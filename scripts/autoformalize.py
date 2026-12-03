#!/usr/bin/env python3
"""
scripts/autoformalize.py
Phase 4: Lean 4 Autoformalization, Soundness/Novelty Gates, Premise Retrieval,
and Subgoal-Decomposing Proof Search with SymPy/Plausible Subgoal Pruning.

Implements:
- Fast cached LEAN_PATH execution via `lean --json --stdin` (zero lake lock contention).
- Upgrade 2 (Stage 3B Gates): Vacuity Check, Novelty Check (`exact?`), Lean-native `plausible` Gate.
- Upgrade 4: ChromaDB Mathlib4 Premise Retrieval passed into formalization & prover prompts.
- Upgrade 3 (Stage 4A/4B): LLM Subgoal Decomposition (`have` skeletons) + Subgoal SymPy/Plausible Pruner.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if REPO_ROOT not in sys.path:
    sys.path.insert(0, REPO_ROOT)

try:
    from scripts.llm_client import generate_text, generate_json, detect_provider
except ImportError:
    try:
        from llm_client import generate_text, generate_json, detect_provider
    except ImportError:
        generate_text = None
        generate_json = None
        detect_provider = None

try:
    from scripts.index_kb import retrieve_premises
except ImportError:
    try:
        from index_kb import retrieve_premises
    except ImportError:
        retrieve_premises = None

try:
    from scripts.evaluate_empirical import evaluate_subgoal_with_sympy
except ImportError:
    try:
        from evaluate_empirical import evaluate_subgoal_with_sympy
    except ImportError:
        evaluate_subgoal_with_sympy = None


DEFAULT_IMPORTS = [
    "import Mathlib.Data.Nat.Basic",
    "import Mathlib.Data.Nat.Prime.Basic",
    "import Mathlib.Data.Nat.ModEq",
    "import Mathlib.Data.Nat.Totient",
    "import Mathlib.Tactic.Ring",
    "import Mathlib.Tactic.Linarith",
    "import Mathlib.Tactic.NormNum",
    "import Mathlib.Tactic.IntervalCases",
]

CORE_FALLBACK_HEADER = """
-- Core Lean 4 definitions fallback when Mathlib is not in path
abbrev ℕ := Nat
def Nat.Prime (p : Nat) : Prop := p > 1 ∧ ∀ m, m ∣ p → m = 1 ∨ m = p
def Nat.ModEq (n a b : Nat) : Prop := a % n = b % n
notation:50 a " ≡ " b " [MOD " n "]" => Nat.ModEq n a b
opaque Nat.totient (n : Nat) : Nat
"""

# Cache LEAN_PATH per working_dir so repeated Lean checks avoid Lake process startup & locks
_LEAN_PATH_CACHE: Dict[str, Optional[str]] = {}


def load_conjectures(filepath: str) -> List[Dict[str, Any]]:
    """Loads conjecture records from a JSON file."""
    if not os.path.exists(filepath):
        print(f"Error: Conjectures file not found: {filepath}", file=sys.stderr)
        return []
    with open(filepath, "r", encoding="utf-8") as f:
        return json.load(f)


def save_conjectures(conjectures: List[Dict[str, Any]], filepath: str, quiet: bool = False):
    """Saves conjecture records to a JSON file."""
    with open(filepath, "w", encoding="utf-8") as f:
        json.dump(conjectures, f, indent=2)
    if not quiet:
        print(f"Updated conjectures saved to '{filepath}'.")


def get_cached_lean_path(working_dir: Optional[str]) -> Optional[str]:
    """Resolves and caches LEAN_PATH inside a Lake project directory."""
    if not working_dir:
        return None
    abs_dir = os.path.abspath(working_dir)
    if abs_dir in _LEAN_PATH_CACHE:
        return _LEAN_PATH_CACHE[abs_dir]

    has_lake = (
        os.path.exists(os.path.join(abs_dir, "lakefile.toml"))
        or os.path.exists(os.path.join(abs_dir, "lakefile.lean"))
    )
    if not has_lake:
        _LEAN_PATH_CACHE[abs_dir] = None
        return None

    try:
        proc = subprocess.run(
            ["lake", "env", os.path.abspath(sys.executable), "-c", "import os; print(os.environ.get('LEAN_PATH', ''))"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            cwd=abs_dir,
            timeout=30,
        )
        lp = proc.stdout.strip()
        if proc.returncode == 0 and lp:
            _LEAN_PATH_CACHE[abs_dir] = lp
            return lp
    except Exception:
        pass

    _LEAN_PATH_CACHE[abs_dir] = None
    return None


def _parse_lean_json_lines(stdout: str) -> List[Dict[str, Any]]:
    """Parses line-delimited JSON diagnostics emitted by `lean --json`."""
    messages = []
    for line in stdout.strip().splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            messages.append(json.loads(line))
        except json.JSONDecodeError:
            pass
    return messages


def run_lean_checker(lean_source: str, working_dir: Optional[str] = None, timeout: int = 90) -> Tuple[int, List[Dict[str, Any]], str]:
    """
    Invokes the Lean 4 compiler on `lean_source` with `--json` diagnostics.
    Uses cached LEAN_PATH + `lean --json --stdin` when available to eliminate Lake startup
    overhead and OneDrive temp-file locks; falls back to `lake env lean --json <temp>`.
    Returns (return_code, diagnostic_messages_list, raw_stderr).
    """
    abs_cwd = os.path.abspath(working_dir) if working_dir and os.path.exists(working_dir) else os.getcwd()
    lean_path = get_cached_lean_path(working_dir)

    if lean_path:
        env = os.environ.copy()
        env["LEAN_PATH"] = lean_path
        try:
            proc = subprocess.run(
                ["lean", "--json", "--stdin"],
                input=lean_source,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                env=env,
                cwd=abs_cwd,
                timeout=timeout,
            )
            return proc.returncode, _parse_lean_json_lines(proc.stdout), proc.stderr
        except subprocess.TimeoutExpired:
            return 1, [{"severity": "error", "data": f"Compilation timed out after {timeout}s"}], "Timeout"
        except Exception:
            pass

    # Fallback path via temp file (when no lake project or LEAN_PATH resolution failed)
    if working_dir and os.path.exists(working_dir):
        temp_lean_path = os.path.join(abs_cwd, f"_temp_eval_{os.getpid()}.lean")
        with open(temp_lean_path, "w", encoding="utf-8") as f:
            f.write(lean_source)
    else:
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
            f.write(lean_source)
            temp_lean_path = os.path.abspath(f.name)

    try:
        cmd = ["lean", "--json", temp_lean_path]
        if working_dir and (os.path.exists(os.path.join(abs_cwd, "lakefile.toml")) or os.path.exists(os.path.join(abs_cwd, "lakefile.lean"))):
            cmd = ["lake", "env", "lean", "--json", temp_lean_path]

        try:
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                cwd=abs_cwd,
                timeout=timeout,
            )
        except subprocess.TimeoutExpired:
            return 1, [{"severity": "error", "data": f"Compilation timed out after {timeout}s"}], "Timeout"

        return proc.returncode, _parse_lean_json_lines(proc.stdout), proc.stderr
    finally:
        try:
            if os.path.exists(temp_lean_path):
                os.remove(temp_lean_path)
        except Exception:
            pass


def check_mathlib_available(working_dir: Optional[str] = None) -> bool:
    """Checks whether Mathlib imports are accessible in the current Lean environment."""
    if not working_dir or not os.path.exists(working_dir):
        return False
    pkg_mathlib = os.path.join(working_dir, ".lake", "packages", "mathlib")
    if not os.path.exists(pkg_mathlib):
        return False
    test_code = "import Mathlib.Data.Nat.Basic\n#check Nat\n"
    ret, msgs, _ = run_lean_checker(test_code, working_dir=working_dir, timeout=60)
    has_error = any(m.get("severity") == "error" for m in msgs)
    return ret == 0 and not has_error


def clean_statement_syntax(stmt: str) -> str:
    """Normalizes whitespace and strips trailing proof blocks or comments from a Lean 4 statement."""
    s = stmt.strip()
    s = re.sub(r':=\s*(?:by\s+.*|sorry.*)$', '', s, flags=re.DOTALL).strip()
    return s


def extract_signature_prefix(stmt_clean: str) -> Optional[str]:
    """
    Extracts the declaration header (`theorem/lemma name (binders)`) before the top-level unnested `:`.
    """
    depth = 0
    for i, ch in enumerate(stmt_clean):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            return stmt_clean[:i].strip()
    return None


def rename_theorem_decl(stmt_clean: str, new_name: str) -> str:
    """Replaces the theorem/lemma identifier name so multiple gates can share one file cleanly."""
    return re.sub(r'^(?:theorem|lemma|example)\s+([A-Za-z0-9_.\']+)?', f'theorem {new_name}', stmt_clean, count=1)


def _format_premises_block(premises: Optional[List[Dict[str, Any]]]) -> str:
    """Formats retrieved Mathlib4 premises for injection into LLM prompts."""
    if not premises:
        return ""
    lines = ["Retrieved Mathlib4 Premises (available via DEFAULT_IMPORTS or standard Nat/Prime/ModEq/Totient):"]
    for p in premises:
        sig = p.get("signature") or p.get("lean4_signature") or ""
        lname = p.get("lemma_name") or ""
        desc = p.get("description") or ""
        lines.append(f"- {lname}: `{sig}`" + (f" — {desc}" if desc else ""))
    return "\n".join(lines)


def autoformalize_with_llm(
    conjecture: Dict[str, Any],
    provider: Optional[str] = None,
    api_key: Optional[str] = None,
    model: Optional[str] = None,
    few_shot_seeds: Optional[List[Dict[str, Any]]] = None,
    retrieved_premises: Optional[List[Dict[str, Any]]] = None,
    error_feedback: Optional[List[str]] = None,
) -> Optional[str]:
    """
    Translates an informal mathematical statement into a typed Lean 4 theorem signature
    using LLM API (Gemini or OpenAI), enriched with retrieved Mathlib4 premises.
    """
    informal = conjecture.get("informal_statement", "")
    test_vars = conjecture.get("test_variables", [])

    system_instruction = (
        "You are an expert formal mathematician specializing in Lean 4 and Mathlib4. "
        "Translate informal Elementary Number Theory conjectures into valid Lean 4 theorem signatures.\n"
        "RULES:\n"
        "1. Use ONLY notations from `Mathlib.Data.Nat.Basic`, `Mathlib.Data.Nat.Prime.Basic`, `Mathlib.Data.Nat.ModEq`, and `Mathlib.Data.Nat.Totient`.\n"
        "2. Quantify variables over `ℕ`, use explicit `(hp : Nat.Prime p)` (NEVER `[Fact p.Prime]`), and use `≡ ... [MOD ...]` (NEVER `[ZMOD ...]`).\n"
        "3. Beware of Lean 4 natural number truncated subtraction: enforce appropriate hypotheses (e.g. p > 3) "
        "so subtraction on ℕ does not silently truncate to 0.\n"
        "4. Output ONLY the theorem declaration line without markdown or explanations, e.g. "
        "'theorem prime_example (p : ℕ) (hp : Nat.Prime p) : ...' "
        "Do NOT include proofs, ':= by', or 'sorry'."
    )

    prompt = (
        f"Translate the following informal Elementary Number Theory conjecture into a single, valid Lean 4 theorem signature.\n"
        f"Informal Statement: {informal}\n"
        f"Test Variables: {json.dumps(test_vars)}\n"
    )

    if error_feedback:
        prompt += f"\nPrevious Lean 4 statement `{conjecture.get('lean4_statement', '')}` failed with compiler error(s):\n" + "\n".join(error_feedback[:2]) + "\nFix the Lean 4 signature.\n"

    if retrieved_premises:
        prompt += "\n" + _format_premises_block(retrieved_premises) + "\n"

    if few_shot_seeds:
        prompt += "\nExamples from Knowledge Base:\n"
        for s in few_shot_seeds[:3]:
            prompt += f"- Informal: {s.get('informal_statement')}\n  Lean 4: {s.get('lean4_signature')}\n"

    if generate_text:
        res, used_prov = generate_text(
            prompt=prompt,
            system_instruction=system_instruction,
            provider=provider,
            api_key=api_key,
            model=model,
            temperature=0.0,
        )
        if res:
            print(f"  Autoformalized with {used_prov}", flush=True)
            return clean_statement_syntax(res)

    openai_key = api_key or os.environ.get("OPENAI_API_KEY", "")
    if provider in (None, "openai") and openai_key.startswith(("sk-", "sk-proj-")):
        try:
            from openai import OpenAI
            client = OpenAI(api_key=openai_key)
            resp = client.chat.completions.create(
                model=model or "gpt-4o-mini",
                messages=[
                    {"role": "system", "content": system_instruction},
                    {"role": "user", "content": prompt},
                ],
                temperature=0.0,
            )
            content = resp.choices[0].message.content.strip()
            content = re.sub(r'^```(?:lean4?|lean)?', '', content).strip()
            content = re.sub(r'```$', '', content).strip()
            return clean_statement_syntax(content)
        except Exception as e:
            print(f"Warning: LLM autoformalization call failed: {e}", file=sys.stderr)
    return None


# ---------------------------------------------------------------------------
# Upgrade 2 (Stage 3B): Lean 4 Semantic Soundness & Novelty Gates
# ---------------------------------------------------------------------------

def run_lean_soundness_gates(
    statement: str,
    use_mathlib: bool = True,
    working_dir: Optional[str] = None,
    exact_timeout: int = 40,
    plausible_timeout: int = 45,
    verbose: bool = False,
) -> Dict[str, Any]:
    """
    Runs the three Stage 3B automated Lean 4 checks on a candidate theorem statement:
      0. Elaboration Check (`by sorry`) -> rejects syntax/type errors early.
      1. Vacuity Check (`: False := by first | omega | aesop`) -> catches contradictory hypotheses.
      2. Lean-native Counterexample Gate (`by plausible`) -> catches semantic translation bugs (e.g. ℕ subtraction).
      3. Novelty Check (`by exact?`) -> flags theorems already provable in 1 line by Mathlib.

    Returns a structured gate report dict.
    """
    stmt_clean = clean_statement_syntax(statement)
    base_header = "\n".join(DEFAULT_IMPORTS) + "\n\n" if use_mathlib else CORE_FALLBACK_HEADER + "\n\n"

    report: Dict[str, Any] = {
        "elaboration_ok": False,
        "compiler_errors": [],
        "vacuity_status": "unchecked",
        "plausible_status": "unchecked",
        "lean_counterexample": None,
        "novelty_status": "unchecked",
        "already_in_mathlib": False,
        "mathlib_exact_match": None,
        "gate_passed": False,
        "rejection_reason": None,
    }

    # Gate 0: Syntax & Type Elaboration Check
    sorry_src = f"{base_header}{stmt_clean} := by\n  sorry\n"
    ret, msgs, stderr = run_lean_checker(sorry_src, working_dir=working_dir, timeout=60)
    errors = [m.get("data", "") for m in msgs if m.get("severity") == "error"]
    if errors or ret != 0:
        if not errors:
            errors = [m.get("data", "") for m in msgs if m.get("data")]
            if not errors and stderr:
                errors = [stderr.strip()]
            if not errors:
                errors = [f"Compilation failed with exit code {ret}"]
        report["compiler_errors"] = errors
        report["rejection_reason"] = "type_error"
        return report

    report["elaboration_ok"] = True

    # Gate 1 & Gate 2: Combined Vacuity Check + Plausible Counterexample Check (single Lean call)
    sig_prefix = extract_signature_prefix(stmt_clean)
    vac_tactic = "first | omega | aesop" if use_mathlib else "omega"

    if use_mathlib and sig_prefix:
        vac_decl = f"{rename_theorem_decl(sig_prefix, '_gate_vacuity')} : False := by\n  {vac_tactic}"
        plaus_decl = f"{rename_theorem_decl(stmt_clean, '_gate_plausible')} := by\n  plausible (config := {{ sorryIfNoTestable := true, numInst := 100 }})"
        gate_header = "\n".join(DEFAULT_IMPORTS + ["import Plausible"]) + "\n\n"
        header_lines = len(gate_header.splitlines())
        vac_start_line = header_lines + 1
        plaus_start_line = vac_start_line + len(vac_decl.splitlines()) + 1
        combined_src = f"{gate_header}{vac_decl}\n\n{plaus_decl}\n"

        _, g_msgs, _ = run_lean_checker(combined_src, working_dir=working_dir, timeout=plausible_timeout)

        vac_msgs = [m for m in g_msgs if (m.get("pos") or {}).get("line", 0) < plaus_start_line]
        plaus_msgs = [m for m in g_msgs if (m.get("pos") or {}).get("line", 0) >= plaus_start_line]

        # Analyze Vacuity Gate
        vac_errors = [m for m in vac_msgs if m.get("severity") == "error"]
        vac_sorry = [m for m in vac_msgs if m.get("severity") == "warning" and "sorry" in m.get("data", "")]
        if not vac_errors and not vac_sorry:
            report["vacuity_status"] = "vacuous"
            report["rejection_reason"] = "vacuously_true"
            report["compiler_errors"] = ["Hypotheses alone derive False via `first | omega | aesop` (vacuously true theorem)."]
            if verbose:
                print("  [Stage 3B Gate] FAILED Vacuity Check: hypotheses entail False!", flush=True)
            return report
        report["vacuity_status"] = "consistent"

        # Analyze Plausible Gate
        ce_msgs = [m.get("data", "") for m in plaus_msgs if m.get("severity") == "error" and "Found a counter-example!" in m.get("data", "")]
        if ce_msgs:
            ce_text = ce_msgs[0].strip()
            report["plausible_status"] = "counterexample_found"
            report["lean_counterexample"] = ce_text
            report["rejection_reason"] = "lean_counterexample"
            report["compiler_errors"] = [ce_text]
            if verbose:
                print(f"  [Stage 3B Gate] FAILED `plausible` Gate: {ce_text.splitlines()[1] if len(ce_text.splitlines()) > 1 else ce_text}", flush=True)
            return report

        info_msgs = [m.get("data", "") for m in plaus_msgs if "Unable to find a counter-example" in m.get("data", "")]
        report["plausible_status"] = "passed" if info_msgs else "inconclusive"
        if verbose:
            print(f"  [Stage 3B Gate] Vacuity=consistent | Plausible={report['plausible_status']}", flush=True)
    elif sig_prefix:
        # Core fallback without Mathlib/Plausible: run vacuity check only
        vac_decl = f"{rename_theorem_decl(sig_prefix, '_gate_vacuity')} : False := by\n  {vac_tactic}\n"
        v_ret, v_msgs, _ = run_lean_checker(f"{base_header}{vac_decl}", working_dir=working_dir, timeout=30)
        v_errors = [m for m in v_msgs if m.get("severity") == "error"]
        if v_ret == 0 and not v_errors:
            report["vacuity_status"] = "vacuous"
            report["rejection_reason"] = "vacuously_true"
            report["compiler_errors"] = ["Hypotheses alone derive False (vacuously true)."]
            return report
        report["vacuity_status"] = "consistent"
        report["plausible_status"] = "skipped_no_mathlib"

    # Gate 3: Novelty Check via `exact?`
    if use_mathlib:
        exact_src = f"{base_header}{stmt_clean} := by\n  exact?\n"
        e_ret, e_msgs, _ = run_lean_checker(exact_src, working_dir=working_dir, timeout=exact_timeout)
        e_errors = [m.get("data", "") for m in e_msgs if m.get("severity") == "error"]
        e_infos = [m.get("data", "") for m in e_msgs if m.get("severity") == "information" and "Try this:" in m.get("data", "")]
        e_sorry = [m for m in e_msgs if m.get("severity") == "warning" and "sorry" in m.get("data", "")]

        if any("timed out" in err.lower() for err in e_errors):
            report["novelty_status"] = "exact_timeout"
        elif e_ret == 0 and not e_errors and not e_sorry:
            matched_line = ""
            if e_infos:
                lines = [ln.strip() for ln in e_infos[0].splitlines() if "exact " in ln]
                matched_line = re.sub(r'^\[apply\]\s*', '', lines[0]) if lines else e_infos[0].strip()
            report["novelty_status"] = "already_in_mathlib"
            report["already_in_mathlib"] = True
            report["mathlib_exact_match"] = matched_line or "exact? closed goal"
            if verbose:
                print(f"  [Stage 3B Gate] Novelty Check (`exact?`): ALREADY IN MATHLIB -> {report['mathlib_exact_match']}", flush=True)
        else:
            report["novelty_status"] = "novel_or_non_trivial"
            if verbose:
                print("  [Stage 3B Gate] Novelty Check (`exact?`): Passed (not a 1-line Mathlib lemma)", flush=True)

    report["gate_passed"] = True
    return report


# ---------------------------------------------------------------------------
# Upgrade 3 (Stage 4A & 4B): Subgoal Decomposition & Subgoal SymPy Pruning
# ---------------------------------------------------------------------------

def extract_have_subgoals(proof_body: str) -> List[Dict[str, str]]:
    """
    Extracts `have <name> : <proposition> := ...` subgoals from a Lean 4 tactic proof body.
    """
    subgoals: List[Dict[str, str]] = []
    seen = set()
    # Match `have h_name : prop :=` allowing `=` and type annotations inside `prop`
    pattern = re.compile(r'\bhave\s+([A-Za-z0-9_\']+)\s*:\s*((?:(?!:=).)+?)\s*:=', re.DOTALL)
    for m in pattern.finditer(proof_body):
        name = m.group(1).strip()
        prop = re.sub(r'\s+', ' ', m.group(2)).strip()
        key = (name, prop)
        if prop and key not in seen:
            seen.add(key)
            subgoals.append({"name": name, "statement": prop})
    return subgoals


def _indent_proof_body(body: str) -> str:
    """Normalizes indentation of a Lean tactic proof block under `:= by`."""
    lines = body.strip().splitlines()
    if lines and lines[0].strip() in ("by", ":= by"):
        lines = lines[1:]
    # Strip minimum common leading indentation
    non_empty = [ln for ln in lines if ln.strip()]
    if not non_empty:
        return "  sorry"
    min_indent = min(len(ln) - len(ln.lstrip()) for ln in non_empty)
    normalized = [("  " + ln[min_indent:]) if ln.strip() else "" for ln in lines]
    return "\n".join(normalized)


def prune_subgoals(
    subgoals: List[Dict[str, str]],
    conjecture: Dict[str, Any],
    stmt_clean: str,
    use_mathlib: bool = True,
    working_dir: Optional[str] = None,
    use_plausible_fallback: bool = True,
    verbose: bool = False,
) -> Tuple[bool, Optional[Dict[str, Any]]]:
    """
    Stage 4B: Tests every intermediate `have` subgoal with SymPy (`evaluate_subgoal_with_sympy`),
    and optionally falls back to Lean `plausible` if SymPy cannot parse the proposition.
    Returns (all_plausible, first_falsified_record_or_None).
    """
    test_vars = conjecture.get("test_variables", [])
    sig_prefix = extract_signature_prefix(stmt_clean)
    header = "\n".join(DEFAULT_IMPORTS + ["import Plausible"]) + "\n\n"

    for sg in subgoals:
        sg_name = sg.get("name", "h")
        sg_stmt = sg.get("statement", "").strip()
        if not sg_stmt:
            continue

        # 1. SymPy empirical test
        if evaluate_subgoal_with_sympy and test_vars:
            status, ce, bound = evaluate_subgoal_with_sympy(
                sg_stmt,
                test_variables=test_vars,
                max_prime=500,
                max_n=150,
                max_samples=80,
                verbose=False,
            )
            if status == "refuted" and ce:
                if verbose:
                    print(f"    [Stage 4B Pruner] PRUNED `have {sg_name} : {sg_stmt}` via SymPy -> {ce.get('discrepancy')}", flush=True)
                return False, {
                    "subgoal_name": sg_name,
                    "subgoal_statement": sg_stmt,
                    "pruned_by": "sympy",
                    "counterexample": ce,
                }
            elif status == "empirically_plausible":
                if verbose:
                    print(f"    [Stage 4B Pruner] `have {sg_name} : {sg_stmt}` OK (SymPy bound={bound})", flush=True)
                continue

        # 2. Optional Lean `plausible` fallback for propositions SymPy couldn't parse
        if use_plausible_fallback and use_mathlib and sig_prefix:
            # Only test closed predicates (no references to earlier `have` local variables)
            prior_names = {s.get("name", "") for s in subgoals if s is not sg}
            if any(re.search(rf'\b{re.escape(pn)}\b', sg_stmt) for pn in prior_names if pn):
                continue
            check_decl = f"{rename_theorem_decl(sig_prefix, '_subgoal_check')} : {sg_stmt} := by\n  plausible (config := {{ sorryIfNoTestable := true, numInst := 60 }})\n"
            _, p_msgs, _ = run_lean_checker(f"{header}{check_decl}", working_dir=working_dir, timeout=30)
            ce_msgs = [m.get("data", "") for m in p_msgs if m.get("severity") == "error" and "Found a counter-example!" in m.get("data", "")]
            if ce_msgs:
                if verbose:
                    print(f"    [Stage 4B Pruner] PRUNED `have {sg_name} : {sg_stmt}` via Lean `plausible`", flush=True)
                return False, {
                    "subgoal_name": sg_name,
                    "subgoal_statement": sg_stmt,
                    "pruned_by": "lean_plausible",
                    "counterexample": {"discrepancy": ce_msgs[0].strip()},
                }

    return True, None


def propose_subgoal_proof_with_llm(
    conjecture: Dict[str, Any],
    stmt_clean: str,
    retrieved_premises: Optional[List[Dict[str, Any]]] = None,
    feedback: Optional[str] = None,
    provider: Optional[str] = None,
    api_key: Optional[str] = None,
    model: Optional[str] = None,
    temperature: float = 0.0,
) -> Tuple[List[Dict[str, str]], Optional[str]]:
    """
    Stage 4A: Prompts LLM to decompose a Lean 4 theorem into intermediate `have` subgoals
    using retrieved Mathlib4 premises and feedback from prior SymPy/Lean failures.
    Returns (subgoals_list, proof_body_str).
    """
    if not generate_json:
        return [], None

    system_instruction = (
        "You are an expert Lean 4 + Mathlib4 formal theorem prover. "
        "Prove the Elementary Number Theory theorem cleanly using 3 to 7 concise `have` subgoals.\n"
        "IMPORTANT CONSTRAINTS:\n"
        "1. Available imports ONLY:\n"
        "   Mathlib.Data.Nat.Basic, Mathlib.Data.Nat.Prime.Basic, Mathlib.Data.Nat.ModEq, "
        "   Mathlib.Data.Nat.Totient, Mathlib.Tactic.Ring, Mathlib.Tactic.Linarith, "
        "   Mathlib.Tactic.NormNum, Mathlib.Tactic.IntervalCases.\n"
        "2. Do NOT use `sorry` or `admit`, and NEVER invent constants like `Nat.sub_mod` (it does NOT exist).\n"
        "3. `Nat.dvd_iff_mod_eq_zero` has IMPLICIT arguments: write `rw [Nat.dvd_iff_mod_eq_zero] at h` with NO extra arguments.\n"
        "4. `omega` ONLY reads `%` (modulo), NOT `∣` (`¬2 ∣ p`) and NOT powers (`p^2`). Always convert EVERY `¬(d ∣ p)` to `p % d ≠ 0` FIRST!\n"
        "5. Follow these VERIFIED Lean 4.35 templates:\n"
        "   - Prime non-divisibility -> modulo hypothesis (`omega` readable):\n"
        "     `have hm2 : p % 2 = 1 := by have h2 : ¬(2 ∣ p) := fun h => by have := (Nat.Prime.dvd_iff_eq hp (by decide)).mp h; omega; rw [Nat.dvd_iff_mod_eq_zero] at h2; omega`\n"
        "     `have hm3 : p % 3 ≠ 0 := by have h3 : ¬(3 ∣ p) := fun h => by have := (Nat.Prime.dvd_iff_eq hp (by decide)).mp h; omega; rw [Nat.dvd_iff_mod_eq_zero] at h3; exact h3`\n"
        "   - Power positivity: `have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)`\n"
        "   - Modular power reduction (use `(try norm_num at *); (try omega)` to avoid `No goals to be solved`):\n"
        "     ```lean\n"
        "     have hmod : p ^ 2 % 24 = 1 := by\n"
        "       rw [Nat.pow_mod]\n"
        "       have hlt : p % 24 < 24 := Nat.mod_lt p (by decide)\n"
        "       interval_cases h : p % 24 <;> (try norm_num) <;> try omega\n"
        "     ```\n"
        "   - Closing `M ∣ (p ^ k - 1)` once `p ^ k % M = 1` and `1 ≤ p ^ k`: `exact Nat.dvd_of_mod_eq_zero (by omega)`.\n"
        "   - Closing `[MOD m]`: `change a % m = b % m; rw [Nat.pow_mod]; have hlt : p % m < m := Nat.mod_lt p (by decide); interval_cases h : p % m <;> (try norm_num) <;> try omega`.\n"
        "   - Closing `a * b ∣ c` for coprime factors (`24 = 8 * 3`, `240 = 16 * 15`):\n"
        "     `exact (by decide : Nat.Coprime 16 15).mul_dvd_of_dvd_of_dvd hd16 hd15`\n"
        "6. Return STRICT JSON matching:\n"
        "{\n"
        '  "subgoals": [{"name": "h1", "statement": "p % 2 = 1"}],\n'
        '  "proof_body": "have hm2 : p % 2 = 1 := by ...\\n..."\n'
        "}"
    )

    prompt = (
        f"Informal Conjecture: {conjecture.get('informal_statement', '')}\n"
        f"Lean 4 Theorem Signature:\n{stmt_clean}\n"
    )
    if retrieved_premises:
        prompt += "\n" + _format_premises_block(retrieved_premises) + "\n"
    if feedback:
        prompt += f"\nPREVIOUS ATTEMPT FEEDBACK (MUST FIX):\n{feedback}\n"

    data, used_prov = generate_json(
        prompt=prompt,
        system_instruction=system_instruction,
        provider=provider,
        api_key=api_key,
        model=model,
        temperature=temperature,
    )
    if not isinstance(data, dict):
        return [], None

    proof_body = (data.get("proof_body") or "").strip()
    if not proof_body:
        return [], None

    raw_sgs = data.get("subgoals") if isinstance(data.get("subgoals"), list) else []
    parsed_sgs: List[Dict[str, str]] = []
    seen = set()
    for sg in raw_sgs:
        if isinstance(sg, dict) and sg.get("statement"):
            nm = str(sg.get("name", "h")).strip()
            st = str(sg.get("statement", "")).strip()
            if (nm, st) not in seen:
                seen.add((nm, st))
                parsed_sgs.append({"name": nm, "statement": st})
    for sg in extract_have_subgoals(proof_body):
        key = (sg["name"], sg["statement"])
        if key not in seen:
            seen.add(key)
            parsed_sgs.append(sg)

    print(f"    [Stage 4A Planner] Proposed {len(parsed_sgs)} `have` subgoals via {used_prov}", flush=True)
    return parsed_sgs, proof_body


def attempt_proof_tactics(
    statement: str,
    tactics: List[str],
    use_mathlib: bool = True,
    working_dir: Optional[str] = None,
    verbose: bool = False,
    skip_elaboration_check: bool = False,
) -> Tuple[str, Optional[str], List[str]]:
    """
    Attempts fast 1-step tactic proof closure on a theorem statement.
    Bundles candidate tactics via `first | t1 | t2 | ...` into a single Lean invocation
    for speed, then pinpoints the winning tactic when closed.
    Returns (status, proof_script, list_of_compiler_errors).
    """
    stmt_clean = clean_statement_syntax(statement)
    header = "\n".join(DEFAULT_IMPORTS) + "\n\n" if use_mathlib else CORE_FALLBACK_HEADER + "\n\n"

    if not skip_elaboration_check:
        test_sorry_source = f"{header}{stmt_clean} := by\n  sorry\n"
        ret, msgs, stderr = run_lean_checker(test_sorry_source, working_dir=working_dir)
        errors = [m.get("data", "") for m in msgs if m.get("severity") == "error"]
        if errors or ret != 0:
            if not errors:
                errors = [m.get("data", "") for m in msgs if m.get("data")] or ([stderr.strip()] if stderr else [f"Exit code {ret}"])
            if verbose:
                print(f"  Elaboration/Type Error: {errors}", flush=True)
            return "type_error", None, errors

    if not tactics:
        return "unproved", "by sorry", []

    # Fast combined check: `first | omega | ring | decide | ...`
    combined_tactic = "first | " + " | ".join(tactics)
    if verbose:
        print(f"  Attempting 1-step tactic sweep: '{combined_tactic}'...", flush=True)
    c_src = f"{header}{stmt_clean} := by\n  {combined_tactic}\n"
    c_ret, c_msgs, _ = run_lean_checker(c_src, working_dir=working_dir, timeout=60)
    c_errors = [m.get("data", "") for m in c_msgs if m.get("severity") == "error"]
    c_warnings = [m.get("data", "") for m in c_msgs if m.get("severity") == "warning" and "sorry" in m.get("data", "")]

    if c_ret == 0 and not c_errors and not c_warnings:
        # Pinpoint which single tactic succeeded if more than one was provided
        if len(tactics) > 1:
            for tac in tactics:
                p_src = f"{header}{stmt_clean} := by\n  {tac}\n"
                p_ret, p_msgs, _ = run_lean_checker(p_src, working_dir=working_dir, timeout=45)
                p_errs = [m for m in p_msgs if m.get("severity") == "error"]
                p_warns = [m for m in p_msgs if m.get("severity") == "warning" and "sorry" in m.get("data", "")]
                if p_ret == 0 and not p_errs and not p_warns:
                    if verbose:
                        print(f"  -> Proof closed with tactic: 'by {tac}'", flush=True)
                    return "proved", f"by {tac}", []
        return "proved", f"by {combined_tactic}", []

    if verbose:
        print("  -> 1-step tactics did not close the proof.", flush=True)
    return "unproved", "by sorry", []


def attempt_subgoal_decomposition_proof(
    conjecture: Dict[str, Any],
    statement: str,
    use_mathlib: bool = True,
    working_dir: Optional[str] = None,
    retrieved_premises: Optional[List[Dict[str, Any]]] = None,
    provider: Optional[str] = None,
    api_key: Optional[str] = None,
    model: Optional[str] = None,
    max_rounds: int = 3,
    verbose: bool = False,
) -> Tuple[str, str, List[str], List[Dict[str, Any]]]:
    """
    Executes Upgrade 3 (Stage 4A + Stage 4B):
      - Prompts LLM to propose a structured `have` subgoal skeleton using Stage 4 ChromaDB premises.
      - Runs Stage 4B SymPy + Lean `plausible` pruner on every intermediate `have` subgoal.
      - If a subgoal is falsified, prunes immediately without wasting Lean compile cycles and feeds
        the exact counterexample back to the LLM.
      - If all subgoals survive, verifies the complete proof script in Lean 4.
    Returns (status, proof_script, compiler_errors, pruning_history).
    """
    stmt_clean = clean_statement_syntax(statement)
    header = "\n".join(DEFAULT_IMPORTS) + "\n\n" if use_mathlib else CORE_FALLBACK_HEADER + "\n\n"
    pruning_history: List[Dict[str, Any]] = []
    feedback: Optional[str] = None
    last_errors: List[str] = []

    for rnd in range(1, max_rounds + 1):
        if verbose:
            print(f"  [Stage 4A] Subgoal Decomposition Round {rnd}/{max_rounds}...", flush=True)

        round_temp = 0.0 if rnd == 1 else min(0.25, 0.1 * rnd)
        subgoals, proof_body = propose_subgoal_proof_with_llm(
            conjecture=conjecture,
            stmt_clean=stmt_clean,
            retrieved_premises=retrieved_premises,
            feedback=feedback,
            provider=provider,
            api_key=api_key,
            model=model,
            temperature=round_temp,
        )
        if not proof_body:
            if verbose:
                print("    [Stage 4A] LLM did not return a candidate proof skeleton.", flush=True)
            break

        if "sorry" in proof_body or "admit" in proof_body:
            feedback = "Your proof_body contained `sorry` or `admit`. Provide a complete proof without placeholders."
            pruning_history.append({"round": rnd, "event": "rejected_placeholder"})
            continue

        # Stage 4B: Subgoal Counterexample Pruner
        if subgoals:
            all_ok, falsified = prune_subgoals(
                subgoals=subgoals,
                conjecture=conjecture,
                stmt_clean=stmt_clean,
                use_mathlib=use_mathlib,
                working_dir=working_dir,
                verbose=verbose,
            )
            if not all_ok and falsified:
                ce_info = falsified["counterexample"]
                print(
                    f"    [Stage 4B Round {rnd} Pruner] PRUNED `{falsified['subgoal_name']} : {falsified['subgoal_statement']}` "
                    f"({falsified['pruned_by']}: {ce_info.get('discrepancy', ce_info)})",
                    flush=True,
                )
                pruning_history.append({"round": rnd, "event": "subgoal_pruned", **falsified})
                feedback = (
                    f"Your intermediate subgoal `have {falsified['subgoal_name']} : {falsified['subgoal_statement']}` is FALSE!\n"
                    f"Pruned by {falsified['pruned_by']} with counterexample: {json.dumps(ce_info)}.\n"
                    "Revise the subgoal statements and proof skeleton so every `have` step holds across the entire domain."
                )
                continue

        # Compile full candidate proof in Lean 4
        indented_body = _indent_proof_body(proof_body)
        full_src = f"{header}{stmt_clean} := by\n{indented_body}\n"
        ret, msgs, stderr = run_lean_checker(full_src, working_dir=working_dir, timeout=60)
        errors = [m.get("data", "") for m in msgs if m.get("severity") == "error"]
        sorry_warns = [m.get("data", "") for m in msgs if m.get("severity") == "warning" and "sorry" in m.get("data", "")]

        if ret == 0 and not errors and not sorry_warns:
            print(f"  -> [Stage 4] PROVED via {len(subgoals)}-step `have` decomposition (Round {rnd})!", flush=True)
            return "proved", f"by\n{indented_body}", [], pruning_history

        if not errors:
            errors = [stderr.strip()] if stderr else [f"Lean failed with exit code {ret}"]
        last_errors = errors
        pruning_history.append({"round": rnd, "event": "lean_compiler_error", "errors": errors[:3]})

        err_blob = "\n".join(errors[:3])
        hints = []
        if "Unknown constant `Nat.sub_mod`" in err_blob:
            hints.append(
                "HINT: `Nat.sub_mod` does NOT exist in Mathlib4. Instead prove `have hmod : p ^ k % M = 1 := by ...` "
                "and `have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)`, then `exact Nat.dvd_of_mod_eq_zero (by omega)`."
            )
        if "Function expected at" in err_blob and "Nat.dvd_iff_mod_eq_zero" in err_blob:
            hints.append(
                "HINT: `Nat.dvd_iff_mod_eq_zero` has implicit arguments `{m n}`; write `rw [Nat.dvd_iff_mod_eq_zero] at h` "
                "with NO positional arguments."
            )
        if "No goals to be solved" in err_blob:
            hints.append(
                "HINT: `No goals to be solved` happens when `<;> omega` runs on a branch already closed by `norm_num`. "
                "Use `interval_cases h : p % M <;> (try norm_num) <;> try omega`."
            )
        if "interval_cases failed" in err_blob and "upper bound" in err_blob:
            hints.append("HINT: Add `have hlt : p % M < M := Nat.mod_lt p (by decide)` right before `interval_cases h : p % M`.")
        if "Did not find an occurrence of the pattern" in err_blob and "% ?n" in err_blob:
            hints.append("HINT: Prove `have hmod : p ^ k % M = 1 := by rw [Nat.pow_mod]; ...` FIRST before proving `(p ^ k - 1) % M = 0`.")
        if "unsolved goals" in err_blob and "∣" in err_blob and ("interval_cases" in proof_body or "% " in err_blob):
            hints.append(
                "HINT: `omega` cannot use `¬(2 ∣ p)` or `¬(3 ∣ p)` directly! Rewrite them via "
                "`rw [Nat.dvd_iff_mod_eq_zero] at h2` so `p % 2 = 1` and `p % 3 ≠ 0` are in context BEFORE `interval_cases`."
            )
        if "omega could not prove" in err_blob and "^" in (proof_body + stmt_clean):
            hints.append(
                "HINT: `omega` cannot handle powers (`^`). Use `rw [Nat.pow_mod]` + "
                "`have hlt : p % M < M := Nat.mod_lt p (by decide)` + "
                "`interval_cases h : p % M <;> (try norm_num) <;> try omega`."
            )
        if ("linarith failed" in err_blob or "nlinarith" in err_blob) and "^" in proof_body:
            hints.append("HINT: For `1 ≤ p ^ k`, use `Nat.one_le_pow k p (by omega)` instead of `linarith`/`nlinarith`.")
        if "Nat.Prime.dvd_iff_eq" in proof_body and "type mismatch" in err_blob:
            hints.append("HINT: `(Nat.Prime.dvd_iff_eq hp (by decide)).mp h` yields `p = a` (not `a = p`); just pass `; omega`.")

        feedback = "Lean 4 compiler reported errors on your proof:\n" + err_blob
        if hints:
            feedback += "\n" + "\n".join(hints)
        first_err_line = errors[0].replace("\n", " | ")[:140]
        print(f"    [Stage 4 Round {rnd} Compiler Error] {first_err_line}", flush=True)

    return "unproved", "by sorry", last_errors, pruning_history


def process_autoformalization(
    input_file: str,
    output_file: str,
    lean_output_file: str,
    tactics: List[str],
    only_plausible: bool = True,
    target_id: Optional[str] = None,
    working_dir: Optional[str] = None,
    db_dir: Optional[str] = "chroma_db",
    use_llm: bool = False,
    provider: Optional[str] = None,
    api_key: Optional[str] = None,
    model: Optional[str] = None,
    skip_gates: bool = False,
    max_subgoal_rounds: int = 3,
    verbose: bool = False,
):
    """
    Orchestrates Stage 3B & Stage 4:
      1. ChromaDB Premise Retrieval (Upgrade 4)
      2. Autoformalization (LLM if enabled)
      3. Lean 4 Semantic & Novelty Gates: Vacuity + `plausible` + `exact?` (Upgrade 2)
      4. 1-step tactics + LLM Subgoal Decomposition & Subgoal SymPy Pruner (Upgrade 3)
    """
    conjectures = load_conjectures(input_file)
    if not conjectures:
        return

    print(f"Loaded {len(conjectures)} conjectures from '{input_file}'.", flush=True)
    mathlib_ready = check_mathlib_available(working_dir=working_dir)
    print(f"Lean 4 Environment: Mathlib available = {mathlib_ready}", flush=True)

    proved_count = 0
    known_mathlib_count = 0
    unproved_count = 0
    rejected_gate_count = 0
    type_err_count = 0

    lean_file_entries = []

    for c in conjectures:
        cid = c.get("conjecture_id", "")
        if target_id and cid != target_id:
            continue

        status_emp = c.get("verification_status", "")
        if only_plausible and status_emp != "empirically_plausible":
            continue

        print(f"\nProcessing [{cid}]: \"{c.get('informal_statement')}\"", flush=True)

        # Upgrade 4: Retrieve relevant Mathlib4 lemmas from ChromaDB for Stage 4
        retrieved_premises: List[Dict[str, Any]] = []
        if retrieve_premises and db_dir and os.path.exists(db_dir):
            query_txt = f"{c.get('informal_statement', '')} {c.get('lean4_statement', '')}"
            retrieved_premises = retrieve_premises(db_dir, query_txt, top_k=6)
            c["retrieved_premises"] = [p["lemma_name"] for p in retrieved_premises]
            if retrieved_premises:
                print(f"  [Upgrade 4 RAG] Retrieved Mathlib4 premises: {', '.join(c['retrieved_premises'][:5])}", flush=True)

        # Obtain or normalize Lean 4 statement (re-autoformalize if missing or uses unimported [ZMOD]/[Fact])
        lean_stmt = c.get("lean4_statement")
        needs_formalization = (not lean_stmt) or ("[ZMOD" in lean_stmt) or ("[Fact" in lean_stmt)
        if needs_formalization and use_llm:
            print("  Querying LLM for autoformalization...", flush=True)
            new_stmt = autoformalize_with_llm(
                c,
                provider=provider,
                api_key=api_key,
                model=model,
                retrieved_premises=retrieved_premises,
            )
            if new_stmt:
                lean_stmt = new_stmt
                c["lean4_statement"] = new_stmt
                print(f"  Autoformalized: {lean_stmt}", flush=True)

        if not lean_stmt:
            print(f"  Skipping [{cid}]: No Lean 4 statement available.", flush=True)
            continue

        # Upgrade 2 (Stage 3B): Automated Lean 4 Soundness & Novelty Gates
        gate_report: Dict[str, Any] = {}
        if not skip_gates:
            gate_report = run_lean_soundness_gates(
                lean_stmt,
                use_mathlib=mathlib_ready,
                working_dir=working_dir,
                verbose=verbose,
            )
            # If signature had an elaboration error and LLM is available, attempt one autoformalization repair
            if gate_report.get("rejection_reason") == "type_error" and use_llm:
                print("  Elaboration error on initial signature; repairing with LLM...", flush=True)
                repaired_stmt = autoformalize_with_llm(
                    c,
                    provider=provider,
                    api_key=api_key,
                    model=model,
                    retrieved_premises=retrieved_premises,
                    error_feedback=gate_report.get("compiler_errors"),
                )
                if repaired_stmt:
                    lean_stmt = repaired_stmt
                    c["lean4_statement"] = repaired_stmt
                    print(f"  Repaired signature: {lean_stmt}", flush=True)
                    gate_report = run_lean_soundness_gates(
                        lean_stmt,
                        use_mathlib=mathlib_ready,
                        working_dir=working_dir,
                        verbose=verbose,
                    )
            c["gate_results"] = {
                "vacuity_status": gate_report["vacuity_status"],
                "plausible_status": gate_report["plausible_status"],
                "novelty_status": gate_report["novelty_status"],
                "already_in_mathlib": gate_report["already_in_mathlib"],
                "mathlib_exact_match": gate_report["mathlib_exact_match"],
            }
            c["already_in_mathlib"] = gate_report["already_in_mathlib"]

            if not gate_report["gate_passed"]:
                reason = gate_report["rejection_reason"] or "type_error"
                c["proof_status"] = reason
                c["proof_script"] = "by sorry"
                c["compiler_errors"] = gate_report["compiler_errors"]
                if reason == "type_error":
                    type_err_count += 1
                    print(f"  -> RESULT: TYPE/ELABORATION ERROR: {gate_report['compiler_errors'][:1]}", flush=True)
                else:
                    rejected_gate_count += 1
                    print(f"  -> RESULT: REJECTED BY STAGE 3B GATE ({reason})", flush=True)
                save_conjectures(conjectures, output_file, quiet=True)
                continue

            # Flag if `exact?` already solved it in 1 line
            if gate_report["already_in_mathlib"]:
                known_mathlib_count += 1
                proved_count += 1
                match_script = f"by {gate_report['mathlib_exact_match']}"
                c["proof_status"] = "proved"
                c["proof_script"] = match_script
                c["compiler_errors"] = []
                print(f"  -> RESULT: PROVED (Already in Mathlib via `exact?`: {gate_report['mathlib_exact_match']})", flush=True)
                lean_file_entries.append({
                    "id": cid,
                    "informal": c.get("informal_statement", ""),
                    "statement": clean_statement_syntax(lean_stmt),
                    "script": c["proof_script"],
                })
                save_conjectures(conjectures, output_file, quiet=True)
                continue

        # Stage 4 Step 1: Fast 1-step tactic sweep
        p_status, proof_script, errors = attempt_proof_tactics(
            lean_stmt,
            tactics=tactics,
            use_mathlib=mathlib_ready,
            working_dir=working_dir,
            verbose=verbose,
            skip_elaboration_check=not skip_gates,
        )

        # Stage 4 Step 2 (Upgrade 3): Subgoal Decomposition + Subgoal SymPy Pruning
        pruning_history: List[Dict[str, Any]] = []
        if p_status == "unproved":
            if use_llm:
                p_status, proof_script, errors, pruning_history = attempt_subgoal_decomposition_proof(
                    conjecture=c,
                    statement=lean_stmt,
                    use_mathlib=mathlib_ready,
                    working_dir=working_dir,
                    retrieved_premises=retrieved_premises,
                    provider=provider,
                    api_key=api_key,
                    model=model,
                    max_rounds=max_subgoal_rounds,
                    verbose=verbose,
                )
            elif verbose:
                print("  [Stage 4A] Offline mode (no LLM key): skipping LLM subgoal decomposition.", flush=True)

        c["proof_status"] = p_status
        c["proof_script"] = proof_script or "by sorry"
        c["compiler_errors"] = errors
        if pruning_history:
            c["subgoal_pruning_history"] = pruning_history

        if p_status == "proved":
            proved_count += 1
            print(f"  -> RESULT: PROVED", flush=True)
        elif p_status == "unproved":
            unproved_count += 1
            print("  -> RESULT: UNPROVED (passed Stage 3B gates, proof left as sorry)", flush=True)
        else:
            type_err_count += 1
            print(f"  -> RESULT: TYPE/ELABORATION ERROR: {errors[:1]}", flush=True)

        lean_file_entries.append({
            "id": cid,
            "informal": c.get("informal_statement", ""),
            "statement": clean_statement_syntax(lean_stmt),
            "script": c["proof_script"],
        })
        save_conjectures(conjectures, output_file, quiet=True)

    save_conjectures(conjectures, output_file)

    header = "\n".join(DEFAULT_IMPORTS) + "\n\n" if mathlib_ready else CORE_FALLBACK_HEADER + "\n\n"
    lean_content = f"{header}/-\n  Generated by AI Mathematical Conjecture Formalizer\n  Target Domain: Elementary Number Theory\n-/\n\n"
    for entry in lean_file_entries:
        lean_content += f"/--\n  ID: {entry['id']}\n  Informal: {entry['informal']}\n--/\n"
        lean_content += f"{entry['statement']} := {entry['script']}\n\n"

    os.makedirs(os.path.dirname(os.path.abspath(lean_output_file)), exist_ok=True)
    with open(lean_output_file, "w", encoding="utf-8") as f:
        f.write(lean_content)
    print(f"Exported {len(lean_file_entries)} autoformalized theorems to '{lean_output_file}'.")

    print(
        f"\nPhase 4 Summary: {proved_count} proved ({known_mathlib_count} already in Mathlib), "
        f"{unproved_count} unproved, {rejected_gate_count} gate-rejected, {type_err_count} type errors."
    )


def main():
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    if hasattr(sys.stderr, 'reconfigure'):
        sys.stderr.reconfigure(encoding='utf-8', errors='replace')

    parser = argparse.ArgumentParser(description="Autoformalize sound conjectures into Lean 4 and run Stage 3B/4 verification.")
    parser.add_argument("--input", type=str, default="conjectures_master.json", help="Path to input conjectures JSON")
    parser.add_argument("--output", type=str, default="conjectures_master.json", help="Path to output updated JSON")
    parser.add_argument("--lean_file", type=str, default="math_discovery/MathDiscovery/Theorems.lean", help="Path to output Lean 4 theorems file")
    parser.add_argument("--working_dir", type=str, default="math_discovery", help="Lean/Lake package directory")
    parser.add_argument("--db_dir", type=str, default="chroma_db", help="ChromaDB vector store directory for Stage 4 premise retrieval")
    parser.add_argument("--all", action="store_true", help="Process all conjectures instead of only empirically plausible")
    parser.add_argument("--use_llm", action="store_true", help="Use LLM API to autoformalize and run Stage 4A subgoal decomposition")
    parser.add_argument("--skip_gates", action="store_true", help="Skip Stage 3B Vacuity/Plausible/exact? gates")
    parser.add_argument("--max_subgoal_rounds", type=int, default=3, help="Max iterations for Stage 4A/4B subgoal prover")
    parser.add_argument("--target_id", type=str, default=None, help="Target specific conjecture ID")
    parser.add_argument("--tactics", type=str, default="omega,ring,decide,rfl,linarith,aesop", help="Comma-separated Lean 4 1-step tactics")
    parser.add_argument("--provider", type=str, default="auto", choices=["auto", "gemini", "openai"], help="LLM provider: gemini, openai, or auto")
    parser.add_argument("--model", type=str, default=None, help="LLM model name (e.g. gemini-3.5-flash-lite or gpt-4o-mini)")
    parser.add_argument("--api_key", type=str, default=None, help="Explicit API key for Gemini or OpenAI")
    parser.add_argument("--verbose", action="store_true", help="Print verbose compiler diagnostics")

    args = parser.parse_args()
    tactics_list = [t.strip() for t in args.tactics.split(",") if t.strip()]

    working_dir = args.working_dir if os.path.exists(args.working_dir) else None
    lean_out = args.lean_file if working_dir else "Theorems.lean"

    process_autoformalization(
        input_file=args.input,
        output_file=args.output,
        lean_output_file=lean_out,
        tactics=tactics_list,
        only_plausible=not args.all,
        target_id=args.target_id,
        working_dir=working_dir,
        db_dir=args.db_dir,
        use_llm=args.use_llm,
        provider=args.provider if args.provider != "auto" else None,
        api_key=args.api_key,
        model=args.model,
        skip_gates=args.skip_gates,
        max_subgoal_rounds=args.max_subgoal_rounds,
        verbose=args.verbose,
    )


if __name__ == "__main__":
    main()
