# AI-Assisted Mathematical Conjecture Generation & Formal Verification in Lean 4

This repository contains the codebase, verification pipeline, and datasets for the thesis project on automated mathematical discovery, empirical verification, and formal theorem proving in **Elementary Number Theory**.

## 📌 Overview

The system establishes an end-to-end, closed-loop AI pipeline designed to eliminate hallucinations in automated mathematical reasoning by passing candidate conjectures through a multi-stage validation funnel:

1. **Contextual Conjecture Generation**: Domain-grounded generation via structured knowledge retrieval (RAG with ChromaDB).
2. **Quality & Syntax Filtering**: Heuristic checks, domain consistency, and syntactic schema validation.
3. **Empirical Counterexample Testing**: High-throughput falsification testing over large integer domains in Python.
4. **Autoformalization**: Translating verified informal conjectures into strictly typed Lean 4 statements.
5. **Formal Verification in Lean 4**: Automated compilation and tactic-driven proof verification within Lean 4.

For detailed architecture, mathematical targets, and design specifications, refer to [PROJECT_SPEC.md](PROJECT_SPEC.md).

---

## 📁 Repository Structure

```text
├── math_discovery/            # Lean 4 project and verified theorems
│   ├── MathDiscovery/         # Lean source files (Basic.lean, Theorems.lean)
│   ├── lakefile.toml          # Lake build configuration
│   └── lean-toolchain         # Lean version specification
├── scripts/                   # Core Python automation pipeline
│   ├── run_pipeline.py        # End-to-end closed-loop pipeline orchestrator
│   ├── llm_client.py          # Unified Gemini & OpenAI API client
│   ├── index_kb.py            # Embeds seed KB & Mathlib4 premises into ChromaDB
│   ├── generate_conjectures.py# LLM-guided & heuristic conjecture generation
│   ├── evaluate_empirical.py  # SymPy empirical counterexample search engine
│   └── autoformalize.py       # Lean 4 autoformalization, soundness gates & proof search
├── conjectures_master.json    # Master registry of generated conjectures
├── counterexamples_db.json    # Logged counterexamples and falsified candidates
├── knowledge_base.jsonl       # Seed axioms, theorems, and definitions
├── Theorems.lean              # Standalone Lean formalization file
├── thesis_into_doc.pdf        # Thesis introductory documentation
└── PROJECT_SPEC.md            # Detailed system and architecture specifications
```

---

## 🚀 Getting Started

### Prerequisites

- **Python**: 3.10+
- **Lean 4 & Lake**: `leanprover/lean4:v4.35.0` installed via `elan` ([Lean installation guide](https://lean-lang.org/lean4/doc/quickstart.html))

### Setup

1. **Clone the repository**:
   ```bash
   git clone https://github.com/Real-Professor/lean-math-discovery.git
   cd lean-math-discovery
   ```

2. **Python Environment & Dependencies**:
   ```bash
   python -m venv .venv
   # Linux/macOS:
   source .venv/bin/activate
   # Windows (PowerShell):
   .venv\Scripts\Activate.ps1

   pip install chromadb sympy google-genai openai python-dotenv
   ```

3. **Configure LLM API Keys (Optional)**:
   Create a `.env` file in the repository root (already ignored by `.gitignore`) or export an environment variable:
   ```env
   GEMINI_API_KEY=your_gemini_api_key_here
   # Or use OpenAI instead:
   # OPENAI_API_KEY=your_openai_api_key_here
   ```
   > If no API key is provided, the pipeline automatically falls back to the offline structured number theory generator.

4. **Build Lean 4 & Mathlib Environment**:
   ```bash
   cd math_discovery
   lake exe cache get  # Fetch prebuilt Mathlib cache
   lake build
   cd ..
   ```

---

## ▶️ How to Run

### Option 1: Run the Full Closed-Loop Pipeline (Recommended)

`scripts/run_pipeline.py` orchestrates all stages automatically: verifying/indexing ChromaDB (`number_theory_kb` and `mathlib_premises`), generating candidate conjectures, running SymPy empirical counterexample search, running Lean 4 soundness gates (`vacuity`, `plausible`, `exact?`), and attempting proof search with Mathlib premise retrieval and subgoal decomposition.

**Basic run (auto-detects `GEMINI_API_KEY` / `OPENAI_API_KEY`, or uses offline fallback):**
```bash
python scripts/run_pipeline.py
```

**Run with custom generation count, strategy, and verbose Lean diagnostics:**
```bash
python scripts/run_pipeline.py \
  --count 5 \
  --strategy rag_retrieval \
  --query "modular congruences prime squares divisibility" \
  --verbose
```

**Run with a specific LLM provider/model and append to existing conjectures:**
```bash
python scripts/run_pipeline.py \
  --provider gemini \
  --model gemini-2.5-flash \
  --count 3 \
  --append \
  --verbose
```

**Common `run_pipeline.py` flags:**
| Flag | Default | Description |
| :--- | :--- | :--- |
| `--count` | `3` | Number of candidate conjectures to generate |
| `--strategy` | `rag_retrieval` | Generation mode: `rag_retrieval`, `from_definitions`, or `from_examples` |
| `--query` | `"modular congruences prime squares divisibility"` | Retrieval query for RAG context |
| `--provider` | `auto` | LLM provider: `auto`, `gemini`, or `openai` |
| `--model` | Provider default | Explicit model name (e.g., `gemini-2.5-flash`, `gpt-4o-mini`) |
| `--max_prime` / `--max_n` | `10000` / `1000` | Empirical testing bounds for primes and integers |
| `--samples` | `500` | Max variable assignments tested per conjecture |
| `--max_subgoal_rounds` | `3` | Max rounds for subgoal decomposition proof search |
| `--skip_gates` | `false` | Skip Lean 4 vacuity, `plausible`, and `exact?` novelty gates |
| `--append` | `false` | Append new conjectures to `conjectures_master.json` instead of replacing |
| `--verbose` | `false` | Print detailed empirical traces and Lean compiler diagnostics |

---

### Option 2: Run Pipeline Stages Individually

1. **Index Seed Knowledge Base & Mathlib4 Premises into ChromaDB**:
   ```bash
   python scripts/index_kb.py --reset
   ```
   *(Pass `--skip_premises` to index only `knowledge_base.jsonl`, or `--query "..."` to test retrieval.)*

2. **Generate Candidate Conjectures**:
   ```bash
   python scripts/generate_conjectures.py --strategy rag_retrieval --count 3 --provider auto
   ```

3. **Run Empirical Counterexample Search (SymPy)**:
   ```bash
   python scripts/evaluate_empirical.py --max_prime 10000 --max_n 1000 --samples 500 --verbose
   ```

4. **Autoformalize, Run Soundness Gates & Prove in Lean 4**:
   ```bash
   python scripts/autoformalize.py --use_llm --max_subgoal_rounds 3 --verbose
   ```
   *(Pass `--all` to process every conjecture in `conjectures_master.json`, or `--target_id CONJ_...` for a single conjecture.)*

---

### Verify Formalized Theorems with Lake

After running the pipeline, verify that the generated Lean file builds cleanly against Mathlib:
```bash
cd math_discovery
lake build
```

### Output Artifacts
- `conjectures_master.json`: Full state of all generated conjectures (`verification_status`, `proof_status`, `lean4_statement`, `proof_script`, compiler diagnostics).
- `counterexamples_db.json`: Refuted conjectures and the concrete counterexamples that falsified them.
- `math_discovery/MathDiscovery/Theorems.lean`: Generated Lean 4 theorem statements and proofs.
