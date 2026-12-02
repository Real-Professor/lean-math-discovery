#!/usr/bin/env python3
"""
scripts/index_kb.py
Index seed knowledge base theorems into ChromaDB for vector-based context retrieval.
"""

import argparse
import json
import os
import re
import sys
from typing import Any, Dict, List, Optional
import chromadb


CURATED_MATHLIB_PREMISES: List[Dict[str, str]] = [
    {
        "lemma_name": "Nat.Prime.eq_two_or_odd",
        "module": "Mathlib.Data.Nat.Prime.Basic",
        "signature": "theorem Nat.Prime.eq_two_or_odd {p : ℕ} (hp : Nat.Prime p) : p = 2 ∨ p % 2 = 1",
        "description": "Every prime number p is either 2 or odd (p % 2 = 1). Essential for splitting odd primes p > 2.",
        "tags": "prime, odd, parity, mod 2, p > 2, p > 3"
    },
    {
        "lemma_name": "Nat.Prime.mod_two_eq_one_iff_ne_two",
        "module": "Mathlib.Data.Nat.Prime.Basic",
        "signature": "theorem Nat.Prime.mod_two_eq_one_iff_ne_two {p : ℕ} (hp : Nat.Prime p) : p % 2 = 1 ↔ p ≠ 2",
        "description": "A prime p satisfies p % 2 = 1 if and only if p ≠ 2.",
        "tags": "prime, odd, mod 2, ne_two"
    },
    {
        "lemma_name": "Nat.Prime.five_le_of_ne_two_of_ne_three",
        "module": "Mathlib.Data.Nat.Prime.Basic",
        "signature": "theorem Nat.Prime.five_le_of_ne_two_of_ne_three {p : ℕ} (hp : Nat.Prime p) (h_two : p ≠ 2) (h_three : p ≠ 3) : 5 ≤ p",
        "description": "A prime not equal to 2 or 3 is at least 5 (p > 3 implies p ≥ 5).",
        "tags": "prime, bound, p > 3, divisibility 24"
    },
    {
        "lemma_name": "Nat.Prime.dvd_iff_eq",
        "module": "Mathlib.Data.Nat.Prime.Basic",
        "signature": "theorem Nat.Prime.dvd_iff_eq {p a : ℕ} (hp : Nat.Prime p) (a1 : a ≠ 1) : a ∣ p ↔ p = a",
        "description": "A divisor a ≠ 1 of a prime p must equal p. Useful to show prime p > 3 is not divisible by 2 or 3.",
        "tags": "prime, divisibility, factor"
    },
    {
        "lemma_name": "Nat.Prime.coprime_iff_not_dvd",
        "module": "Mathlib.Data.Nat.Prime.Basic",
        "signature": "theorem Nat.Prime.coprime_iff_not_dvd {p n : ℕ} (pp : Nat.Prime p) : Nat.Coprime p n ↔ ¬p ∣ n",
        "description": "A prime p is coprime to n if and only if p does not divide n.",
        "tags": "prime, coprime, divisibility"
    },
    {
        "lemma_name": "Nat.Prime.dvd_mul",
        "module": "Mathlib.Data.Nat.Prime.Basic",
        "signature": "theorem Nat.Prime.dvd_mul {p a b : ℕ} (hp : Nat.Prime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b",
        "description": "Euclid's Lemma: If prime p divides a * b, then p divides a or p divides b.",
        "tags": "prime, divisibility, product, euclid"
    },
    {
        "lemma_name": "Nat.Coprime.mul_dvd_of_dvd_of_dvd",
        "module": "Mathlib.Data.Nat.GCD.Basic",
        "signature": "theorem Nat.Coprime.mul_dvd_of_dvd_of_dvd {a b c : ℕ} (h : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c",
        "description": "If a and b are coprime and both divide c, then a * b divides c. Crucial for splitting 24 ∣ x into 8 ∣ x and 3 ∣ x, or 30 ∣ x into 2, 3, 5.",
        "tags": "coprime, divisibility, product, 24, 30, chinese remainder"
    },
    {
        "lemma_name": "Nat.modEq_and_modEq_iff_modEq_mul",
        "module": "Mathlib.Data.Nat.ModEq",
        "signature": "theorem Nat.modEq_and_modEq_iff_modEq_mul {a b m n : ℕ} (hmn : Nat.Coprime m n) : a ≡ b [MOD m] ∧ a ≡ b [MOD n] ↔ a ≡ b [MOD m * n]",
        "description": "Chinese Remainder combinator: congruence mod m and mod n for coprime m, n implies congruence mod m * n.",
        "tags": "modular congruence, coprime, product, chinese remainder"
    },
    {
        "lemma_name": "Nat.modEq_zero_iff_dvd",
        "module": "Mathlib.Data.Nat.ModEq",
        "signature": "theorem Nat.modEq_zero_iff_dvd {n a : ℕ} : a ≡ 0 [MOD n] ↔ n ∣ a",
        "description": "Bridges modular congruence a ≡ 0 [MOD n] with divisibility n ∣ a.",
        "tags": "modEq, divisibility, dvd, zero"
    },
    {
        "lemma_name": "Nat.modEq_iff_dvd'",
        "module": "Mathlib.Data.Nat.ModEq",
        "signature": "theorem Nat.modEq_iff_dvd' {n a b : ℕ} (h : a ≤ b) : a ≡ b [MOD n] ↔ n ∣ b - a",
        "description": "Bridges congruence a ≡ b [MOD n] with natural subtraction divisibility n ∣ b - a when a ≤ b.",
        "tags": "modEq, subtraction, divisibility, dvd"
    },
    {
        "lemma_name": "Nat.ModEq.pow_card_sub_one_eq_one",
        "module": "Mathlib.FieldTheory.Finite.Basic",
        "signature": "theorem Nat.ModEq.pow_card_sub_one_eq_one {p : ℕ} (hp : Nat.Prime p) {n : ℕ} (hpn : Nat.Coprime n p) : n ^ (p - 1) ≡ 1 [MOD p]",
        "description": "Fermat's Little Theorem over Nat: for prime p and coprime n, n ^ (p - 1) ≡ 1 [MOD p].",
        "tags": "fermat, prime, power, congruence, modEq"
    },
    {
        "lemma_name": "Nat.ModEq.pow_totient",
        "module": "Mathlib.FieldTheory.Finite.Basic",
        "signature": "theorem Nat.ModEq.pow_totient {x n : ℕ} (h : Nat.Coprime x n) : x ^ Nat.totient n ≡ 1 [MOD n]",
        "description": "Euler's Totient Theorem over Nat: for coprime x and n, x ^ Nat.totient n ≡ 1 [MOD n].",
        "tags": "euler, totient, congruence, coprime, power"
    },
    {
        "lemma_name": "ZMod.pow_card_sub_one_eq_one",
        "module": "Mathlib.FieldTheory.Finite.Basic",
        "signature": "theorem ZMod.pow_card_sub_one_eq_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) : a ^ (p - 1) = 1",
        "description": "Fermat's Little Theorem in ZMod p.",
        "tags": "fermat, zmod, prime, power"
    },
    {
        "lemma_name": "Nat.totient_prime",
        "module": "Mathlib.Data.Nat.Totient",
        "signature": "theorem Nat.totient_prime {p : ℕ} (hp : Nat.Prime p) : Nat.totient p = p - 1",
        "description": "Euler's totient of a prime p is p - 1.",
        "tags": "totient, prime, subtraction"
    },
    {
        "lemma_name": "Nat.totient_mul",
        "module": "Mathlib.Data.Nat.Totient",
        "signature": "theorem Nat.totient_mul {m n : ℕ} (h : Nat.Coprime m n) : Nat.totient (m * n) = Nat.totient m * Nat.totient n",
        "description": "Multiplicativity of Euler's totient function on coprime integers.",
        "tags": "totient, multiplicative, coprime"
    },
    {
        "lemma_name": "Nat.dvd_sub",
        "module": "Mathlib.Data.Nat.Basic",
        "signature": "theorem Nat.dvd_sub {k m n : ℕ} (hm : k ∣ m) (hn : k ∣ n) : k ∣ m - n",
        "description": "If k divides m and k divides n, then k divides m - n in Nat.",
        "tags": "divisibility, subtraction, dvd"
    },
    {
        "lemma_name": "Nat.dvd_mul_left",
        "module": "Init.Data.Nat.Dvd",
        "signature": "theorem Nat.dvd_mul_left (a b : ℕ) : a ∣ b * a",
        "description": "a divides b * a.",
        "tags": "divisibility, multiplication"
    },
    {
        "lemma_name": "Nat.dvd_mul_right",
        "module": "Init.Data.Nat.Dvd",
        "signature": "theorem Nat.dvd_mul_right (a b : ℕ) : a ∣ a * b",
        "description": "a divides a * b.",
        "tags": "divisibility, multiplication"
    },
    {
        "lemma_name": "Nat.mul_mod",
        "module": "Init.Data.Nat.Div.Basic",
        "signature": "theorem Nat.mul_mod (a b n : ℕ) : (a * b) % n = ((a % n) * (b % n)) % n",
        "description": "Modulo distributes over multiplication: (a * b) % n = ((a % n) * (b % n)) % n.",
        "tags": "modulo, multiplication, remainder"
    },
    {
        "lemma_name": "Nat.pow_mod",
        "module": "Init.Data.Nat.Div.Basic",
        "signature": "theorem Nat.pow_mod (a b n : ℕ) : a ^ b % n = (a % n) ^ b % n",
        "description": "Modular exponentiation reduction: a ^ b % n = (a % n) ^ b % n.",
        "tags": "modulo, power, exponentiation"
    },
    {
        "lemma_name": "Nat.dvd_iff_mod_eq_zero",
        "module": "Init.Data.Nat.Dvd",
        "signature": "theorem Nat.dvd_iff_mod_eq_zero (m n : ℕ) : m ∣ n ↔ n % m = 0",
        "description": "Divisibility m ∣ n is equivalent to n % m = 0, allowing omega/modular arithmetic.",
        "tags": "divisibility, modulo, omega, remainder"
    },
    {
        "lemma_name": "Nat.even_or_odd",
        "module": "Mathlib.Data.Nat.Basic",
        "signature": "theorem Nat.even_or_odd (n : ℕ) : Even n ∨ Odd n",
        "description": "Every natural number n is either even or odd.",
        "tags": "parity, even, odd, case split"
    },
    {
        "lemma_name": "Nat.Prime.dvd_of_dvd_pow",
        "module": "Mathlib.Data.Nat.Prime.Basic",
        "signature": "theorem Nat.Prime.dvd_of_dvd_pow {p m n : ℕ} (pp : Nat.Prime p) (h : p ∣ m ^ n) : p ∣ m",
        "description": "If prime p divides m^n, then p divides m.",
        "tags": "prime, power, divisibility"
    },
]


def load_knowledge_base(kb_path: str):
    """Loads records from a JSONL knowledge base file."""
    records = []
    if not os.path.exists(kb_path):
        raise FileNotFoundError(f"Knowledge base file not found: {kb_path}")
    
    with open(kb_path, "r", encoding="utf-8") as f:
        for line_num, line in enumerate(f, 1):
            line = line.strip()
            if not line:
                continue
            try:
                record = json.loads(line)
                records.append(record)
            except json.JSONDecodeError as e:
                print(f"Warning: Skipping invalid JSON at line {line_num}: {e}", file=sys.stderr)
    return records


def index_knowledge_base(kb_path: str, db_dir: str, collection_name: str = "number_theory_kb", reset: bool = False):
    """Indexes knowledge base records into ChromaDB persistent database."""
    records = load_knowledge_base(kb_path)
    print(f"Loaded {len(records)} records from '{kb_path}'.")

    client = chromadb.PersistentClient(path=db_dir)
    
    if reset:
        try:
            client.delete_collection(collection_name)
            print(f"Deleted existing collection '{collection_name}'.")
        except Exception:
            pass

    collection = client.get_or_create_collection(
        name=collection_name,
        metadata={"description": "Elementary Number Theory seed theorems and formal Lean 4 signatures"}
    )

    documents = []
    metadatas = []
    ids = []

    for r in records:
        # Construct search text incorporating concept name, subtopic, informal statement, and tags
        tags_str = ", ".join(r.get("tags", []))
        doc_text = (
            f"Concept: {r.get('concept_name', '')}\n"
            f"Subtopic: {r.get('subtopic', '')}\n"
            f"Statement: {r.get('informal_statement', '')}\n"
            f"Tags: {tags_str}"
        )
        
        # Prepare metadata scalar values for ChromaDB
        meta = {
            "id": str(r.get("id", "")),
            "concept_name": str(r.get("concept_name", "")),
            "subtopic": str(r.get("subtopic", "")),
            "formal_type": str(r.get("formal_type", "")),
            "lean4_signature": str(r.get("lean4_signature", "")),
            "informal_statement": str(r.get("informal_statement", "")),
            "lean4_imports": json.dumps(r.get("lean4_imports", [])),
            "tags": tags_str,
            "related_ids": json.dumps(r.get("related_ids", []))
        }

        documents.append(doc_text)
        metadatas.append(meta)
        ids.append(str(r.get("id")))

    if ids:
        collection.upsert(
            documents=documents,
            metadatas=metadatas,
            ids=ids
        )
        print(f"Successfully indexed {len(ids)} theorems into ChromaDB collection '{collection_name}' at '{db_dir}'.")

    return client, collection


def query_index(db_dir: str, query_text: str, top_k: int = 3, collection_name: str = "number_theory_kb"):
    """Queries the ChromaDB collection and prints top matching documents."""
    client = chromadb.PersistentClient(path=db_dir)
    collection = client.get_collection(name=collection_name)
    
    results = collection.query(
        query_texts=[query_text],
        n_results=top_k
    )

    print(f"\n--- Search Results for Query: '{query_text}' (top {top_k}) ---")
    if not results or not results.get("ids") or not results["ids"][0]:
        print("No matching results found.")
        return []

    matched_records = []
    for i in range(len(results["ids"][0])):
        res_id = results["ids"][0][i]
        metadata = results["metadatas"][0][i] if results.get("metadatas") else {}
        document = results["documents"][0][i] if results.get("documents") else ""
        distance = results["distances"][0][i] if results.get("distances") else None
        
        print(f"\nResult {i+1} [ID: {res_id}] (Distance: {distance:.4f} if distance else 'N/A'):")
        print(f"  Concept: {metadata.get('concept_name')}")
        print(f"  Subtopic: {metadata.get('subtopic')}")
        print(f"  Informal: {metadata.get('informal_statement')}")
        print(f"  Lean 4: {metadata.get('lean4_signature')}")

        matched_records.append({
            "id": res_id,
            "metadata": metadata,
            "document": document,
            "distance": distance
        })
    return matched_records


DEFAULT_MATHLIB_DIR = os.path.join("math_discovery", ".lake", "packages", "mathlib", "Mathlib")

TARGET_MATHLIB_FILES = [
    ("Mathlib.Data.Nat.Prime.Basic", os.path.join("Data", "Nat", "Prime", "Basic.lean")),
    ("Mathlib.Data.Nat.ModEq", os.path.join("Data", "Nat", "ModEq.lean")),
    ("Mathlib.Data.Nat.Totient", os.path.join("Data", "Nat", "Totient.lean")),
    ("Mathlib.Data.Nat.GCD.Basic", os.path.join("Data", "Nat", "GCD", "Basic.lean")),
    ("Mathlib.Data.Nat.ChineseRemainder", os.path.join("Data", "Nat", "ChineseRemainder.lean")),
    ("Mathlib.FieldTheory.Finite.Basic", os.path.join("FieldTheory", "Finite", "Basic.lean")),
]


def scan_mathlib_premises(mathlib_dir: str = DEFAULT_MATHLIB_DIR, max_per_file: int = 35) -> List[Dict[str, str]]:
    """
    Scans installed Mathlib4 Elementary Number Theory Lean files to extract real theorem/lemma
    names, qualified namespaces, signatures, and docstrings for Stage 4 premise retrieval.
    """
    if not mathlib_dir or not os.path.exists(mathlib_dir):
        return []

    extracted: List[Dict[str, str]] = []
    for mod_name, rel_path in TARGET_MATHLIB_FILES:
        full_path = os.path.join(mathlib_dir, rel_path)
        if not os.path.exists(full_path):
            continue

        try:
            with open(full_path, "r", encoding="utf-8", errors="replace") as f:
                lines = f.readlines()
        except Exception:
            continue

        ns_stack: List[str] = []
        last_doc = ""
        file_count = 0
        i = 0
        while i < len(lines) and file_count < max_per_file:
            line = lines[i].strip()

            # Track docstrings /-- ... -/
            if line.startswith("/--"):
                doc_lines = [line[3:]]
                while i + 1 < len(lines) and "-/" not in lines[i]:
                    i += 1
                    doc_lines.append(lines[i].strip())
                last_doc = " ".join(doc_lines).replace("-/", "").strip()
                i += 1
                continue

            # Track namespace / end blocks
            ns_match = re.match(r'^namespace\s+([A-Za-z0-9_.]+)', line)
            if ns_match:
                ns_stack.append(ns_match.group(1))
                i += 1
                continue

            end_match = re.match(r'^end\s+([A-Za-z0-9_.]+)', line)
            if end_match:
                ended = end_match.group(1)
                if ns_stack and ns_stack[-1] == ended:
                    ns_stack.pop()
                elif ended in ns_stack:
                    ns_stack.remove(ended)
                i += 1
                continue

            # Match public theorem/lemma declarations
            thm_match = re.match(r'^(?:@[a-zA-Z0-9_,\s]+\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.\']+)(.*)', line)
            if thm_match and not line.startswith("private "):
                raw_name = thm_match.group(1)
                if "_root_." in raw_name:
                    qual_name = raw_name.replace("_root_.", "")
                elif ns_stack and not raw_name.startswith(ns_stack[-1] + "."):
                    qual_name = ".".join(ns_stack) + "." + raw_name
                else:
                    qual_name = raw_name

                # Collect multi-line signature up to ':='
                sig_parts = [line]
                j = i
                while ":=" not in " ".join(sig_parts) and j + 1 < len(lines) and (j - i) < 4:
                    j += 1
                    sig_parts.append(lines[j].strip())
                sig_text = re.sub(r'\s+', ' ', " ".join(sig_parts))
                sig_text = sig_text.split(":=")[0].strip()

                if len(sig_text) < 280 and not raw_name.startswith("_"):
                    extracted.append({
                        "lemma_name": qual_name,
                        "module": mod_name,
                        "signature": sig_text,
                        "description": last_doc or f"Mathlib4 lemma {qual_name} from {mod_name}",
                        "tags": f"mathlib, {mod_name.lower()}, {qual_name.lower()}"
                    })
                    file_count += 1
                last_doc = ""
            elif line and not line.startswith("@[") and not line.startswith("--"):
                last_doc = ""

            i += 1

    return extracted


def index_mathlib_premises(
    db_dir: str,
    mathlib_dir: str = DEFAULT_MATHLIB_DIR,
    collection_name: str = "mathlib_premises",
    reset: bool = False
) -> int:
    """Indexes curated and scanned Mathlib4 lemmas into ChromaDB for Stage 4 premise retrieval."""
    by_name: Dict[str, Dict[str, str]] = {}
    for p in scan_mathlib_premises(mathlib_dir=mathlib_dir):
        by_name[p["lemma_name"]] = p
    for p in CURATED_MATHLIB_PREMISES:
        # Curated entries override scanned ones for cleaner descriptions
        by_name[p["lemma_name"]] = p

    premises = list(by_name.values())
    client = chromadb.PersistentClient(path=db_dir)

    if reset:
        try:
            client.delete_collection(collection_name)
        except Exception:
            pass

    collection = client.get_or_create_collection(
        name=collection_name,
        metadata={"description": "Mathlib4 Elementary Number Theory lemma names and signatures for Stage 4 proof search"}
    )

    documents, metadatas, ids = [], [], []
    for p in premises:
        doc_text = (
            f"Lemma: {p['lemma_name']}\n"
            f"Signature: {p['signature']}\n"
            f"Module: {p['module']}\n"
            f"Description: {p['description']}\n"
            f"Tags: {p.get('tags', '')}"
        )
        documents.append(doc_text)
        metadatas.append({
            "lemma_name": p["lemma_name"],
            "module": p["module"],
            "signature": p["signature"],
            "description": p["description"],
        })
        ids.append(f"PREM_{p['lemma_name']}")

    if ids:
        collection.upsert(documents=documents, metadatas=metadatas, ids=ids)
        print(f"Successfully indexed {len(ids)} Mathlib4 premises into ChromaDB collection '{collection_name}'.")
    return len(ids)


def retrieve_premises(
    db_dir: str,
    query_text: str,
    top_k: int = 5,
    mathlib_dir: str = DEFAULT_MATHLIB_DIR,
    include_kb: bool = True
) -> List[Dict[str, Any]]:
    """
    Retrieves the top_k most relevant Mathlib4 lemmas for a theorem goal/statement in Stage 4.
    Automatically initializes the 'mathlib_premises' collection if missing.
    """
    if not db_dir:
        return []

    os.makedirs(db_dir, exist_ok=True)
    client = chromadb.PersistentClient(path=db_dir)

    try:
        prem_col = client.get_collection(name="mathlib_premises")
        if prem_col.count() == 0:
            index_mathlib_premises(db_dir, mathlib_dir=mathlib_dir)
            prem_col = client.get_collection(name="mathlib_premises")
    except Exception:
        index_mathlib_premises(db_dir, mathlib_dir=mathlib_dir)
        prem_col = client.get_collection(name="mathlib_premises")

    results: List[Dict[str, Any]] = []
    seen_names = set()

    try:
        res = prem_col.query(query_texts=[query_text], n_results=top_k)
        if res and res.get("ids") and res["ids"][0]:
            for i in range(len(res["ids"][0])):
                meta = res["metadatas"][0][i]
                lname = meta.get("lemma_name", "")
                if lname and lname not in seen_names:
                    seen_names.add(lname)
                    results.append({
                        "lemma_name": lname,
                        "signature": meta.get("signature", ""),
                        "module": meta.get("module", ""),
                        "description": meta.get("description", ""),
                        "distance": res["distances"][0][i] if res.get("distances") else None
                    })
    except Exception as e:
        print(f"Warning: Premise retrieval error: {e}", file=sys.stderr)

    if include_kb:
        try:
            kb_col = client.get_collection(name="number_theory_kb")
            kb_res = kb_col.query(query_texts=[query_text], n_results=min(2, top_k))
            if kb_res and kb_res.get("ids") and kb_res["ids"][0]:
                for i in range(len(kb_res["ids"][0])):
                    meta = kb_res["metadatas"][0][i]
                    sig = meta.get("lean4_signature", "")
                    m = re.search(r'(?:theorem|lemma)\s+([A-Za-z0-9_.]+)', sig)
                    lname = m.group(1) if m else meta.get("concept_name", "")
                    if lname and lname not in seen_names:
                        seen_names.add(lname)
                        results.append({
                            "lemma_name": lname,
                            "signature": sig,
                            "module": meta.get("lean4_imports", ""),
                            "description": meta.get("informal_statement", ""),
                            "distance": kb_res["distances"][0][i] if kb_res.get("distances") else None
                        })
        except Exception:
            pass

    results.sort(key=lambda r: r["distance"] if r["distance"] is not None else 999.0)
    return results[:top_k]


def main():
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    if hasattr(sys.stderr, 'reconfigure'):
        sys.stderr.reconfigure(encoding='utf-8', errors='replace')

    parser = argparse.ArgumentParser(description="Index knowledge_base.jsonl and Mathlib4 premises into ChromaDB")
    parser.add_argument("--kb_path", type=str, default="knowledge_base.jsonl", help="Path to knowledge_base.jsonl")
    parser.add_argument("--db_dir", type=str, default="chroma_db", help="Directory for ChromaDB persistent storage")
    parser.add_argument("--mathlib_dir", type=str, default=DEFAULT_MATHLIB_DIR, help="Path to Mathlib directory")
    parser.add_argument("--collection", type=str, default="number_theory_kb", help="ChromaDB KB collection name")
    parser.add_argument("--skip_premises", action="store_true", help="Skip indexing Mathlib4 premises")
    parser.add_argument("--reset", action="store_true", help="Reset existing collections before indexing")
    parser.add_argument("--query", type=str, default=None, help="Optional test query to run after indexing")
    parser.add_argument("--top_k", type=int, default=3, help="Number of results for test query")

    args = parser.parse_args()

    index_knowledge_base(args.kb_path, args.db_dir, collection_name=args.collection, reset=args.reset)
    if not args.skip_premises:
        index_mathlib_premises(args.db_dir, mathlib_dir=args.mathlib_dir, reset=args.reset)

    if args.query:
        query_index(args.db_dir, args.query, top_k=args.top_k, collection_name=args.collection)
        if not args.skip_premises:
            prems = retrieve_premises(args.db_dir, args.query, top_k=args.top_k, mathlib_dir=args.mathlib_dir)
            print(f"\n--- Top Mathlib4 Premises for Query: '{args.query}' ---")
            for i, p in enumerate(prems, 1):
                print(f"  {i}. [{p['lemma_name']}] ({p['module']})\n     {p['signature']}")


if __name__ == "__main__":
    main()
