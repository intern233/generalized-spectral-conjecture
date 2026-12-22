#!/usr/bin/env python3
"""Release verification script for the Generalized Spectral Conjecture Lean 4 formalization.

Checks:
  1. Source inventory (SHA-256 digests of all 18 modules, tools, and manifests; module import closure; pinned toolchain/mathlib).
  2. Comment/string-stripped lexical scan across all 20 Lean files (18 modules + StatementCheck.lean + Audit.lean).
  3. Strict `lake --wfail build` (warningAsError = true, autoImplicit = false, relaxedAutoImplicit = false).
  4. Verbatim and full-type `Meta.isDefEq` statement verification (`tools/StatementCheck.lean`, all 38 canonical PaperStatements declarations).
  5. Module-ownership three-axiom and dependency audit (`tools/Audit.lean`, including theorem proof bodies & recursor rules).
  6. Replayable-declaration kernel replay (`LEAN_NUM_THREADS=2 lake env leanchecker -v GeneralizedSpectralConjecture`).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN = "leanprover/lean4:v4.33.1"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
PROJECT_PREFIX = "GeneralizedSpectralConjecture"

EXPECTED_PAPER_DECLARATIONS = [
    "GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_sufficiency",
    "GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_integer_sufficiency",
    "GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_necessity",
    "GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_iff",
    "GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_integer_iff",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_2_1_dense",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_2_1_integer",
    "GeneralizedSpectralConjecture.PaperStatements.lemma_2_2_scalar_peeling",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_3_1_polynomial_normalization_seq",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_3_1_polynomial_normalization",
    "GeneralizedSpectralConjecture.PaperStatements.lemma_3_2_integer_unit_interpolation_pointSet",
    "GeneralizedSpectralConjecture.PaperStatements.lemma_3_2_integer_unit_interpolation_openUnitDisk",
    "GeneralizedSpectralConjecture.PaperStatements.lemma_3_2_integer_unit_interpolation",
    "GeneralizedSpectralConjecture.PaperStatements.lemma_3_3_integer_two_entry",
    "GeneralizedSpectralConjecture.PaperStatements.lemma_4_1_graph_mixing_eventually",
    "GeneralizedSpectralConjecture.PaperStatements.lemma_4_1_graph_mixing",
    "GeneralizedSpectralConjecture.PaperStatements.lemma_5_1_graph_assembly_abstract",
    "GeneralizedSpectralConjecture.PaperStatements.lemma_5_1_graph_assembly",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_6_1_graph_module_privatePath",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_6_1_graph_module",
    "GeneralizedSpectralConjecture.PaperStatements.lemma_6_2_shiftEquivalent_of_dimModule",
    "GeneralizedSpectralConjecture.PaperStatements.strongShiftEquivalent_of_elemPolyEquiv",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_7_1_quadratic_direct",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_7_2_quadratic_size_bound",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_7_2_quadratic_asymptotic_bound",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_8_1_order_three_family",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_8_1_order_three_all_mod3",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_8_2_rank_two_trace_bound",
    "GeneralizedSpectralConjecture.PaperStatements.example_bh1993_optimal_order4",
    "GeneralizedSpectralConjecture.PaperStatements.proposition_8_3_minimum_order_four_family",
    "GeneralizedSpectralConjecture.PaperStatements.example_M_optimal_order3",
    "GeneralizedSpectralConjecture.PaperStatements.example_uniform_family_order31",
    "GeneralizedSpectralConjecture.PaperStatements.example_B33_order31_lag29",
    "GeneralizedSpectralConjecture.PaperStatements.example_B313_order31_lag29",
    "GeneralizedSpectralConjecture.PaperStatements.example_M_order31_from_family",
    "GeneralizedSpectralConjecture.PaperStatements.example_forward_diag8_J2_order33",
    "GeneralizedSpectralConjecture.PaperStatements.example_nonfield_Z_sqrt2_half_order20",
    "GeneralizedSpectralConjecture.PaperStatements.example_laurent_two_hub_two_stage_order23",
]
EXPECTED_COMPILER_PARTIAL_AUX = (3, 3, 0)  # (count, self_edges, nonself_refs)

FORBIDDEN_IDENTIFIERS = [
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "opaque",
    "partial",
    "native_decide",
    "implemented_by",
    "extern",
    "sorryAx",
    "ofReduceBool",
    "trustCompiler",
]


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip Lean line comments `--`, nested block comments `/- ... -/`, and string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if text[i] == "\\" and i + 1 < n:
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_str = True
                out.append(" ")
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


def header_imports(path: Path) -> list[str]:
    stripped = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
    imports: list[str] = []
    for line in stripped.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.startswith("import "):
            for tok in s[len("import ") :].split():
                imports.append(tok)
        else:
            break
    return imports


def collect_project_lean_files(root: Path) -> list[Path]:
    files = [root / f"{PROJECT_PREFIX}.lean"]
    sub = sorted((root / PROJECT_PREFIX).glob("*.lean"))
    files.extend(sub)
    return files


def build_inventory_dict(root: Path) -> dict:
    files = collect_project_lean_files(root)
    entries = []
    total_bytes = 0
    total_lines = 0
    for f in files:
        rel = f.relative_to(root).as_posix()
        mod = rel.removesuffix(".lean").replace("/", ".")
        raw = f.read_bytes()
        lines = raw.decode("utf-8").count("\n")
        imps = [
            imp
            for imp in header_imports(f)
            if imp == PROJECT_PREFIX or imp.startswith(f"{PROJECT_PREFIX}.")
        ]
        entries.append(
            {
                "path": rel,
                "module": mod,
                "bytes": len(raw),
                "lines": lines,
                "sha256": hashlib.sha256(raw).hexdigest(),
                "project_imports": imps,
            }
        )
        total_bytes += len(raw)
        total_lines += lines
    audit_path = root / "tools" / "Audit.lean"
    stmt_path = root / "tools" / "StatementCheck.lean"
    return {
        "entrypoint": PROJECT_PREFIX,
        "toolchain": TOOLCHAIN,
        "mathlib_revision": MATHLIB_REV,
        "module_count": len(entries),
        "total_source_bytes": total_bytes,
        "total_source_lines": total_lines,
        "audit_lean_sha256": sha256(audit_path),
        "statement_check_lean_sha256": sha256(stmt_path),
        "verify_release_py_sha256": sha256(root / "tools" / "verify_release.py"),
        "lakefile_toml_sha256": sha256(root / "lakefile.toml"),
        "lake_manifest_sha256": sha256(root / "lake-manifest.json"),
        "sources": entries,
    }


def lexical_scan(root: Path) -> dict:
    pattern = re.compile(r"\b(" + "|".join(FORBIDDEN_IDENTIFIERS) + r")\b")
    audit_forbidden = [t for t in FORBIDDEN_IDENTIFIERS if t != "partial"]
    audit_pattern = re.compile(r"\b(" + "|".join(audit_forbidden) + r")\b")
    hits: list[dict] = []
    files = collect_project_lean_files(root) + [root / "tools" / "StatementCheck.lean"]
    for f in files:
        rel = f.relative_to(root).as_posix()
        cleaned = strip_lean_comments_and_strings(f.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), 1):
            for m in pattern.finditer(line):
                hits.append({"file": rel, "line": lineno, "token": m.group(1), "text": line.strip()})
    audit_file = root / "tools" / "Audit.lean"
    cleaned_audit = strip_lean_comments_and_strings(audit_file.read_text(encoding="utf-8"))
    for lineno, line in enumerate(cleaned_audit.splitlines(), 1):
        for m in audit_pattern.finditer(line):
            hits.append({"file": "tools/Audit.lean", "line": lineno, "token": m.group(1), "text": line.strip()})
    return {"files_scanned": len(files) + 1, "forbidden_hits": hits}


def verify_inventory(root: Path) -> dict:
    inv_path = root / "source_inventory.json"
    require(inv_path.is_file(), f"Missing {inv_path}")
    expected = json.loads(inv_path.read_text(encoding="utf-8"))
    actual = build_inventory_dict(root)
    require(actual["toolchain"] == (root / "lean-toolchain").read_text(encoding="utf-8").strip(), "Toolchain mismatch")
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    require(len(mathlib) == 1 and mathlib[0]["rev"] == MATHLIB_REV, "Mathlib revision mismatch")
    require(actual == expected, "source_inventory.json mismatch against current working tree")

    # Verify import closure from entrypoint covers every module
    graph = {e["module"]: e["project_imports"] for e in actual["sources"]}
    seen: set[str] = set()
    stack = [actual["entrypoint"]]
    while stack:
        m = stack.pop()
        require(m in graph, f"Unknown project module in import graph: {m}")
        if m not in seen:
            seen.add(m)
            stack.extend(graph[m])
    require(seen == set(graph), f"Import closure mismatch: missing {set(graph) - seen}")
    return {
        "module_count": actual["module_count"],
        "total_source_bytes": actual["total_source_bytes"],
        "total_source_lines": actual["total_source_lines"],
        "inventory_sha256": sha256(inv_path),
        "audit_lean_sha256": actual["audit_lean_sha256"],
        "statement_check_lean_sha256": actual["statement_check_lean_sha256"],
        "verify_release_py_sha256": actual["verify_release_py_sha256"],
        "toolchain": TOOLCHAIN,
        "mathlib_revision": MATHLIB_REV,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate-inventory", action="store_true", help="Write source_inventory.json from current sources")
    parser.add_argument("--skip-build", action="store_true", help="Skip lake build (only run inventory, lexical scan, and Audit.lean)")
    parser.add_argument("--receipt", type=Path, help="Optional path to write JSON validation receipt")
    args = parser.parse_args()

    if args.generate_inventory:
        inv = build_inventory_dict(ROOT)
        out_path = ROOT / "source_inventory.json"
        out_path.write_text(json.dumps(inv, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote {out_path} ({inv['module_count']} modules, {inv['total_source_lines']} lines, {inv['total_source_bytes']} bytes)")
        return 0

    receipt: dict = {
        "start_utc": utc_now(),
        "source_root": str(ROOT),
        "skip_build": args.skip_build,
        "checks": [],
    }
    failed = False

    # 1. Source inventory & import closure
    try:
        receipt["sources"] = verify_inventory(ROOT)
        print("SOURCE_INVENTORY_PREFLIGHT_PASSED", flush=True)
    except Exception as exc:
        receipt["preflight_error"] = f"{type(exc).__name__}: {exc}"
        print(f"SOURCE_INVENTORY_PREFLIGHT_FAILED: {exc}", flush=True)
        failed = True

    # 2. Lexical scan for forbidden constructs
    lex = lexical_scan(ROOT)
    receipt["lexical_scan"] = lex
    if lex["forbidden_hits"]:
        print(f"LEXICAL_SCAN_FAILED: {len(lex['forbidden_hits'])} hits", flush=True)
        for h in lex["forbidden_hits"][:10]:
            print(" ", h, flush=True)
        failed = True
    else:
        print(f"LEXICAL_SCAN_PASSED ({lex['files_scanned']} files, 0 forbidden tokens)", flush=True)

    def run_cmd(label: str, cmd: list[str], expected_marker: str | None = None, extra_env: dict[str, str] | None = None) -> str:
        nonlocal failed
        t0 = time.monotonic()
        env = os.environ.copy()
        if extra_env:
            env.update(extra_env)
        res = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        dt = round(time.monotonic() - t0, 2)
        ok = res.returncode == 0
        if expected_marker is not None:
            if label == "LeanVersion":
                ok = ok and expected_marker in res.stdout
            else:
                prefix = expected_marker.split()[0]
                markers = [s.strip() for s in res.stdout.splitlines() if s.strip().startswith(prefix)]
                ok = ok and markers == [expected_marker]
        rec = {
            "name": label,
            "command": cmd,
            "exit_code": res.returncode,
            "seconds": dt,
            "status": "passed" if ok else "failed",
        }
        receipt["checks"].append(rec)
        print(f"{label}: {rec['status']} (exit {res.returncode}, {dt}s)", flush=True)
        if not ok:
            failed = True
            print(res.stdout[-4000:], flush=True)
        return res.stdout

    if not failed:
        ver_out = run_cmd("LeanVersion", ["lake", "env", "lean", "--version"], "version 4.33.1")
        receipt["lean_version"] = ver_out.strip()
        if not args.skip_build:
            run_cmd("StrictBuild", ["lake", "--wfail", "build"])
        expected_count = len(EXPECTED_PAPER_DECLARATIONS)
        expected_set = set(EXPECTED_PAPER_DECLARATIONS)
        stmt_out = run_cmd(
            "StatementCheck",
            [
                "lake", "env", "lean",
                "-DwarningAsError=true",
                "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false",
                "tools/StatementCheck.lean",
            ],
            f"STATEMENT_CHECK_DEFEQ_PASSED {expected_count}",
        )
        # Parse and assert exact full-type Meta.isDefEq signature check results
        sig_names: list[str] = []
        sig_expr_eq = 0
        sig_defeq_only: list[str] = []
        sig_failed: list[str] = []
        sig_re = re.compile(r"^SIG (\S+) expr=(true|false) defeq=(true|false)$")
        for line in stmt_out.splitlines():
            m = sig_re.match(line.strip())
            if line.strip().startswith("SIG ") and m is None:
                print("INVALID_SIGNATURE_LINE", line)
                failed = True
            if m:
                sname, sexpr, sdefeq = m.group(1), m.group(2), m.group(3)
                sig_names.append(sname)
                if sdefeq != "true":
                    sig_failed.append(sname)
                elif sexpr == "true":
                    sig_expr_eq += 1
                else:
                    sig_defeq_only.append(sname)
        stmt_guard_re = re.compile(r"^STMT_EXPORTS ACTUAL (\d+) EXPECTED (\d+) MISSING \[(.*)\] EXTRA \[(.*)\]$")
        stmt_guard = None
        for line in stmt_out.splitlines():
            mg = stmt_guard_re.match(line.strip())
            if mg:
                stmt_guard = {
                    "actual": int(mg.group(1)),
                    "expected": int(mg.group(2)),
                    "missing": mg.group(3),
                    "extra": mg.group(4),
                }
        sig_missing = sorted(expected_set - set(sig_names))
        sig_extra = sorted(set(sig_names) - expected_set)
        sig_dups = sorted({n for n in sig_names if sig_names.count(n) > 1})
        stmt_guard_ok = (
            sum(line.strip().startswith("STMT_EXPORTS") for line in stmt_out.splitlines()) == 1
            and stmt_guard is not None
            and stmt_guard["actual"] == expected_count
            and stmt_guard["expected"] == expected_count
            and stmt_guard["missing"] == ""
            and stmt_guard["extra"] == ""
        )
        receipt["statement_check_summary"] = {
            "checked_count": len(sig_names),
            "expected_count": expected_count,
            "all_defeq": len(sig_failed) == 0 and len(sig_names) == expected_count,
            "expr_equal_count": sig_expr_eq,
            "defeq_only_declarations": sig_defeq_only,
            "env_export_guard": stmt_guard,
        }
        if sig_failed or sig_missing or sig_extra or sig_dups or len(sig_names) != expected_count or not stmt_guard_ok:
            print(
                "STATEMENT_CHECK_SET_ASSERTION_FAILED:",
                {
                    "failed": sig_failed,
                    "missing": sig_missing,
                    "extra": sig_extra,
                    "duplicates": sig_dups,
                    "env_export_guard": stmt_guard,
                },
                flush=True,
            )
            failed = True

        audit_out = run_cmd(
            "ThreeAxiomAudit",
            [
                "lake", "env", "lean",
                "-DwarningAsError=true",
                "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false",
                "tools/Audit.lean",
            ],
            "OWNED_AXIOM_AUDIT_PASSED",
        )
        run_cmd(
            "LeanCheckerReplay",
            ["lake", "env", "leanchecker", "-v", PROJECT_PREFIX],
            extra_env={"LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "2")},
        )
        # Parse and assert summary counters, exact declaration set, and exact compiler_partial_aux triple
        audit_summary: dict = {"paper_declarations": []}
        audit_guard_re = re.compile(r"^ACTUAL (\d+) EXPECTED (\d+) MISSING \[(.*)\] EXTRA \[(.*)\]$")
        audit_guard = None
        count_re = re.compile(r"AUDITED_(?:MODULES|OWNED_DECLARATIONS|THEOREM_BODIES|PAPER_DECLARATIONS) [0-9]+")
        paper_re = re.compile(r"PAPER_DECL_OK (\S+) : \[([^\]]*)\]")
        allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
        for line in audit_out.splitlines():
            line = line.strip()
            if line.startswith("AUDITED_") and not line.startswith("AUDITED_COMPILER_PARTIAL_AUX "):
                if not count_re.fullmatch(line):
                    print("INVALID_AUDIT_COUNTER", line)
                    failed = True
                    continue
            if line.startswith("PAPER_DECL_OK"):
                mp = paper_re.fullmatch(line)
                axs = mp.group(2).split(", ") if mp and mp.group(2) else []
                if not mp or len(axs) != len(set(axs)) or not set(axs) <= allowed_axioms:
                    print("INVALID_PAPER_AXIOMS", line)
                    failed = True
                    continue
            mg = audit_guard_re.match(line)
            if mg:
                audit_guard = {
                    "actual": int(mg.group(1)),
                    "expected": int(mg.group(2)),
                    "missing": mg.group(3),
                    "extra": mg.group(4),
                }
            elif line.startswith("PAPER_DECL_OK "):
                audit_summary["paper_declarations"].append(line[len("PAPER_DECL_OK ") :])
            elif line.startswith("AUDITED_MODULES "):
                audit_summary["audited_modules"] = int(line.split()[1])
            elif line.startswith("AUDITED_OWNED_DECLARATIONS "):
                audit_summary["audited_owned_declarations"] = int(line.split()[1])
            elif line.startswith("AUDITED_THEOREM_BODIES "):
                audit_summary["audited_theorem_bodies"] = int(line.split()[1])
            elif line.startswith("AUDITED_COMPILER_PARTIAL_AUX "):
                audit_summary["compiler_partial_aux"] = line[len("AUDITED_COMPILER_PARTIAL_AUX ") :]
            elif line.startswith("AUDITED_PAPER_DECLARATIONS "):
                audit_summary["audited_paper_declarations"] = int(line.split()[1])
        decl_names = [d.split(" : ")[0] for d in audit_summary["paper_declarations"]]
        decl_missing = sorted(expected_set - set(decl_names))
        decl_extra = sorted(set(decl_names) - expected_set)
        decl_dups = sorted({n for n in decl_names if decl_names.count(n) > 1})
        aux_str = audit_summary.get("compiler_partial_aux", "")
        aux_match = re.fullmatch(r"(\d+) \(self_edges=(\d+), nonself_refs=(\d+)\)", aux_str)
        aux_triple = tuple(int(g) for g in aux_match.groups()) if aux_match else None
        if aux_triple is not None:
            audit_summary["compiler_partial_aux_parsed"] = {
                "count": aux_triple[0],
                "self_edges": aux_triple[1],
                "nonself_refs": aux_triple[2],
            }
        audit_summary["env_export_guard"] = audit_guard
        audit_guard_ok = (
            all(
                sum(line.strip().startswith(prefix) for line in audit_out.splitlines()) == 1
                for prefix in (
                    "ACTUAL", "AUDITED_MODULES", "AUDITED_PAPER_DECLARATIONS",
                    "AUDITED_OWNED_DECLARATIONS", "AUDITED_THEOREM_BODIES",
                    "AUDITED_COMPILER_PARTIAL_AUX",
                )
            )
            and audit_guard is not None
            and audit_guard["actual"] == expected_count
            and audit_guard["expected"] == expected_count
            and audit_guard["missing"] == ""
            and audit_guard["extra"] == ""
        )
        if (
            audit_summary.get("audited_modules") != 18
            or audit_summary.get("audited_paper_declarations") != expected_count
            or len(decl_names) != expected_count
            or len(set(decl_names)) != expected_count
            or decl_missing
            or decl_extra
            or decl_dups
            or not audit_guard_ok
            or audit_summary.get("audited_owned_declarations", 0) < 3300
            or audit_summary.get("audited_theorem_bodies", 0) < 2800
            or aux_triple != EXPECTED_COMPILER_PARTIAL_AUX
        ):
            print(
                "AUDIT_COUNTER_ASSERTION_FAILED:",
                {
                    "summary": audit_summary,
                    "missing": decl_missing,
                    "extra": decl_extra,
                    "duplicates": decl_dups,
                    "aux_triple": aux_triple,
                    "expected_aux_triple": EXPECTED_COMPILER_PARTIAL_AUX,
                    "env_export_guard": audit_guard,
                },
                flush=True,
            )
            failed = True
        receipt["audit_summary"] = audit_summary

    receipt["finished_utc"] = utc_now()
    receipt["status"] = "failed" if failed else "passed"
    receipt["exit_code"] = 1 if failed else 0

    if args.receipt:
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        args.receipt.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote receipt: {args.receipt}", flush=True)

    print("RELEASE_VERIFICATION_FAILED" if failed else "RELEASE_VERIFICATION_PASSED", flush=True)
    return receipt["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
