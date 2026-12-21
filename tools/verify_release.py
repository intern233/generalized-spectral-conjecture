#!/usr/bin/env python3
"""Release verification script for the Generalized Spectral Conjecture Lean 4 formalization.

Checks:
  1. Source inventory (SHA-256 digests of all 18 modules, tools, and manifests; module import closure; pinned toolchain/mathlib).
  2. Comment/string-stripped lexical scan across all 20 Lean files (18 modules + StatementCheck.lean + Audit.lean).
  3. Strict `lake --wfail build` (warningAsError = true, autoImplicit = false, relaxedAutoImplicit = false).
  4. Verbatim statement-type verification (`tools/StatementCheck.lean`, all 35 canonical PaperStatements declarations).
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
        ok = res.returncode == 0 and (expected_marker is None or expected_marker in res.stdout)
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
        run_cmd(
            "StatementCheck",
            [
                "lake", "env", "lean",
                "-DwarningAsError=true",
                "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false",
                "tools/StatementCheck.lean",
            ],
        )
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
        # Parse and assert summary counters from Audit.lean output
        audit_summary: dict = {"paper_declarations": []}
        for line in audit_out.splitlines():
            if line.startswith("PAPER_DECL_OK "):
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
        if (
            audit_summary.get("audited_modules") != 18
            or audit_summary.get("audited_paper_declarations") != 35
            or len(decl_names) != 35
            or len(set(decl_names)) != 35
            or audit_summary.get("audited_owned_declarations", 0) < 3200
            or audit_summary.get("audited_theorem_bodies", 0) < 2700
            or "nonself_refs=0" not in audit_summary.get("compiler_partial_aux", "")
        ):
            print("AUDIT_COUNTER_ASSERTION_FAILED:", audit_summary, flush=True)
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
