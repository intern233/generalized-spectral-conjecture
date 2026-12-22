"""Measure what the Python wrapper checks outside of the release test cases.
All child output below is mocked. This is NOT the result of running Lean.
Run with Python -B from lean/. No project files are changed.
"""
import importlib.util, io, contextlib, sys, subprocess
from pathlib import Path
from unittest.mock import patch
t=Path(sys.argv[sys.argv.index("--logdir")+1]) if "--logdir" in sys.argv else Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("verify_release",Path("tools/verify_release.py"))
v=importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
s0=(t/"StatementCheck.log").read_text()
a0=(t/"Audit.log").read_text()
inventory=v.verify_inventory(v.ROOT)
lex=v.lexical_scan(v.ROOT)
bad=1 if "--hardened" in sys.argv else 0
def run(desc,st=s0,au=a0,expected=0):
    def fixture(cmd,**kwargs):
        response={"tools/StatementCheck.lean":st,"tools/Audit.lean":au,"--version":"version 4.33.1"}.get(cmd[-1],"")
        return subprocess.CompletedProcess(cmd,0,stdout=response)
    with patch.object(v,"verify_inventory",return_value=inventory),patch.object(v,"lexical_scan",return_value=lex),patch.object(v.subprocess,"run",side_effect=fixture),patch.object(sys,"argv",["test"]),contextlib.redirect_stdout(io.StringIO()):
        res=v.main()
    print("MOCK CHILD LOGS:",desc,"-> exit",res)
    assert res==expected
def alter(s,x,y):
    assert x in s
    return s.replace(x,y,1)
run("positive control")
run("counter 18 -> 19",au=alter(a0,"AUDITED_MODULES 18","AUDITED_MODULES 19"),expected=1)
run("counter with trailing text",au=alter(a0,"AUDITED_MODULES 18","AUDITED_MODULES 18 trailing"),expected=bad)
run("success marker 38 -> 380",st=alter(s0,"STATEMENT_CHECK_DEFEQ_PASSED 38","STATEMENT_CHECK_DEFEQ_PASSED 380"),expected=bad)
run("altered single axiom list",au=alter(a0,"[propext, Classical.choice, Quot.sound]","[sorryAx]"),expected=bad)
run("duplicated end marker",au=a0+"OWNED_AXIOM_AUDIT_PASSED\n",expected=bad)
run("malformed extra signature",st=s0+"SIG example expr=true defeq=false trailing\n",expected=bad)
run("repeated axiom",au=alter(a0,"[propext, Classical.choice, Quot.sound]","[propext, propext]"),expected=bad)
run("different axiom order",au=alter(a0,"[propext, Classical.choice, Quot.sound]","[Quot.sound, Classical.choice, propext]"))
run("allowed subset only",au=alter(a0,"[propext, Classical.choice, Quot.sound]","[propext]"))
