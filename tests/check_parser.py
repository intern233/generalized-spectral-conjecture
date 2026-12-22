"""Unit-test the release result parser, in memory, using recorded Lean output.
No changes to project files. Does not execute Lean. Use the real runs for proof validation.
"""
import re, sys, io, contextlib, importlib.util, subprocess
from pathlib import Path
from unittest.mock import patch
root=Path.cwd()
t=Path(sys.argv[sys.argv.index("--logdir")+1]) if "--logdir" in sys.argv else Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('verify_release',root/'tools/verify_release.py')
v=importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
stmt=(t/'StatementCheck.log').read_text()
audit=(t/'Audit.log').read_text()
inventory=v.verify_inventory(root)
lex=v.lexical_scan(root)
assert not lex['forbidden_hits']
def run(label,s=stmt,a=audit,expected=1):
    def output(cmd,**kwargs):
        if cmd[-1]=='tools/StatementCheck.lean': out=s
        elif cmd[-1]=='tools/Audit.lean': out=a
        elif cmd[-1]=='--version':out='version 4.33.1'
        else:out=''
        return subprocess.CompletedProcess(cmd,0,stdout=out)
    with (patch.object(v,'verify_inventory',return_value=inventory),
          patch.object(v,'lexical_scan',return_value=lex),
          patch.object(v.subprocess,'run',side_effect=output),
          patch.object(sys,'argv',['test']),
          contextlib.redirect_stdout(io.StringIO()) as captured):
        code=v.main()
    print(label,'status',code,'expected',expected)
    assert code==expected, captured.getvalue()
run('original logs',expected=0)
for name,orig,key in [('SC',stmt,'SIG '),('Audit',audit,'PAPER_DECL_OK ')]:
 first=next(l for l in orig.splitlines(True) if l.startswith(key))
 unknown=first.replace('theorem_1_1_sufficiency','unlisted_name')
 assert unknown!=first
 for test,bad in [('missing',orig.replace(first,'')),('extra',orig+unknown),('duplicate',orig+first),('replaced',orig.replace(first,unknown))]:
    run(name+' '+test,**({'s':bad} if name=='SC' else {'a':bad}))
run('failed defeq',s=stmt.replace('defeq=true','defeq=false',1))
run('missing marker',s=stmt.replace('STATEMENT_CHECK_DEFEQ_PASSED','-'))
for orig,bad in [('AUX 3','AUX 4'),('self_edges=3','self_edges=2'),('nonself_refs=0','nonself_refs=1'),('nonself_refs=0)','nonself_refs=0) extra')]:
 assert orig in audit
 run('aux '+bad,a=audit.replace(orig,bad))
print('parser controls passed')
for key,head,orig in [('s','STMT_EXPORTS ACTUAL',stmt),('a','ACTUAL',audit)]:
    guard=next(line for line in orig.splitlines(True) if line.startswith(head+' '))
    assert orig.count(guard)==1
    wrong=guard.replace('ACTUAL 38','ACTUAL 39')
    for label,value in [('absent',''),('actual',wrong),('expected',guard.replace('EXPECTED 38','EXPECTED 39')),
                        ('missing',guard.replace('MISSING []','MISSING [v]')),
                        ('extra',guard.replace('EXTRA []','EXTRA [v]')),
                        ('malformed',guard.strip()+' trailing\n')]:
        run(head+' '+label,**{key:orig.replace(guard,value)})
    for label,value,want in [('repeated',guard*2,0),('bad then good',wrong+guard,0),('good then bad',guard+wrong,1)]:
        run(head+' '+label,expected=1 if '--fixed' in sys.argv else want,**{key:orig.replace(guard,value)})
print('guard simulations completed')
for prefix in ['AUDITED_MODULES','AUDITED_PAPER_DECLARATIONS','AUDITED_OWNED_DECLARATIONS','AUDITED_THEOREM_BODIES','AUDITED_COMPILER_PARTIAL_AUX']:
 first=next(l for l in audit.splitlines(True) if l.startswith(prefix+' '))
 run('duplicate '+prefix,a=audit+first,expected=1 if '--fixed' in sys.argv else 0)
