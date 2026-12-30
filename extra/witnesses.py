"""Cross-check the 20- and 23-vertex recipes against all corresponding Lean entries.
Run from the project root, using Python with the supplementary requirements installed.
"""
from pathlib import Path
import ast, re, sys, importlib.util
if not __debug__:
    raise RuntimeError("Remove Python optimization flags.")
sys.path.insert(0,str(Path("supplementary/checks").resolve()))
import verify_gsc_jordan as j
base=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("ascending",base/"verify_laurent_chain.py")
laur=importlib.util.module_from_spec(spec)
spec.loader.exec_module(laur)
src=Path("GeneralizedSpectralConjecture/ConcreteCertificates.lean").read_text()
w,stage,pencil=laur.check_chain()
assert laur.check_subdivision(w,stage,pencil)[0]==23
aa=laur.subdivide(w)
edges=re.findall(r'\((\d+), (\d+), (\d+)\)',src.split('private def edges23')[1].split('/--')[0])
bb=laur.sp.zeros(23)
for x,y,z in edges: bb[int(x),int(y)]+=int(z)
assert aa==bb
c=aa**11
pos=[(i,k) for i in range(23) for k in range(23) if c[i,k]==min(c)]
print('23: all 529 entries match, minimum at power 11:',min(c),pos)
out={}
def capture(frame,event,arg):
    if event=='return' and frame.f_code is j.main.__code__:
        out.update(frame.f_locals)
sys.setprofile(capture)
try: j.main()
finally: sys.setprofile(None)
for name,var,d in [('A','a',1),('B','b',1),('S','stabilized',1),('P','p',1),('P128','p_inv',128),('L','left',1),('R32','right',32)]:
    block=src.split('private def rows_'+name+' : List (List ZSqrt2) := ',1)[1].split('\n]',1)[0]+'\n]'
    rows=ast.literal_eval(block.replace('⟨','(').replace('⟩',')'))
    pairs=[[j.Quadratic(*x) if isinstance(x,tuple) else j.Quadratic(x) for x in r] for r in rows]
    matrix=[[x*d for x in r] for r in out[var]]
    assert matrix==pairs, name
    print('20: rows_'+name,'matches',var,'times',d,'all entries',len(rows),len(rows[0]))
