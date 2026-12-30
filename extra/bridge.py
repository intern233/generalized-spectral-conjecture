"""Extra audit. Compare the printed two short witness recipes to all six Lean arrays."""
import sys,re,ast
if not __debug__:
    raise RuntimeError("Remove Python optimization flags.")
from sympy import Matrix as M,eye,zeros,expand,diag,degree
import verify_gsc_bh1993_family as fam,verify_gsc_forward as fwd
from pathlib import Path
s=Path(sys.argv[1]).read_text()
def literal(n):
 r=s.split("def "+n+" : Matrix (Fin ")[1].split(":=")[1].split("[[")[1].split("]]")[0]
 return M(ast.literal_eval("[["+r+"]]"))
t=fwd.t
B,W,V0=fam.uniform_graph()
def ex(U):return U.applyfunc(expand)
def do(A,B,W,T,D,U,V0,a,d,tag):
 E=eye(A.rows)[:,:B.rows]
 R=sum((A**(a-j)*E*ex(T*U).applyfunc(lambda c:c.coeff(t,j)) for j in range(a+1)),zeros(A.rows,B.rows))
 V=(E.T*R).inv()*E.T*A**d
 assert A*R==R*B and V*A==B*V and R*V==A**d and V*R==B**d and all(w.is_Integer for w in V)
 print(tag,'formula TU minor', (E.T*R).det(), 'same as Lean?', R==literal('R_'+tag), V==literal('V_'+tag))
 assert R==literal('R_'+tag) and V==literal('V_'+tag)
 h=B.rows
 L=ex((T*diag(D,*([1]*(h-1)))).col_join(M([[t]+[0]*(h-1)]))*V0.inv())
 for j in range(W.cols):
  for k in range(1,max(degree(W[i,j],t) for i in range(W.rows))):L=L.col_join(t**k*L.row(j))
 assert L.rows==A.rows and max(degree(x,t) for x in L)==a
 R=sum((ex(L).applyfunc(lambda c:c.coeff(t,j))*B**(a-j) for j in range(a+1)),zeros(A.rows,B.rows))
 V=(E.T*R).inv()*E.T*A**d
 assert A*R==R*B and V*A==B*V and R*V==A**d and V*R==B**d and all(w.is_Integer for w in V)
 print(tag,'formula lift minor', (E.T*R).det(), 'same as Lean?', R==literal('R_'+tag), V==literal('V_'+tag))
 assert R==literal('R_'+tag) and V==literal('V_'+tag)
x=1+t
k=1-t+t**2
U=M([[x*(2-x*k),x*k-1],[1-x*k,k]])*M([[1,3*t*k],[0,1]])
for y,tag in [(0,'B33'),(10,'B313')]:
 dic={fam.X:0,fam.Y:y}
 w=W.subs(dic)
 do(fwd.expand_by_destination(w),B.subs(dic),w,fam.T,fam.D,U,V0.subs(dic),12,29,tag)
w=fwd.positive_graph_polynomials(fwd.normalized_pencil())
U=fwd.truncated_rescaling(1)*fwd.truncated_rescaling(2)*M([[1,0,0],[0,1,t*(1-t)],[0,0,1]])
do(fwd.expand_by_destination(w),fwd.B,w,fwd.T,fwd.D,U,eye(3),10,21,'fwd33')
