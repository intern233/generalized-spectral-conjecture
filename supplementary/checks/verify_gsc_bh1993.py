#!/usr/bin/env python3
"""Forward integral realization for Boyle--Handelman's 1993 quadratic example.

Place beside verify_gsc_forward.py; both use Python 3 and SymPy.  --edges gives
the 31-by-31 matrix in zero-based CSV triples; --witness gives full integer R,V.
Without arguments all checks run and a compact report is printed.
"""
import sys

from sympy import Matrix, Symbol, ZZ, diag, div, expand, eye, factor, ones, zeros
from sympy.matrices.normalforms import smith_normal_form

from verify_gsc_forward import coefficients, expand_by_destination, expanded, reachable, t

B = Matrix([[2, 3], [3, -1]])
p = 1-t-11*t**2
D = 1-t-6*t**2
T = Matrix([[1-t, -1], [t, 1]])
w = ones(1, 2)


def build_pencil():
    # Eliminate with 3t/(1+t) and rescale by 1+t and its reciprocal.
    # Substitute the second Taylor truncation 1-t+t^2 for each reciprocal.
    x, k = 1+t, 1-t+t**2
    a = 3*t*k
    C = Matrix([[x*(2-x*k), x*k-1], [1-x*k, k]])
    E = expanded(C*Matrix([[1, a], [0, 1]]))
    F = Matrix([[1, 0], [a, 1]])
    assert expand(E.det()) == expand(F.det()) == expand(T.det()) == 1
    assert w*T == Matrix([[1, 0]])
    P = expanded(E*(eye(2)-t*B)*F)
    for entry in P-diag(p, 1):
        assert all(c == 0 for c in coefficients(entry)[:3])
    return P, F


def head_of_series(numerator, M):
    seq = coefficients(numerator)+[0]*(M+1)
    for n in range(1, M+1):
        seq[n] += seq[n-1]
        if n >= 2:
            seq[n] += 6*seq[n-2]
    assert min(seq[:M+1]) >= 0
    return sum(seq[n]*t**n for n in range(M+1))


def nonnegative_stage_graph(P):
    N = expanded(D*eye(2)-T*P*diag(1, D)*T.inv())
    heads, q = zeros(2), zeros(2, 1)
    for i, cutoff in enumerate([10, 9]):
        for j in range(2):
            heads[i, j] = head_of_series(N[i, j], cutoff)
        remainder = expand(N[i, 0]-D*heads[i, 0])
        q[i, 0], rest = div(remainder, t, t)
        assert rest == 0
    assert list(q) == [40687*t**10+90015*t**11, 4421*t**9+10329*t**10+27*t**11]
    assert expanded(D*heads+t*q*w-N) == zeros(2)
    # Elimination of the stage variable: Z=tY_1, X=T diag(D,1)Y.
    assert expanded((eye(2)-heads)*T*diag(D, 1)-t*q*Matrix([[1, 0]])-T*P) == zeros(2)
    graph = heads.row_join(q).col_join((t*w).row_join(Matrix([[1-D]])))
    assert all(min(coefficients(entry)) >= 0 and coefficients(entry)[0] == 0 for entry in graph)
    return graph


def witnesses(A, G, F):
    # Multiplying on the right by F^{-1} maps the original two coordinates into
    # the stage elimination above. Reinsert deterministic delay coordinates.
    lift = expanded((T*diag(D, 1)).col_join(Matrix([[t, 0]]))*F.inv())
    for j in range(G.cols):
        degree = max(len(coefficients(G[i, j])) for i in range(G.rows))-1
        for k in range(1, degree):
            lift = lift.col_join(t**k*lift.row(j))
    lift = expanded(lift)
    h = max(len(coefficients(entry)) for entry in lift)-1
    assert h == 12
    R = zeros(A.rows, 2)
    for j in range(h+1):
        R += lift.applyfunc(lambda entry: entry.coeff(t, j))*B**(h-j)
    assert A*R == R*B
    lag = 29
    power = A**lag
    minor = R[:2, :]
    assert minor.det() == 200425553735
    V = minor.inv()*power[:2, :]
    assert all(entry.is_Integer for entry in R) and all(entry.is_Integer for entry in V)
    assert V*A == B*V and R*V == power and V*R == B**lag
    return R, V


def main():
    assert expand((eye(2)-t*B).det()-p) == 0 and expand(D-p) == 5*t**2
    P, F = build_pencil()
    G = nonnegative_stage_graph(P)
    A = expand_by_destination(G)
    assert A.rows == 31 and sum(entry != 0 for entry in A) == 67
    assert reachable(A) == reachable(A.T) == A.rows and A[2, 2] == 1
    z = Symbol("z")
    chi = A.charpoly(z).as_expr()
    assert expand(chi-z**29*(z**2-z-11)) == 0
    smith = smith_normal_form(eye(A.rows)+A, domain=ZZ)
    assert [abs(smith[i, i]) for i in range(A.rows)] == [1]*29 + [3, 3]
    R, V = witnesses(A, G, F)
    if "--edges" in sys.argv:
        print("source,target,weight")
        for i in range(A.rows):
            for j in range(A.cols):
                if A[i, j]:
                    print(f"{i},{j},{A[i,j]}")
    elif "--witness" in sys.argv:
        print("R =", R.tolist())
        print("V =", V.tolist())
    else:
        print("Given B =", B.tolist())
        print("31 vertices, 67 nonzero entries. Strongly connected, with a loop of length one.")
        print("Characteristic polynomial:", factor(chi))
        print("Smith(I+A): 29 ones, 3, 3. All polynomial presentation identities verified.")
        print("Integer matrices R(31x2), V(2x31) satisfy AR=RB, VA=BV, RV=A^29, VR=B^29.")


if __name__ == "__main__":
    main()
