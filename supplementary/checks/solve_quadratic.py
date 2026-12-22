#!/usr/bin/env python3
"""Solve the integral irreducible quadratic case with negative determinant.

Input B has trace a>=1, determinant -b<0, and nonsquare a*a+4*b. Produces an
exact 3-state polynomial graph for a primitive matrix shift equivalent over Z.

    python solve_quadratic.py 2 3 3 -1
    python solve_quadratic.py 2 3 3 -1 --edges
    python solve_quadratic.py --test

Requires Python 3.10+ and SymPy, with verify_gsc_forward.py in this directory.
"""
import argparse
import json
from math import gcd, isqrt

from sympy import Matrix, Symbol, diag, div, expand, eye, ones, zeros

from verify_gsc_forward import coefficients, expand_by_destination, expanded, reachable, t


def quadratic_data(B):
    a, b = int(B.trace()), -int(B.det())
    if a < 1 or b < 1:
        raise ValueError("required: trace >=1 and determinant <0")
    discr = a*a+4*b
    if isqrt(discr)**2 == discr:
        raise ValueError("required: nonsquare discriminant (irrational eigenvalues)")
    return a, b, discr


def integral_basis(B, a, b, discr):
    def valid(d):
        n = abs(int(d))
        if (a, b) == (1, 1):
            return n <= 1  # 1 < plastic constant < 2
        return n == 0 or n*n < a*n+b-1

    def choose(W):
        C = W.inv()*B*W
        if C[0, 1]*C[1, 0] <= 0:
            return None
        swap = abs(C[0, 0]) < abs(C[1, 1])
        d = C[0, 0] if swap else C[1, 1]
        if not valid(d):
            return None
        return W*Matrix([[0, 1], [1, 0]]) if swap else W

    W = choose(eye(2))
    if W is not None:
        return W
    # Consecutive convergents bracket the irrational Perron slope. Their cones
    # eventually exclude the other eigendirection, so one diagonal lies in range.
    assert B[0, 1] != 0
    # Complete quotient = (P+sqrt(discr))/Q. All floors and iterates use
    # integer arithmetic, including the initially negative denominator case.
    P, Q = a-2*int(B[0, 0]), 2*int(B[0, 1])
    root_floor = isqrt(discr)
    p_old, p_new, q_old, q_new = 0, 1, 1, 0
    while True:
        partial = (P+root_floor+int(Q < 0))//Q
        p_old, p_new = p_new, partial*p_new+p_old
        q_old, q_new = q_new, partial*q_new+q_old
        if q_old != 0:
            selected = choose(Matrix([[q_old, q_new], [p_old, p_new]]))
            if selected is not None:
                assert abs(selected.det()) == 1
                return selected
        P = partial*Q-P
        assert (discr-P*P) % Q == 0
        Q = (discr-P*P)//Q



def scalar_denominator(a, b, p):
    if (a, b) == (1, 1):
        D, delay = 1-t**2-t**3, 3
        assert expand((1-t**3)*(D-p) - (t*D+t**6)) == 0
    else:
        D, delay = 1-a*t-(b-1)*t**2, 1
        assert expand((1-t)*(D-p) - (t**2*D+(a-1)*t**3+(b-1)*t**4)) == 0
    return D, delay


def pencil(B, W, cutoff):
    C = W.inv()*B*W
    d = C[1, 1]
    x = 1-d*t
    k = sum((d*t)**j for j in range(cutoff+1))
    rescale = Matrix([[x*(2-x*k), x*k-1], [1-x*k, k]])
    left = expanded(rescale*Matrix([[1, C[0, 1]*t*k], [0, 1]])*W.inv())
    right = W*Matrix([[1, 0], [C[1, 0]*t*k, 1]])
    assert expand(left.det()*right.det()) == 1
    return expanded(left*(eye(2)-t*B)*right), left, right


def split_nonnegative(N, D):
    # Past deg(N), residual coefficients come just from (1-D) times earlier
    # nonnegative terms. Testing finite polynomial identities certifies all degrees.
    h = coefficients(1-D)
    heads, entrances = zeros(2), zeros(2, 1)
    for i in range(2):
        bound = max(len(coefficients(N[i, j]))-1 for j in range(2))
        bound = max(bound, len(h), 2)
        for j in range(2):
            numerator = coefficients(N[i, j])
            seq = []
            for n in range(bound+1):
                cn = numerator[n] if n < len(numerator) else 0
                cn += sum(h[k]*seq[n-k] for k in range(1, min(n, len(h)-1)+1))
                if cn < 0:
                    return None
                seq.append(cn)
            heads[i, j] = sum(c*t**n for n, c in enumerate(seq))
        residual = expand(N[i, 0]-D*heads[i, 0])
        q, rest = div(residual, t, t)
        terms = coefficients(q)
        if rest or terms[0] or min(terms) < 0 or max(terms) == 0:
            return None
        entrances[i, 0] = q
    assert expanded(D*heads+t*entrances*ones(1, 2)-N) == zeros(2)
    return heads, entrances


def solve(B):
    a, b, discr = quadratic_data(B)
    W = integral_basis(B, a, b, discr)
    p = 1-a*t-b*t**2
    D, H = scalar_denominator(a, b, p)
    T = Matrix([[1-t**H, -1], [t**H, 1]])
    w = ones(1, 2)
    assert w*T == Matrix([[1, 0]]) and T.det() == 1
    L = 0
    while True:
        P, left, right = pencil(B, W, L)
        for entry in P-diag(p, 1):
            assert all(c == 0 for c in coefficients(entry)[:L+1])
        N = expanded(D*eye(2)-T*P*diag(1, D)*T.inv())
        split = split_nonnegative(N, D)
        if split is not None:
            break
        L += 1
    G, q = split
    graph = G.row_join(q).col_join((t*w).row_join(Matrix([[1-D]])))
    assert all(min(coefficients(c)) >= 0 and coefficients(c)[0] == 0 for c in graph)
    # The stage relation is DZ=t*w*X. Set X=T diag(D,1)Y and Z=tY_1.
    assert expanded((eye(2)-G)*T*diag(D, 1)-t*q*Matrix([[1, 0]])-T*P) == zeros(2)
    return dict(matrix=B, basis=W, left=left, right=right, D=D, T=T, L=L,
                H=H, p=p, graph=graph)


def verify_ordinary(result):
    graph, B = result["graph"], result["matrix"]
    A = expand_by_destination(graph)
    assert reachable(A) == reachable(A.T) == A.rows
    loop_support = [n for n, c in enumerate(coefficients(graph[2, 2])) if c]
    assert gcd(*loop_support) == 1
    z = Symbol("z")
    assert expand(A.charpoly(z).as_expr()-z**(A.rows-2)*B.charpoly(z).as_expr()) == 0
    return A


def integer_witnesses(A, result):
    """Explicit intertwiners from the Laurent lift and its coordinate recovery."""
    B, D, T, F, graph = [result[k] for k in ("matrix", "D", "T", "right", "graph")]
    # Lift a core column to all hubs, the stage, and each deterministic delay.
    G = expanded((T*diag(D, 1)).col_join(Matrix([[t, 0]]))*F.inv())
    for j in range(graph.cols):
        degree = max(len(coefficients(graph[i, j])) for i in range(graph.rows))-1
        for k in range(1, degree):
            G = G.col_join(t**k*G.row(j))
    G = expanded(G)
    h = max(len(coefficients(entry)) for entry in G)-1
    R = zeros(A.rows, 2)
    for j in range(h+1):
        R = R*B+G.applyfunc(lambda entry: entry.coeff(t, j))
    # Recovery is F times (t^{-1} Z,(T^{-1}X)_2). Store t times the map
    # so its entries are polynomials. Enough powers of A kill the nilpotent part.
    rec = zeros(2, A.rows)
    rec[0, 2] = 1
    rec[1, :2] = t*T.inv().row(1)
    rec = expanded(F*rec)
    d = max(len(coefficients(entry)) for entry in rec)-1
    V = zeros(2, A.rows)
    for j in range(d+1):
        V = V*A+rec.applyfunc(lambda entry: entry.coeff(t, j))
    V = V*(A**(A.rows+1))
    lag = h+d+A.rows
    assert all(entry.is_Integer for entry in R) and all(entry.is_Integer for entry in V)
    assert A*R == R*B and V*A == B*V and R*V == A**lag and V*R == B**lag
    return lag, R, V


def polynomial_coefficients(M):
    return [[coefficients(M[i, j]) for j in range(M.cols)] for i in range(M.rows)]


def as_json(result):
    out = {key: polynomial_coefficients(result[key]) for key in ("graph", "T", "left", "right")}
    out["matrix"] = [[int(c) for c in row] for row in result["matrix"].tolist()]
    out["basis"] = [[int(c) for c in row] for row in result["basis"].tolist()]
    for key in ("D", "p"):
        out[key] = coefficients(result[key])
    out.update(truncation_order=result["L"], delay=result["H"],
               coefficient_order="ascending in t")
    return json.dumps(out, separators=(",", ":"))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("entries", nargs="*", type=int, help="row-major entries")
    cli.add_argument("--edges", action="store_true", help="print ordinary matrix as CSV triples")
    cli.add_argument("--witness", action="store_true", help="output full integer SE matrices and lag")
    cli.add_argument("--test", action="store_true", help="execute exact specimen checks")
    args = cli.parse_args()
    if args.test:
        # The third input hides both small pivots by a change of basis.
        for B in [Matrix([[2, 3], [3, -1]]), Matrix([[1, 1], [1, 0]]),
                  Matrix([[25, -4], [149, -24]])]:
            result = solve(B)
            A = verify_ordinary(result)
            lag, _, _ = integer_witnesses(A, result)
            print("B =", B.tolist(), "basis =", result["basis"].tolist(),
                  "delay =", result["H"], "Taylor order =", result["L"],
                  "ordinary order =", A.rows, "integer SE lag =", lag)
        return
    if len(args.entries) not in (0, 4):
        cli.error("supply four integer entries in row-major order")
    B = Matrix(2, 2, args.entries or [2, 3, 3, -1])
    try:
        result = solve(B)
    except ValueError as exc:
        cli.error(str(exc))
    if args.witness:
        A = verify_ordinary(result)
        lag, R, V = integer_witnesses(A, result)
        print(json.dumps(dict(lag=lag, R=[[int(c) for c in r] for r in R.tolist()],
                              V=[[int(c) for c in r] for r in V.tolist()])))
    elif args.edges:
        A = verify_ordinary(result)
        print("source,target,weight")
        for i in range(A.rows):
            for j in range(A.cols):
                if A[i, j]:
                    print(f"{i},{j},{A[i, j]}")
    else:
        print(as_json(result))


if __name__ == "__main__":
    main()
