#!/usr/bin/env python3
"""Construct and verify an integral primitive representative for diag(8,J_2(-1)).

Requires Python 3 and SymPy.  python verify_gsc_forward.py --edges prints the
full sparse ordinary matrix as zero-based CSV triples.  All arithmetic is exact.
"""
import sys
from collections import deque

from sympy import Matrix, Poly, Symbol, ZZ, diag, div, expand, eye, factor, ones, zeros
from sympy.matrices.normalforms import smith_normal_form

t = Symbol("t")
z = Symbol("z")
B = Matrix([[8, 0, 0], [0, -1, 1], [0, 0, -1]])
I = eye(3)
p = (1 - 8*t)*(1 + t)**2
D = 1 - 2*t - t**2
w = ones(1, 3)
T = Matrix([[1 - 2*t, -1, -1], [t, 1, 0], [t, 0, 1]])


def expanded(matrix):
    return matrix.applyfunc(expand)


def coefficients(poly):
    return [int(c) for c in reversed(Poly(poly, t).all_coeffs())]


def series(numerator, cutoff):
    """Coefficients of numerator/D, through cutoff."""
    out = coefficients(numerator) + [0]*(1 + cutoff)
    for n in range(1, cutoff + 1):
        out[n] += 2*out[n-1]
        if n >= 2:
            out[n] += out[n-2]
    return out[:cutoff+1]


def truncated_rescaling(j):
    """Unimodular truncation of the scaling by x,1/x on coordinates 0,j."""
    x = 1 + t
    k = 1 - t
    C = eye(3)
    C[0, 0], C[0, j] = x*(2-x*k), x*k-1
    C[j, 0], C[j, j] = 1-x*k, k
    assert expand(C.det()) == 1
    return C


def normalized_pencil():
    # The exact elimination adds t/(1+t) times row 2 to row 1.
    # Use t*(1-t), the same Taylor polynomial 1-t used in both rescalings.
    eliminate = eye(3)
    eliminate[1, 2] = t*(1-t)
    E = expanded(truncated_rescaling(1)*truncated_rescaling(2)*eliminate)
    P = expanded(E*(I-t*B))
    assert expand(E.det()) == 1
    assert expand(T.det()) == 1 and w*T == Matrix([[1, 0, 0]])
    assert all(not sum(abs(c) for c in coefficients(a)[:2]) for a in P-diag(p, 1, 1))
    return P


def positive_graph_polynomials(P):
    # K=N/D. Extract an exactly common row tail, keeping a nonnegative head.
    N = expanded(D*I-T*P*diag(1, D, D)*T.inv())
    heads = zeros(3)
    entrances = zeros(3, 1)
    cutoffs = []
    for i in range(3):
        max_head = 0
        for j in range(3):
            discrepancy, remainder = div(N[i, j]-N[i, 0], D, t)
            assert remainder == 0
            max_head = max(max_head, len(coefficients(discrepancy))-1)
        while True:
            for j in range(3):
                head = series(N[i, j], max_head)
                assert min(head) >= 0
                heads[i, j] = sum(c*t**n for n, c in enumerate(head))
            remainder = expand(N[i, 0]-D*heads[i, 0])
            terms = coefficients(remainder)
            if len(terms) >= 2 and min(terms) >= 0 and terms[0] == 0 and terms[1] == 0:
                break
            max_head += 1
            assert max_head < 20
        entrances[i, 0] = div(remainder, t, t)[0]
        cutoffs.append(max_head)
    assert (cutoffs, list(entrances)) == (
        [8, 7, 7],
        [33*t**9 + 84*t**8,
         t**9 + 1342*t**8 + 3239*t**7,
         t**9 + 1236*t**8 + 2982*t**7])
    assert expanded(D*heads+t*entrances*w-N) == zeros(3)
    # After the unit pivot in the shared stage: X=TY, Y_1=DW, Z=tW.
    reduced = (I-heads)*T*diag(D, 1, 1)-t*entrances*Matrix([[1, 0, 0]])
    assert expanded(reduced-T*P) == zeros(3)
    return heads.row_join(entrances).col_join((t*w).row_join(Matrix([[1-D]])))


def expand_by_destination(poly_graph):
    # Polynomial paths with the same destination share their deterministic suffix.
    # tau[dest][k] is k unit steps before dest. Access from a hub costs one step.
    size = poly_graph.rows
    edges = []
    for dest in range(poly_graph.cols):
        entries = [coefficients(poly_graph[src, dest]) for src in range(poly_graph.rows)]
        max_degree = max(map(len, entries))-1
        tau = [dest]
        for _ in range(1, max_degree):
            edges.append((size, tau[-1], 1))
            tau.append(size)
            size += 1
        for src, coeffs in enumerate(entries):
            assert coeffs[0] == 0 and min(coeffs) >= 0
            for degree, weight in enumerate(coeffs[1:], 1):
                if weight:
                    edges.append((src, tau[degree-1], weight))
    A = zeros(size)
    for src, dest, weight in edges:
        A[src, dest] += weight
    # Eliminate all deterministic suffix nodes as an independent polynomial check.
    h = poly_graph.rows
    X, Y, Z, H = A[:h, :h], A[:h, h:], A[h:, :h], A[h:, h:]
    chain_sum = zeros(size-h)
    power = eye(size-h)
    for j in range(size-h+1):
        if power == zeros(size-h):
            break
        chain_sum += t**j*power
        power *= H
    assert power == zeros(size-h)
    assert expanded(t*X+t**2*Y*chain_sum*Z-poly_graph) == zeros(h)
    return A


def reachable(A):
    todo = deque([0])
    seen = {0}
    while todo:
        i = todo.popleft()
        for j in range(A.rows):
            if A[i, j] and j not in seen:
                seen.add(j)
                todo.append(j)
    return len(seen)


def direct_integer_shift_equivalence(A, graph):
    # Lift the three surviving input coordinates to every vertex of the graph.
    # On the hub/stage coordinates, X=T diag(D,1,1) Y and Z=tY_1. Each
    # deterministic suffix node k steps before dest has coordinate t^k X_dest.
    lift = (T*diag(D, 1, 1)).col_join(Matrix([[t, 0, 0]]))
    for dest in range(graph.cols):
        max_degree = max(len(coefficients(graph[src, dest])) for src in range(graph.rows))-1
        for k in range(1, max_degree):
            lift = lift.col_join(t**k*lift.row(dest))
    lift = expanded(lift)
    h = max(len(coefficients(entry)) for entry in lift)-1
    assert h == 10
    # Evaluate the polynomial lift on the right at B^{-1}, multiplied by B^h.
    # The resulting expression only needs nonnegative powers of B.
    R = zeros(A.rows, 3)
    for j in range(h+1):
        R += lift.applyfunc(lambda entry: entry.coeff(t, j))*B**(h-j)
    assert A*R == R*B

    # The first three rows give a nonsingular minor. Solve R*V=A^lag there,
    # then verify integrality and every full-size defining identity over Z.
    minor = R[:3, :]
    assert minor.det() == 788529152
    lag = 21
    power = A**lag
    V = minor.inv()*power[:3, :]
    assert all(value.is_Integer for value in R) and all(value.is_Integer for value in V)
    assert R*V == power and V*R == B**lag and V*A == B*V
    return lag


def main():
    assert expand(D-p) == 4*t+14*t**2+8*t**3
    P = normalized_pencil()
    graph = positive_graph_polynomials(P)
    A = expand_by_destination(graph)
    n = A.rows
    assert n == 33
    assert reachable(A) == reachable(A.T) == n
    assert A[3, 3] == 2  # period one
    assert expand(A.charpoly(z).as_expr()-z**(n-3)*(z-8)*(z+1)**2) == 0
    one_plus_A = eye(n)+A
    smith = smith_normal_form(one_plus_A, domain=ZZ)
    smith_diagonal = [abs(int(smith[i, i])) for i in range(n)]
    assert smith_diagonal == [1]*(n-2)+[9, 0]
    # Check both nullities directly by rational rank, independently of the Smith form.
    assert one_plus_A.to_DM().rank() == n-1
    assert (one_plus_A**2).to_DM().rank() == n-2
    lag = direct_integer_shift_equivalence(A, graph)
    if "--edges" in sys.argv:
        print("source,target,weight")
        for i in range(n):
            for j in range(n):
                if A[i, j]:
                    print(f"{i},{j},{A[i,j]}")
    else:
        print("Vertices:", n, "nonzero ordinary matrix entries:", sum(c != 0 for c in A))
        print("Strongly connected; stage self-loop weight 2; primitive.")
        print("Row cutoffs: (8, 7, 7). Polynomial stage and Laurent-pivot identities verified.")
        print("Characteristic polynomial:", factor(A.charpoly(z).as_expr()))
        print("Smith(I+A): 31 ones, 9, 0; nullities of I+A,(I+A)^2: 1,2.")
        print("Integer shift equivalence: four defining identities verified at lag", lag)


if __name__ == "__main__":
    main()
