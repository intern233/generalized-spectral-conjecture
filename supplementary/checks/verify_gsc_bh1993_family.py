"""One 31-vertex construction for B=[[2,u],[v,-1]] for all u,v>=3.

The uniform assertions use exact polynomial identities over Z[X,Y,t] with
u=3+X and v=3+Y. Four finite nonnegative arrays certify every specialization.
Two of them are tested also by explicit integer SE witnesses.
Run from any directory with Python 3 and SymPy.
"""
from sympy import Matrix, Poly, Symbol, diag, expand, eye, factor, ones, zeros

from verify_gsc_forward import coefficients, expand_by_destination, expanded, reachable, t


X, Y = Symbol("X"), Symbol("Y")
D = 1 - t - 6*t**2
T = Matrix([[1-t, -1], [t, 1]])


def coeffs_in_t(expr):
    return list(reversed(Poly(expr, t).all_coeffs()))


def uniform_graph():
    u, v = 3+X, 3+Y
    B = Matrix([[2, u], [v, -1]])
    x, k = 1+t, 1-t+t**2
    correction = Matrix([[x*(2-x*k), x*k-1], [1-x*k, k]])
    left = correction*Matrix([[1, u*t*k], [0, 1]])
    right = Matrix([[1, 0], [v*t*k, 1]])
    assert all(expand(m.det()) == 1 for m in (left, right, T))
    P = expanded(left*(eye(2)-t*B)*right)
    N = expanded(D*eye(2) - T*P*diag(1, D)*T.inv())
    head = zeros(2)
    entrance = zeros(2, 1)
    for i, cutoff in enumerate([10, 9]):
        for j in range(2):
            seq = coeffs_in_t(N[i, j]) + [0]*(1+cutoff)
            for n in range(1, cutoff+1):
                seq[n] += seq[n-1]
                if n >= 2:
                    seq[n] += 6*seq[n-2]
            head[i, j] = expand(sum(seq[n]*t**n for n in range(cutoff+1)))
        entrance[i] = expand((N[i, 0] - D*head[i, 0])/t)
    assert expanded(D*head + t*entrance*ones(1, 2)-N) == zeros(2)
    eliminated = (eye(2)-head)*T*diag(D, 1) - t*entrance*Matrix([[1, 0]])
    assert expanded(eliminated-T*P) == zeros(2)
    graph = head.row_join(entrance).col_join((t*ones(1, 2)).row_join(Matrix([[1-D]])))
    supports = {(0, 0): 0, (1, 0): 0, (0, 1): 0, (1, 1): 0}
    for entry in graph:
        for (dx, dy, dt), c in Poly(entry, X, Y, t).terms():
            if c:
                assert dx in (0, 1) and dy in (0, 1) and dt > 0
                assert c.is_Integer and c > 0
                supports[dx, dy] += 1
    # The graph with X=Y=0 already contains each largest destination delay;
    # no positive specialization can disconnect a vertex or change its order.
    base = graph.subs({X: 0, Y: 0})
    def degrees(G):
        return [max(Poly(G[i, j], t).degree() for i in range(G.rows)) for j in range(G.cols)]
    assert degrees(base) == degrees(graph) == [10, 10, 11]
    A0 = expand_by_destination(base)
    assert A0.rows == 31 and reachable(A0) == reachable(A0.T) == 31 and A0[2, 2] == 1
    print("Positive coefficients by parameter monomial:", supports)
    print("All polynomial identities, specialization support, and common order 31 verified.")
    return B, graph, right


def certificate(B, graph, right, basis):
    A = expand_by_destination(graph)
    lift = expanded((T*diag(D, 1)).col_join(Matrix([[t, 0]]))*right.inv())
    for j in range(graph.cols):
        degree = max(len(coefficients(graph[i, j])) for i in range(graph.rows))-1
        for s in range(1, degree):
            lift = lift.col_join(t**s * lift.row(j))
    lift = expanded(lift)
    degree = max(len(coefficients(entry)) for entry in lift)-1
    R = zeros(A.rows, 2)
    for n in range(degree+1):
        R += lift.applyfunc(lambda c: c.coeff(t, n))*B**(degree-n)
    power = A**29
    V = R[:2, :].inv()*power[:2, :]
    # Change from the convenient basis of B to that of the published example.
    original = basis*B*basis.inv()
    R = R*basis.inv()
    V = basis*V
    assert all(k.is_Integer for k in R) and all(k.is_Integer for k in V)
    assert A*R == R*original and V*A == original*V
    assert R*V == power and V*R == original**29
    z = Symbol("z")
    assert expand(A.charpoly(z).as_expr()-z**29*original.charpoly(z).as_expr()) == 0
    print(original.tolist(), "order", A.rows, "lag 29 exact", factor(A.charpoly(z).as_expr()))


def main():
    B, graph, right = uniform_graph()
    for substitutions, basis in (
        ({X: 0, Y: 0}, eye(2)),
        ({X: 0, Y: 10}, Matrix([[-3, -1], [-2, -1]])),
    ):
        certificate(B.subs(substitutions), graph.subs(substitutions),
                    right.subs(substitutions), basis)


if __name__ == "__main__":
    main()
