#!/usr/bin/env python3
"""Symbolic shift-equivalence certificate and lower-bound arithmetic. Requires SymPy."""

import sympy as sp


h, z = sp.symbols("h z")
m = 4*h - 1
d = 5*h - 1
b = (2*h - 1)*d - 1
k = m*d - h
A = sp.Matrix([[1, 0, 1, 1], [0, 0, 1, 5*h],
               [b - h, b, 0, h*d], [1, 1, 0, 0]])
B = sp.Matrix([[2*h, m], [m, 1 - 2*h]])
X = sp.Matrix([[h, 2*h - 1], [h, 2*h], [b, h], [1, 0]])
Y = sp.Matrix([[1, 0, 2, 5*h + 1], [5*h - 2, d, -1, -1]])


def check():
    for difference in (A*X - X*B, Y*A - B*Y, X*Y - A**2, Y*X - B**2):
        assert all(sp.expand(entry) == 0 for entry in difference)
    assert sp.expand(B.charpoly(z).as_expr() - (z**2 - z - k)) == 0
    assert sp.expand(A.charpoly(z).as_expr() - z**2*(z**2 - z - k)) == 0
    assert sp.expand(4*k - (5*m**2 - 1)) == 0
    assert sp.expand(b - h - 2*h*(5*h - 4)) == 0

    # The two incident two-cycle products must be at least 3h-1 each.
    u_min = 3*h - 1
    forced_lower_bound = 2*u_min + 4*u_min**2
    assert sp.expand(4*forced_lower_bound - (9*m**2 - 1)) == 0
    assert sp.expand(forced_lower_bound - k - m**2) == 0
    # h=1 gives the signed quadratic matrix with reciprocal spectrum x²-x-11.
    assert B.subs(h, 1) == sp.Matrix([[2, 3], [3, -1]])
    for value in (1, 2, 4, 6):
        example = A.subs(h, value)
        assert all(entry >= 0 for entry in example)
        assert len(example.strongly_connected_components()) == 1 and example[0, 0] == 1
    print("All polynomial identities hold identically in h.")
    print("For h=1, the order-four primitive representative is")
    print(A.subs(h, 1))
    print("For every h>=1, the order-three obstruction exceeds k by (4h-1)^2.")


if __name__ == "__main__":
    check()
