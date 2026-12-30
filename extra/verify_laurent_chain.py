#!/usr/bin/env python3
"""Verify a two-hub, two-stage Laurent presentation and its ordinary graph.

Run with Python 3 and SymPy: python verify_laurent_chain.py
All equalities are symbolic over Z[t,t^-1] or Q(t).
"""

import sympy as sp


t = sp.symbols("t")


def same(left, right):
    difference = left - right
    if isinstance(difference, sp.MatrixBase):
        return all(sp.cancel(entry) == 0 for entry in difference)
    return sp.cancel(difference) == 0


def subdivide(weights):
    """Expand each monomial c*t^k as a private path of weights c,1,...,1."""
    size = weights.rows
    edges = []
    for source in range(weights.rows):
        for target in range(weights.cols):
            for (degree,), coefficient in reversed(sp.Poly(weights[source, target], t).terms()):
                if coefficient == 0:
                    continue
                assert degree > 0 and coefficient.is_Integer and coefficient > 0
                internal = list(range(size, size + degree - 1))
                size += degree - 1
                path = [source, *internal, target]
                for step, (start, end) in enumerate(zip(path, path[1:])):
                    edges.append((start, end, coefficient if step == 0 else 1))
    adjacency = sp.zeros(size)
    for start, end, weight in edges:
        adjacency[start, end] += weight
    return adjacency


def check_chain():
    h1, h2 = t**2, t**2 + t**3
    d1, d2 = 1 - h1, 1 - h2
    denominator = d1 * d2
    direct = sp.Matrix([[t**2, 2*t], [0, t**3]])
    head1 = sp.Matrix([2*t**3 + t**4, t**4])
    head2 = sp.Matrix([t**4 + t**5, 3*t**3 + t**6])
    change = sp.Matrix([[1 - t**2, -t], [t, 1]])
    exits = sp.Matrix([[1, t]])
    assert change.det() == 1
    assert same(exits * change, sp.Matrix([[1, 0]]))

    returns = direct + head1 * exits / d1 + head2 * exits / denominator
    pencil = (change.inv() * (sp.eye(2) - returns) * change
              * sp.diag(denominator, 1)).applyfunc(sp.cancel)
    assert all(sp.Poly(entry, t, domain=sp.ZZ) is not None for entry in pencil)
    assert same(pencil.subs(t, 0), sp.eye(2))

    # The four vertices are hubs X1,X2 followed by stages Z1,Z2.
    weights = direct.row_join(head1/t).row_join(head2/t**2)
    weights = weights.col_join(sp.Matrix([[t, t**2, h1, 0], [0, 0, t, h2]]))
    stage_pencil = sp.eye(4) - weights

    # Keep the whole left and right factors. The column variables after this
    # first change are (Y1,Y2,Z1,W), with X=change*Y and Z2=t^2 W.
    left = sp.eye(4)
    right = sp.diag(change, 1, t**2)

    # Stage 2: -t Z1+d2*t^2 W=0. Subtract its W-coefficient by substituting
    # Z1 = Z1_new+t*d2*W, then clear Z1_new out of every other equation.
    shear = sp.eye(4)
    shear[2, 3] = t * d2
    right *= shear
    current = left * stage_pencil * right
    for row in range(3):
        shear = sp.eye(4)
        shear[row, 3] = sp.cancel(current[row, 2] / t)
        left = shear * left
    scale = sp.eye(4)
    scale[3, 3] = -1/t
    left = scale * left
    current = left * stage_pencil * right
    assert same(current[3, :], sp.Matrix([[0, 0, 1, 0]]))
    assert same(current[2, :], sp.Matrix([[-t, 0, 0, t*denominator]]))

    # Stage 1 now says Y1=D*W. Scale the stage row, change the W column,
    # and remove the Y1 pivot from the two hub equations.
    scale = sp.eye(4)
    scale[2, 2] = -1/t
    left = scale * left
    shear = sp.eye(4)
    shear[0, 3] = denominator
    right *= shear
    current = left * stage_pencil * right
    for row in range(2):
        shear = sp.eye(4)
        shear[row, 2] = -current[row, 0]
        left = shear * left
    right = right[:, [3, 1, 0, 2]]  # (W,Y2) followed by the two unit pivots
    assert same(left.det(), t**(-2)) and same(right.det(), t**2)
    assert same(left * stage_pencil * right, sp.diag(change * pencil, 1, 1))
    assert same(stage_pencil.det(), pencil.det())
    return weights, stage_pencil, pencil


def check_subdivision(weights, stage_pencil, pencil):
    adjacency = subdivide(weights)
    hubs_and_stages = weights.rows
    full = sp.eye(adjacency.rows) - t * adjacency
    b = full[:hubs_and_stages, hubs_and_stages:]
    c = full[hubs_and_stages:, :hubs_and_stages]
    h = full[hubs_and_stages:, hubs_and_stages:]
    internal = adjacency[hubs_and_stages:, hubs_and_stages:]
    # Private internal paths form disjoint chains, so H=I-t*internal has
    # a finite polynomial inverse and determinant one.
    inverse = sp.eye(internal.rows)
    power = sp.eye(internal.rows)
    for degree in range(1, internal.rows + 1):
        power *= internal
        if power.is_zero_matrix:
            break
        inverse += t**degree * power
    assert power.is_zero_matrix and same(h * inverse, sp.eye(internal.rows))
    identity = sp.eye(hubs_and_stages)
    zeros = sp.zeros(internal.rows, hubs_and_stages)
    left = identity.row_join(-b * inverse).col_join(zeros.row_join(sp.eye(internal.rows)))
    right = identity.row_join(zeros.T).col_join((-inverse * c).row_join(inverse))
    assert same(left * full * right, sp.diag(stage_pencil, sp.eye(internal.rows)))

    # Independent ordinary determinant check, entirely in integer arithmetic.
    coefficients = adjacency.charpoly().all_coeffs()
    reciprocal_characteristic = sum(value*t**i for i, value in enumerate(coefficients))
    assert same(reciprocal_characteristic, pencil.det())
    assert len(adjacency.strongly_connected_components()) == 1
    # Row-major traversal and increasing degree match the paper and Lean's adj23.
    assert adjacency.shape == (23, 23)
    power11 = adjacency**11
    assert min(power11) == power11[15, 17] == 8
    # The h2 monomials expand to individual based cycles of lengths 2 and 3.
    return adjacency.rows, sp.expand(reciprocal_characteristic)


def main():
    weights, stage_pencil, pencil = check_chain()
    total, reciprocal = check_subdivision(weights, stage_pencil, pencil)
    print("Two hubs, two stages: Laurent equivalence and both pivot signs verified.")
    print("Left and right stage multipliers have determinants t^(-2) and t^2.")
    print(f"Subdivision: {total} ordinary vertices, strong connectivity, unit-pivot identity verified.")
    print(f"Reciprocal characteristic polynomial: {reciprocal}")


if __name__ == "__main__":
    main()
