"""Numerical stress test for the integral unit interpolation lemma.

Run with Python 3 and mpmath 1.3.0. No part of the manuscript proof depends
on this test. All logarithmic computations use 320 decimal digits. At the end
a separate finite-product calculation checks the actual unit values and jets.
"""

from collections import namedtuple
from dataclasses import dataclass

import mpmath as mp


NodeData = namedtuple("NodeData", ["repeated", "real", "complex"])


@dataclass(frozen=True)
class Targets:
    value: object
    derivative: object
    negative_node_value: object
    complex_value: object


def algebra_log_factor(nodes, degree):
    """Coordinates are f(a), f'(a), f(b), Re f(z), Im f(z)."""
    a, b, z = nodes
    complex_log = mp.log1p(-(z**degree))
    return mp.matrix([
        mp.log1p(-(a**degree)),
        -degree * a ** (degree - 1) / (1 - a**degree),
        mp.log1p(-(b**degree)),
        complex_log.real,
        complex_log.imag,
    ])


def shift_coordinates(vector, nodes, exponent):
    """Multiply a finite jet by the indicated power of the local variable."""
    a, b, z = nodes
    complex_value = z**exponent * mp.mpc(vector[3], vector[4])
    return mp.matrix([
        a**exponent * vector[0],
        a**exponent * (vector[1] + exponent * vector[0] / a),
        b**exponent * vector[2],
        complex_value.real,
        complex_value.imag,
    ])


def supnorm(vector):
    return max(abs(x) for x in vector)


def exact_series(exponents, degree_limit, sign):
    """Truncated Taylor coefficients from the integer binomial recurrence."""
    coefficients = [1] + [0] * degree_limit
    for degree, exponent in exponents:
        if degree > degree_limit:
            break
        exponent *= sign
        binomial = 1
        updated = coefficients.copy()
        for power in range(1, degree_limit // degree + 1):
            numerator = binomial * (exponent - power + 1)
            assert numerator % power == 0
            binomial = numerator // power
            coefficient = (-1) ** power * binomial
            for index in range(power * degree, degree_limit + 1):
                updated[index] += coefficient * coefficients[index - power * degree]
        coefficients = updated
    return coefficients


def direct_product(exponents, a, b, z):
    """Evaluate an integer Euler product and its derivative without logs."""
    va, derivative, vb, vz = mp.mpf(1), mp.mpf(0), mp.mpf(1), mp.mpc(1)
    for n, exponent in exponents:
        fa, fb, fz = 1 - a**n, 1 - b**n, 1 - z**n
        factor = fa**exponent
        derivative = derivative * factor - (
            va * exponent * factor * n * a ** (n - 1) / fa
        )
        va *= factor
        vb *= fb**exponent
        vz *= fz**exponent
    return va, derivative, vb, vz


def run():
    mp.mp.dps = 320
    # A positive double node, a negative node, and one conjugate pair form
    # a five-dimensional real jet algebra. The target on the conjugate pair
    # lies just off the logarithm's negative real branch cut.
    a = mp.mpf(3) / 8
    b = -mp.mpf(13) / 20
    z = mp.mpc(-mp.mpf(3) / 8, mp.mpf(2) / 3)
    nodes = NodeData(a, b, z)
    targets = Targets(
        value=mp.mpf(80) / 3,
        derivative=-mp.mpf(1901) / 9,
        negative_node_value=mp.mpf(1) / 5000,
        complex_value=mp.mpc(-mp.mpf(11) / 10, mp.mpf(1) / 300000),
    )
    complex_log = mp.log(targets.complex_value)
    residual = mp.matrix([
        mp.log(targets.value),
        targets.derivative / targets.value,
        mp.log(targets.negative_node_value),
        complex_log.real,
        complex_log.imag,
    ])
    dimension, first_degree, blocks = 5, 11, 80
    digits = []
    errors = {}
    max_normalized_error = mp.mpf(0)
    for block in range(blocks):
        start = first_degree + dimension * block
        factors = [algebra_log_factor(nodes, start + j) for j in range(dimension)]
        basis = mp.matrix(dimension)
        for column, factor in enumerate(factors):
            basis[:, column] = shift_coordinates(factor, nodes, -start)
        coordinates = mp.lu_solve(basis, shift_coordinates(residual, nodes, -start))
        exponents = [int(mp.nint(coordinate)) for coordinate in coordinates]
        for offset, (factor, exponent) in enumerate(zip(factors, exponents)):
            residual -= exponent * factor
            digits.append((start + offset, exponent))
        next_degree = start + dimension
        max_normalized_error = max(
            max_normalized_error, supnorm(shift_coordinates(residual, nodes, -next_degree))
        )
        if block + 1 in (1, 5, 10, 20, 40, blocks):
            errors[block + 1] = supnorm(residual)

    va, derivative, vb, vz = direct_product(digits, a, b, z)
    conjugate_value = direct_product(digits, a, b, z.conjugate())[3]
    direct_errors = [
        abs(va - targets.value),
        abs(derivative - targets.derivative),
        abs(vb - targets.negative_node_value),
        abs(vz - targets.complex_value),
        abs(conjugate_value - targets.complex_value.conjugate()),
    ]
    degree_limit = 45
    series = exact_series(digits, degree_limit, 1)
    inverse = exact_series(digits, degree_limit, -1)
    assert series[:first_degree] == [1] + [0] * (first_degree - 1)
    for n in range(degree_limit + 1):
        assert sum(series[j] * inverse[n - j] for j in range(n + 1)) == int(n == 0)
    assert errors[80] < mp.mpf("1e-45")
    assert errors[80] < errors[40] < errors[20] < errors[10] < errors[5] < errors[1]
    assert max(direct_errors) < mp.mpf("1e-45")

    print(f"{mp.mp.dps} decimal digits; {blocks} blocks; degrees {first_degree}..{digits[-1][0]}")
    print("blocks     sup norm of remaining logarithmic jet")
    for block, error in errors.items():
        print(f"{block:>6}     {mp.nstr(error, 7)}")
    print("largest normalized end-of-block residual:", mp.nstr(max_normalized_error, 7))
    print("largest absolute exponent in first block:", max(abs(e) for _, e in digits[:dimension]))
    print("largest absolute exponent thereafter:", max(abs(e) for _, e in digits[dimension:]))
    print("direct unit errors at a, derivative at a, b, conjugate pair:")
    print("  " + "  ".join(mp.nstr(error, 6) for error in direct_errors))
    print(f"finite product times its inverse: exact integer identity through degree {degree_limit}")
    print("Numerical interpolation test only.")


if __name__ == "__main__":
    run()
