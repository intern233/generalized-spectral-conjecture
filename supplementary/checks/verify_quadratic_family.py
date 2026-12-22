"""Exact checks of the minimal-order family. The all-parameters proof is in the paper."""
from math import isqrt


def product(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def main():
    f = [[1, 0, 2], [0, 1, -1]]
    for q in range(1000):
        h = 9*q + 5
        g = [[1, 1], [2, 0], [h, 2*h]]
        a, b = product(g, f), product(f, g)
        assert a == [[1, 1, 1], [2, 0, 4], [h, 2*h, 0]]
        assert all(x > 0 for row in product(a, a) for x in row)
        assert b == [[1+2*h, 1+4*h], [2-h, -2*h]]
        assert [[x % 3 for x in row] for row in b] == [[2, 0], [0, 2]]
        assert b[0][0]+b[1][1] == 1
        assert b[0][0]*b[1][1]-b[0][1]*b[1][0] == -(9*h+2)
        disc = 9*(1+4*h)
        assert isqrt(disc)**2 < disc
        assert product(a,g) == product(g,b) and product(f,a) == product(b,f)
    print('Verified 1000 exact integer examples of the sharp rank-two family.')


if __name__ == '__main__':
    main()
