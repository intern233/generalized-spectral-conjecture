"""The four-state solution of the matrix on p. 147 of Boyle-Handelman (1993).

This check uses integer multiplication only. Run `python verify_minimal_example.py`.
"""


def product(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def main():
    b = [[2, 3], [3, -1]]
    a = [[1, 0, 1, 1], [0, 0, 1, 3], [1, 2, 0, 2], [2, 2, 0, 0]]
    x = [[1, 0], [2, -1], [1, 1], [0, 2]]
    y = [[4, 4, 1, 3], [1, 0, 2, 4]]
    a2, b2 = product(a, a), product(b, b)
    assert product(a, x) == product(x, b)
    assert product(y, a) == product(b, y)
    assert product(x, y) == a2 and product(y, x) == b2
    assert min(entry for row in product(a2, a) for entry in row) == 2
    print('The four identities hold over Z at lag 2; every entry of A^3 is at least 2.')
    print('XY =', a2)
    print('YX =', b2)


if __name__ == '__main__':
    main()
