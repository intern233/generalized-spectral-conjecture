"""Exact tests on reduced and conjugate signed integral pencils. Requires SymPy."""
from math import isqrt
from sympy import Matrix
from solve_quadratic import solve, t


def main():
    count = changed = max_cutoff = 0
    basis_change = Matrix([[1, 3], [2, 7]])
    for a in (1, 2, 4):
        for e in (1, 2):
            for m, n in ((1, 1), (1, 3), (3, 1), (2, 2), (3, 4)):
                b = e*(a+e)+m*n
                if isqrt(a*a+4*b)**2 == a*a+4*b:
                    continue
                reduced = Matrix([[a+e,m], [n,-e]])
                for matrix in (reduced, basis_change*reduced*basis_change.inv()):
                    result = solve(matrix)
                    assert result['p'] == 1-a*t-b*t**2
                    count += 1
                    max_cutoff = max(max_cutoff,result['L'])
                    changed += result['basis'] != Matrix.eye(2)
    print(f'{count} integral quadratic inputs passed the full polynomial presentation and positivity checks. ' 
          f'{changed} required a change from the standard basis. Largest Taylor cutoff: {max_cutoff}.')


if __name__ == '__main__':
    main()
