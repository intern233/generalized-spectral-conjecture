#!/usr/bin/env python3
"""Exact structured test of primitive similarity after a nilpotent extension.

Run with standard Python 3.10+. Entries are represented as a+b*sqrt(2).
No numerical eigenvalues, symbolic packages or external data are used.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import lcm


@dataclass(frozen=True)
class Quadratic:
    a: Fraction = Fraction(0)
    b: Fraction = Fraction(0)

    def __add__(self, other):
        if not isinstance(other, Quadratic):
            other = Quadratic(other)
        return Quadratic(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __mul__(self, other):
        if not isinstance(other, Quadratic):
            other = Quadratic(other)
        return Quadratic(self.a * other.a + 2 * self.b * other.b,
                         self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __neg__(self):
        return Quadratic(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __truediv__(self, other):
        norm = Fraction(other.a * other.a - 2 * other.b * other.b)
        return self * Quadratic(other.a/norm, -other.b/norm)

    def __bool__(self):
        return bool(self.a or self.b)


ZERO, ONE, U = Quadratic(), Quadratic(1), Quadratic(0, 1)


def zeros(n, m):
    return [[ZERO] * m for _ in range(n)]


def identity(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def transpose(matrix):
    return list(map(list, zip(*matrix)))


def mv(matrix, vector):
    return [sum((c * x for c, x in zip(row, vector) if c and x), ZERO) for row in matrix]


def mm(left, right):
    return transpose([mv(left, col) for col in transpose(right)])


def power(matrix, n):
    out = identity(len(matrix))
    for _ in range(n):
        out = mm(out, matrix)
    return out


def polynomial(matrix, coefficients):
    """Horner evaluation with coefficients in increasing order."""
    value = zeros(len(matrix), len(matrix))
    for c in reversed(coefficients):
        value = mm(value, matrix)
        for i in range(len(matrix)):
            value[i][i] += c
    return value


def convolution(p, q):
    out = [ZERO] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def monic_gcd(p, q):
    p, q = list(p), list(q)
    while any(q):
        while any(p) and len(p) >= len(q):
            factor = p[-1] / q[-1]
            d = len(p)-len(q)
            for i, coefficient in enumerate(q):
                p[d+i] -= factor*coefficient
            while len(p) > 1 and not p[-1]:
                p.pop()
        p, q = q, p
    return [c / p[-1] for c in p]


def inverse_determinant(matrix):
    n = len(matrix)
    rows = [r[:] + e for r, e in zip(matrix, identity(n))]
    determinant = ONE
    for j in range(n):
        i = next(i for i in range(j, n) if rows[i][j])
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            determinant = -determinant
        pivot = rows[j][j]
        determinant *= pivot
        rows[j] = [x / pivot for x in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                factor = rows[i][j]
                rows[i] = [x-factor*y for x,y in zip(rows[i],rows[j])]
    return [r[n:] for r in rows], determinant


def common_denominator(matrix):
    return lcm(*(Fraction(a).denominator for row in matrix for x in row for a in (x.a,x.b)))


def block_diagonal(*blocks):
    n = sum(map(len, blocks))
    out = zeros(n,n)
    start = 0
    for block in blocks:
        for i,row in enumerate(block):
            out[start+i][start:start+len(block)] = row[:]
        start += len(block)
    return out


def companion(p):
    n = len(p)-1
    assert p[-1] == ONE
    out = zeros(n,n)
    for i in range(n-1):
        out[i+1][i] = ONE
    for i in range(n):
        out[i][-1] = -p[i]
    return out


def reachable(matrix):
    seen, queue = {0}, [0]
    for i in queue:
        for j,c in enumerate(matrix[i]):
            if c and j not in seen:
                seen.add(j)
                queue.append(j)
    return len(seen)


def main():
    a = zeros(20,20)
    def edge(i,j,weight=ONE):
        a[i][j] += weight
    for i in range(5):
        edge(i,i+1)
    edge(0,6); edge(6,7); edge(7,0)
    for i in (8,12,16,18):
        edge(5,i); edge(i,i+1); edge(i+1,i,U)
        if i < 16:
            edge(i,i+2); edge(i+2,i+3); edge(i+3,i+2,U); edge(i+2,0)
        else:
            edge(i,0)
    assert all(c in (ZERO,ONE,U) for row in a for c in row)
    assert reachable(a) == reachable(transpose(a)) == 20
    assert a[8][9] and a[9][8] and a[0][6] and a[6][7] and a[7][0]
    f = [-U,ZERO,ONE]
    ff = convolution(f,f)
    q = convolution(convolution([ZERO,ZERO,ONE],ff),[-ONE,ZERO,ZERO,ONE])
    for i,c in enumerate(f):
        q[i] -= 2*c
    q[1] -= 2*ONE
    assert monic_gcd(f,q) == [ONE]
    assert monic_gcd(q,[i*q[i] for i in range(1,len(q))]) == [ONE]
    b = block_diagonal(companion(q),companion(ff),companion(f),companion(f))
    j3 = zeros(3,3)
    j3[0][1] = j3[1][2] = ONE
    stabilized = block_diagonal(b,j3)
    a3 = power(a,3)
    e = identity(20)
    v_q = mv(polynomial(a,ff), mv(a3,e[0]))
    v_ff = mv(polynomial(a,q), mv(a3,e[10]))
    v_f1 = [y-x for x,y in zip(e[8],e[16])]
    v_f2 = [y-x for x,y in zip(e[8],e[18])]
    columns = []
    for v, length in ((v_q,9),(v_ff,4),(v_f1,2),(v_f2,2)):
        for _ in range(length):
            columns.append(v)
            v = mv(a,v)
    w = e[3][:]
    for j in (11,15,17,19):
        w[j] = ONE
    w[0] = -ONE
    columns.extend((mv(a,mv(a,w)),mv(a,w),w))
    p = transpose(columns)
    p_inv, det = inverse_determinant(p)
    assert det == Quadratic(2**28)
    assert common_denominator(p) == 1 and common_denominator(p_inv) == 128
    assert mm(a,p) == mm(p,stabilized)
    assert mm(p,p_inv) == identity(20)

    # Shift-equivalence witnesses of lag 3 follow from the conjugacy.
    left = [r[:17] for r in p]
    right = mm(power(b,3),p_inv[:17])
    assert common_denominator(left) == 1 and common_denominator(right) == 32
    assert mm(a,left) == mm(left,b) and mm(right,a) == mm(b,right)
    assert mm(left,right) == a3 and mm(right,left) == power(b,3)
    traces = [sum((row[i] for i,row in enumerate(power(a,n))),ZERO) for n in range(1,8)]
    assert traces == [ZERO,12*U,3*ONE,24*ONE,ZERO,3*ONE+24*U,14*ONE]
    print('A has 20 vertices, weighted edges 1 or sqrt(2), strongly connected, two cycles of lengths 2 and 3.')
    print('B=Comp(q) + Comp(f^2) + Comp(f) + Comp(f), rank 17; q squarefree and gcd(q,f)=1.')
    print('A P=P (B + J_3(0)); determinant of P: 2^28. Largest common denominators: P=1, P inverse=128.')
    print('The four lag-3 shift-equivalence identities hold with common denominators 1 and 32.')
    print('First seven traces: 0,12sqrt(2),3,24,0,3+24sqrt(2),14.')


if __name__ == '__main__':
    main()
