"""Finite checks of star counts, Boolean selectors and exponents."""
import json
from fractions import Fraction
from itertools import product
from math import lcm


def require(test):
    if not test:
        raise RuntimeError("counterexample")


def stars(a=3, b=4, r=2):
    """Count stars with an integer weight unit for the uniform final draw."""
    s = r + 1
    unit = lcm(*range(1, b + 1))
    total = heavy_events = anchors = tests = 0
    for codes in product(range(1 << a), repeat=b):
        e = sum(c.bit_count() for c in codes)
        if not e:
            continue
        nbr = [[x for x in range(a) if c >> x & 1] for c in codes]
        count = sum(len(row)**s for row in nbr)
        require(count * b**(s-1) >= e**s)
        total += 1
        for row in nbr:
            d = len(row)
            if d == 0:
                continue
            anchors += 1
            marg = [[0]*b for _ in range(a)]
            for T in product(row, repeat=s):
                adj = [v for v in range(b) if all(x in nbr[v] for x in T)]
                for v in adj:
                    marg[T[0]][v] += unit // len(adj)
            pi = [sum(col) for col in zip(*marg)]
            require(sum(pi) == d**s * unit)
            for L in (1, 2):
                # K(v | z) has denominator d^(s-1) * unit.
                # pi(v) has denominator d^s * unit.
                bad = [{z for z in row if d*e*marg[z][v] > L*a*b*pi[v]}
                       for v in range(b)]
                require(all(len(S)*L*a*b <= d*e for S in bad))
                heavy_events += sum(map(len, bad))
                for j in range(1, r+1):
                    for labels in product(range(b), repeat=j):
                        common = (1 << a) - 1
                        for v in labels:
                            common &= codes[v]
                        terms = 0
                        for z in row:
                            if any(z in bad[v] for v in labels):
                                continue
                            term = 1
                            for v in labels:
                                term *= marg[z][v]
                            terms += term
                        rhs = common.bit_count()
                        for v in labels:
                            rhs *= L*a*b*pi[v]
                        require(terms*(d*e)**j <= rhs)
                        tests += 1
    require(heavy_events > 0)
    return dict(graphs=total, positive_anchors=anchors,
                likelihood_violations_excluded=heavy_events,
                list_comparisons=tests)


def alphabet(k=3):
    q = 1 << k
    words = list(product(range(q), range(2)))
    masks = []
    for x, a in words:
        masks.append(sum(1 << i for i, (y, b) in enumerate(words)
                         if (a ^ b) == (x & y).bit_count() % 2))
    require(all(m.bit_count() == q for m in masks))
    require(all(bool(masks[i] & masks[j]) == (i ^ j != 1)
                for i in range(2*q) for j in range(2*q)))
    selectors = 0
    for u in range(1 << (2*q)):
        if u.bit_count() != q:
            continue
        if any((u >> (2*x)) & 3 == 3 for x in range(q)):
            continue
        selectors += 1
        count = sum((u & l & m).bit_count() for l in masks for m in masks)
        require(count == q**3)
    require(selectors == 1 << q)
    # Orthogonality for every pair of basis vectors implies the
    # quadratic identity for every real measure on these symbols.
    for i, j in product(range(2*q), repeat=2):
        z = q - (masks[i] ^ masks[j]).bit_count()
        require(z == q*((i == j) - (i ^ j == 1)))
    return dict(vectors=q, selectors=selectors, pairs=(2*q)**2)


def exponents():
    out = {}
    for r, d in product((2, 3, 4, 7, 11, 50, 100), (4, 16, 128)):
        delta = Fraction(1, d)
        alpha = r+1-delta
        base, limit = 2-Fraction(1, r), 2-Fraction(1, r+1)
        value = 2-1/alpha
        require(base < value < limit)
        require(limit - base == Fraction(1, r*(r+1)))
        eta = delta / (32*(r+1)**2)
        require(delta/8 + 2*r*(r+1)*eta <= delta/4)
        require(delta/8 + delta/4 + delta/16 - delta == -9*delta/16)
        out[f"r={r},delta={delta}"] = str(value)
    return out


if __name__ == "__main__":
    print(json.dumps(dict(stars=stars(), alphabet=alphabet(),
                          exponents=exponents()), sort_keys=True, indent=2))
