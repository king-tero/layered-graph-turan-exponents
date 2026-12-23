"""Exact rational checks for the bounded-degree estimates of Section 4."""
from fractions import Fraction as Q
import json


def require(condition):
    if not condition:
        raise ArithmeticError("bounded-degree estimate failed")


def coefficient(r, h, tau):
    if r == 2:
        return (1 - tau) * (h**2 / 2 - h**4 / 12)**2 * (1 - h**4 / 16) / h**2
    return (1 - tau) * h**2 / 2 * (1 - Q(1, r)) * (1 - h**2 / r)**3


def main():
    tau, c, delta = Q(1, 1000), Q(1, 16), Q(1, 10**6)
    totals, values = 0, {}
    for r in range(2, 65):
        h = Q(11, 20) if r == 2 else Q(1, 2) - tau
        lower = coefficient(r, h, tau)
        require(lower > (Q(66, 1000) if r == 2 else Q(63, 1000)))
        require((lower - c) * h**2 / 2 >= 10 * delta)
        if r in (2, 3):
            values[r] = str(lower)
        for ell in range(1, r + 1):
            xi, B = Q(ell, r + ell), Q(r + ell, r)
            D = 1 + tau * xi
            theta = D / B
            require(0 < theta < 1 and 1 - theta >= (1 - tau) * xi)
            require(2 - D >= h and (2 - D - h)**2 >= h**2 * (1 - Q(1, r)))
            gain = c * xi / r**2
            require(0 < gain < Q(1, r))
            if (r, ell) == (2, 1):
                require(gain == Q(1, 192))
            totals += 1
    print(json.dumps({"coefficients": values, "pairs": totals,
                      "maximum_r": 64, "delta": str(delta)}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
