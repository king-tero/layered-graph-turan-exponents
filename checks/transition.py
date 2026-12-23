"""Exact one-step tests for conditional resampling."""
from fractions import Fraction as F
from itertools import product
import json


def check(ok):
    if not ok:
        raise ArithmeticError("unexpected transition")


def transition(xy, yx, q, eta, priors, A, start, out):
    # X is the parent side and Y the side of the hidden anchor Z.
    # A is the support of Z before observing the specified parents.
    m, n = len(xy), len(yx)
    law = {}
    likelihood = F(0)
    for z in A:
        weights = []
        for prior in priors:
            mass = sum(prior[x] for x in yx[z])
            if mass < eta*q:
                out["low_mass_parent_kernels"] += 1
                break
            weights.append({x: prior[x]/mass for x in yx[z] if prior[x]})
        else:
            for t in product(*weights):
                h = F(1, len(A))
                for x, kernel in zip(t, weights):
                    h *= kernel[x]
                law.setdefault(t, {})[z] = h
                likelihood += h
    check(likelihood <= 1)
    rejected = low_mass = F(0)
    for t, joint in law.items():
        prob = sum(joint.values())
        base = F(1)
        for x, prior in zip(t, priors):
            base *= prior[x]
        check(max(joint.values())*len(A)*(eta*q)**len(t) <= base)
        if prob < eta*base:
            rejected += prob
            out["rejected_tuples"] += 1
            continue
        post = {z: p/prob for z, p in joint.items()}
        check(sum(post.values()) == 1)
        check(all(all(x in yx[z] for x in t) for z in post))
        check(max(post.values())*eta*n*q**(not start)*(eta*q)**len(t) <= 1)
        out["ordinary_tuples"] += 1
        low = F(0)
        total = F(0)
        for x in range(m):
            mass = sum(post.get(z, F(0)) for z in xy[x])
            w = sum(post.get(z, F(0))/len(yx[z]) for z in xy[x])
            check(w*m*q <= mass)
            total += w
            if mass < eta*q:
                low += w
                out["low_mass_next_anchors"] += int(w > 0)
            else:
                for z in xy[x]:
                    atom = post.get(z, F(0))/mass
                    check(atom*eta*n*q**(not start)*(eta*q)**(len(t)+1) <= 1)
                    out["atom_tests"] += 1
        check(total == 1 and low <= eta)
        low_mass += low*prob
    check(low_mass <= eta and rejected <= eta)
    out["histories"] += 1


def run():
    out = dict.fromkeys(["hosts", "histories", "ordinary_tuples", "atom_tests",
                         "rejected_tuples", "low_mass_parent_kernels",
                         "low_mass_next_anchors"], 0)
    for rows in product(range(1, 8), repeat=3):
        if rows[0] | rows[1] | rows[2] != 7:
            continue
        xy = [[i for i in range(3) if u >> i & 1] for u in rows]
        yx = [[i for i, row in enumerate(xy) if j in row] for j in range(3)]
        q = F(min(map(len, xy+yx)), 3)
        out["hosts"] += 1
        u = [F(1, 3)] * 3
        v = [F(1, 13), F(3, 13), F(9, 13)]
        for eta in (F(1, 40), F(9, 10)):
            for priors in ([], [u], [v, v[::-1]], [u, u]):
                transition(xy, yx, q, eta, priors, range(3), True, out)
                for A in xy:
                    transition(xy, yx, q, eta, priors, A, False, out)
    check(min(out.values()) > 0)
    return out


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
