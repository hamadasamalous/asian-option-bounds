"""Carries out the proofs of Theorems 1 and 3 for random martingales with finitely many values, in exact fractions.
python construction.py          (Python 3.9 or later, no packages; about two minutes)

A law of k further prices is a dictionary {price: (probability, law of the k-1 prices after it)}; the law of no price is {}."""
import random
from fractions import Fraction as Fr


def mix(parts, k):
    """mixture of the laws in parts = [(probability, law of k prices), ...]"""
    if k == 0: return {}
    found = {}
    for p, law in parts:
        for x, (q, rest) in law.items():
            if p: found.setdefault(x, []).append((p*q, rest))
    out = {}
    for x, v in found.items():
        total = sum(q for q, _ in v); out[x] = (total, mix([(q/total, r) for q, r in v], k-1))
    return out


# ---------------------------------------------------------------- Theorem 1
def exchange(y, Y, y2, Y2, a, s, s2, w):
    """Lemma 1: laws Y, Y2 that start at y <= y2 and stand with the sums a and s+s2-a; returns laws for the sums s <= s2.  w: weights"""
    if not w or s == s2: return Y, Y2
    l = (s2-a)/(s2-s); C, C2 = crossed(y, Y, y2, Y2, s, s2, w); return mix([(l, Y), (1-l, C)], len(w)), mix([(l, Y2), (1-l, C2)], len(w))

def crossed(y, Y, y2, Y2, s, s2, w):
    """the case a = s2: the larger sum stands with the lower price"""
    if y == y2: return Y2, Y
    e = sum(p*q*(x2-x) for x, (p, _) in Y.items() for x2, (q, _) in Y2.items() if x < x2); t = (y2-y)/e; A, B = [], []; assert 0 < t <= 1
    for x, (p, R) in Y.items():
        for x2, (q, R2) in Y2.items():
            keep = p*q
            if x < x2:
                r, r2 = exchange(x, R, x2, R2, s2+w[0]*x, s+w[0]*x, s2+w[0]*x2, w[1:])
                A.append((p*q*t, {x: (Fr(1), r)})); B.append((p*q*t, {x2: (Fr(1), r2)})); keep = p*q*(1-t)
            if keep: A.append((keep, {x2: (Fr(1), R2)})); B.append((keep, {x: (Fr(1), R)}))
    return mix(A, len(w)), mix(B, len(w))

def move(law, v, w):
    """Lemma 2: the weight v of today's price goes to the next price, whose own weight is w[0]"""
    out = []
    for x, (p, R) in law.items():
        for x2, (q, R2) in law.items():
            if x == x2: out.append((p*p, {x: (Fr(1), R)}))
            if x < x2: r, r2 = exchange(x, R, x2, R2, v*x2+w[0]*x, (v+w[0])*x, (v+w[0])*x2, w[1:]); out += [(p*q, {x: (Fr(1), r)}), (p*q, {x2: (Fr(1), r2)})]
    return mix(out, len(w))

def worst_case(law, dates):
    """Step 1 of the proof of Theorem 1.  dates: (weight, is it a quoted date?).  Returns the law pi and the weights w_i"""
    if not dates: return {}, []
    (v, quoted), parts = dates[0], []
    for x, (p, R) in law.items(): S, w = worst_case(R, dates[1:]); parts.append((p, {x: (Fr(1), S)} if quoted else move(S, v, w)))
    W = [v]+w if quoted else [v+w[0]]+w[1:]; return mix(parts, len(W)), W


# ---------------------------------------------------------------- Theorem 3
def merge(Z, l):
    """Lemma 6 for given earlier prices.  Z = {z: (probability, law of the last price)}; returns the new laws of the last price"""
    out = {}
    for z, (_, L) in Z.items():
        new = {}
        for z2, (q, L2) in Z.items():
            up = z < z2; e = sum(a*b*abs(r2-r) for r, a in L.items() for r2, b in L2.items() if (r < r2 if up else r > r2)) if z != z2 else 1; t = abs(z2-z)/e; assert 0 <= t <= 1
            for r, a in L.items():
                for r2, b in L2.items():
                    c = q*a*b*(t if (r < r2 if up else r > r2) else 0); new[r2] = new.get(r2, 0)+c; new[r] = new.get(r, 0)+q*a*b-c
        out[z] = {r: l*L.get(r, 0)+(1-l)*new.get(r, 0) for r in {**L, **new}}
    return out

def one_early_move(law, v):
    """proof of Theorem 3: the pair (Z, last price) as {z: (probability, law of the last price)}, for the weights v of the early prices"""
    out = {}
    for x, (p, R) in law.items():
        if len(v) == 1: out[x] = [(p, {r: q for r, (q, _) in R.items()})]; continue
        Z = one_early_move(R, v[1:]); S = sum(v[1:]); l = S/(v[0]+S); new = merge(Z, l)
        for z, (q, _) in Z.items(): out.setdefault(l*z+(1-l)*x, []).append((p*q, new[z]))
    return {y: (sum(p for p, _ in c), {r: sum(p*L.get(r, 0) for p, L in c)/sum(p for p, _ in c) for r in {r for _, L in c for r in L}}) for y, c in out.items()}


# ---------------------------------------------------------------- tests
def tree(rng, y, k):
    """random martingale with k prices that starts at y"""
    if k == 0: return {}
    parts = []
    for _ in range(rng.choice([1, 1, 2])):
        c = rng.randint(1, 4); a, b = (Fr(rng.randint(1, 6), rng.randint(1, 2)) for _ in range(2))
        if rng.random() < .3: parts.append((c, {y: (Fr(1), tree(rng, y, k-1))}))
        else: parts.append((c, {y-a: (b/(a+b), tree(rng, y-a, k-1)), y+b: (a/(a+b), tree(rng, y+b, k-1))}))
    total = sum(c for c, _ in parts); return mix([(Fr(c, total), L) for c, L in parts], k)

def paths(law, k):
    return [((), Fr(1))] if k == 0 else [((x,)+p, q*r) for x, (q, rest) in law.items() for p, r in paths(rest, k-1)]

def law_of(pairs):
    out = {}
    for x, p in pairs: out[x] = out.get(x, 0)+p
    return {x: p for x, p in out.items() if p}

def compare(low, high):
    """is E(S-K)^+ under the law low at most that under high for every K, and the mean the same?  Returns (yes, strictly for some K)"""
    call = lambda L, K: sum(p*(x-K) for x, p in L.items() if x > K); gaps = [call(high, K)-call(low, K) for K in {**low, **high}]
    return min(gaps) >= 0 and sum(p*x for x, p in low.items()) == sum(p*x for x, p in high.items()), max(gaps) > 0

def martingale(law, y, k):
    return k == 0 or (sum(p for p, _ in law.values()) == 1 and all(p > 0 for p, _ in law.values()) and sum(p*x for x, (p, _) in law.items()) == y and all(martingale(r, x, k-1) for x, (_, r) in law.items()))

def test_highest(cases, periods, most, limit, seed):
    rng = random.Random(seed); n = strict = 0
    while n < cases:
        dates = [d for _ in range(periods) for d in [(Fr(rng.randint(0, 5)), False) for _ in range(rng.randint(1, most))]+[(Fr(rng.choice([0, 0, 1, 3])), True)]]; k = len(dates); X = tree(rng, Fr(0), k); P = paths(X, k)
        if len(P) > limit: continue
        pi, w = worst_case(X, dates); Q = paths(pi, periods); at = [j for j, (_, quoted) in enumerate(dates) if quoted]; assert martingale(pi, 0, periods)
        assert all(law_of((x[i], p) for x, p in Q) == law_of((x[j], p) for x, p in P) for i, j in enumerate(at)), 'laws at the quoted dates'
        ok, more = compare(law_of((sum(v*a for (v, _), a in zip(dates, x)), p) for x, p in P), law_of((sum(v*a for v, a in zip(w, x)), p) for x, p in Q)); assert ok, 'convex order'
        n += 1; strict += more
    return n, strict

def test_lowest(cases, most, limit, seed):
    rng = random.Random(seed); n = strict = 0
    while n < cases:
        m = rng.randint(2, most); v = [Fr(rng.randint(1, 5)) for _ in range(m)]; w = Fr(rng.randint(1, 8)); X = tree(rng, Fr(0), m+1); P = paths(X, m+1); S = sum(v)
        if len(P) > limit: continue
        pair = one_early_move(X, v); assert all(sum(L.values()) == 1 and min(L.values()) >= 0 and sum(r*q for r, q in L.items()) == z for z, (_, L) in pair.items()), 'mean of the last price given Z'
        assert law_of((S*z, p) for z, (p, _) in pair.items()) == law_of((sum(a*b for a, b in zip(v, x)), p) for x, p in P), 'law of the early average'
        assert law_of((r, p*q) for p, L in pair.values() for r, q in L.items()) == law_of((x[-1], p) for x, p in P), 'law at the quoted date'
        ok, less = compare(law_of((S*z+w*r, p*q) for z, (p, L) in pair.items() for r, q in L.items()), law_of((sum(a*b for a, b in zip(v, x))+w*x[-1], p) for x, p in P)); assert ok, 'convex order'
        n += 1; strict += less
    return n, strict

if __name__ == '__main__':
    print('Exact fractions.  Every martingale below passed: same laws at the quoted dates, martingale property, all call prices compared.')
    for periods, cases, most, limit in ((1, 500, 3, 80), (2, 500, 2, 80), (3, 300, 1, 60)):
        print('highest price, %d quoted date(s): %d martingales; the model of the proof is strictly dearer for some strike in %d' % (periods, *test_highest(cases, periods, most, limit, 100+periods)), flush=True)
    print('lowest price, one quoted date   : %d martingales; the model of the proof is strictly cheaper for some strike in %d' % test_lowest(1000, 3, 40, 7), flush=True)
