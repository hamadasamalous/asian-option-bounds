"""Reproduces the numbers in Sections 2, 5, 6 and 7 of the paper.   python check_numbers.py [direct]
Needs numpy and scipy.  About six minutes; the optional part "direct" solves the full monthly problem
on a coarse grid and takes about three more."""
import sys, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.stats import norm

# ---------------------------------------------------------------- random problems, solved in full
def spread(rng, x, p, k):
    """law of a mean-preserving spread of the discrete law (x, p)"""
    out = {}
    for xi, pi in zip(x, p):
        for q in rng.dirichlet(np.ones(k)):
            a = rng.uniform(0, 6)*rng.integers(0, 2); b = rng.uniform(0, 6)*rng.integers(0, 2); lo, hi = xi-a, xi+b
            if a == 0 or b == 0: out[round(xi, 9)] = out.get(round(xi, 9), 0)+pi*q; continue
            out[round(lo, 9)] = out.get(round(lo, 9), 0)+pi*q*b/(a+b); out[round(hi, 9)] = out.get(round(hi, 9), 0)+pi*q*a/(a+b)
    xs = np.array(sorted(out)); return xs, np.array([out[v] for v in xs])

def solve(cost, grids, fixed):
    """largest mean of cost over martingales on the product of the grids; fixed: {axis: law}"""
    shape = tuple(len(g) for g in grids); N = int(np.prod(shape)); rows, cols, vals, rhs = [], [], [], []; r = 0
    along = lambda v, ax: np.broadcast_to(v.reshape([-1 if a == ax else 1 for a in range(len(shape))]), shape).ravel()
    for ax, law in fixed.items():
        rows.append(r+along(np.arange(shape[ax]), ax)); cols.append(np.arange(N)); vals.append(np.ones(N)); rhs += list(law); r += shape[ax]
    for ax in range(len(shape)-1):
        head = int(np.prod(shape[:ax+1])); lab = np.broadcast_to(np.arange(head).reshape(shape[:ax+1]+(1,)*(len(shape)-ax-1)), shape).ravel()
        rows.append(r+lab); cols.append(np.arange(N)); vals.append(along(grids[ax+1], ax+1)-along(grids[ax], ax)); rhs += [0.0]*head; r += head
    A = coo_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(r, N)).tocsr()
    s = linprog(-cost.ravel(), A_eq=A, b_eq=np.array(rhs), bounds=(0, None), method='highs'); return -s.fun if s.status == 0 else None

def phi_random(rng, lo, hi):
    ks = rng.uniform(lo, hi, rng.integers(1, 5)); ws = rng.dirichlet(np.ones(len(ks))); return lambda z: sum(wi*np.abs(z-ki) for wi, ki in zip(ws, ks))

one = lambda: (np.array([0.0]), np.array([1.0]))
def three_laws(rng):
    k = (1, 2, 1) if rng.random() < .5 else (2, 1, 1); l1 = spread(rng, *one(), k[0]); l2 = spread(rng, *l1, k[1]); return l1, l2, spread(rng, *l2, k[2])

def three(target, seed, kind=None):
    """rule minus true maximum for three maturities, with one free price in every period but the last (there the final price itself is
    the worst case, by Jensen's inequality); kind: control in which the rule must be able to fail"""
    rng = np.random.default_rng(seed); n = bad = 0; worst = 9.0
    while n < target:
        l1, l2, l3 = three_laws(rng); X1, X2, X3 = l1[0], l2[0], l3[0]
        if len(X1) < 2 or (kind is None and len(X1)*len(X2)*len(X3) > 400): continue
        w = rng.dirichlet(np.ones(3)); m = max(abs(X3).max(), 1); f = phi_random(rng, -m, m)
        if kind == 'negative weight': w[rng.integers(0, 2)] *= -1
        phi = (lambda z, f=f: -f(z)) if kind == 'concave payoff' else f
        fixed3 = {0: l1[1], 1: l2[1], 2: l3[1]}; rule = lambda: solve(phi(w[0]*X1[:, None, None]+w[1]*X2[None, :, None]+w[2]*X3), [X1, X2, X3], fixed3)
        if kind is None:
            v = rule(); z1 = np.unique(np.concatenate([[0.0], X1, rng.uniform(X1.min(), X1.max(), 1)])); z2 = np.unique(np.concatenate([X1, X2, rng.uniform(X2.min(), X2.max(), 1)])); limit = 26000
        else: z1 = np.unique(np.concatenate([[0.0], X1])); z2 = np.unique(np.concatenate([X1, X2])); limit = 12000
        shape = (len(z1), len(X1), len(z2), len(X2), len(X3))
        if np.prod(shape) > limit: continue
        if kind is not None: v = rule()
        V = solve(phi(w[0]*z1[:, None, None, None, None]+w[1]*z2[None, None, :, None, None]+w[2]*X3)+np.zeros(shape), [z1, X1, z2, X2, X3], {1: l1[1], 3: l2[1], 4: l3[1]})
        if v is None or V is None: continue
        n += 1; bad += v-V < (-1e-7 if kind is None else -1e-6); worst = min(worst, v-V)
    return n, bad, worst

def four(target, seed):
    rng = np.random.default_rng(seed); n = bad = 0; worst = 9.0
    while n < target:
        l1 = spread(rng, *one(), 1); l2 = spread(rng, *l1, 1); l3 = spread(rng, *l2, 1); l4 = spread(rng, *l3, 1); X1, X2, X3, X4 = l1[0], l2[0], l3[0], l4[0]
        if len(X1) < 2 or len(X2) < 3 or len(X4) > 6: continue
        w = rng.dirichlet(np.ones(4)); m = max(abs(X4).max(), 1); phi = phi_random(rng, -m, m)
        v = solve(phi(w[0]*X1[:, None, None, None]+w[1]*X2[None, :, None, None]+w[2]*X3[None, None, :, None]+w[3]*X4), [X1, X2, X3, X4], {0: l1[1], 1: l2[1], 2: l3[1], 3: l4[1]})
        z1 = np.unique(np.concatenate([[0.0], X1])); z2 = np.unique(np.concatenate([X1, X2])); z3 = np.unique(np.concatenate([X2, X3])); g = [z1, X1, z2, X2, z3, X3, X4]; shape = tuple(map(len, g))
        if np.prod(shape) > 60000: continue
        V = solve(phi(w[0]*z1.reshape(-1, 1, 1, 1, 1, 1, 1)+w[1]*z2.reshape(-1, 1, 1, 1, 1)+w[2]*z3.reshape(-1, 1, 1)+w[3]*X4)+np.zeros(shape), g, {1: l1[1], 3: l2[1], 5: l3[1], 6: l4[1]})
        if v is None or V is None: continue
        n += 1; bad += v-V < -1e-6; worst = min(worst, v-V)
    return n, bad, worst

# ---------------------------------------------------------------- the monthly example
def chain(x, sig, per_month):
    """one step of a martingale random walk on the grid x with the local variance of Black-Scholes, absorbed at both ends"""
    h = x[1]-x[0]; q = sig**2*x**2/(12*per_month*h*h); q[0] = q[-1] = 0; assert q.max() < 1
    return np.diag(1-q)+np.diag(q[1:]/2, -1)+np.diag(q[:-1]/2, 1)

def programme(weights, laws, x, u, phi, method='highs'):
    """largest mean of phi(sum w_k X_k / sum w) over martingales on the grid x started at u; laws[k] is None if no option
    with that date is quoted.  States: (running sum, price).  Returns the value, the static payoffs b_i and the number of unknowns."""
    m = len(x); h = x[1]-x[0]; g = np.arange(m); W = sum(weights); rows, cols, vals, rhs, margins = [], [], [], [], []; nv = r = 0; S = np.array([0]); X = np.array([u])
    for k, w in enumerate(weights):
        ns = len(S); v0 = nv; nv += ns*m; var = v0+np.arange(ns*m).reshape(ns, m)
        rows.append(np.repeat(r+np.arange(ns), m)); cols.append(var.ravel()); vals.append(np.ones(ns*m))
        if k: rows.append(r+into); cols.append(flow); vals.append(-np.ones(len(flow))); rhs += [0.0]*ns
        else: rhs += [1.0]
        r += ns; rows.append(np.repeat(r+np.arange(ns), m)); cols.append(var.ravel()); vals.append(((x[None, :]-X[:, None])/h).ravel()); rhs += [0.0]*ns; r += ns
        if laws[k] is not None:
            rows.append(np.tile(r+np.arange(m), ns)); cols.append(var.ravel()); vals.append(np.ones(ns*m)); rhs += list(laws[k]); margins.append((r, r+m)); r += m
        T = S[:, None]+w*g[None, :]
        if k == len(weights)-1: c = np.zeros(nv); c[v0:] = phi((T*h+W*x[0])/W).ravel(); break
        states, into = np.unique((T*m+g[None, :]).ravel(), return_inverse=True); flow = var.ravel(); S = states//m; X = x[states % m]
    A = coo_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(r, nv)).tocsr()
    s = linprog(-c, A_eq=A, b_eq=np.array(rhs), bounds=(0, None), method=method); assert s.status == 0, s.message
    return -s.fun, [-s.eqlin.marginals[a:b] for a, b in margins], nv

def envelope(F, x):
    """concave envelope on the grid x of every row of F"""
    out = F.copy()
    for i, f in enumerate(F):
        hull = [0]
        for j in range(1, len(x)):
            while len(hull) > 1 and (f[hull[-1]]-f[hull[-2]])*(x[j]-x[hull[-1]]) <= (f[j]-f[hull[-1]])*(x[hull[-1]]-x[hull[-2]]): hull.pop()
            hull.append(j)
        out[i] = np.interp(x, x[hull], f[hull])
    return out

def backward(months, x, u, phi, step):
    """backward induction for the average of `months` equally weighted prices; step(G, k) turns the value after observation k into the value before it"""
    m = len(x); h = x[1]-x[0]; g = np.arange(m); F = np.repeat(phi(np.arange(months*(m-1)+1)*h/months+x[0])[:, None], m, axis=1)
    for k in range(months, 0, -1): F = step(F[np.arange((k-1)*(m-1)+1)[:, None]+g[None, :], g[None, :]], k)
    return float(np.interp(u, x, F[0]))

def bs_law(k, x, u, sig):
    """law on the grid whose call prices are the Black-Scholes prices at the grid points"""
    v = sig*np.sqrt(k/12); d = (np.log(u/x)+v*v/2)/v; C = u*norm.cdf(d)-x*norm.cdf(d-v); C[0] = u-x[0]; C[-1] = 0; e = np.concatenate([[C[0]+x[1]-x[0]], C, [0.0]]); return (e[2:]-2*e[1:-1]+e[:-2])/(x[1]-x[0])

# ---------------------------------------------------------------- the lowest price (Section 5)
R = lambda v, k, n: v.reshape([-1 if i == k else 1 for i in range(n)])
def lowest(cost, grids, fixed):
    """smallest mean of cost over martingales on the product of the grids"""
    v = solve(-np.broadcast_to(cost, tuple(map(len, grids))), grids, fixed); return None if v is None else -v

def early(target, seed):
    """two maturities: can two moves before t1 be cheaper than one?  Every average of two moves is on the grid of the single move"""
    rng = np.random.default_rng(seed); n = bad = wait_best = 0; worst = 9.0
    while n < target:
        X, mu = spread(rng, *spread(rng, *one(), 2), 1)
        if not 3 <= len(X) <= 7: continue
        m = abs(X).max(); a = rng.uniform(.1, .9); lam = rng.integers(1, 4)/4; f = phi_random(rng, -m, m)
        Z = np.unique(np.concatenate([[0.0], np.linspace(X.min(), X.max(), 9), X])); Y = np.unique((lam*Z[:, None]+(1-lam)*Z[None, :]).ravel().round(12))
        two = lowest(f(a*(lam*R(Z, 0, 3)+(1-lam)*R(Z, 1, 3))+(1-a)*R(X, 2, 3)), [Z, Z, X], {2: mu}); single = lowest(f(a*R(Y, 0, 2)+(1-a)*R(X, 1, 2)), [Y, X], {1: mu})
        if two is None or single is None: continue
        n += 1; bad += two-single < -1e-8; worst = min(worst, two-single); wait_best += mu@f((1-a)*X)-single < 1e-9
    return n, bad, worst, wait_best

def stebegg_example():
    """X_1 uniform on -2,-1,1,2, payoff |integral of X over [0,2]|: lowest price, and the inequality that proves it"""
    q = np.sqrt(3); X = np.array([-2., -1, 1, 2]); Z = np.unique(np.concatenate([np.linspace(-2, 2, 801), [2-q, q-2]]))
    value = lowest(np.abs(R(Z, 0, 2)+R(X, 1, 2)), [Z, X], {1: np.ones(4)/4}); c = 7-4*q; z = np.linspace(-2, 2, 400001); d = np.sign(z)*np.maximum(abs(z)/(2+abs(z)), (abs(z)-c)/(1+abs(z)))
    room = min((abs(z+x)-abs(x)+(c if abs(x) == 1 else 0)-d*(x-z)).min() for x in X); return value, 2*q-2, room

def three_maturities():
    """the example with three maturities: exact price of the model that moves in the middle, then the best model that moves only right after the start"""
    h = Fr(1, 2); paths = [((0, -h, -1, -1, -1), Fr(1, 3)), ((0, -h, h, -1, -1), Fr(1, 24)), ((0, -h, h, 1, -3), Fr(1, 24)), ((0, -h, h, 1, 3), Fr(1, 12)), ((0, h, h, h, -3), Fr(5, 24)), ((0, h, h, h, 3), Fr(7, 24))]
    for k in range(4):   # martingale property
        heads = {}
        for p, q in paths: heads.setdefault(p[:k+1], []).append((p[k+1], q))
        assert all(sum(a*q for a, q in v) == past[-1]*sum(q for _, q in v) for past, v in heads.items())
    law = lambda i: {str(a): str(sum(q for p, q in paths if p[i] == a)) for a in sorted({p[i] for p, _ in paths})}
    exact = sum(q*abs((Fr(p[0]+p[1])/2+p[3]+p[4])/3+Fr(3, 4)) for p, q in paths); X1 = np.array([-1., .5]); X2 = np.array([-3., -1, 3]); m1 = np.array([1, 2])/3; m2 = np.array([2, 3, 3])/8; out = []
    for a, b in [(20, 10), (40, 20)]:
        Z1 = np.arange(-a, a//2+1)/a; Z2 = np.arange(-3*b, 3*b+1)/b; out.append(lowest(np.abs((R(Z1, 0, 4)+R(Z2, 2, 4)+R(X2, 3, 4))/3+.75), [Z1, X1, Z2, X2], {1: m1, 3: m2}))
    waiting = lowest(np.abs((R(Z2, 1, 3)+R(X2, 2, 3))/3+.75), [X1, Z2, X2], {0: m1, 2: m2}); return law(2), law(4), exact, out, waiting

def first_law():
    """remark after Corollary 1: highest price of (x+y)+ for a law at the first date and for a smaller one, checked with fractions (primal and dual)"""
    out = []; Y = [Fr(v) for v in (-2, 0, 2, 3)]; nu = [Fr(1, 2), Fr(1, 12), Fr(1, 4), Fr(1, 6)]
    for X, m in (([Fr(-1), Fr(1), Fr(3)], [Fr(2, 3), Fr(1, 6), Fr(1, 6)]), ([Fr(-1), Fr(2)], [Fr(2, 3), Fr(1, 3)])):
        n, k = len(X), len(Y); c = [[max(x+y, Fr(0)) for y in Y] for x in X]
        A = [[float(a == i) for a in range(n) for _ in range(k)] for i in range(n)]+[[float(q == j) for _ in range(n) for q in range(k)] for j in range(k)]+[[float(Y[q]-X[a]) if a == i else 0.0 for a in range(n) for q in range(k)] for i in range(n)]
        s = linprog([-float(v) for r in c for v in r], A_eq=A, b_eq=[float(v) for v in m+nu]+[0.0]*n, bounds=(0, None), method='highs')
        P = [[Fr(s.x[i*k+j]).limit_denominator(1000) for j in range(k)] for i in range(n)]; d = [Fr(-v).limit_denominator(1000) for v in s.eqlin.marginals]; f, g, h = d[:n], d[n:n+k], d[n+k:]
        assert all(p >= 0 for r in P for p in r) and all(sum(P[i]) == m[i] and sum(P[i][j]*(Y[j]-X[i]) for j in range(k)) == 0 for i in range(n)) and all(sum(P[i][j] for i in range(n)) == nu[j] for j in range(k))
        assert all(f[i]+g[j]+h[i]*(Y[j]-X[i]) >= c[i][j] for i in range(n) for j in range(k))
        v = sum(P[i][j]*c[i][j] for i in range(n) for j in range(k)); assert v == sum(f[i]*m[i] for i in range(n))+sum(g[j]*nu[j] for j in range(k)); out.append(v)
    return out

def last_date_counts():
    """example (3) in Section 5: |mean of S_0..S_11 - 30|, S_0 = 30, S_11 uniform on 41 points of [25,35] (prices minus 30):
    waiting, lowest price, best early move if every price has to be one of the 41 points"""
    X = np.linspace(-5, 5, 41); mu = np.ones(41)/41; move = lambda Z: lowest(np.abs(10*R(Z, 0, 2)+R(X, 1, 2))/12, [Z, X], {1: mu}); return mu@abs(X)/12, move(np.arange(-160, 161)/80), move(X)

def waiting_rule(target, seed):
    """Corollary 2 for calls; k is the price at t1 at which the waiting model is at the money, often an atom of the law:
    cases, waiting optimal by the rule, disagreements with the linear programme"""
    rng = np.random.default_rng(seed); n = bad = opt = 0
    while n < target:
        j = rng.integers(2, 6); X = np.sort(rng.choice(np.arange(-6, 7), j, replace=False)).astype(float); m = rng.dirichlet(np.ones(j)*2)
        if m.min() < .04: continue
        w1 = rng.uniform(.3, .7); w2 = 1-w1; u = m@X; k = float(rng.choice(X)) if rng.random() < .7 else rng.uniform(X[0], X[-1]); K = w1*u+w2*k; f = lambda s: np.maximum(s-K, 0)
        d = min(3, min(abs(x-k) for x in X if abs(x-k) > 1e-9)*w2/w1); Z = np.unique(np.concatenate([[u], u+np.linspace(-1, 1, 161)*d, u+np.linspace(-1, 1, 161)*.05*d, np.linspace(X[0], X[-1], 121)]))
        gain = m@f(w1*u+w2*X)-lowest(f(w1*R(Z, 0, 2)+w2*R(X, 1, 2)), [Z, X], {1: m}); rule = (X <= k+1e-12).all() or (X >= k-1e-12).all() or j == 2 or (j == 3 and abs(X[1]-k) < 1e-12); n += 1; opt += rule; bad += (gain < 1e-9) != rule
    return n, opt, bad

def floating(target, seed):
    """highest floating-strike price, only the last law given: can two early moves beat one?"""
    rng = np.random.default_rng(seed); n = bad = 0; worst = -9.0
    while n < target:
        X, mu = spread(rng, *spread(rng, *one(), 2), 1)
        if not 3 <= len(X) <= 7: continue
        lam = rng.integers(1, 4)/4; f = phi_random(rng, -3, 3); w = rng.uniform(.6, 1); Z = np.unique(np.concatenate([[0.0], np.linspace(X.min(), X.max(), 9), X])); Y = np.unique((lam*Z[:, None]+(1-lam)*Z[None, :]).ravel().round(12))
        two = solve(f(w*R(X, 2, 3)-w*(lam*R(Z, 0, 3)+(1-lam)*R(Z, 1, 3))), [Z, Z, X], {2: mu}); single = solve(f(w*R(X, 1, 2)-w*R(Y, 0, 2)), [Y, X], {1: mu})
        if two is None or single is None: continue
        n += 1; bad += two-single > 1e-8; worst = max(worst, two-single)
    return n, bad, worst

def wang(n=1200):
    """largest difference between our linear programme and the exact prices in Table 3 of Wang (2026): two prices, first law uniform on [0,3]
    (here n midpoints), second law (1/2-b, b, b, 1/2-b) on 0,1,2,3, call ((x+y)/2-K)+"""
    rows = [(1, -1/4, -1/8, lambda l: (48*l*l+8*l+1)/6, lambda l: (128*l**3+16*l*l+9)/12), (1, -1/8, 0, lambda l: (4*l-1)**2/18, lambda l: (64*l**3-24*l*l+41)/54), (1, 0, 1/18, lambda b: b, lambda b: 41/54),
            (1.5, -1/2, -1/4, lambda l: -(2*l-1)*(2*l+3)/12, lambda l: -(16*l**3+12*l*l-15)/36), (1.5, -1/4, -1/6, lambda l: -(12*l*l+12*l+1)/4, lambda l: -(144*l**3+108*l*l-19)/36), (1.5, -1/6, 0, lambda l: 6*l*l, lambda l: (16*l**3+1)/2),
            (2, -1/4, -1/8, lambda l: (48*l*l+8*l+1)/6, lambda l: (128*l**3+16*l*l+3)/12), (2, -1/8, 0, lambda l: (4*l-1)**2/18, lambda l: (2*l+1)*(16*l*l-14*l+7)/27), (2, 0, 1/18, lambda b: b, lambda b: 7/27)]
    X = (np.arange(n)+.5)*3/n; Y = np.arange(4.0); worst = 0.0
    for K, lo, hi, b, V in rows:
        for l in np.linspace(lo, hi, 5): q = b(l); worst = max(worst, abs(solve(np.maximum((R(X, 0, 2)+R(Y, 1, 2))/2-K, 0), [X, Y], {0: np.ones(n)/n, 1: np.array([.5-q, q, q, .5-q]).clip(0)})-V(l)))
    return 5*len(rows), worst

if __name__ == '__main__':
    print('three maturities   : cases %d, violations %d, smallest rule minus maximum %.1e' % three(3374, 1), flush=True)
    print('four maturities    : cases %d, violations %d, smallest rule minus maximum %.1e' % four(686, 4), flush=True)
    print('control, neg weight: cases %d, rule fails in %d, largest failure %.2f' % (lambda a: (a[0], a[1], -a[2]))(three(839, 5, 'negative weight')), flush=True)
    print('control, concave   : cases %d, rule fails in %d, largest failure %.2f' % (lambda a: (a[0], a[1], -a[2]))(three(852, 6, 'concave payoff')), flush=True)
    u, sig = 100.0, 0.2; phi = lambda a: np.maximum(a-100.0, 0); x = np.arange(50, 181, 5.0); Q = np.linalg.matrix_power(chain(x, sig, 10), 10); law = {k: (x == u).astype(float)@np.linalg.matrix_power(Q, k) for k in range(1, 13)}
    print('price of the monthly Asian call in the model behind the laws: %.4f' % backward(12, x, u, phi, lambda G, k: G@Q.T))
    for quoted in [[12], [6, 12], [4, 8, 12], [3, 6, 9, 12]]:
        v, b, nv = programme(np.diff([0]+quoted).tolist(), [law[k] for k in quoted], x, u, phi); static = dict(zip(quoted, b))
        hedge = backward(12, x, u, phi, lambda G, k: envelope(G-static[k][None, :] if k in static else G, x))+sum(law[k]@static[k] for k in quoted)
        print('quoted %-13s highest price by Theorem 1 %.4f (%d unknowns); hedge of the monthly option with the same static positions %.4f; difference %.0e' % (quoted, v, nv, hedge, hedge-v), flush=True)
    print('unknowns of the full monthly problem on this grid:', sum((len(x)-1)*k+1 for k in range(12))*len(x)**2)
    print('highest price of (x+y)+ for the larger and the smaller first law: %s and %s' % tuple(first_law()))
    print("Wang's Table 3: %d prices recomputed, largest difference %.0e" % wang(), flush=True)
    print('\nLOWEST PRICE\ntwo maturities: cases %d, two early moves cheaper than one in %d, smallest difference %.1e, waiting optimal in %d' % early(3477, 11), flush=True)
    print('uniform law on -2,-1,1,2: lowest price %.10f, 2*sqrt(3)-2 = %.10f, smallest slack of the inequality %.1e' % stebegg_example())
    keep = law[6] > 1e-13; X, mu = x[keep], law[6][keep]/law[6][keep].sum(); Z = np.arange(500, 1801)/10
    for K in (90., 95., 100., 105., 110.):
        call = lambda a: np.maximum(a-K, 0); print('quoted 6 and 12 months, strike %3.0f: waiting %.3f, lowest price %.3f' % (K, mu@call((u+X)/2), lowest(call((R(Z, 0, 2)+R(X, 1, 2))/2), [Z, X], {1: mu})), flush=True)
    print('average that includes the last date: waiting %.4f, lowest price %.4f, with all prices on the 41 points %.4f' % last_date_counts())
    print('rule for calls in Corollary 2: cases %d, waiting optimal in %d, disagreements with the linear programme %d' % waiting_rule(1500, 3), flush=True)
    print('floating strike, one law given: cases %d, two early moves give more than one in %d, largest difference %.1e' % floating(1500, 21), flush=True)
    print('three maturities: laws %s and %s, price %s if the move comes in the middle of the first period; one move right after the start %.4f and %.4f (two grids); waiting %.4f' % (lambda a: (a[0], a[1], a[2], *a[3], a[4]))(three_maturities()), flush=True)
    if 'direct' in sys.argv[1:]:
        x = np.arange(50, 181, 10.0)
        for quoted in [[12], [6, 12]]:
            full, _, nf = programme([1]*12, [bs_law(k, x, u, sig) if k in quoted else None for k in range(1, 13)], x, u, phi, 'highs-ipm')
            v, _, nv = programme(np.diff([0]+quoted).tolist(), [bs_law(k, x, u, sig) for k in quoted], x, u, phi)
            print('coarse grid, quoted %-8s full monthly problem %.8f (%d unknowns); highest price by Theorem 1 %.8f (%d unknowns); difference %.0e' % (quoted, full, nf, v, nv, full-v), flush=True)
