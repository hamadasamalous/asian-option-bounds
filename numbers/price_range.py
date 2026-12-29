"""Figure 1 of the paper: range of the arbitrage-free prices of a one-year call on the average price, with one and with two
quoted maturities.   python price_range.py   writes price_range.csv and fig_price_range.pdf (numpy, scipy, matplotlib; a minute or two)."""
import csv, numpy as np
from check_numbers import R, chain, lowest, solve

X = np.arange(50, 181, 5.0); U = 100.0; STEP = chain(X, .2, 10)          # martingale random walk, ten steps a month
LAW = {k: (X == U).astype(float)@np.linalg.matrix_power(STEP, 10*k) for k in (6, 12)}
call = lambda K: (lambda a: np.maximum(a-K, 0))

def model(K, n=120):
    """price in the walk behind the laws; the average over the year is the mean of the prices on the n intervals between its steps"""
    m = len(X); g = np.arange(m); F = np.repeat(call(K)((U+(n-1)*X[0]+(X[1]-X[0])*np.arange((n-1)*(m-1)+1))/n)[:, None], m, axis=1)
    for k in range(n-1, 0, -1): F = F[np.arange((k-1)*(m-1)+1)[:, None]+g[None, :], g[None, :]]@STEP.T
    return float(F[0, list(X).index(U)])

def price_range(K, z=np.arange(500, 1801)/10):
    """(lowest, highest) price with 12-month options only, and with 6- and 12-month options; continuous averaging"""
    f = call(K); keep = LAW[6] > 1e-13; x, p = X[keep], LAW[6][keep]/LAW[6][keep].sum()
    return max(U-K, 0.0), float(LAW[12]@f(X)), lowest(f((R(z, 0, 2)+R(x, 1, 2))/2), [z, x], {1: p}), solve(f((R(X, 0, 2)+R(X, 1, 2))/2), [X, X], {0: LAW[6], 1: LAW[12]})

def table(strikes): return [(K, *price_range(K), model(K)) for K in strikes]

def draw(ax, rows):
    """bands: lowest to highest price, minus the amount (100 - strike)+ that every price contains"""
    K, lo1, hi1, lo2, hi2, mid = np.array(rows).T; own = np.maximum(U-K, 0)
    ax.fill_between(K, lo1-own, hi1-own, color='#DDDDDD', lw=0, label='range if only 12-month options are quoted')
    ax.fill_between(K, lo2-own, hi2-own, color='#8DB4D4', lw=0, label='range if 6- and 12-month options are quoted')
    ax.plot(K, hi1-own, color='#7A7A7A', lw=.8); ax.plot(K, lo2-own, color='#1F4E79', lw=.9); ax.plot(K, hi2-own, color='#1F4E79', lw=.9)
    ax.plot(K, mid-own, color='black', lw=1.4, ls=(0, (4, 2)), label='price in the model behind the quotes')
    ax.set_xlim(K[0], K[-1]); ax.set_ylim(0, 8.6); ax.set_xticks(range(80, 121, 10)); ax.set_xlabel('Strike'); ax.set_ylabel('Price minus (100 \u2212 strike)\u207a')

if __name__ == '__main__':
    import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
    rows = table(np.arange(80, 121, 1.0))
    with open('price_range.csv', 'w', newline='') as fh: w = csv.writer(fh); w.writerow(['strike', 'lowest_12', 'highest_12', 'lowest_6_12', 'highest_6_12', 'model']); w.writerows([[round(v, 6) for v in r] for r in rows])
    plt.rcParams.update({'font.size': 8, 'axes.spines.top': False, 'axes.spines.right': False, 'legend.frameon': False, 'pdf.fonttype': 42})
    fig, ax = plt.subplots(figsize=(4.4, 3.3), layout='constrained'); draw(ax, rows); fig.legend(loc='outside lower center', ncols=1); fig.savefig('fig_price_range.pdf')
