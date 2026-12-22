"""Check the side 64 table used in the lower bound (Section 3 of the paper).

The file side64-quadrant.json stores one 32 x 32 quadrant; the full table is its
reflection in both axes. Prints the common axis sum A, the largest entry U and the
largest weight D of a strict increasing or decreasing chain, then the rate limit
(A - D) / (5A - 3D). Python 3 standard library only.
"""
import json, os, sys
from fractions import Fraction as F

path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "side64-quadrant.json")
q = json.load(open(path))
w = [r + r[::-1] for r in q + q[::-1]]
n = len(w)
rows = {sum(r) for r in w}
cols = {sum(c) for c in zip(*w)}
assert len(rows) == 1 and rows == cols, "axis sums differ"
assert min(min(r) for r in w) >= 0

def chain(w):
    n = len(w)
    pm = [[0] * (n + 1) for _ in range(n + 1)]
    for i in range(n):
        for j in range(n):
            pm[i + 1][j + 1] = max(pm[i][j + 1], pm[i + 1][j], pm[i][j] + w[i][j])
    return pm[n][n]

A = rows.pop()
U = max(max(r) for r in w)
D = max(chain(w), chain([r[::-1] for r in w]))
print("side", n, "A", A, "U", U, "D", D)
assert (A, U, D) == (90475516, 6567168, 64000420)
rho = F(1271, 12500)
e = 2 * rho / (1 - rho)
g = A - D - e * D / (1 - 2 * e)
print("e", e, "g", g, float(g))
assert e == F(2542, 11229) and g == F(79456, 1229)
lim = F(A - D, 5 * A - 3 * D)
print("rate limit", lim, float(lim))
assert rho < lim
print("OK")
