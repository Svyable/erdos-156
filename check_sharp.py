"""Independent exact-rational controls for the sharp disk bound (PhaseSharp.lean).

Positive: the 5/72 certificate margins, sharp-bound equality at a real
point, tangent equality at a rational unit point.
Falsifier/boundary: one step larger r or s breaks the margins; the
large-regime hypothesis 3e<=H is essential (exact rational point in
the third-harmonic regime with (Re z)^3 < H-e inside the disk);
delta=7/100 exceeds the two-harmonic certificate ceiling (float
diagnostic, labelled as such -- not a proof).
Guards are explicit raises so controls survive python3 -O.
"""
from fractions import Fraction as F
import math

def need(ok, *ctx):
    if not ok:
        raise AssertionError(ctx)

h, k, e = F(6366, 10000), F(2122, 10000), F(5, 36)   # delta = 5/72, e = 2*delta
r, s = F(7924, 10000), F(388, 1000)
need(3 * e <= h, "first harmonic in large regime", 3 * e, h)
need(3 * e > k, "third harmonic not in large regime")
need(r**3 < h - e, "sharp first-harmonic margin", r**3, h - e)
need(32 * s**3 < 27 * k * (1 - (e / k) ** 2) ** 2, "third disk margin")
need(4 * r**3 - 3 * r + s > 0, "tangent margin", 4 * r**3 - 3 * r + s)
# Boundary falsifiers: next digit up breaks each margin.
need(F(7925, 10000) ** 3 >= h - e, "r boundary must fail")
need(32 * F(389, 1000) ** 3 >= 27 * k * (1 - (e / k) ** 2) ** 2,
     "s boundary must fail")
# Coefficient gain is strict and exact.
need(F(144, 67) > F(15, 7), "144/67 > 15/7")
need(F(5, 72) > F(1, 15), "5/72 > 1/15")
need(2 / (1 - F(5, 72)) == F(144, 67), "coeff = 2/(1-delta)")
# Sharp equality at a real point: t=4/5, e=1/10, H=t^3+e, 3e<=H.
t, ee = F(4, 5), F(1, 10)
H = t**3 + ee
need(3 * ee <= H and t**3 == H - ee, "real-point equality")
# Tangent equality at rational unit point (4/5, 3/5), r=4/5.
x, y = F(4, 5), F(3, 5)
need(x * x + y * y == 1, "unit point")
need(x**3 - 3 * x * y * y == 4 * x**3 - 3 * x, "tangent equality")
# Large-regime hypothesis is essential: exact rational z inside the
# third-harmonic disk (H=k, e=5/36, H<3e) with (Re z)^3 < H-e.
zx, zy = F(403, 1000), F(266, 1000)
q = zx * zx + zy * zy
need((q * zx - k) ** 2 + (q * zy) ** 2 <= e * e, "counterpoint in disk")
need(zx**3 < k - e, "sharp bound fails outside large regime", zx**3, k - e)
# Disk-polynomial equality branches (exact identity check).
for A, qq in [(F(3, 4), F(1, 2)), (F(3, 16), F(1, 2)), (F(2), F(1, 3))]:
    need(4 * A**3 - 27 * qq**2 * (A - qq**2) ** 2
         == (A - 3 * qq**2) ** 2 * (4 * A - 3 * qq**2), "factor identity", A, qq)
need(27 * (F(1, 2) * (F(3, 4) - F(1, 4))) ** 2 == 4 * F(3, 4) ** 3,
     "optimizing branch equality")
# Certificate ceiling diagnostic (float, not a proof): exact
# H=2/pi, K=2/(3pi), sharp first bound, disk third bound, tangent.
def tangent_gap(delta):
    ee2 = 2 * delta
    Hh, Kk = 2 / math.pi, 2 / (3 * math.pi)
    rr = (Hh - ee2) ** (1 / 3)
    ss = (27 * Kk * (1 - (ee2 / Kk) ** 2) ** 2 / 32) ** (1 / 3)
    return 4 * rr**3 - 3 * rr + ss
need(tangent_gap(5 / 72) > 0, "ceiling diagnostic: 5/72 inside")
need(tangent_gap(7 / 100) < 0, "ceiling diagnostic: 7/100 outside")
lo, hi = 5 / 72, 7 / 100
for _ in range(60):
    mid = (lo + hi) / 2
    if tangent_gap(mid) > 0:
        lo = mid
    else:
        hi = mid
print(f"PASS sharp margins r={float(r)} s={float(s)} "
      f"tangent={float(4*r**3-3*r+s):.6f}; boundary/essential-hypothesis "
      f"falsifiers pass; certificate ceiling delta*~{lo:.6f} "
      f"(coeff~{2/(1-lo):.6f}, float diagnostic)")
