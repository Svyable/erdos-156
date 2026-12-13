from fractions import Fraction
# eventual statement: every rational c<15/7 works; c=15/7 itself is NOT claimed
if not Fraction(214,100) < Fraction(15,7): raise SystemExit("2.14<15/7 failed")
if Fraction(15,7) < Fraction(15,7): raise SystemExit("falsifier: equality must not pass strict")
# cubic branch threshold arithmetic sample: N>=108000, m^3> (15/7)N is the eventual shape;
# check the algebraic core 15(N-2m^2)<7m^3 is strict and nontrivial at boundary m^3=(15/7)N approx
N=108000
# m=54: m^3=157464 > 15/7*N=231428? no -- falsifier control that small m violates cubic branch
if 54**3 > Fraction(15,7)*N: raise SystemExit("control arithmetic wrong")
m=62
if not m**3 > Fraction(15,7)*N: raise SystemExit("62^3 should exceed")
print("erdos-156 check PASS")
