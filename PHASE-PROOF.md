# Phase-sensitive first/third harmonic obstruction

Base: a83ef3c61d5a262ed0bf51ae15bbdadced73dafc (PR #160, dedicated exact-head CI passed).
Pin: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
This is an improved lower-constant variant for inclusion-maximal strong integer Sidon sets. It is not a new resolution of the original upper-existence question.

## Exact unconditional statements

For every N >= 2 and every maximal strong Sidon set A in [1,N], m=|A|,

    15 (N - 2 m^2) < 7 max(2 N, m^3).

Subtraction is rational. Moreover, for N >= 108000 the 2N branch is impossible and

    15 N < 7 m^3 + 30 m^2.

For each positive integer L, if N >= max(108000, L^3+2 L^2), then

    15 L N < (7 L + 30) m^3.

The exact eventual statement is exported as phase_eventual_lower_constant: for every rational c < 15/7 there exists N0 such that for all N >= N0 and every actual maximal strong Sidon A in [1,N], c N < |A|^3. This is the asymptotic lower-constant assertion, in eventual rational quantifier form, not a written-only limit passage. In particular the liminf for the minimum cardinality is >=15/7. No assumption about a limiting ratio is used.

## The mechanism

For a unit-circle source character Z, retain complex phase rather than just |E Z|. The actual signed iid convolution at that character is radialCube(z)=|z|^2 z, where z=E Z. We derive a lower bound for the real part of ANY complex root whose radial cube lies in a disk about a positive real number.

Write x=Re z, q=|z|^2, H>e>=0 and assume |q z-H|<=e. Squaring gives

    H^2-e^2 <= q(2 H x-q^2).

The right side is positive, so q>=0, 2 H x>=q^2, and x>=0. Put A=2 H x. The exact polynomial identity

    4 A^3 - 27 q^2 (A-q^2)^2 = (A-3 q^2)^2 (4 A-3 q^2)

proves 27(H^2-e^2)^2 <=32 H^3 x^3. If H>=h>e, monotonicity of h(1-(e/h)^2)^2 implies 32 x^3 >=27 h(1-(e/h)^2)^2. The whole inequality is algebraic; no complex root branch or numerical root approximation is used.

The third harmonic is not independent of the first. For c=Re Z, |Z|=1, Re Z^3=4 c^3-3c. For r>=1/2 and c in [-1,1],

    (4 c^3-3c) - ((12r^2-3)c-8r^3) = (c-r)^2 (4c+8r) >=0.

Thus Re E Z>=r implies Re E Z^3>=4r^3-3r. This is a phase-sensitive positivity certificate on the entire circle and does not assume symmetry.

Center the exact grid {1/N,...,1} at (N+1)/(2N). Its first and third character expectations at frequencies pi,3pi are respectively +H and -K, with H=1/(N sin(pi/(2N)))>=2/pi and K=1/(N sin(3pi/(2N)))>=2/(3pi) for N>=2. Both signs and magnitudes follow from the finite geometric sum; in particular the third denominator is positive even at N=2.

Under TV<=1/15, the two centered output harmonics lie in disks of radius e=2/15 about +H and -K. Take h=6366/10000, k=2122/10000. The bound pi<3.1416 gives H>=h, K>=k. The rational disk margins force

    Re E Z > 78892/100000,
    -Re E Z^3 > 40325/100000.

But 4(78892/100000)^3 - 3(78892/100000) + 40325/100000 > 0, contradicting the tangent bound. Therefore the actual signed-grid TV is >1/15. This requires no restriction on the source rational support. The previous two-harmonic gap was >1/35.

## Maximality and quantifiers

The unchanged PR #120/#160 coverage and finite pushforward theorems supply at least two ordered signed-triple representations at every point of [1,N] outside at most 2 m^2 exceptions. The overlap formula turns TV>1/15 into the finite inequality above. If the maximum were 2N, then N<30 m^2 and m^3<=2N imply m<60, hence N<108000. For N beyond the explicit cutoff the cubic branch holds. The effective-coefficient theorem uses the cubic inequality to show m>L, then charges 30m^2 to (30/L)m^3. Choosing L by rational Archimedean arithmetic proves the full eventual quantifiers.

## Scope and falsifiers

The finite probability law, independence, identical marginal law, nonnegative normalized rational weights, exact grid with N>=2, and half-L1 TV convention are retained. Dependent copies X1=X2=X3=U_N give a counterlaw; so do independent heterogeneous copies X1=U_N, X2=X3=0. N=1 is a point-mass counterexample. The tangent pointwise positivity can fail for r<1/2 (take c=-1, r=1/4). All these are exact rational diagnostic controls. The generic Chebyshev/tangent and polynomial positivity ingredients are classical; novelty or optimality of the particular lower-constant application is not claimed. No external proof text copied.

Next attack: optimize the disk-real-part certificate using q>=x^2 as well, or use joint first/second/third Toeplitz positivity and further odd harmonics. The current constant is a proved lower bound, not an optimality assertion.

## Reproduce

From research/erdos156-signed-triple with the committed toolchain/manifest:

    lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Analysis.SpecialFunctions.Complex.Log Mathlib.Analysis.Real.Pi.Bounds Mathlib.Algebra.Ring.GeomSum
    lake build PhaseRigidity PhaseGrid PhaseSidon
    lake env lean -DwarningAsError=true PhaseAudit.lean | tee phase-audit.log
    python3 audit_phase.py phase-audit.log
    python3 check_phase.py
    python3 -O check_phase.py

The three new libraries are opt-in targets; old source and default build targets are unchanged. Dedicated exact-head CI is separate from local Lean verification. Draft only.
