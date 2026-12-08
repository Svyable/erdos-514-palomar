# Short ascent: replace Hardy maximal estimates by annular area

2026-12-06. Mathematical derivation, not yet a Lean proof. This is an alternative to the conformal metric estimates in Section 2 of Lewis–Rossi–Weitsman (1984), doi:10.1007/BF02384375. It uses the usual conformal area/change-of-variables identity and Cauchy–Schwarz (the extremal-length method), not a new maximal-function theorem. No historical priority claim.

## Statement

For every m>0 there is a universal C_m such that if D is a proper simply connected plane domain, a belongs to D, and a measurable set G of angles in [0,2π) has angular measure at least m, some θ in G has a conformal radial image of finite length <= C_m dist(a,∂D). Here F:unit disk -> D is a conformal bijection with F(0)=a. The endpoint exists in ∂D. In conjunction with LRW Lemma A's positive-ray set (of fixed positive angular measure, in the near-maximal regime), this gives the short-ascent lemma. This does NOT prove Hall's lemma or the Riemann mapping theorem.

## 1. Normalize using just Koebe quarter

Choose a point w outside D with d=|a-w|>0 arbitrarily close to dist(a,∂D), and put H=(F-a)/d. Then H(0)=0 and H omits a point v of modulus 1. For each z in the disk, apply the quarter theorem to H composed with the disk automorphism sending 0 to z. The disk centered at H(z) of radius (1-|z|²)|H'(z)|/4 lies in H(disk). Since v is omitted,

    |H'(z)| <= 4 |H(z)-v| / (1-|z|²).

For r<=1/2 and g(r)=H(re^{iθ})-v, we have |g'(r)|<=6|g(r)| and |g(0)|=1. Because g never vanishes, (log|g|)'<=6, hence |g(r)|<=e^{6r}<=e³. Thus the entire first half-radius has length at most 3e³ (or e³-1 by integrating the sharper bound), and |H(re^{iθ})|<=1+e³ throughout. Fix R0=2+e³. This uses only Koebe quarter and ordinary one-variable differentiation; neither a global growth theorem nor the full distortion theorem is needed.

## 2. Control rays that reach a remote circle

Fix R>R0. Define the nonnegative Borel metric on the plane

    ρ_R(w) = 1/|w| if R0 < |w| < R, else 0.

For each θ with sup_{0<=r<1}|H(re^{iθ})|>R, a first crossing from radius R0 to R occurs after r=1/2. On the interval from the last R0 hit before the first R hit, the integral of ρ_R(H(re^{iθ})) |H'(re^{iθ})| dr is at least log(R/R0), by absolute continuity and the chain rule for log modulus. Endpoint values do not affect the integral. Cauchy–Schwarz with weights r and 1/r on [1/2,1) gives

    (log(R/R0))² <= log(2) * ∫_(1/2)^1 ρ_R(H(re^{iθ}))² |H'(re^{iθ})|² r dr.

Integrate over the escaping angles. By Tonelli, polar coordinates, and injective conformal change of variables, the integral over all angles of the right-hand energy (without log 2) is at most

    ∫_(R0<|w|<R) |w|^-2 dA(w) = 2π log(R/R0).

Therefore the angular measure of these escaping rays is <= 2π log(2)/log(R/R0). The angular set is Borel: use continuity and a countable dense family of radial times in (0,1). Choose R so large that this bound is < m/4. No Hardy-space maximal theorem or logarithmic-derivative global energy estimate has been used.

## 3. Control ordinary length on the other rays

For every angle not in the escaping set the radial image stays in the closed R disk. Put

    E_R(θ)=∫_(1/2)^1 1_{|H(re^{iθ})|<=R} |H'(re^{iθ})|² r dr.

Again injective area change gives ∫ E_R(θ) dθ <= π R². For the nonescaping rays, Cauchy–Schwarz gives squared length of their outer half-radius <= log(2)*E_R(θ), including infinite values by monotone convergence on truncated radial intervals. Thus angles which are nonescaping but whose outer length exceeds L have measure <= π R² log(2)/L². Choose L so this is < m/4. The union of the two bad sets has measure < m/2, so some direction in G avoids both. It has total normalized length <= 3e³+L.

The original F-ray has length <= (3e³+L)d. Choose w with d<=2 dist(a,∂D) (or choose a nearest boundary point), giving the claimed constant. Since the ray has finite length, its image is Cauchy as r->1, and converges to a finite point in closure D. The limit cannot lie inside D, since continuity of F^{-1} there would imply re^{iθ} converges to an interior disk point. Hence it is on ∂D. Extend by this limit to a continuous rectifiable arc on [0,1]; variation equals the increasing limit of the finite radial-interval lengths. These facts also need Lean implementation.

## 4. Consequences for the exact local ascent obligation

For u=log max(1,|f|), a continuous subharmonic function, let D be the component of {u<t} containing a with u(a)=s, where 0<s<t<=b*s and b>1 close to 1. D must be proved simply connected and proper. Normalize w=max(0,(u-α*s)/(t-α*s)) on D with fixed 0<α<1. Its value at a is >=(1-α)/(b-α), so the near-maximal hypothesis of Hall is satisfied by choosing b close enough to 1. Apply Hall to w∘F to get a set G of uniformly positive angular measure, then the above metric selection. The entire ray has u>=α*s. A finite boundary endpoint of D has u=t by continuity and component maximality. For any z with u(z)>=t, z is outside D, hence dist(a,∂D)<=|a-z|. The local rectifiable arc has length <= C|a-z|, precisely the recurrence input needed by the existing arc-time work.

## 5. Lean dependency decisions

Keep: Riemann mapping theorem, Koebe quarter theorem, near-maximal Hall selection, component topology, elementary differential/real integral calculus, injective conformal area formula, Tonelli, Cauchy–Schwarz and Markov. Remove: Hardy H^{1/4} development, Hardy–Littlewood radial maximal theorem, global logarithmic-derivative area bound, full Koebe distortion/growth theorem. Do not claim these removed estimates were previously formalized.

The source for the classical method is https://doi.org/10.1007/BF02384375 . General background on annular extremal-length metrics: https://www.math.utoronto.ca/ilia/Teaching/MAT1502.2021/The%20Extremal%20Length%20Method.pdf . Targeted search also found radial-length literature, e.g. "Lengths of Radii Under Conformal Maps of the Unit Disc"; this argument is not a priority claim. No unconditional part(ii) proof or Palomar readiness is asserted.

Next formal work: establish the conformal change-of-variables API at the pinned Mathlib revision and implement the two truncated energy inequalities as real mathematical theorems. Only then connect the radial selection to Hall and short ascent. The abstract measure-selection lemma is separately testable; the energy inequalities must NOT be installed as axioms.
