# Direct construction of the radial-envelope theorem

Research proof, 5 December 2026. This gives a self-contained classical
replacement for the Hayman envelope used in the dominating-number
classification. Cauchy-integral localization of exponential growth is
classical (it is closely related to the Mittag-Leffler function and to
Cauchy-integral tract constructions). No priority for this technique or
for the envelope theorem is claimed. The proposed cardinality
classification remains subject to independent mathematical and priority
review.

## The precise target

For every sequence \(g:\mathbb N\to\mathbb N\), there exists an
algebraically transcendental entire function \(f\) such that
\(M_f(r)\to\infty\), \(M_f(n)\ge g(n)\) for every integer \(n\ge2\),
and on every continuous escaping path \(\gamma\) on which
\(|f(\gamma(t))|\to\infty\), there is a finite \(C\) with
\[
 |f(\gamma(t))|\le \exp(|\gamma(t)|^C)
\]
eventually. This is exactly the (slightly stronger discrete-bound
version of the) HaymanEnvelope proposition in DominatingThreshold.lean.

## 1. An entire function localized to a narrow sector

Fix \(s>0\), an integer \(p\ge4\), \(\alpha=\pi/p\), and
\(G(w)=\exp((w/s)^p)\). For \(a>0\), let \(\Gamma_a\) run from infinity
inward on the ray at angle \(+\alpha\) to \(a e^{i\alpha}\), clockwise
on the circle of radius \(a\) to \(a e^{-i\alpha}\), then outward to
infinity on the ray at angle \(-\alpha\). This is the positive
orientation on the boundary of the exterior sector
\(\{ |w|>a,\ |\arg w|<\alpha\}\).
On both radial rays \(|G(w)|=\exp(-(|w|/s)^p)\).
For \(z\notin\Gamma_a\), put
\[
 I_a(z)=\frac{1}{2\pi i}\int_{\Gamma_a}\frac{G(w)}{w-z}\,dw.
\]
The integrals converge absolutely. On compact subsets off the contour
they converge locally uniformly, including the differentiated kernel:
the tail is bounded by a constant times
\(\int^\infty e^{-(t/s)^p}\,dt/t\) (and by a constant times the
corresponding \(dt/t^2\) integral after differentiation). Thus \(I_a\)
is holomorphic off \(\Gamma_a\).

For \(0<a<b\), the difference of the contours cancels their common
infinite rays exactly. The resulting oriented contour is the positively
oriented boundary of the **bounded** annular sector
\(\{a<|w|<b,\ |\arg w|<\alpha\}\). Cauchy's theorem and integral formula
therefore give, whenever \(z\) is off both contours,
\[
 I_a(z)-I_b(z)=
 \begin{cases}
 G(z),& a<|z|<b,\ |\arg z|<\alpha,\\
 0,&z\text{ outside the closed annular sector}.
 \end{cases}
\]
Only the cases strictly off the two contours are used below; a point on
a radial boundary between \(a\) and \(b\) is excluded.

Define \(H_{s,p}(z)=-I_a(z)\) for **any** \(a>|z|\). Consistency follows
from the zero case of the bounded-contour identity. This defines an
entire function, since a single \(a\) can be used on any fixed disk and
\(I_a\) is holomorphic there. The definition avoids any appeal to a
boundary jump formula or to a contour deformation at infinity.
For \(a=s\) the identities imply:
\[
 H_{s,p}(z)=-I_s(z)\quad (|\arg z|>\alpha\text{ or }|z|<s),\qquad
 H_{s,p}(z)=G(z)-I_s(z)\quad (|z|>s,\ |\arg z|<\alpha).
\]
The first formula also includes \(z=0\).

### Uniform exterior and compact-disk estimates

Put \(K=2+2\pi e\). At \(a=s\),
\[
 \int_{\Gamma_s}|G(w)|\,|dw|\le Ks,\qquad
 \int_{\Gamma_s}|G(w)|\,|dw|/|w|\le K.
\]
Indeed, each ray contributes at most \(s\int_1^\infty e^{-v}\,dv\)
to the first integral and at most \(\int_1^\infty e^{-v}\,dv\)
to the second, since \(v^p\ge v\) for \(v\ge1\). The arc has length
\(2\alpha s\le 2\pi s\), and \(|G|\le e\) there.

If \(|z|\le s-\delta\), \(\delta>0\), then
\(|w-z|\ge\delta\) for \(w\in\Gamma_s\), so
\[
 |H_{s,p}(z)|\le Ks/(2\pi\delta).
\]
If \(\beta\in(0,\pi/2)\) and \(\alpha\le\beta/2\), let
\(W_\beta=\{z\ne0:|\arg z|<\beta\}\). For \(z\notin W_\beta\),
the circular angular separation from every \(w\in\Gamma_s\) is at
least \(\beta/2\) (or \(z=0\)). Minimizing the distance over the
nonnegative radial coordinate of \(z\) gives
\(|w-z|\ge |w|\sin(\beta/2)\), also when the angle is at least
\(\pi/2\). Hence
\[
 |H_{s,p}(z)|\le K/(2\pi\sin(\beta/2)).
\]
These two estimates are uniform in \(p\) subject to the angle constraint.

### An arbitrarily large peak at fixed radius

Fix \(r>s\). At the positive real point \(z=r\), the arc is at distance
at least \(r-s\), and the rays are at distance at least
\(|w|\sin(\pi/p)\). Since \(\sin(\pi/p)\ge 2/p\) for \(p\ge2\),
\[
 |I_s(r)|\le \frac{Ks}{2\pi(r-s)}+\frac{p}{2\pi}.
\]
(The first term bounds the arc; the two ray integrals with \(dw/|w|\)
have total at most \(2\).) Thus
\[
 |H_{s,p}(r)|\ge e^{(r/s)^p}
             -\frac{Ks}{2\pi(r-s)}-\frac{p}{2\pi}\longrightarrow\infty
 \quad(p\to\infty).
\]
In particular this large peak does not require increasing either
the exterior bound or the compact-disk bound.

### Finite order for each fixed spike

For \(|z|=r\ge s\), choose \(a=2r\) in the defining formula. On
\(\Gamma_a\), \(|w-z|\ge |w|/2\). Along the rays the same exponentially
decaying estimate applies; the inner arc now has
\(|G(w)|\le \exp((2r/s)^p)\). Consequently
\[
 |H_{s,p}(z)|\le \frac{2}{\pi}
             +2\exp((2r/s)^p)
 \qquad (r\ge s).
\]
This proves a global finite-order upper bound without estimating a
Cauchy transform near the rays of its fixed contour.

## 2. Disjoint sectors and a locally uniform series

Index the spikes by integers \(n\ge2\), set
\[
 \theta_n=2^{-n},\quad\beta_n=2^{-n-3},\quad s_n=n-\tfrac12,
 \qquad W_n=e^{i\theta_n}W_{\beta_n}.
\]
The open sectors are pairwise disjoint: the sum of adjacent half-widths
is \(3\theta_n/16<\theta_n/2=\theta_n-\theta_{n+1}\), and the angular
intervals lie inside \((0,1)\). Choose
\[
 c_n=\frac{2^{-n}}{1+Ks_n/\pi+K/(2\pi\sin(\beta_n/2))}>0.
\]
By section 1, for any sufficiently large \(p\) with
\(\pi/p\le\beta_n/2\), the entire function
\(h(z)=c_n H_{s_n,p}(e^{-i\theta_n}z)\) satisfies
\[
 |h(z)|\le2^{-n}\quad
 \text{if }|z|\le n-1\text{ or }z\notin W_n .
\]
At \(z_n=n e^{i\theta_n}\), its modulus can be made arbitrarily large
by increasing \(p\). Let \(p_n\) be an integer so large that the
angle constraint holds and
\[
 |h_n(z_n)|\ge g(n)+e^n+1,\qquad
 h_n(z)=c_n H_{s_n,p_n}(e^{-i\theta_n}z).
\]
This is a separate finite choice for each \(n\); no circular dependence
on any earlier coefficient or on the menu is present.

Define \(f(z)=\sum_{n\ge2}h_n(z)\). For a fixed compact disk, all
sufficiently late terms are bounded by \(2^{-n}\) on the disk, so the
series converges absolutely and locally uniformly. The sum is entire.
Since \(z_n\in W_n\) and the sectors are disjoint, every other summand at
\(z_n\) has modulus at most \(2^{-k}\). Consequently
\[
 M_f(n)\ge |f(z_n)|\ge |h_n(z_n)|-\sum_{k\ne n}2^{-k}
                       \ge g(n)+e^n .
\]
Maximum modulus monotonicity implies \(M_f(r)\to\infty\).

The growth \(M_f(n)\ge e^n\) excludes all polynomial functions.
For completeness it also excludes algebraic dependence over
\(\mathbb C[z]\): suppose a nonzero polynomial relation
\(\sum_{j=0}^d a_j(z)f(z)^j=0\) holds, with \(a_d\) a nonzero
polynomial. The case \(d=0\) is impossible. For all sufficiently large
\(|z|\), the leading monomial of \(a_d\) gives a uniform lower bound
\(c|z|^{\deg a_d}\) for its modulus, and each \(a_j\) has a polynomial
upper bound. At points where \(|f(z)|>1\), division by
\(|a_d(z)||f(z)|^{d-1}\) yields
\[
 |f(z)|\le \sum_{j<d}|a_j(z)/a_d(z)|,
\]
a polynomial upper bound in \(|z|\). At the other points \(|f(z)|\le1\).
This contradicts the exponential lower bound at \(z_n\). Thus \(f\)
is algebraically transcendental in the exact sense of the Lean statement.

## 3. Every asymptotic path has finite order

Outside \(\bigcup_n W_n\), all summands have modulus at most \(2^{-n}\)
and hence \(|f|\le1\). If \(\gamma\) escapes and \(|f(\gamma(t))|\to\infty\),
then for some \(T\) its entire tail lies in the union of the open sectors.
The continuous image of the connected interval \([T,\infty)\) is
connected. A disjoint union of open sectors separates any connected
subset meeting two of them, because one sector and the union of all
others are disjoint relatively open sets. Therefore this tail lies in
a **single** \(W_j\).

On \(W_j\), all summands other than \(h_j\) again have total modulus
at most \(1\). Section 1 gives
\[
 |f(z)|\le 1+c_j(2/\pi+2e^{(2|z|/s_j)^{p_j}}).
\]
For \(r=|z|\) sufficiently large, the logarithm of the right side is
at most \(r^{p_j+1}\). This follows by dividing
\((2r/s_j)^{p_j}+O(1)\) by \(r^{p_j+1}\), whose ratio tends to zero.
Thus \(|f(\gamma(t))|\le \exp(|\gamma(t)|^{p_j+1})\) eventually.
This is exactly the finite-order-on-asymptotic-paths property.

## Consequence and formalization boundary

The construction proves HaymanEnvelope classically, directly, for
arbitrary \(g\). Combined with the two Lean-verified cardinality
reductions in PR #7 and the classical cardinal argument in
DominatingNumber.md, it gives a self-contained proof of the proposed
exact threshold \(\mathfrak d\), apart from the ordinary standard
complex-analysis facts (Cauchy theorem/formula, locally uniform
holomorphic convergence, maximum modulus) and the already formalized
part-(i) and adaptive results. In particular the classification no
longer depends on access to Hayman's original article.

The companion Lean module LocalizedEnvelope.lean isolates the
single-spike existence property: each disjoint open region admits an
entire spike of arbitrarily large prescribed value, uniformly small
off that region and on the inner disk, with a finite-order bound.
The abstract assembly is a proof candidate until CI passes.
The contour construction and existence of such regions/spikes are
proved here classically, **not yet formally**. Do not label the
unconditional envelope or cardinality theorem as fully kernel-verified
on the basis of this manuscript.

## Context

- W. K. Hayman, On the growth of integral functions on asymptotic
  paths, J. Indian Math. Soc. (N.S.) 24 (1960), 251–264.
- L. Rempe, *On a question of Eremenko concerning escaping components
  of entire functions*, and related Cauchy-integral tract constructions:
  for example Rottenfußer, Rückert, Rempe and Schleicher,
  *Dynamic rays of bounded-type entire functions*, Ann. of Math.
  173 (2011), 77–125, https://arxiv.org/abs/0704.3213 .
- Hayman and Lingham, *Research Problems in Function Theory*,
  https://arxiv.org/abs/1809.07200 .
- The localized-sector proof uses the elementary bounded-contour
  identity above, not a claimed import of any of these papers'
  proof bodies.

The Lean interface uses zero-based indices (physical radius n+2) and weights exp(-n) instead of 2^-n, with their finite sum called `error`. The classical spike proof works unchanged for arbitrary positive summable weights: replace c_n by the corresponding weight divided by the same bound, and replace the peak margin 1 by the total weight. The finite-order estimate absorbs that finite constant as before.
