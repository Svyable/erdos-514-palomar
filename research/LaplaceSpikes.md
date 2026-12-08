# Laplace-integral alternative for the localized spike

An alternative to the exterior-sector Cauchy-integral construction
in LocalizedSectorEnvelope.md. This uses only a polynomial entire
integrand, a primitive, and ordinary real integrals. It avoids the
bounded-annular-sector Cauchy formula and yields uniform estimates by
an elementary substitution. The local spike proof below is classical;
the generic ray-rotation lemma in RayRotation.lean is a Lean candidate
until its dedicated CI gate passes.

For an integer \(k\ge1\), define the entire-function candidate
\[
 L_k(z)=\int_0^\infty k t^{k-1}
             \exp(-t^{k+1}+zt^k)\,dt .
\]
For \(|z|\le R\), the exponent in the absolute value is bounded above
by \(-t^{k+1}+Rt^k\), which for \(t\ge 2R\) is at most
\(-t^{k+1}/2\). The integral and its z-derivative (with an additional
factor \(t^k\)) converge locally uniformly; differentiation under the
integral gives an entire function.

## Uniform compact bound and arbitrarily large peak

If \(|z|\le1-\delta\), \(0<\delta<1\), the integral on \([0,1]\)
has absolute value at most \(e\), and on \([1,\infty)\)
the exponent is at most \(-\delta t^k\). Substitution \(u=t^k\)
bounds the latter integral by \(1/\delta\). Thus
\[
 |L_k(z)|\le e+1/\delta
\]
uniformly in \(k\). For any fixed real \(x>1\), choose \(b\in(1,x)\).
The integrand is real positive at \(x\), and its exponential factor
is at least one for \(1\le t\le b\), giving
\[
 L_k(x)\ge\int_1^b k t^{k-1}\,dt=b^k-1\to+\infty .
\]

## Uniform exterior bound in an arbitrarily narrow sector

Fix \(0<\beta<\pi/2\), set \(\sigma=\pi/2-\beta/2\), and choose
\(k\) large enough that \((1+1/k)\sigma\le\pi/2-\beta/4\).
Write \(c=\sin(\beta/4)>0\). For \(|\arg z|\ge\beta\), there
is a choice \(\tau\in\{0,\sigma,-\sigma\}\) with
\(\operatorname{Re}(z e^{i\tau})\le0\): use zero if
\(\operatorname{Re}z\le0\), and the sign of \(\arg z\) otherwise.
For \(z=0\) choose zero.

The polynomial entire integrand
\[
 Q(w)=k w^{k-1}\exp(-w^{k+1}+zw^k)
\]
can be integrated along the ray \(w=t e^{i\tau/k}\) instead of the
positive real ray. Here is a direct justification using a primitive,
without an improper-contour theorem. Set \(a=1\), \(b=e^{i\tau/k}\),
and close the two finite rays of length \(R\) by the line segment
\(w=R(1+u(b-1))\), \(0\le u\le1\). Since Q is entire, its integral
along the closed triangle is zero. On the closing segment the argument
of \(w\) lies between 0 and \(\tau/k\), and \(|w|\ge R\cos(|\tau|/(2k))\).
Consequently \(\operatorname{Re}(w^{k+1})\ge c|w|^{k+1}\).
The norm of the closing integrand is at most
\[
 R|b-1|\,k R^{k-1}\exp\big(-c|w|^{k+1}+|z||w|^k\big),
\]
which tends to zero uniformly in \(u\) as \(R\to\infty\).
Both ray integrals converge absolutely by the same polynomial
decay estimate. Taking limits gives the ray identity
\[
 L_k(z)=e^{i\tau}\int_0^\infty k t^{k-1}
   \exp\big(-e^{i(1+1/k)\tau}t^{k+1}+ze^{i\tau}t^k\big)\,dt.
\]
In this expression the real part of the exponent is at most
\(-ct^{k+1}\). Bound the integral on \([0,1]\) by 1 and on
\([1,\infty)\) by the integral of \(k t^{k-1}e^{-ct^k}\).
Therefore
\[
 |L_k(z)|\le1+1/c
\]
uniformly in k and z outside the fixed open sector. At zero the
same bound holds.

## Finite order of each fixed spike

For \(r=|z|\) and \(t\ge0\),
\[
 -t^{k+1}+rt^k\le-\tfrac12t^{k+1}+2^k r^{k+1}.
\]
Indeed for \(t\ge2r\) the term \(rt^k\) is at most
\(t^{k+1}/2\), and for \(t\le2r\) it is at most \(2^k r^{k+1}\).
Integrating the resulting bound and substituting \(u=t^k\) on
\([1,\infty)\) gives
\[
 |L_k(z)|\le 3\exp(2^k r^{k+1}).
\]
This is a finite-order bound for each fixed k.

## Local spike and remaining formal work

For physical radius \(n\ge2\), set \(s=n-1/2\) as in the
Cauchy-integral construction, and put
\(h(z)=c_n L_k(e^{-i\theta_n}z/s)\).
Use \(\delta=1-(n-1)/s>0\) and the preceding uniform sector bound
to choose \(c_n>0\), independently of k, small enough for the
specified compact and exterior error weights. Increase k so that
the peak at \(z_n=n e^{i\theta_n}\) exceeds the desired height.
The finite-order bound absorbs the fixed summable error of all
other spikes. Thus the Laplace method also proves the exact
LocalizedSpikeExistence proposition classically.

Formal route: generic primitive/closing-segment identity (RayRotation.lean),
real-integral convergence and differentiation under the integral,
uniform integral estimates, angular geometry, sector assembly.
No analytic existence axiom is needed in the intended final proof.
The current ray-rotation lemma takes the explicit integrability and
closing-segment decay inequalities as hypotheses. These must still
be proved for Q in Lean.

## Verification update (6 December 2026)

The Laplace proof, including the angular sector construction and global entire series, is now Lean-verified in `LaplaceKernel.lean`, `LaplaceBounds.lean`, `ArcRotation.lean`, `LaplaceRotation.lean` and `SectorSpikes.lean`. The unconditional `haymanEnvelope` and `exact_threshold_unconditional` passed the axiom audit at [run 47646822835](https://github.com/Svyable/erdos-514/actions/runs/47646822835). This supersedes the earlier conditional/formalization-roadmap status above. The separate independent replay remains a certification gate.
