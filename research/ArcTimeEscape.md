# Arc-time growth: a smaller target for unconditional Erdős 514(ii)

2026-12-06. The classical analytic existence theorem remains to be formalized.
The new PathLength declarations reduce it to one pointwise certificate rather
than an integral. They are submitted to CI, not claimed checked locally.

## Certificate and reduction

For f entire, seek a continuous arclength path gamma on nonnegative times with
time-power growth: for each n in N, eventually t^n <= |f(gamma(t))|.

1. The n=1 bound implies |f(gamma(t))| -> infinity; compactness of closed disks
   implies spatial escape.
2. Arclength gives |gamma(t)| <= |gamma(0)|+t <= 2t eventually. The n+1 bound
   gives |f(gamma(t))/gamma(t)^n| >= t/2^n eventually.
3. For epsilon>0 choose n with n epsilon >=1. At every sufficiently late visit
   to |z|<r, t <= (t^n)^epsilon <= M_f(r)^epsilon. All early visits also lie
   within this time interval once r is large. Thus the set of ALL visit times
   is contained in [0,M_f(r)^epsilon], and L_gamma(r)<=M_f(r)^epsilon eventually.
   Applying the existing half-exponent reduction gives little-o on the same
   path. No integration or conversion of infinite measure is needed.

## Classical route to the certificate

This is a mathematical derivation from the local short-ascent lemma in
Lewis--Rossi--Weitsman (1984), Lemma 1; it is NOT a new proof of that lemma.
Source: https://doi.org/10.1007/BF02384375
See also https://doi.org/10.1112/jlms/s2-32.3.497 (Wu, 1985).

Let u(z)=log max(1,|f(z)|). It is continuous subharmonic and its circle maximum
U(r) satisfies U(r)/log r -> infinity by Cauchy coefficient estimates. Fix
0<alpha<1 (say alpha=1/2). The LRW lemma has constants delta0>0 and C>0 for
bounded subharmonic v on a simply connected proper domain D: if 0<=v<=1
and v(a)>=1-delta0, a rectifiable path joins a to a finite boundary point,
stays in D with v>0 before its endpoint, and has length <= C dist(a,boundary D).
Choose b>1 sufficiently close to 1 that (1-alpha)/(b-alpha)>=1-delta0.

Start at a_0 with u(a_0)=s_0>0, and set s_n=s_0 b^n. Inductively let D_n be
the component of {u<b s_n} containing a_n, where u(a_n)=s_n. This domain is
simply connected: a Jordan curve in D_n bounds an interior on which u is
strictly below the level by the maximum principle, and that interior belongs
to the same component. Equivalently, use the connected-complement
characterization of simple connectivity. D_n is proper since u is unbounded.
The normalized v=max(0,(u-alpha*s_n)/((b-alpha)*s_n)) satisfies the lemma.
Hence choose an arc from a_n to a_{n+1} with u(a_{n+1})=b s_n, u>=alpha s_n
throughout, and length l_n <= C dist(a_n,boundary D_n).

Choose R_n>=1 with U(R_n)>=b s_n and log R_n=o(s_n). Such radii exist:
for every eta>0, U(exp(eta*s_n))>b*s_n eventually. One can take the first
radius >=1 with U>=b*s_n, or use a diagonal choice of eta tending to zero.
A point on that circle lies outside D_n; the line segment from a_n to that
point hits the boundary, so l_n<=C(|a_n|+R_n).

Write S_n=sum_{j<n} l_j and A=|a_0|+1. Then
S_{n+1}+A <= (1+C)(S_n+A)+C R_n.
For every eta>0, R_j<=exp(eta*s_j) for all sufficiently large j; the finitely
many earlier terms can be absorbed in a constant K_eta. Iterating gives
S_{n+1}+A <= K_eta (n+1)(1+C)^(n+1) exp(eta*s_n).
Since s_n=s_0 b^n, log(S_{n+1}+A)/s_n -> 0 (eta arbitrary).

Concatenate the finite arcs and parametrize by arclength. Their total length
is infinite: u(a_n)->infinity implies |a_n|->infinity, and S_n dominates the
distance from a_0. The arcs have positive lengths since their endpoint values
are distinct. For t in stage n, t<=S_{n+1}, u(gamma(t))>=alpha*s_n. Hence for
each fixed integer k, eventually k*log(max(1,t))<=alpha*s_n. Since u is
positive there, |f(gamma(t))|=exp(u(gamma(t)))>=t^k. This proves the certificate
classically from the stated local lemma.

## Formal work queue (not solved by introducing a new axiom)

- Short ascent: LRW Lemma A (Hall-type radial estimate) and Lemma 1
  (conformal mapping plus control of radial lengths). Audit Mathlib for the
  precise missing conformal distortion and maximal-function lemmas. This is
  still the hard analytic bottleneck; the pointwise reduction does not
  eliminate it.
- Establish simple connectivity of sublevel components from the maximum
  principle, using the existing Riemann mapping / planar topology library.
- Establish the maximum modulus superlog bound using the existing part-I
  non-polynomial / Taylor coefficient infrastructure.
- Prove the scalar geometric-level recurrence and arclength concatenation.
  These can be checked independently of the analytic lemma.
- Discharge TimePowerEscapeExistence, then run exact upstream comparator
  replay for the full unconditional length variant. Until that happens,
  neither this target nor the original WeightedEscapeExistence is proved
  in Lean.

The explicit finite-level ascent theorem and recurrence isolate the exact
remaining analytic and geometric obligations. No claim of new historical
priority, independent human review, or unconditional formal verification.
