# Path lengths in Erdős 514(ii) and 1115

6 December 2026. Literature review, precise statement proposals, and
proof-development roadmap. The new analytic existence results have
not been kernel-verified by this repository.

## Historical and semantic distinction

- Erdős 514 asks for superpolynomial growth along one escaping path
  and a length estimate in terms of its maximum modulus. The original
  wording does not specify a sharp exponent or even a particular
  convention for length. https://www.erdosproblems.com/514
- Erdős 1115 concerns finite-order entire functions and asymptotic
  paths to infinity in modulus; the explicit linear-length question
  has a classical negative answer. The existing upstream statement
  (merged PR #7694, by veljjanoski) uses arc length parametrization on
  nonnegative times and volume of visits to the open disc, counted
  with multiplicity:
  https://github.com/google-deepmind/formal-conjectures/pull/7694
  https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/ErdosProblems/1115.lean
- The source book *Research Problems in Function Theory* by Hayman
  and Lingham (2018 draft) distinguishes Problem 2.7 (initial length
  up to the first circle intersection) and 2.41 (length inside the
  disc). https://arxiv.org/html/1809.07200v2
  These are not interchangeable: a curve can return to a disk many
  times after its first exit. A full-disc upper bound implies the
  first-hit bound, not conversely. A full-disc lower bound does not
  automatically imply a first-hit lower bound.

## 514(ii): a positive theorem, not an unspecified open claim

Primary antecedent: J. Lewis, J. Rossi and A. Weitsman, *On the
growth of subharmonic functions along paths*, Ark. Mat. 22 (1984),
109–119, Theorem 1, pp. 109–110. DOI:
https://doi.org/10.1007/BF02384375
Full text:
https://projecteuclid.org/journals/arkiv-for-matematik/volume-22/issue-1-2/On-the-growth-of-subharmonic-functions-along-paths/10.1007/BF02384375.pdf#page=1

If u is subharmonic in the plane and its circle maximum divided by
log r tends to infinity, one path to infinity simultaneously has
u(z)/log|z| → infinity and finite weighted arc length
∫ exp(-εu(z)) |dz| for every ε>0. The paper constructs the path
as a concatenation of finite-length arcs. In its introduction it
credits Huber and Talpur for antecedents and Zhang for the finite-order
entire special case. Wu, *Length of Paths for Subharmonic Functions*,
JLMS 32 (1985), 497–505, Theorem B, quotes the result:
https://doi.org/10.1112/jlms/s2-32.3.497

P. Chojecki, *A note on an Erdős path problem for transcendental
entire functions*, April 2026, Theorem 1 (p. 2) and proof (pp. 4–5),
explicitly applies this theorem to obtain the first-hit length
O(M(r)^ε) for every ε>0 along one superpolynomial path.
https://www.ulam.ai/research/erdos514.pdf
The PDF was inspected, including the theorem and proof of the length
bound. It uses a clipped logarithm max(log|f|,-1) in the extended-real
sense. In Lean, using log(max(1,‖f‖)) is safer at zeros.

**Full-disc strengthening (immediate consequence of LRW).** For every
transcendental entire f there exists one arc-length-parametrized
escaping curve γ such that for each integer n≥0,
|f(γ(t))/γ(t)^n| → ∞, and, for each real ε>0,
\[
 \ell_\gamma(r)=\operatorname{meas}\{t\ge0:|\gamma(t)|<r\}
                 =O(M_f(r)^\varepsilon).
\]
Apply LRW to u(z)=log max(1,|f(z)|); Cauchy's coefficient estimate
gives the required superlogarithmic growth. The locally rectifiable
path has infinite total length because it escapes, and may be
parametrized by arc length (extend constantly for negative times).
The growth limit is unaffected by this reparametrization. For all
large r with M_f(r)≥1, maximum modulus bounds exp(εu) by M_f(r)^ε
at every visit to the disk. Hence, with S_r={t≥0:|γ(t)|<r},
\[
 \ell_\gamma(r)
 =\int_{S_r}1\,dt
 \le M_f(r)^\varepsilon\int_{S_r}e^{-\varepsilon u(\gamma(t))}\,dt
 \le M_f(r)^\varepsilon\int_0^\infty e^{-\varepsilon u(\gamma(t))}\,dt .
\]
This includes later reentries, unlike a first-hit estimate.
Taking ε/2 first also yields little-o of M_f(r)^ε, since M_f(r)
tends to infinity. No assertion of optimality or priority for
this elementary consequence is made.

The proposed upstream statement in PR #8514 explicitly uses the
existing Erdos1115.IsArcLengthParam and lengthInDisc. The new
PathLength.lean formalizes the measure inequality and the reduction
from an explicit WeightedEscapeExistence hypothesis. The classical
path-existence theorem itself is NOT assumed as an axiom or claimed
as a completed Lean proof. A long-term formalization should inspect
LRW Lemma A (Hall-type estimate), Lemma 1 (short subharmonic
superlevel escape), and the iterative construction in section 3.
Mathlib v4.35.0-rc2 has RiemannMapping and bounded variation, but
a filename scan did not find Runge/Mergelyan or subharmonic modules;
specific library gaps need theorem-level investigation.

## 1115: a sharp growth threshold already in the literature

A. A. Gol'dberg and A. È. Eremenko, *On asymptotic curves of entire
functions of finite order*, Mat. Sb. 109(151) (1979), 555–581;
English translation Math. USSR-Sb. 37 (1980), 509–533.
https://doi.org/10.1070/SM1980v037n04ABEH001989
https://www.mathnet.ru/eng/sm2401

The abstract, section 1 Theorem 1 (pp. 510–513), and Theorem 2
(p. 513 and following) were inspected in the English translation.
Theorem 1 supplies, for arbitrary φ(r)→∞, an order-zero entire
function with log M_f(r)=O(φ(r)(log r)^2) and no asymptotic path
of linear length. Theorem 2 extends the counterexample existence
to prescribed orders; this stronger order-specific result is not
needed to prove the existing 1115 statement.

Conversely, Hayman's *Slowly growing integral and subharmonic
functions*, Comment. Math. Helv. 34 (1960), 75–84, is credited
in Hayman–Lingham Problems 2.7 and 2.41 (also Piranian in 2.41)
with existence of an asymptotic straight ray under
log M_f(r)=O((log r)^2). Thus the log-square bound is sharp as
a growth-only sufficient condition for a universal linear-length
guarantee. The original Hayman ray paper was not inspected directly
in this review; the assertion is taken from Hayman–Lingham and
the existing upstream literature account. No claim of an optimal
path length for each individual finite-order f follows.

The closed-disc counterexample in Gol'dberg–Eremenko transfers
to open discs: length_closed(r) ≤ length_open(2r), for r>0.
Hence an O(r) bound on open-disc length would imply one on
closed-disc length. The converse implication follows from
open-disc inclusion in the closed disc. Nonconstant f is required
to exclude the vacuous constant-function case.

Proposed separate upstream branch:
https://github.com/Svyable/formal-conjectures/tree/erdos-1115-path-length-threshold
It states both slow-growth threshold variants without changing the
existing theorem. Creation of the upstream PR was denied by GitHub
permissions; no upstream submission is claimed.

## Alternative constructive target for the original 1115 obstruction

The following is a direct classical proof candidate for order-zero
counterexamples, adapted from the scaled polynomial barrier method
of Gol'dberg–Eremenko, Theorem 1. It does not establish their sharp
log-square envelope for arbitrary φ. Its simpler alternating gates
avoid continuous argument and winding-number formalization. It is
not asserted to be new, nor to have passed independent peer review.

For k≥2 choose k distinct radii 2<r_1<...<r_k<3.
On each circle forbid the complement of a cap, alternating between
the gates Re z≥r_j/2 and Re z≤-r_j/2. To be precise use closed
forbidden arcs Re z≤r_j/2 at odd j and Re z≥-r_j/2 at even j;
avoiding the arcs forces the strict corresponding gate. The compact
set K consisting of the closed unit disk and these finitely many
proper circular arcs has connected complement. Each arc is disjoint
from the other arcs and disk; paths in the complement can pass
around the endpoints. Mergelyan's polynomial approximation theorem
(or polynomial Runge approximation on slightly thickened disjoint
neighborhoods) gives a polynomial P_k with P_k(0)=1 and
|P_k|≤e^{-1} on every forbidden arc. Indeed approximate the
function one on the disk and zero on the arcs to error less than
1/10, then divide by the value at zero. These are classical
approximation inputs, not yet implemented in Lean.

Let R_k be large, and write
\[
 Q_k(z)=Q_{k-1}(z)P_k(z/R_k)^{q_k},\qquad Q_1=1.
\]
The integer q_k is chosen so that
q_k≥ log max(1,M_{Q_{k-1}}(3R_k))+k+2, for instance its ceiling.
Because Q_{k-1} is a fixed polynomial, q_k=O(log R_k) as R_k→∞.
On the new forbidden arcs scaled by R_k we get |Q_k|≤e^{-k-2}.

Choose R_k so large that 3R_{k-1}<R_k and
sup_{|z|≤3R_{k-1}} |P_k(z/R_k)^{q_k}-1|≤2^{-k}.
This is possible because P_k(w)=1+O(w) near zero and
q_k/R_k→0. Consequently the infinite product converges locally
uniformly, by the standard summable-product estimate. Every
later factor is bounded by 1+2^{-j} on the earlier barriers.
Their product is at most exp(∑_{j>k}2^{-j})<e, so the limit f
has |f|≤e^{-k-1}<1/2 on every forbidden arc in the k-th annulus.
Also f(0)=1, so f is nonconstant.

For fixed P_k and δ=1/k there is A_k<∞ with
log^+ |P_k(w)|≤A_k |w|^δ for every complex w.
For |w|≤1 this follows from P_k(0)=1 and the finite polynomial
coefficient bound |P_k(w)-1|≤C_k|w|;
for |w|≥1 use |P_k(w)|≤C'_k |w|^degree and log x=O(x^δ).
Enlarge R_k further to ensure q_k A_k R_k^{-1/k}≤2^{-k}.
For each fixed ε>0, the factors with 1/k≤ε then contribute
at most ∑2^{-k}r^ε to log^+ M_f(r) for r≥1.
The finitely many earlier polynomial factors contribute O(log r).
Thus log^+ M_f(r)=O(r^ε) for every ε>0. Applying this with
ε=a/2 and absorbing constants yields
|f(z)|≤c_a exp(|z|^a) for every a>0: f has order zero.
It cannot be a nonconstant polynomial, because polynomial modulus
diverges uniformly at infinity, whereas f is small on distant arcs.

Every asymptotic path to infinity in modulus eventually avoids all
forbidden arcs, since its modulus under f eventually exceeds one.
Such a path also escapes spatially: bounded points would have
bounded f by compactness. Fix its starting time T after which
|f(γ(t))|>1. For all large k, the point γ(T) is inside radius
2R_k. Choose the first successive encounters after T with the
scaled radii R_k r_j. They occur in order by continuity and
escape; before the first encounter with the largest radius the
path remains within the open disk of radius 3R_k. Consecutive
gate points differ in real part by at least 2R_k (each radius
exceeds 2R_k and each real part has magnitude greater than R_k).
Thus the duration between first and last crossings in arc length
parametrization is at least 2(k-1)R_k. It contributes at least
that much to lengthInDisc(3R_k), so
\[
 \ell_\gamma(3R_k)/(3R_k)\ge 2(k-1)/3\longrightarrow\infty .
\]
This proves failure of every linear bound for every asymptotic
path, using only real-part separation for the geometric step.
It even gives a first-hit obstruction at these outer radii.

The remaining formalization plan:
1. Prove a general geometric gate lemma from ordered crossings,
   arc-length endpoint distance, and measure of a time interval.
   PathLength.lean implements its basic endpoint, duration and
   finite-crossings reductions; CI is the verification gate.
2. Supply ordered first crossings using continuity on [T,∞)
   (or extend the nonnegative-time Lipschitz path constantly).
3. Formalize polynomial approximation on the particular disk/arc
   compact sets, possibly via an elementary dedicated Runge proof.
4. Formalize scale selection and summable-product convergence,
   with order-zero global growth control. This is distinct from
   the previous 514 sector-spike construction, which does not
   force winding or length and has infinite global order.

## Status and publication boundary

514(ii): precise full-disc subpower upper bound is classically
justified; conditional Lean reduction authored, unconditional
weighted-path existence still open as a formalization target.
1115: negative linear-length theorem is classical; the sharp
slow-growth variants are proposed statements, not new formal
proofs. The alternate barrier proof is a classical proof candidate
and its geometric reductions are authored for CI. No new
historical priority, optimality theorem, independent human review,
registry acceptance or upstream merge is claimed. The previously
verified 514(i), (iii) and cardinal results are unaffected.
