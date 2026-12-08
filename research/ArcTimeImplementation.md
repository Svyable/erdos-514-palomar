# Arc-time implementation checkpoint

The objective is the unconditional exact upstream length theorem, not additional cardinal variants.

## Reuse and finite estimates

The checked part-(i) path meets every sufficiently large circle after any fixed time, by the intermediate-value property. Its eventual lower bound on the quotient |f(z)/z^n| yields M_f(r)>=r^n for every sufficiently large r. In particular for b real and eta>0, M_f(exp(eta*s))>=exp(b*s) eventually. This is the inverse-radius estimate needed in ArcTimeEscape.md. We reuse the proved part-(i) result instead of reproving Cauchy coefficient estimates. This is not circular: part (i) was established without quantitative lengths, using Taylor shifts and tracts.

A second independent theorem bounds S(n+1)<=A*S(n)+C*R(n) under R(n)<=K*E(n), E>=1 nondecreasing, by S(n)<=B*Q^n*E(n), for B>=max(1,S(0)) and Q>=max(1,A+C*K). To apply it, choose E(n)=exp(eta*s_n) where s_n=s_0*b^n (b>1), and absorb finitely many early R(n) into K. The bound supplies the scalar growth estimate once exponential domination of n by b^n and index bookkeeping are formalized.

All four declarations are new CI targets, not locally checked. No new axioms or sorry are introduced.

## Analytic dependencies: source and reuse

- Lewis, Rossi, Weitsman, Ark. Mat. 22 (1984), 109–119, [original paper](https://projecteuclid.org/journals/arkiv-for-matematik/volume-22/issue-1-2/On-the-growth-of-subharmonic-functions-along-paths/10.1007/BF02384375.pdf). The proof of Lemma 1 uses conformal mapping, Koebe's quarter theorem, Hall-type estimate, and a radial maximal estimate for H^{1/4}. Do not treat the lemma as already in Mathlib.
- [TauCeti conformal Koebe development](https://taucetiproject.org/docs/TauCeti/Analysis/Complex/Conformal/Koebe.html) and [Mathlib Riemann mapping PR #33505](https://github.com/leanprover-community/mathlib4/pull/33505) are candidates for reuse. Inspect the actual pinned Lean source, dependency revisions, licenses and axiom footprint before porting. Documentation alone is not proof of compatibility with v4.35.0-rc2.
- [girving/ray](https://github.com/girving/ray), in particular Ray/Koebe/Koebe.lean, documents a Lean Koebe quarter theorem. Again, port/replay and attribution are prerequisites.
- Do not import a large external project merely because it mentions conformal maps. Isolate the smallest standard-axiom proof and compare it with the exact pinned Mathlib API; prefer direct reuse over duplicate formalization.

## Next gates, ordered

1. Check the four new theorems in the expanded path-length workflow. Repair elaboration errors if any.
2. Establish scalar asymptotics of the majorant, and the arclength concatenation interface. They can be tested without the short-ascent lemma.
3. Verify the conformal-mapping library candidates at the actual toolchain; prove the local radial-length estimate and high-value radial selection lemma.
4. Prove simple connectivity of sublevel components and assemble short ascent. No unproved global axiom allowed.
5. Discharge TimePowerEscapeExistence; add an exact unconditional upstream length wrapper with the Problem 1115 definitions, and run Comparator with the original five declarations plus the new one.
6. Freeze the verified commit, update Palomar metadata and re-review upstream. Do not certify part (ii) before gate 5.

This branch does not claim the analytic gap is closed. The first-hit versus total-visit distinction is preserved; the downstream time-power certificate controls all visits.
