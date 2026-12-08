# Quantifier order in Erdős 514(iii)

- Prescribed comparison: for each divergent Φ fixed before f, there is a transcendental entire f defeating that Φ along every escaping path. The same witness can defeat every power (PR #2).
- Power comparison: even allowing the exponent to depend on f, the universal positive-power assertion is false (already merged and verified).
- Adaptive comparison: if Φ may be chosen after f and a path on which |f| tends to infinity is known, the answer is positive, with Φ nondecreasing, everywhere ≥ 1 and divergent. The classical first-part theorem gives the path. The selection lemma in PR #3 explicitly assumes that path. PR #4 supplies it with the attributed part-(i) formalization.

Selection proof: with A(t) tending to infinity and B bounded above on each compact interval [0,T], define D(t)=sqrt(A(t)). For each u take the infimum of the set containing max(1,u) and every max(1,D(t)) with t≥0 and B(t)≥u. The set is nonempty and bounded below by 1; its infimum is monotone in u. For a given L choose T so D≥L after T, and bound B≤C on [0,T]. If u≥max(L,C+1), every candidate is ≥L, so the infimum tends to infinity. Along t≥0 the infimum is ≤max(1,D(t)), hence eventually A(t)/Φ(B(t))≥sqrt(A(t)), which tends to infinity. Apply with A=|f∘γ| and B=M_f(|γ|); local boundedness follows from continuity and compact disks. No regularity of A or B beyond the stated hypotheses is needed in the abstract selection lemma.

The original question about path length is separate. This note does not assert a new proof of part (i) or a new length bound.

The unconditional adaptive bridge is now implemented in Solution.lean (`Erdos514.adaptive_comparison`) using the Apache-2.0 part-(i) formalization of HongJin HE at pinned revision b932841ff3d80f369a5a9308b6b3e88a78dd37ee. The integrated theorem passed Lean, NanoDa and con-ron in PR #4, run 47587081292, and was merged. See the imported attribution notice.

Intermediate quantifier order: even a countable preassigned family cannot be sufficient. PR #5 gives one witness defeating every member, and passed Lean and standard-axiom auditing. The literal liminf version and explicit negation of a countable menu are now added to Comparator.
