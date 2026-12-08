# Proof map and scope

The direct proof implements the explicit counterexample in Theorem A of the manuscript. It does not invoke the Hayman existence theorem.

| Stage | Declaration / module |
| --- | --- |
| Coefficients and convergence | `coefficient_ge`, `summable_terms`, `differentiable_counterexample` |
| Imaginary-axis bound | `norm_counterexample_axis` |
| Real growth and maximum modulus | `real_growth`, `maxModulus_tendsto`, `peak_lower` |
| Opposite semicircle bounds | `barrier_upper`, `barrier_small` |
| Geometry of every escaping path | `axis_or_semicircle`, `arbitrarily_small_on_path` |
| All positive powers | `counterexample_small_ratio` |
| Algebraic transcendence over ℂ[X] | `transcendental_counterexample` |
| Explicit witness | `directConstruction : DirectConstructionGoal` |
| Original statement | `Erdos514.not_parts_iii` in Solution.lean |

All direct declarations are in the namespace `Erdos514.DirectConstruction` except the public statement wrapper. The construction uses the same integer recurrence as the paper and zero-based indices for summands. The Lean barrier bound uses a finite positive constant for the geometric tail instead of evaluating that sum exactly.

Acceptance gates: pinned Lean/Mathlib build, axiom audit of the witness and the exact negative theorem, and independent Comparator replay against the matching statement in Challenge.lean. Only the standard axioms propext, Classical.choice and Quot.sound are permitted. The source-only Challenge file contains intentional admissions and is not an imported dependency of Solution.lean. Check CI on the revision being assessed; authored proof code alone does not establish successful verification.

The arbitrary-prescribed-comparison extension is implemented in `Erdos514/PrescribedComparison.lean` as `prescribedComparison : PrescribedComparisonGoal`; public wrappers `Erdos514.prescribed_comparison` and `Erdos514.not_exists_universal_comparison` are both checked against independent Challenge statements. The original fixed-power proof remains intact for regression. The quantifier order is distinct; no regularity beyond divergence is imposed on the prescribed function.

Remaining scope: the adaptive version in which a comparison may be chosen after the entire function is addressed separately. The direct construction does not prove Hayman's exact existential theorem, the length-estimate question, or the positive first part of Erdős 514.

Adaptive closure: `Erdos514.adaptive_comparison` in Solution.lean connects the verified selection theorem to the imported, attributed part-(i) theorem. It preserves all superpolynomial comparisons on the selected path. The integrated theorem passed all three kernels in PR #4. The original five public statements remain regression targets. Path length is separate.

Countable closure: PR #5 passed Lean and standard-axiom auditing. `Erdos514/Liminf.lean` provides a direct filter-liminf proof; the new public countable and prescribed liminf statements and menu negation are included in Comparator. All new targets require CI on the exact revision. No claim is made about the separate length question.
