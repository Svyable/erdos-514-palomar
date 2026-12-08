# Prescribed comparison: proof extension

Generalizes the verified power construction by allowing any schedule satisfying the lower recurrence. At stage n the next coefficient is chosen only after the previous coefficient is fixed. The new threshold is (n+1) times the semicircle upper bound, plus one. Divergence of Phi supplies a uniform eventual bound, so neither monotonicity nor continuity is needed.

The same witness retains the power-comparison obstruction. The original proof is preserved as a regression baseline; common geometry and polynomial lemmas are reused.

Acceptance: Lean build, axiom audit and independent Comparator replay of the exact public theorem Erdos514.prescribed_comparison. This is a proof candidate until those gates pass, and a formalization of a known classical result, not a priority claim.

The initial implementation passed the pinned Lean build and axiom audit in [run 47572390774](https://github.com/Svyable/erdos-514/actions/runs/47572390774) at commit 596878605946. All final acceptance gates apply to the actual PR head. The explicit negation of a universal comparison is checked as a separate public theorem.
