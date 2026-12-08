# Erdős Problem 514(iii)

Direct alternating-exponential counterexamples for the power and prescribed divergent comparison readings of Erdős 514(iii). The negative power and arbitrary-prescribed-comparison theorems are independently verified and merged. The unconditional adaptive positive theorem is independently verified and merged. The countable-family obstruction is Lean/axiom-verified and merged. The unconditional cardinal classification and small-menu strengthening are also Lean/axiom-verified and merged in PR #11, with independent cardinal replay passed (see Cardinal classification below).

## Results and verification status

| Result | Status |
| --- | --- |
| No fast path under Hayman's growth hypotheses | Lean proof imported from the supplied Palomar project; previously reported kernel/Comparator checked |
| Negative answer conditional on existence of a Hayman function | Lean proof imported |
| One explicit entire function defeating every positive power of the maximum modulus | Lean-verified: `Erdos514.DirectConstruction.directConstruction` |
| Unconditional negative answer in the exact upstream power-comparison formulation | Lean and independent kernels verified in [PR #1](https://github.com/Svyable/erdos-514/pull/1) and [run 47538807126](https://github.com/Svyable/erdos-514/actions/runs/47538807126) |
| Counterexample for each prescribed divergent comparison function (same witness defeats all powers) | `Erdos514.prescribed_comparison`; initial Lean build and axiom audit [passed](https://github.com/Svyable/erdos-514/actions/runs/47572390774); independent replay [passed](https://github.com/Svyable/erdos-514/actions/runs/47572877434) |
| No universal divergent comparison function | `Erdos514.not_exists_universal_comparison`; independently verified in [PR #2](https://github.com/Svyable/erdos-514/pull/2) |
| Adaptive comparison given an escaping path with diverging modulus | Lean/axiom-verified in [PR #3](https://github.com/Svyable/erdos-514/pull/3) |
| Adaptive comparison for every transcendental entire function, on a superpolynomial path | `Erdos514.adaptive_comparison`; independently verified in [PR #4](https://github.com/Svyable/erdos-514/pull/4) and [run 47587081292](https://github.com/Svyable/erdos-514/actions/runs/47587081292) |

The classical result asserts that there is a single entire function \(f\), algebraically transcendental over \(\mathbb C[z]\), such that for every \(\varepsilon>0\) and every continuous path \(\gamma\) with \(|\gamma(t)|\to\infty\),

$$
\liminf_{t\to\infty}\frac{|f(\gamma(t))|}{M_f(|\gamma(t)|)^\varepsilon}=0,\qquad
M_f(r)=\max_{|z|=r}|f(z)|.
$$

The proof constructs \(f(z)=\sum_{n\ge1}\exp(\lambda_n((-1)^{n+1}z-n-1/2))\), where \(\lambda_0=0\) and \(\lambda_n=2n(n+1)(\lambda_{n-1}+n)\). Alternating semicircle bounds and a bounded imaginary axis obstruct every escaping path. For arbitrary prescribed \(\Phi\to+\infty\), choose the coefficients recursively to also defeat \(\Phi(M_f)\). The function may depend on \(\Phi\).

## Repository

- [Manuscript (LaTeX)](paper/erdos514.tex): self-contained proof, precise quantifiers, provenance and limitations.
- [Defs](Erdos514/Defs.lean): definitions ported from Formal Conjectures.
- [FastPath](Erdos514/FastPath.lean): original Hayman-based proofs.
- [Challenge](Challenge.lean) and [Solution](Solution.lean): matching Comparator statements and proofs. Challenge is intentionally a statement-only harness; it is not a proof artifact.
- [DirectConstruction](Erdos514/DirectConstruction.lean): explicit series and precise witness proposition.
- [Foundations](Erdos514/Foundations.lean): coefficient bounds, summability, entire limit and imaginary-axis bound.
- [Bounds](Erdos514/Bounds.lean): real growth, maximum modulus, alternating semicircle estimates.
- [PathBarrier](Erdos514/PathBarrier.lean) and [SmallRatio](Erdos514/SmallRatio.lean): geometric argument and arbitrarily late small ratios.
- [Transcendence](Erdos514/Transcendence.lean): algebraic transcendence, full witness, unconditional negative answer.
- [PrescribedComparison](Erdos514/PrescribedComparison.lean): generalized coefficient schedule, uniform eventual comparison thresholds and the arbitrary-comparison witness.
- [Direct proof entry point](DirectProof.lean) and [axiom audit](research/DirectAudit.lean).
- [Proof map and remaining scope](research/ROADMAP.md).
- [Comparator configuration](comparator.json): matches the original reduction statements, unconditional power negative answer, prescribed comparison, explicit negation of a universal comparison, the adaptive positive theorem, exact liminf statements, and countable-menu negation.

## Reproduce

Install [elan](https://github.com/leanprover/elan) and use the pinned toolchain and Mathlib manifest. From the repository root:

    lake exe cache get
    lake build
    lake env lean research/DirectAudit.lean
    lake env lean research/Audit.lean
    bash scripts/verify-comparator.sh

Comparator requires its bundled executables and bubblewrap on a supported system. Compile the paper with a standard TeX Live installation:

    cd paper
    pdflatex -halt-on-error -interaction=nonstopmode erdos514.tex
    pdflatex -halt-on-error -interaction=nonstopmode erdos514.tex

Verification evidence is the [CI run](https://github.com/Svyable/erdos-514/actions) for the exact revision being inspected. A proof is certified only after the Lean build and axiom audits pass; the Comparator job separately checks statement fidelity and replays the exported proofs with the toolchain's NanoDa and con-ron kernels. The intentionally admitted challenge declarations are not imported by the solution. The direct witness proof has no Hayman existence hypothesis. No registry submission or institutional endorsement is implied.

## Provenance and scope

- [Erdős Problem 514](https://www.erdosproblems.com/514) and its [discussion](https://www.erdosproblems.com/forum/thread/514).
- W. K. Hayman, *On the growth of integral functions on asymptotic paths*, J. Indian Math. Soc. (N.S.) 24 (1960), 251–264.
- Hayman and Lingham, [Research problems in function theory](https://arxiv.org/abs/1809.07200), Problem 2.6.
- [Yuta Oriike's alternating-exponential note](https://github.com/yuta0x89/ErdosProblems/blob/main/notes/514/erdos_514_third_question_forum_note.tex), with revised historical attribution to Hayman's Theorem 2 in the [May 10, 2026 discussion](https://www.erdosproblems.com/forum/user/YutaOriike). The mathematical construction is adapted with fixed radii, an explicit recurrence, uniform eventual thresholds (no monotonicity assumption), and a proof of algebraic transcendence over C[z]. No external Lean source was copied for the direct negative construction. The positive adaptive proof separately imports the attributed part-(i) formalization.
- [Formal Conjectures PR #8514](https://github.com/google-deepmind/formal-conjectures/pull/8514), from which the original formalization was ported via the supplied Palomar bundle.

No novelty, external endorsement, or registry acceptance is claimed. The adaptive reading uses the attributed part-(i) formalization; path length (part ii) is separate. The original alternating-exponential construction does not prove Hayman's exact existence statement; the later localized Laplace construction proves the discrete radial-envelope property used in the cardinal classification.

Maintainer: Sven Hardy Benson. Research and formalization developed with AI assistance (Claude and ChatGPT). Apache-2.0; original definitions and ported proof credit the Formal Conjectures authors. Independent project, not affiliated with Google DeepMind or the Lean FRO.

## Adaptive comparison (positive quantifier order)

If the divergent comparison can depend on the entire function, the answer is positive. The [selection lemma](Erdos514/AdaptiveComparison.lean) is Lean/axiom verified in PR #3. The unconditional `Erdos514.adaptive_comparison` combines it with [HongJin HE's imported part-(i) proof](Erdos514/ImportedPartI/NOTICE.md), retaining superpolynomial growth on the same path; the exact theorem passed Lean, NanoDa and con-ron. The imported proof is attributed, not claimed as original work. The distinct path-length question is not settled by this construction.

## Countable comparison families and exact lower limits

One witness defeats every member of any preassigned countable family of divergent comparisons, even if the index is chosen after f. The [countable theorem](Erdos514/CountableComparison.lean) passed Lean and its axiom audit in [PR #5](https://github.com/Svyable/erdos-514/pull/5). The public `countable_comparison_liminf`, `prescribed_comparison_liminf` and `not_exists_countable_comparison_menu` are additional exact Comparator targets, subject to current CI. The real-valued liminf bridge proves eventual nonnegativity and arbitrarily late smallness, rather than relying on a notational substitution.

## Dedication and structured proof

Dedicated to Leslie Lamport and Paul Erdős, for the discipline of proof and the inexhaustibility of mathematical questions. This dedication is an expression of respect, not an attribution of authorship or endorsement. The manuscript now includes the cardinal classification in a numbered dependency-oriented proof, alongside the original 514(iii) results. The separate `CardinalChallenge.lean` and `CardinalSolution.lean` specify the unconditional radial envelope and cardinal equality; `comparator-cardinal.json` is their independent replay configuration. `Erdos514/SmallMenu.lean` strengthens the lower bound: for any menu with fewer members than the dominating number, one transcendental entire function has quotients with lower limit zero for every member on every escaping path (`small_menu_liminf`). It also proves that the dominating number is uncountable and at most the continuum, so `ℵ₀ < universalNumber ≤ 𝔠`, and that the feasible sizes agree with no hypothesis. The needed radial-envelope property is proved directly in `SectorSpikes`, without assuming Hayman's theorem. Certification is determined by CI for the exact revision. See the repository provenance notices for the imported part-(i) proof and earlier mathematical sources.


## Cardinal classification (Lean-verified)

The minimum cardinality of a universal menu of divergent comparison
functions is the dominating number of the continuum:

$$
\aleph_0 < \mathfrak u_{514} = \mathfrak d \le 2^{\aleph_0}.
$$

The unconditional Lean theorem is
[SectorSpikes.exact_threshold_unconditional](Erdos514/SectorSpikes.lean).
The explicit Laplace construction discharges the radial-envelope hypothesis
rather than postulating Hayman's existence theorem.
[SmallMenu.lean](Erdos514/SmallMenu.lean) strengthens the lower bound:
for every family indexed by a type of cardinality below \(\mathfrak d\),
one entire transcendental function defeats every comparison on every
escaping path. The existing theorem expresses arbitrarily late small
values; the public cardinal wrapper additionally expresses the literal
real-valued filter lower limit.

Evidence: commit [069a4e3](https://github.com/Svyable/erdos-514/commit/069a4e3a817ee604e44279036393c9921a993d6b2078b2489533e754ac871517),
[16-declaration Laplace and six-declaration SmallMenu axiom audit](https://github.com/Svyable/erdos-514/actions/runs/47646822835),
and [cardinal minimum audit](https://github.com/Svyable/erdos-514/actions/runs/47646822808)
passed. Only propext, Classical.choice, Quot.sound were reported.
PR #11 was merged. The [first independent cardinal replay](https://github.com/Svyable/erdos-514/actions/runs/47646822864)
failed at exported statement matching, after successful compilation.
The revised challenge and solution use shared proof-free proposition
definitions and list each definition as a Comparator target. The
[revised independent cardinal replay](https://github.com/Svyable/erdos-514/actions/runs/47647820285)
passed, and the replay remains green on current `main`
([run 47707232354](https://github.com/Svyable/erdos-514/actions/runs/47707232354)
at `0dd0fb7`).

Reproduce the cardinal results, in addition to the original checks:

    lake build Erdos514.SmallMenu CardinalSolution
    lake env lean research/LaplaceAudit.lean
    lake env lean research/SmallMenuAudit.lean
    lake env lean research/CardinalPublicationAudit.lean
    bash scripts/verify-comparator.sh comparator-cardinal.json

No mathematical priority or registry acceptance is claimed.


## Formal Conjectures integration

See [the upstream proof package](research/UpstreamSubmission.md) for exact declaration-name replay and registry submission preparation. The long proofs remain in this repository; a Palomar registry entry has not yet been claimed.
