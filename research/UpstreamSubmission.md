# Formal Conjectures / Palomar submission packet

Updated 2026-12-06. Recommended submission is the exact upstream five-declaration package, not the older generic root comparator. No registry acceptance is claimed.

## Intake settings

- Repository: Svyable/erdos-514
- Commit: full 40-character public Git commit SHA of the final checked snapshot (copy from GitHub's commit page; never truncate a different identifier).
- Project directory: repository root (leave blank).
- Comparator configuration: `comparator-upstream.json`.
- Metadata: `palomar/upstream/formalization.yaml` (the basename must be exactly `formalization.yaml` under current Palomar policy; the older `formalization-upstream.yaml` is not an acceptable explicit metadata path).
- Registry ID: leave blank for a new entry.
- Authorization: the responsible human maintainer must declare their actual relationship and authenticate, then retain the private status-page link and decide whether to register after review.

[Submit](https://submit.palomar-registry.org/) · [Submission instructions](https://palomar-registry.org/how-to-submit) · [Policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

## Exact proof coverage

Upstream [PR #8514](https://github.com/google-deepmind/formal-conjectures/pull/8514), source revision [a125f689](https://github.com/Svyable/formal-conjectures/blob/a125f689b28de198351ef92c3b3926dd98f3dfb3/FormalConjectures/ErdosProblems/514.lean).

The Mathlib-only `UpstreamChallenge.lean` states and defines the following targets; `UpstreamSolution.lean` proves them, with the original definitions compared by Comparator.

| Declaration | Proof |
| --- | --- |
| Erdos514.erdos_514.parts.i | Boas, via attributed HongJin HE development and algebraic-transcendence bridge |
| Erdos514.erdos_514.variants.hayman | Explicit localized radial envelope, giving the infinite-order variant |
| Erdos514.erdos_514.parts.iii | Unconditional alternating-exponential counterexample |
| Erdos514.erdos_514.variants.fixed_comparison | Counterexample for each fixed divergent comparison |
| Erdos514.erdos_514.variants.cardinal_threshold | Exact dominating-number classification; extension, not an original Erdős question |

All five exact-name wrappers and six definitions were replayed on the author-side CI: [main run 47664029541](https://github.com/Svyable/erdos-514/actions/runs/47664029541). All eleven reported workflows for that main revision passed. The new submission snapshot must pass the same gates. No independent human referee or Palomar acceptance is claimed.

The length variant of part (ii) is NOT one of the five targets. The [nine-declaration audit](https://github.com/Svyable/erdos-514/actions/runs/47664029642) includes the conditional full-disc big-O and little-o reductions; unconditional LRW weighted escape existence remains a formalization obligation. The new modulus-only length-envelope classifications are research arguments, not certified theorems, and excluded from this submission. The full original Hayman theorem is stronger than the exact radial-envelope consequence proved here.

## Replay

    lake exe cache get
    lake build UpstreamSolution
    lake env lean research/UpstreamAudit.lean
    bash scripts/verify-comparator.sh comparator-upstream.json

The toolchain is v4.35.0-rc2 and the committed manifest pins Mathlib and dependencies. The root Apache-2.0 LICENSE applies to the repository; the imported proof notices and provenance must be retained. The approved axiom list is propext, Quot.sound and Classical.choice only. Challenge proof holes are intentional and cannot enter the solution export.

## Before updating the upstream attribute

The [maintainer review](https://github.com/google-deepmind/formal-conjectures/pull/8514#pullrequestreview-6200843973) explicitly requests keeping the Palomar linter enabled and deferring formal_proof until registration if necessary. The currently inspected upstream source already contains no override and no formal_proof attribute. Keep it that way until a registered entry covers the exact declaration. After registration, use the registry's actual entry URL for each of the five matched targets, not for the conditional part (ii) length variant. Re-run upstream lint/build and request re-review. Check CLA status separately; the user must complete any personal CLA requirement. The original PR may be split if maintainers prefer keeping the cardinal extension separate.

## Limitations of this preparation

The connected GitHub interface returned 64-character identifiers for some revisions of this repository, whereas Palomar's documented intake requires 40-character public Git SHAs. Verify the actual full public revision in the GitHub UI or a local clone (git rev-parse HEAD after checkout); do not shorten an unverified identifier to manufacture a SHA. This packet is preparation only, not an intake or registration success.
