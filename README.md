# The dominating number and universal growth comparisons for entire functions

Sven Hardy Benson, with material AI assistance from Claude and ChatGPT.

This is the dedicated Palomar publication of the exact cardinal classification and simultaneous small-menu obstruction, extending Erdős Problem 514(iii). It contains the substantive proof development, not merely a wrapper. The minimum cardinality of a universal family of divergent comparison functions equals the dominating number of the continuum.

- [Manuscript](paper/dominating-number-menu.tex)
- [Priority and provenance review](research/PriorityRefereeReview.md)
- [Attribution and registry metadata](palomar/cardinal/formalization.yaml)
- [Comparator configuration](comparator-cardinal-registry.json)

## Scope and reproducibility

The parent SHA-1 export ef7c9d8a1409fbe2ce10ced1a113448da1576b6f is preserved in this repository. This submission retains all 43 Lean files in the local transitive import closure of CardinalRegistryChallenge and CardinalSolution, with their contents and file modes unchanged. It retains the original toolchain, manifest, license, imported proof notice and selected research documentation. Unrelated path-length research, including the non-module Riemann mapping port and its audit, is excluded from this submission and remains in the original [research repository](https://github.com/Svyable/erdos-514). The Lake targets are narrowed to those retained. Only one Comparator configuration remains. No theorem or proof is rewritten and no check is disabled.

Run:

    lake exe cache get
    lake build CardinalSolution
    bash scripts/verify-comparator.sh comparator-cardinal-registry.json

Earlier exact statement replay: https://github.com/Svyable/erdos-514/actions/runs/48022882446. Independent Lean, NanoDa and con-ron kernel acceptance at the parent proof source is documented there. A fresh replay of this scoped revision is required before registration. No historical priority, human peer review or registry acceptance is claimed.

Apache-2.0. See the metadata and imported part-(i) NOTICE for credit to Boas, Hayman, Oriike, HongJin HE, Blass, Formal Conjectures authors and Mathlib. The classical fixed-comparison result is not claimed as new.
