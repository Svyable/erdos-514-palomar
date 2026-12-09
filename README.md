# Four cardinal thresholds for escaping-path growth

Sven Hardy Benson, with material AI assistance from Claude and ChatGPT.

A comparison is a function Φ tending to positive infinity. Given a transcendental
entire function f, a successful path compares |f(z)| with Φ(M_f(|z|)).
Sustained success means their quotient tends to infinity. Intermittent success
means the quotient is unbounded arbitrarily late on a single escaping path,
and additionally |f| must tend to infinity along that path. These are different:
dropping the latter condition allows paths to visit successively farther
maximum-modulus points without keeping |f| large between visits.

| Families | Sustained success | Intermittent success |
| --- | --- | --- |
| Menus: each entire function can choose a comparison and path | 𝔡 | 𝔟 |
| Resistant families: each comparison is defeated by some member, for all paths | 𝔟 | 𝔡 |

These four numbers are the minima. The selected theorems identify the full
sets of feasible sizes with those for dominating and unbounded families in
Baire space. The quantifier order fixes each indexed family before the
adversarial choice; repetition of indexed family members is permitted.

## Scope and replay

This snapshot takes byte-identical Lean sources and pins from
[Svyable/erdos-514 PR #92](https://github.com/Svyable/erdos-514/pull/92) at
`508aa744ab2399aeff1ea0aa41487b32efb50272ef968d297a6271aa4d1a6728`.
It contains the substantive Lean proof, not an external wrapper. The one
Comparator config selects five theorems and 22 definitions. It does not
select the path-length theorem or claim to solve a new question of Erdős.
The [earlier registered entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000076&version=1)
covers the sustained-menu minimum and two obstructions, not this full matrix.

    lake build Erdos514.TukeyThreshold ThresholdSpectrumChallenge
    lake env lean research/ThresholdSpectrumAudit.lean
    bash scripts/verify-comparator.sh comparator.json

The last command requires the external checkers available in Comparator CI.
[Independent replay of the pinned research source](https://github.com/Svyable/erdos-514/actions/runs/48142157970)
passed. See the metadata and imported notices for sources, attribution, and AI
assistance. No claim of historical priority or independent human review.
