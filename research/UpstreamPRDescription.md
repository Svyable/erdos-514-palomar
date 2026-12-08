## Revised description for Formal Conjectures PR #8514

The upstream connector denied permission to edit the PR body. The responsible maintainer may copy the following text into the description.

---

Adds Erdős Problem 514 with the following precise readings and provenance.

| Declaration | Status |
| --- | --- |
| `erdos_514.parts.i` | Classical positive answer (Boas); external Lean proof by HongJin HE, with the non-polynomial/transcendence bridge. |
| `erdos_514.variants.hayman` | Classical infinite-order/finite-order-on-asymptotic-paths consequence; exact external Lean proof via an explicit radial envelope. |
| `erdos_514.parts.iii` | Classical negative answer, even allowing the exponent to depend on the entire function; unconditional external Lean proof. |
| `erdos_514.variants.fixed_comparison` | Negative answer for an arbitrary divergent comparison fixed before the entire function; external Lean proof. |
| `erdos_514.variants.cardinal_threshold` | Extension (not part of Erdős's original question): the minimum universal-menu size equals the dominating number; external Lean proof. |
| `erdos_514.variants.length_bound` | Precise classical positive reading of (ii), following Lewis–Rossi–Weitsman (1984) and Chojecki (2026); unconditional weighted-path existence is not yet formalized. |

The [exact-name external replay](https://github.com/Svyable/erdos-514/actions/runs/47664029541) checks the first five declarations and six definitions using Lean, NanoDa and con-ron, with a standard-axiom audit. The [separate path-length audit](https://github.com/Svyable/erdos-514/actions/runs/47664029642) checks the conditional big-O and little-o reductions for part (ii), not its unconditional existence theorem.

In response to the maintainer's review, the Palomar linter override and the unregistered `formal_proof` attribute are removed from the current source. Pinned external references remain in the docstrings. Registry URLs will be added only after a genuine entry is available and only for the declarations it covers. The cardinal extension can be separated if preferred by maintainers. No registry acceptance or new historical priority is claimed.

The tests exercise the definitions, the exponential example, polynomial exclusion, and the part-(i) bridge. The upstream PR still requires its own checks and maintainer review.
