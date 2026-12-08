# Function-side thresholds and the Galois–Tukey picture

`Erdos514/TukeyThreshold.lean` completes the comparison-side pair proved in
`DominatingThreshold`/`SectorSpikes` (strong, `= 𝔡`) and `GrowthThreshold`
(weak, `= 𝔟`) with the two function-side numbers.

| Number | Question | Value |
|---|---|---|
| `universalNumber` | fewest comparisons so every transcendental entire `f` has one with quotient `→ ∞` along some path | `𝔡` |
| `weakNumber` | fewest comparisons so every `f` has one with quotient frequently large along some path where `|f| → ∞` | `𝔟` |
| `strongResistNumber` | fewest functions so no single comparison has quotient `→ ∞` for all of them | `𝔟` |
| `weakResistNumber` | fewest functions so no single comparison is even frequently large for all of them | `𝔡` |

`four_thresholds` states all four. Each is proved by the same two coding
maps used for the original result: a function goes to the threshold
sequence of its adaptive comparison, and an integer sequence goes to a
spike function whose radial envelope it is. These are exactly the two
components of Galois–Tukey morphisms between the growth-comparison
relations and eventual domination `≤*` on `ℕ → ℕ`, so the four values are
the norms and dual norms of `(ℕ^ℕ, ℕ^ℕ, ≤*)`. That `𝔟 < 𝔡` is consistent
(for example after adding `ℵ₂` Cohen reals) is a metamathematical fact and
is not formalized.

## Prior art and credit

- The cardinal invariants `𝔟` and `𝔡`, and the transfer of such
  dichotomies along Galois–Tukey connections, are standard: E. K. van
  Douwen, *The integers and topology* (1984); P. Vojtáš, *Generalized
  Galois–Tukey connections between explicit relations on classical objects
  of real analysis* (1993); A. Blass, *Combinatorial cardinal
  characteristics of the continuum*, Handbook of Set Theory (2010).
- The analytic input is classical: Hayman (1960) and Boas for the
  constructions; the spikes are Fox–Wright functions.
- Given the `𝔡` result and its coding maps, the `𝔟` statements are the
  routine dual transfers. No novelty is claimed for them.
