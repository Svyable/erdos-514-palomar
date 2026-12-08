# Formalization plan: holomorphic Hall estimate for Erdős 514(ii)

Source: `research/HolomorphicHall.md` (merged in PR #34, written proof
proposal, not yet kernel checked). This plan decomposes that proof into
ordered Lean lemmas. It is a scaffold only: no theorem here is claimed
proved, no axiom is introduced, and nothing in this file changes the
Comparator or Palomar metadata. Do not substitute an axiom for the Hall
estimate (per HolomorphicHall.md §7).

Conventions for all lemmas below:

- Work with strict modulus events `|g z| < B * Real.exp (-L)` and
  extended nonnegative quantities. Never use `Real.log 0` (junk value)
  for the deficit at a zero; `log (B / |g z|)` is only formed where
  `g z ≠ 0`, or replaced by the equivalent strict inequality.
- `𝔻` = unit disk `Metric.ball (0 : ℂ) 1`. Angles `θ : ℝ`, points
  `r • Complex.exp (θ * Complex.I)` with `0 ≤ r < 1`.
- Angular length = `MeasureTheory.Measure` on `ℝ` restricted to a
  `2π`-window, or `Circle` Haar measure; pick one at L0 and keep it.
- Constants `C₁ … C₈` are absolute (independent of `g, B, L, j` and of
  the number/positions of zeros). Track them explicitly; do not hide
  dependence on `v₀`.

## Dependency order

```
L0 setup/measurability
 └─ L1 truncation radii
     └─ L2 finite Blaschke factorization
         ├─ L3 Poisson representation for H
         └─ L4 Green decomposition + center identity
             ├─ L5 Green kernel identity
             ├─ L6 inner-zero majorant ──┐
             ├─ L7 outer-zero split ─────┤
             └─ L8 Poisson kernel bound ─┤
                                         ├─ L9 dyadic bound ∫Pₓdν ≤ C₆Mν
                                         │   └─ L10 triple-arc weak type
                                         └─ L11 combine + Markov
                                             └─ L12 remove truncation
                                                 └─ L13 good-ray corollary
                                                     └─ L14 short-ascent application
L15 sublevel topology (independent; feeds Riemann-map input to L14)
```

## L0 — Extended deficit, bad set, measurability

**Statement (Lean-like).** For `g : ℂ → ℂ` continuous on `𝔻`, `B L : ℝ`,
`0 < B`, `0 < L`, define
`Bad g B L : Set ℝ := {θ | ∃ r ∈ Set.Ico 0 1, ‖g (r • exp (θ*I))‖ < B * exp (-L)}`.
Then `Bad g B L` is measurable, and equals the same set with `r` ranging
over `ℚ ∩ [0,1)` (rational radial times).

**Mathlib deps.** `MeasureTheory` measurability of countable unions;
continuity of `θ ↦ ‖g (r • exp (θ*I))‖` for fixed `r`
(`Complex.continuous_exp`, `Continuous.norm`); density of `ℚ`.
**Difficulty.** Easy–Medium. **Missing.** Choice of angular measure
(`ℝ` window vs `Circle`); keep `d_circle` (circular distance in
`[0, π]`) as a custom definition from here on.

## L1 — Truncation radii with no boundary zero

**Statement.** If `g` is holomorphic and nonzero somewhere on `𝔻`
(`DifferentiableOn ℂ g 𝔻`, `∃ z ∈ 𝔻, g z ≠ 0`, `g 0 ≠ 0`), then there
exists a strictly monotone `t : ℕ → ℝ` with `t j ∈ (0,1)`,
`t j → 1`, and `∀ j θ, g (t j • exp (θ*I)) ≠ 0`. Each
`gⱼ z := g (t j * z)` is holomorphic on a neighborhood of the closed
disk and has finitely many zeros in `𝔻`, none at `0`.

**Mathlib deps.** Identity theorem / discreteness of zeros of analytic
functions (`AnalyticOn`, `AnalyticAt.eventually_ne` style results —
verify exact names); finiteness of zeros on compacta away from
accumulation; `DifferentiableOn.comp` with scaling.
**Difficulty.** Medium. **Missing.** A packaged "finitely many zeros in
closed disk" lemma may need assembly from discreteness + compactness.

## L2 — Finite Blaschke factorization

**Statement.** For `gⱼ` as in L1 with zeros `a₁,…,a_N` (with
multiplicity) in `𝔻`, let
`Bⱼ z := ∏ k, (z - aₖ) / (1 - conj aₖ * z)`. Then there exists `hⱼ`
holomorphic and zero-free on a neighborhood of the closed disk with
`gⱼ = hⱼ * Bⱼ` there, and `‖hⱼ z‖ = ‖gⱼ z‖` for `‖z‖ = 1` (hence
`‖hⱼ‖ ≤ B` on the circle whenever `‖gⱼ‖ ≤ B`).

**Mathlib deps.** `DifferentiableOn.div` + removable singularities
(`DifferentiableOn` extension across isolated zeros — verify API);
`Complex.normSq`, `‖(z-a)/(1-conj a * z)‖ = 1` on `‖z‖=1` by direct
algebra (`Complex.norm_div`, `Complex.normSq`).
**Difficulty.** Hard (no Blaschke API expected in Mathlib; build the
finite product by hand). **Missing.** Removable-singularity packaging
for a finite product; multiplicity bookkeeping (`Finset` vs `Multiset`
of zeros).

**Update (2026-12-07, PR #42).** L2 is proved: `exists_blaschke_factorization`
in `research/HallBlaschkeFactorization.lean` (axiom-clean, no `sorry`).
No custom removable-singularity packaging was needed after all —
Mathlib's extended canonical decomposition (`ECanonicalDecomp`) closes
the gap directly, with the divisor as the multiplicity bookkeeping.
Two corrections to the statement above: a boundary-nonvanishing
hypothesis is required (a zero on the circle cannot be captured by an
interior Blaschke product; discharged by the L1 good radii), and the
zero-free factor is analytic on the closed disk, not on a prescribed
larger ball. Norm transfer on the circle (`‖h z‖ = ‖g z‖`) is
`norm_eq_on_circle_of_blaschke_factorization` in
`research/HallL1L2L3.lean`. The L1+L2+L4 assembly at good radii is
`hall_assembly_good_radius` in the same file: factorization +
circle norm transfer + logarithmic center identity for the Blaschke
factor + canonical-side center budget (`exists_hall_center_budget`).

**Update (2026-12-07, Hall identification + estimate).** The
identification `‖h 0‖ = ‖h' 0‖` between the Blaschke factor and the
canonical factor is now PROVED — and not by comparing zero sets.
`norm_at_zero_eq_of_circle_norm_eq` in
`research/HallL1L2L3.lean` uses the mean-value shortcut: the two
zero-free factors have the same modulus on the unit circle, so their
harmonic log-moduli have the same circle average, hence the same
value at `0` (`HarmonicOnNhd.circleAverage_eq` +
`circleAverage_congr_sphere`). The divisor-support route is
abandoned. Even better, the center budget needs no canonical factor
at all: `log_norm_center_nonneg_of_circle_bound` proves
`0 ≤ log (B / ‖h 0‖)` — hence `0 ≤ deficit B h 0` — directly from
`h` alone, since `log (B / ‖h‖)` is nonnegative on the circle and
its center value is its circle average. The assembly
`hall_assembly_good_radius` now carries both new conjuncts, i.e. the
assembled Hall estimate at good radii: factorization + circle norm
transfer + center identity + center budget on the Blaschke side.

## L3 — Poisson representation for the harmonic term

**Statement.** With `hⱼ` from L2, `H z := Real.log (B / ‖hⱼ z‖)` is
harmonic on the closed disk, `0 ≤ H` there, and for `‖z‖ < 1`,
`H z = ∫ φ in (0)..2π, poissonKernel z φ * H (exp (φ*I)) / (2π)`
for the standard Poisson kernel. In particular the representing
measure `ν_H` (boundary values against `dφ/(2π)`) is nonnegative with
total mass `H 0`.

**Mathlib deps.** Harmonic functions and Poisson integral — check what
Mathlib provides (`Mathlib.Analysis.Complex.Harmonic`,
`Complex.Poisson`? names to verify; this is the likeliest gap).
Fallback: prove the needed special case from `log ‖h‖` harmonicity for
zero-free holomorphic `h` (local holomorphic logarithm / conjugate
harmonic function) + mean-value property.
**Difficulty.** Hard. **Missing.** Possibly the Poisson representation
itself; budget a standalone sub-lemma. Do not assume a general
subharmonic Riesz decomposition (explicitly eliminated by the written
proof).

## L4 — Green decomposition and center identity

**Statement.** For `z ∈ 𝔻` with `gⱼ z ≠ 0`,
`log (B/‖gⱼ z‖) = H z + ∑ a in zeros, G z a` where
`G z a := Real.log ‖(1 - conj a * z)/(z - a)‖ ≥ 0`; and at the center,
`v₀ := log (B/‖g 0‖) = H 0 + ∑ a, log (1/‖a‖)`.

**Mathlib deps.** `Real.log_div`, `Real.log_prod` (needs positivity),
finite sums (`Finset.sum`); `G ≥ 0` from `‖1 - conj a * z‖ ≥ ‖z - a‖`
for `‖z‖,‖a‖ < 1` (direct `Complex.normSq` algebra).
**Difficulty.** Medium. **Missing.** None conceptual; care with
`log` of products at zeros (restrict to `gⱼ z ≠ 0`, extend by the
strict-inequality formulation).

## L5 — Green kernel exact identity

**Statement.** For `z = r•exp(θI)`, `a = q•exp(φI)`, `0 ≤ r,q < 1`,
`d = d_circle θ φ`:
`G z a = (1/2) * log (1 + (1-r²)(1-q²)/‖z-a‖²)` and
`‖z-a‖² = (1-r)² + (1-q)² - 2(1-r)(1-q) + 2rq(1-cos d)` in the
`(x-y)² + 2rq(1-cos d)` form with `x=1-r, y=1-q`.

**Mathlib deps.** Pure real/complex algebra: `Complex.normSq`,
`Complex.normSq_sub`, `Real.cos` identities; `Real.log` algebra.
**Difficulty.** Easy–Medium (standalone real inequality; formalize
first as a warm-up). **Missing.** Definition/lemmas for `d_circle`
(periodicity, `1 - cos d ≥ 2d²/π²` style bounds).

## L6 — Inner zeros: integrable angular majorant

**Statement.** If `0 < q ≤ 1/2` then for all `r ≥ 0`,
`‖r•exp(θI) - a‖ ≥ q*d/π`; hence (for `d > 0`)
`sup_r G ≤ log (2π/(q*d))`, and the angular integral of the majorant
is `≤ C₁ * log (1/q)`. Summing: `J_inner` with `∫ J_inner ≤ C₁*v₀`.

**Mathlib deps.** Geometry: distance from point to ray
(`‖·‖` lower bounds, `Real.sin` estimate `sin d ≥ 2d/π` on `[0,π/2]`);
`MeasureTheory.lintegral` of `log (c/d)` (explicit antiderivative /
`intervalIntegral`); `Finset.sum` of integrals (`lintegral_finset_sum`).
**Difficulty.** Medium. **Missing.** The `d=0` singularity must be
handled as an extended (`ℝ≥0∞`) integral, not `Real.log 0`.

## L7 — Outer zeros: regular/singular split

**Statement.** If `q > 1/2`, `y = 1-q`, `x = 1-r`, then for all `r`,
`G ≤ C₂ * y * Pₓ(d) + K_y(d)` where `Pₓ(d) = x/(x²+d²)` and
`K_y(d) = (1/2)*log (1 + 16π²y²/d²)` (with `K_y(0)=+∞` extended), and
`∫ K_y ≤ C₃*y`. Summing: `J_outer` with `∫ J_outer ≤ C₃*v₀`
(using `y ≤ log (1/q)`).

**Mathlib deps.** L5 identity + `Real.log_one_add_le` (`log(1+t) ≤ t`);
case split `y ∉ [x/2,2x]` vs `d ≥ x/2` vs comparable case; integral of
`K_y` by substitution `d = y*u` (`intervalIntegral` scaling, bounds
`log(1+c/u²) ≤ log(1+c)+2log(1/u)` for `u≤1`, `≤ c/u²` for `u≥1`).
**Difficulty.** Medium–Hard (most casework in the proof).
**Missing.** Uniform constant bookkeeping; `r < 1/4` subcase
(`G ≤ 16y`) folded into `C₂` term.

## L8 — Poisson kernel bound

**Statement.** `H (r•exp(θI)) ≤ C₄ * ∫ φ, Pₓ(d_circle θ φ) ∂ν_H(φ)`
with `x = 1-r`, where `ν_H` is from L3 (mass `H 0 ≤ v₀`).

**Mathlib deps.** L3 representation + pointwise Poisson-kernel
estimate (`1 - 2r cos d + r² = x² + 2r(1-cos d)`, `1-r² ≤ 2x` for
`r ≥ 1/4`; uniform bounds for `r < 1/4`); monotonicity of `lintegral`.
**Difficulty.** Medium (given L3). **Missing.** None beyond L3.

## L9 — Dyadic shell bound by the centered maximal density

**Statement.** Let `ν` be a finite positive measure on the circle
(`ν = ν_H + ∑ outer (1-‖a‖)•δ_{arg a}`, mass `≤ v₀`) and
`Mν θ := ⨆ h ∈ (0,π], ν (I θ h)/h` (`I` = open arc radius `h`, full
circle at `h=π`). Then for all `x ∈ (0,1]`,
`∫ φ, Pₓ(d_circle θ φ) ∂ν(φ) ≤ C₆ * Mν θ`.

**Mathlib deps.** Dyadic decomposition `d < x`, `2^(k-1)x ≤ d < 2^k x`;
`lintegral` over shells; geometric series (`tsum`/`Finset.sum` bounds).
No Hardy-space theorem needed (by design).
**Difficulty.** Medium–Hard. **Missing.** Circle-arc measure API
(`I θ h` as a set, measurability, `ν (I θ h) ≤ Mν θ * min (2^k x) π`).

## L10 — Centered maximal weak-type estimate (triple arcs)

**Statement.** For `λ > 0`,
`angularLength {θ | Mν θ > λ} ≤ 6 * ν(circle) / λ`.

**Mathlib deps.** Greedy Vitali-style selection on the circle:
finite subcover of compacta, decreasing-radius greedy choice, triple-arc
containment, disjointness sum; inner regularity of angular length.
Check Mathlib Vitali covering (`MeasureTheory.Vitali`) for a reusable
form, else prove the 1-D circle case directly.
**Difficulty.** Hard. **Missing.** Openness/lower-semicontinuity of
`{Mν > λ}` (mass of open balls is l.s.c. in the center for `h < π`);
whole-circle arc case (`h = π`) handled separately.

## L11 — Combine: uniform bad-set bound for `gⱼ`

**Statement.** For every `r`, `vⱼ (r•exp(θI)) ≤ J θ + C₇ * Mν θ`
(extended sense), where `J = J_inner + J_outer`, `∫ J ≤ C₅*v₀`.
Hence `angularLength (Bad gⱼ B L) ≤ C₈ * v₀ / L`, uniformly in `j`.

**Mathlib deps.** L4+L6+L7+L8+L9 pointwise; Markov/Chebyshev
(`MeasureTheory.meas_ge_le_lintegral_div` or `lintegral` Markov);
L10 with `λ = L/(2C₇)`-style split; measurability from L0.
**Difficulty.** Medium (assembly). **Missing.** Extended-real
arithmetic discipline (`ℝ≥0∞` lintegrals vs real pointwise bounds).

## L12 — Remove the truncation

**Statement.** `Bad g B L = ⋃ j, Aⱼ` with
`Aⱼ = {θ | ∃ r < t j, ‖g (r•exp(θI))‖ < B*exp(-L)}` monotone in `j`,
each of length `≤ C₈*v₀/L` by L11 applied to `gⱼ`. Hence
`angularLength (Bad g B L) ≤ C₈ * v₀ / L`.

**Mathlib deps.** `MeasureTheory.measure_iUnion` continuity from below
for monotone sets (`Monotone` + `measure_iUnion_eq_iSup`); scaling
`gⱼ (r•exp) = g (t j * r • exp)`.
**Difficulty.** Easy–Medium. **Missing.** None conceptual.

## L13 — Good-ray corollary (the Hall selection)

**Statement.** If `C₈ * v₀ / L < 2π` (resp. `< π` for the application),
then the good set `{θ | ∀ r ∈ [0,1), B*exp(-L) ≤ ‖g (r•exp(θI))‖}` has
angular length `≥ 2π - C₈*v₀/L > 0` (resp. `> π`).

**Mathlib deps.** Complement measure arithmetic from L12.
**Difficulty.** Easy. **Missing.** None. This is the interface lemma
the rest of 514(ii) should consume; state it with `v₀ = log (B/‖g 0‖)`
unfolded so callers never touch the deficit directly.

**Update (2026-12-07, Hall handoff).** L13 is stated as an explicit
proposition in `research/HallHandoff.lean` (`HallGoodAngles C₈`):
if `C₈ * v₀ / L < π` then the good angles have angular measure `> π`.
The center budget feeding `v₀` is proved
(`log_norm_center_nonneg_of_circle_bound` in
`research/HallL1L2L3.lean`); the angular estimates L6–L12 that would
prove L13 remain open.

## L14 — Application to short ascent (514(ii) stage bound)

**Statement.** Let `f` entire transcendental, `D` a component of
`{|f| < exp t}` through `a` with `|f a| = exp s`, `0 < s < t ≤ b*s`,
`F : 𝔻 → D` conformal with `F 0 = a`. Apply L13 to `g = f ∘ F`,
`B = exp t`, `L = t - α*s`, `α = 1/2`. Then `v₀ = t - s`,
`v₀/L ≤ (b-1)/(b-α)`; choosing `b` close to `1` with
`C₈*(b-1)/(b-α) < π` gives good angles of length `> π` with
`|f| ≥ exp (α*s)` on radial images. Combined with the independent
annular-area argument (`ShortAscentAnnularArea.md`, already formalized
separately), one good ray has finite length `≤ C * dist(a, ∂D)` with
endpoint modulus `exp t`.

**Mathlib deps.** Conformal maps / Riemann mapping (check Mathlib
coverage — likely the second big gap after L3); Koebe quarter theorem
if used for `dist` comparison (verify availability); existing repo
lemmas for annular area (import, do not reprove).
**Difficulty.** Hard (depends on Riemann-map API). **Missing.**
Riemann mapping + Koebe in usable form; if absent, isolate as an
explicit hypothesis interface (`∃ F, …`) so L0–L13 stay unconditional.

**Update (2026-12-07, Hall handoff).** The handoff is now stated
explicitly in `research/HallHandoff.lean`, and the assembly
`finite_ascent_of_handoff` is PROVED conditional on the open
interfaces: from a good angle (L13) and the annular-area selection,
the conformal ray closed by its boundary endpoint is a
`FiniteAscent f a s t` with `variationClock ≤ C * (‖a‖ + ‖z‖)` —
exactly the `UniformShortAscent` recurrence input. The open
interfaces, each a `Prop` definition (no sorry, no axiom): the
annular-area selection `ShortRaySelection` (needs Koebe quarter +
§2–3 energy estimates); the boundary-modulus `SublevelBoundaryModulus`;
the first-exit distance comparison `FirstExitDist`; the conformal map
itself `RiemannMapExistence`. Mathlib status verified at v4.35.0-rc2:
Riemann mapping exists only in the forward direction
(`exists_mapsTo_unitBall_injOn_deriv_ne_zero`, `U → ball`,
injective, `deriv ≠ 0`) — the inverse bijection onto `D` is NOT in
Mathlib; Koebe quarter is NOT in Mathlib at all (no `Koebe`
identifier anywhere in the library) — the minimal new lemma is
stated as `KoebeQuarter`. Proved in the same file: the ascent-path
construction (`ascentPath`, endpoint/lower-bound properties), the
good-angle lower-bound transfer, and the disk-ray Lipschitz/variation
facts (`ray_lipschitz`, `ray_variation_le_one`, via Mathlib's
`LipschitzOnWith.comp_eVariationOn_le` + `MonotoneOn.eVariationOn_eq`).
Sharpest remaining gap on the shortest path to a full 514 proof: the
annular-area selection `ShortRaySelection` (Koebe + §2–3 energy
estimates), after the L6–L12 angular estimates that prove
`HallGoodAngles`.

## L15 — Sublevel topology (independent feeder for L14)

**Statement.** For entire `f` and `B > 0`, every component `D` of
`{z | ‖f z‖ < B}` is open and simply connected; if `f` is
transcendental then `D` is proper; every finite boundary point `z` of
`D` satisfies `‖f z‖ = B`.

**Mathlib deps.** Maximum modulus principle
(`Complex.eventually_eq_or_forall_ne` / maximum principle API — verify);
Jordan curve theorem / simple-connectivity characterization (likely
gap — alternative route in HolomorphicHall.md §8: vanishing winding
number + Cauchy integral to build square roots, closer to Riemann-map
API); connected components (`isConnected` / `ConnectedComponent`).
**Difficulty.** Hard. **Missing.** Jordan/simple-connectivity API;
choose the winding-number route if it matches Mathlib better.

## Suggested formalization order

1. L5 + L0 (standalone, no gaps) — warm-up, pins `d_circle` and measure.
2. L6, L7 integrals (real analysis only).
3. L1, L2, L4 (complex analysis, finite factorization).
4. L9, L10 (measure/covering; L10 is the riskiest elementary step).
5. L3/L8 (Poisson — start early in parallel; may need new Mathlib lemmas).
6. L11, L12, L13 (assembly + interface).
7. L15, L14 (topology + Riemann map; isolate hypotheses if API missing).

Each lemma should land as its own PR with `#print axioms` showing only
`propext, Classical.choice, Quot.sound` before the next layer imports it.
No `sorry` in any file imported by `Solution.lean` / `CardinalSolution.lean`
/ `UpstreamSolution.lean`.
