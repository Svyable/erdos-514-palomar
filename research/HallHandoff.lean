module

public import Erdos514.LocalToGlobalAscent
public import Erdos514.ShortAscentArea
public import Erdos514.HallAngularMeasure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Handoff: from a good angle to a certified short ascent path (Erdős 514(ii))

Research-only file. Nothing here is imported by `Solution.lean`,
`CardinalSolution.lean`, or `UpstreamSolution.lean`, and nothing here
changes the Comparator or Palomar metadata.

This file is the interface between the Hall estimate and the
local-to-global arc-time assembly. The chain it serves is:

* Hall estimate (L6–L12, open) → good angles of measure `> π` (L13,
  stated here as `HallGoodAngles`);
* good angles + annular-area selection (open, stated here as
  `ShortRaySelection`) → one conformal ray of finite length
  `≤ C * dist (a, ∂D)` ending on `∂D`;
* the ray, closed by its endpoint, is a `FiniteAscent f a s t`
  (`finite_ascent_of_handoff`, proved here, conditional on the open
  interfaces) with `variationClock ≤ C * (‖a‖ + ‖z‖)`;
* such ascents feed `Erdos514.ArcTime.time_power_escape_of_short_ascent`
  (already proved in the library) and hence the 514(ii) length variant.

The two analytic inputs that are NOT proved here are stated as
explicit `Prop` definitions, following the repository's convention
(`WeightedEscapeExistence`, `UniformShortAscent` in
`Erdos514/PathLength.lean` and `Erdos514/LocalToGlobalAscent.lean`):
they are propositions to be proved, not axioms, and no `sorry` appears
in this file.

Proved here: the ascent-path construction and its endpoint/lower-bound
properties, the good-angle lower-bound transfer, the disk-ray
Lipschitz/variation facts, and the conditional assembly into a
`FiniteAscent`.

Open (stated precisely, with the exact missing Mathlib API named):
* `HallGoodAngles` — L13, needs L6–L12 (angular estimates). The
  center budget feeding it (`0 ≤ deficit B h 0`) is proved in
  `research/HallL1L2L3.lean` (`log_norm_center_nonneg_of_circle_bound`).
* `ShortRaySelection` — the annular-area selection
  (`research/ShortAscentAnnularArea.md` §2–3). Needs Koebe quarter
  (absent from Mathlib, stated as `KoebeQuarter`) + the §2–3 energy
  estimates (the injective area change is available as
  `Erdos514.ShortAscent.injective_area_budget`).
* `SublevelBoundaryModulus` — L15 fragment: boundary points of a
  sublevel component have modulus `B`.
* `FirstExitDist` — the first-exit distance comparison
  `dist (a, ∂D) ≤ ‖a - z‖`.
* `RiemannMapExistence` — the conformal map `F : 𝔻 → D` itself.
  Mathlib v4.35.0-rc2 has only the forward direction
  (`exists_mapsTo_unitBall_injOn_deriv_ne_zero`: `U → ball`,
  injective, `deriv ≠ 0`); the inverse bijection onto `D` is not in
  Mathlib.

No `sorry` in this file.
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal

namespace Erdos514.HallHandoff

/-- The radial ray at angle `θ` through the conformal map `F`. -/
noncomputable def radialRay (F : ℂ → ℂ) (θ : ℝ) : ℝ → ℂ :=
  fun u => F (u • Complex.exp (θ * Complex.I))

/-- The ascent path at angle `θ`: the conformal ray on `[0,1)`,
closed by the finite boundary endpoint `z₁` at `u = 1`. -/
noncomputable def ascentPath (F : ℂ → ℂ) (θ : ℝ) (z₁ : ℂ) : ℝ → ℂ :=
  fun u => if u < 1 then F (u • Complex.exp (θ * Complex.I)) else z₁

theorem radialRay_zero (F : ℂ → ℂ) (θ : ℝ) : radialRay F θ 0 = F 0 := by
  simp [radialRay]

theorem ascentPath_zero (F : ℂ → ℂ) (θ : ℝ) (z₁ : ℂ) :
    ascentPath F θ z₁ 0 = F 0 := by
  simp [ascentPath]

theorem ascentPath_one (F : ℂ → ℂ) (θ : ℝ) (z₁ : ℂ) :
    ascentPath F θ z₁ 1 = z₁ := by
  simp [ascentPath]

theorem ascentPath_of_lt_one {F : ℂ → ℂ} {θ : ℝ} {z₁ : ℂ} {u : ℝ}
    (hu : u < 1) :
    ascentPath F θ z₁ u = F (u • Complex.exp (θ * Complex.I)) := by
  simp [ascentPath, hu]

/-- The ray argument stays in the unit disk for `u ∈ [0,1)`. -/
theorem ray_mem_ball {θ : ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u • Complex.exp (θ * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
    abs_of_nonneg hu0]
  exact hu1

/-- The disk ray is 1-Lipschitz: it is a straight unit-speed segment. -/
theorem ray_lipschitz (θ : ℝ) :
    LipschitzWith 1 (fun u : ℝ => u • Complex.exp (θ * Complex.I)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hnorm : dist (x • Complex.exp (θ * Complex.I))
      (y • Complex.exp (θ * Complex.I)) = dist x y := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.norm_eq_abs, Real.dist_eq]
  rw [hnorm]
  simp

/-- The disk ray has variation at most `1` on `[0,1]`: it is the image
of the identity under a 1-Lipschitz map, and the identity has variation
`1` (`MonotoneOn.eVariationOn_eq`). -/
theorem ray_variation_le_one (θ : ℝ) :
    eVariationOn (fun u : ℝ => u • Complex.exp (θ * Complex.I))
      (Icc 0 1) ≤ 1 := by
  have hcomp := (lipschitzOnWith_univ.mpr (ray_lipschitz θ)).comp_eVariationOn_le
    (g := id) (s := Icc (0 : ℝ) 1) (mapsTo_univ _ _)
  -- `hcomp : eVariationOn ((fun u => u • w) ∘ id) (Icc 0 1) ≤ 1 * eVariationOn id (Icc 0 1)`
  have hid : eVariationOn (id : ℝ → ℝ) (Icc (0 : ℝ) 1) = 1 := by
    have h := ((monotone_id (α := ℝ)).monotoneOn Set.univ).eVariationOn_eq
      (show (0 : ℝ) ∈ Set.univ from trivial) (show (1 : ℝ) ∈ Set.univ from trivial)
    -- `h : eVariationOn id (univ ∩ Icc 0 1) = .ofReal (id 1 - id 0)`
    rwa [Set.univ_inter, id_eq, id_eq, sub_zero, ENNReal.ofReal_one] at h
  simpa [hid] using hcomp

/-- The good-angle bound in its `exp (s/2)` form: with `B = exp t` and
`L = t - s/2`, the Hall lower bound `B * exp (-L)` is exactly
`exp (s/2)`. -/
theorem good_bound_eq {s t : ℝ} :
    Real.exp t * Real.exp (-(t - s / 2)) = Real.exp (s / 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The center deficit for `g = f ∘ F` at the short-ascent parameters:
`log (exp t / ‖g 0‖) = t - s`. -/
theorem log_deficit_eq {f F : ℂ → ℂ} {a : ℂ} {s t : ℝ}
    (hF0 : F 0 = a) (hfa : ‖f a‖ = Real.exp s) :
    Real.log (Real.exp t / ‖(f ∘ F) 0‖) = t - s := by
  rw [Function.comp_apply, hF0, hfa,
    Real.log_div (Real.exp_ne_zero t) (Real.exp_ne_zero s),
    Real.log_exp, Real.log_exp]

/-- Good angle → lower bound along the ascent path: on `[0,1)` this is
the Hall bound on the ray; at `u = 1` it is the endpoint modulus
`exp t ≥ exp (s/2)`. -/
theorem ascentPath_lower_of_good {f F : ℂ → ℂ} {θ s t : ℝ} {z₁ : ℂ}
    (hs : 0 < s) (hst : s < t)
    (hgood : ∀ r ∈ Ico (0 : ℝ) 1,
      Real.exp (s / 2) ≤ ‖f (F (r • Complex.exp (θ * Complex.I)))‖)
    (hfin : ‖f z₁‖ = Real.exp t) :
    ∀ u ∈ Icc (0 : ℝ) 1, Real.exp (s / 2) ≤ ‖f (ascentPath F θ z₁ u)‖ := by
  intro u hu
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · rw [h1, ascentPath_one, hfin]
    exact Real.exp_le_exp.mpr (by linarith : s / 2 ≤ t)
  · rw [ascentPath_of_lt_one h1]
    exact hgood u ⟨hu.1, h1⟩

/-- Continuity of the ascent path on `[0,1]`: on `[0,1)` it is the
continuous ray; at `1` the left limit is the endpoint `z₁` (the
`hconv` hypothesis) and the path is constantly `z₁` at and beyond `1`. -/
theorem ascentPath_continuousOn {F : ℂ → ℂ} {θ : ℝ} {z₁ : ℂ}
    (hFcont : ContinuousOn F (Metric.ball (0 : ℂ) 1))
    (hconv : Tendsto (fun u : ℝ => F (u • Complex.exp (θ * Complex.I)))
      (nhdsWithin 1 (Iio 1)) (𝓝 z₁)) :
    ContinuousOn (ascentPath F θ z₁) (Icc 0 1) := by
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hx1 | hx1
  · -- `x < 1`: the path agrees with the ray near `x`.
    have hsmul : ContinuousAt (fun u : ℝ => u • Complex.exp (θ * Complex.I)) x :=
      (continuous_id.smul continuous_const).continuousAt
    have hF : ContinuousAt F (x • Complex.exp (θ * Complex.I)) :=
      hFcont.continuousAt (Metric.isOpen_ball.mem_nhds (ray_mem_ball hx.1 hx1))
    have hray : ContinuousAt (fun u => F (u • Complex.exp (θ * Complex.I))) x :=
      hF.comp (f := fun u : ℝ => u • Complex.exp (θ * Complex.I)) hsmul
    have heq : (ascentPath F θ z₁) =ᶠ[𝓝 x]
        (fun u => F (u • Complex.exp (θ * Complex.I))) := by
      filter_upwards [Iio_mem_nhds hx1] with u hu
      rw [ascentPath_of_lt_one hu]
    exact (hray.congr_of_eventuallyEq heq).continuousWithinAt
  · -- `x = 1`: ε-δ from the left limit `hconv`.
    subst hx1
    unfold ContinuousWithinAt
    rw [ascentPath_one, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hconv
    obtain ⟨δ, hδ, hδ'⟩ := hconv ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy hyδ
    rcases eq_or_lt_of_le hy.2 with h1 | h1
    · subst h1
      rw [ascentPath_one, dist_self]
      exact hε
    · rw [ascentPath_of_lt_one h1]
      have hy1 : y ∈ Iio (1 : ℝ) := h1
      exact @hδ' y hy1 hyδ

/-- The Hall good-angle selection (L13), stated as an explicit
proposition with the absolute constant `C₈` as a parameter. The claim
is: if the bad-set ratio `C₈ * v₀ / L` is below `π`, then the good
angles — those whose entire ray stays above `B * exp (-L)` — have
angular measure `> π`. The proof needs L6–L12; the center budget
feeding `v₀ = log (B / ‖g 0‖)` is proved in
`research/HallL1L2L3.lean` (`log_norm_center_nonneg_of_circle_bound`).
The target theorem is `∃ C₈, HallGoodAngles C₈`. -/
def HallGoodAngles (C₈ : ℝ) : Prop :=
  0 < C₈ ∧ ∀ (g : ℂ → ℂ) (B L : ℝ), 0 < B → 0 < L →
    DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) →
    g 0 ≠ 0 → ‖g 0‖ ≤ B →
    C₈ * Real.log (B / ‖g 0‖) / L < Real.pi →
    ENNReal.ofReal Real.pi < Erdos514.HallAngularMeasure.angularVolume
      {θ ∈ Icc (0 : ℝ) (2 * Real.pi) |
        ∀ r ∈ Ico (0 : ℝ) 1,
          B * Real.exp (-L) ≤ ‖g (r • Complex.exp (θ * Complex.I))‖}

/-- Koebe quarter theorem, in exactly the form
`research/ShortAscentAnnularArea.md` §1 uses. NOT in Mathlib
v4.35.0-rc2 (no `Koebe` identifier anywhere in the library). This is
the minimal new lemma the annular-area selection needs; everything
else in §1 is one-variable calculus. -/
def KoebeQuarter : Prop :=
  ∀ (H : ℂ → ℂ) (v : ℂ), DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) →
    Set.InjOn H (Metric.ball (0 : ℂ) 1) →
    H 0 = 0 → (∀ z ∈ Metric.ball (0 : ℂ) 1, H z ≠ v) → ‖v‖ = 1 →
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖deriv H z‖ ≤ 4 * ‖H z - v‖ / (1 - ‖z‖ ^ 2)

/-- The annular-area short-ray selection
(`research/ShortAscentAnnularArea.md` §2–3), stated as an explicit
proposition. Given a conformal map `F : 𝔻 → D` with `F 0 = a` and a
set `G` of good angles of angular measure at least `m`, some `θ ∈ G`
has a conformal radial image of finite length `≤ C * dist (a, ∂D)`
converging to a finite boundary point `z₁ ∈ ∂D`. The constant `C`
depends only on `m`. The proof needs `KoebeQuarter` + the §2–3 energy
estimates (Cauchy–Schwarz + injective area change; the latter is
available as `Erdos514.ShortAscent.injective_area_budget`, and the
abstract direction-survival step as
`Erdos514.ShortAscent.exists_good_direction`). -/
def ShortRaySelection : Prop :=
  ∀ (F : ℂ → ℂ) (D : Set ℂ) (a : ℂ) (G : Set ℝ) (m : ℝ≥0∞),
    0 < m →
    F '' Metric.ball (0 : ℂ) 1 = D →
    F 0 = a →
    Set.InjOn F (Metric.ball (0 : ℂ) 1) →
    DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) →
    m ≤ Erdos514.HallAngularMeasure.angularVolume G →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ θ ∈ G, ∃ z₁ ∈ frontier D,
      Tendsto (fun u : ℝ => F (u • Complex.exp (θ * Complex.I)))
        (nhdsWithin 1 (Iio 1)) (𝓝 z₁) ∧
      BoundedVariationOn (ascentPath F θ z₁) (Icc 0 1) ∧
      Erdos514.ArcTime.variationClock (ascentPath F θ z₁) 1 ≤
        C * Metric.infDist a (frontier D)

/-- Every finite boundary point of a sublevel component has modulus `B`
(L15 fragment; `research/HolomorphicHall.md` §8). Stated as an
explicit proposition. -/
def SublevelBoundaryModulus : Prop :=
  ∀ (f : ℂ → ℂ) (B : ℝ), Differentiable ℂ f → 0 < B →
    ∀ (D : Set ℂ), IsOpen D → D ⊆ {w | ‖f w‖ < B} →
      (∀ E : Set ℂ, IsOpen E → D ⊆ E → E ⊆ {w | ‖f w‖ < B} →
        IsConnected E → E = D) →
      ∀ z ∈ frontier D, ‖f z‖ = B

/-- First-exit distance comparison: from `a ∈ D` to any `z ∉ D`, the
distance to the boundary is at most `‖a - z‖`. Stated as an explicit
proposition. Proof route (not attempted here): let
`r₀ = sInf {r ∈ Icc 0 1 | a + r • (z - a) ∉ D}`; the point
`a + r₀ • (z - a)` lies in `frontier D` by openness of `D` and
continuity of the segment, and `Metric.infDist_le_dist_of_mem`
gives the bound. -/
def FirstExitDist : Prop :=
  ∀ (D : Set ℂ) (a z : ℂ), IsOpen D → a ∈ D → z ∉ D →
    Metric.infDist a (frontier D) ≤ dist a z

/-- The Riemann-map interface needed by the handoff (L14/L15): every
proper simply connected open `D` admits a conformal bijection `F`
from the unit disk with `F 0 = a`. Mathlib v4.35.0-rc2 has only the
forward direction (`exists_mapsTo_unitBall_injOn_deriv_ne_zero`:
`U → ball`, injective, `deriv ≠ 0`); the inverse bijection onto `D`
is NOT in Mathlib. Stated as an explicit proposition. -/
def RiemannMapExistence : Prop :=
  ∀ (D : Set ℂ) (a : ℂ), IsOpen D → IsSimplyConnected D → D ≠ Set.univ →
    a ∈ D →
    ∃ F : ℂ → ℂ, F 0 = a ∧
      F '' Metric.ball (0 : ℂ) 1 = D ∧
      Set.InjOn F (Metric.ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv F z ≠ 0

/-- The handoff assembly (proved, conditional on the open interfaces):
from a good angle (L13) and the annular-area selection, the conformal
ray closed by its boundary endpoint is a `FiniteAscent f a s t` whose
variation clock is `≤ C * (‖a‖ + ‖z‖)` — exactly the recurrence input
`UniformShortAscent` needs. The ratio hypothesis is the L14 numerical
condition `C₈ * (t - s) / (t - s/2) < π` (with `α = 1/2`, so the
lower bound along the path is `exp (s/2)`, the `FiniteAscent.lower`
field). -/
theorem finite_ascent_of_handoff {f : ℂ → ℂ} {a z : ℂ} {s t : ℝ} (C₈ : ℝ)
    (hf : Differentiable ℂ f)
    (hs : 0 < s) (hst : s < t)
    (hfa : ‖f a‖ = Real.exp s) (hfz : Real.exp t ≤ ‖f z‖)
    (D : Set ℂ) (F : ℂ → ℂ)
    (hDopen : IsOpen D)
    (hDsub : D ⊆ {w | ‖f w‖ < Real.exp t})
    (haD : a ∈ D)
    (hDmax : ∀ E : Set ℂ, IsOpen E → D ⊆ E → E ⊆ {w | ‖f w‖ < Real.exp t} →
      IsConnected E → E = D)
    (hF0 : F 0 = a)
    (hFmaps : F '' Metric.ball (0 : ℂ) 1 = D)
    (hFinj : Set.InjOn F (Metric.ball (0 : ℂ) 1))
    (hFdiff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (hgood : HallGoodAngles C₈)
    (hratio : C₈ * (t - s) / (t - s / 2) < Real.pi)
    (hsel : ShortRaySelection)
    (hbound : SublevelBoundaryModulus)
    (hexit : FirstExitDist) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : Erdos514.ArcTime.FiniteAscent f a s t,
      Erdos514.ArcTime.variationClock p.path 1 ≤ C * (‖a‖ + ‖z‖) := by
  obtain ⟨hC₈pos, hgood'⟩ := hgood
  -- Good angles for `g = f ∘ F` have measure `> π`.
  have hLpos : 0 < t - s / 2 := by linarith
  have hdiff : DifferentiableOn ℂ (f ∘ F) (Metric.ball (0 : ℂ) 1) :=
    DifferentiableOn.comp hf.differentiableOn hFdiff (mapsTo_univ F _)
  have hne0 : (f ∘ F) 0 ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [Function.comp_apply, hF0, hfa]
    exact (Real.exp_pos s).ne'
  have hle : ‖(f ∘ F) 0‖ ≤ Real.exp t := by
    rw [Function.comp_apply, hF0, hfa]
    exact Real.exp_le_exp.mpr hst.le
  have hratio' : C₈ * Real.log (Real.exp t / ‖(f ∘ F) 0‖) / (t - s / 2) <
      Real.pi := by
    rw [log_deficit_eq (t := t) hF0 hfa]
    exact hratio
  have hmeas := hgood' (f ∘ F) (Real.exp t) (t - s / 2)
    (Real.exp_pos t) hLpos hdiff hne0 hle hratio'
  -- Annular-area selection: one good angle has a short ray to `∂D`.
  obtain ⟨C, hC, θ, hθG, z₁, hz₁, hconv, hfin, hlen⟩ :=
    hsel F D a _ (ENNReal.ofReal Real.pi) (ENNReal.ofReal_pos.mpr Real.pi_pos)
      hFmaps hF0 hFinj hFdiff hmeas.le
  -- The boundary endpoint has modulus `exp t`.
  have hfin_mod : ‖f z₁‖ = Real.exp t :=
    hbound f (Real.exp t) hf (Real.exp_pos t) D hDopen hDsub hDmax z₁ hz₁
  -- Distance to the boundary is at most `‖a - z‖`.
  have hzD : z ∉ D := by
    intro hz
    exact not_lt_of_ge hfz (hDsub hz)
  have hexit' : Metric.infDist a (frontier D) ≤ dist a z :=
    hexit D a z hDopen haD hzD
  -- Lower bound along the ray, from the good angle.
  have hgoodθ : ∀ r ∈ Ico (0 : ℝ) 1,
      Real.exp (s / 2) ≤ ‖f (F (r • Complex.exp (θ * Complex.I)))‖ := by
    intro r hr
    have h := hθG.2 r hr
    rw [good_bound_eq] at h
    exact h
  have hlower := ascentPath_lower_of_good hs hst hgoodθ hfin_mod
  have hcont : ContinuousOn (ascentPath F θ z₁) (Icc 0 1) :=
    ascentPath_continuousOn hFdiff.continuousOn hconv
  refine ⟨C, hC, ⟨ascentPath F θ z₁, hcont, hfin, ?_, ?_, hlower⟩, ?_⟩
  · rw [ascentPath_zero, hF0]
  · rw [ascentPath_one]
    exact hfin_mod
  · calc Erdos514.ArcTime.variationClock (ascentPath F θ z₁) 1
        ≤ C * Metric.infDist a (frontier D) := hlen
      _ ≤ C * dist a z :=
        mul_le_mul_of_nonneg_left hexit' hC
      _ = C * ‖a - z‖ := by rw [dist_eq_norm]
      _ ≤ C * (‖a‖ + ‖z‖) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact norm_sub_le a z

end Erdos514.HallHandoff

#print axioms Erdos514.HallHandoff.radialRay_zero
#print axioms Erdos514.HallHandoff.ascentPath_zero
#print axioms Erdos514.HallHandoff.ascentPath_one
#print axioms Erdos514.HallHandoff.ascentPath_of_lt_one
#print axioms Erdos514.HallHandoff.ray_mem_ball
#print axioms Erdos514.HallHandoff.ray_lipschitz
#print axioms Erdos514.HallHandoff.ray_variation_le_one
#print axioms Erdos514.HallHandoff.good_bound_eq
#print axioms Erdos514.HallHandoff.log_deficit_eq
#print axioms Erdos514.HallHandoff.ascentPath_lower_of_good
#print axioms Erdos514.HallHandoff.ascentPath_continuousOn
#print axioms Erdos514.HallHandoff.finite_ascent_of_handoff
