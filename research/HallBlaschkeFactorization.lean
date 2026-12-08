module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CanonicalDecomposition
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Hall L2: finite Blaschke factorization (proved)

This file closes the one gap left open by `research/HallL1L2L3.lean`:
the existence of a finite Blaschke factorization `g = h * B` with `h`
zero-free holomorphic. (It was formerly `research/HallL1L2L3-draft.lean`,
which stated the factorization with a `sorry`.)

Two corrections to the drafted statement, both material:

* A boundary-nonvanishing hypothesis `hb` is needed: a zero of `g` on
  the unit circle cannot be captured by an interior Blaschke product,
  so the statement as drafted was false without it. In the intended
  use this hypothesis is discharged by the L1 good radii
  (`Erdos514.Hall123.exists_good_truncation_radii`): apply this
  theorem to the rescaled function `gⱼ z = g (tⱼ * z)`.
* The zero-free factor `h` is analytic on the closed disk
  (`AnalyticOnNhd` on `closedBall 0 1`), not on the prescribed larger
  ball `ball 0 (1 + ε)`: Mathlib's canonical factor is analytic on a
  neighborhood of the closed disk, and the proof below takes it
  directly from Mathlib's extended canonical decomposition
  (`ECanonicalDecomp`), so no custom removable-singularity packaging
  or multiplicity bookkeeping is needed. The same decomposition is
  what the main-track files `Erdos514.HallCanonical.lean` and
  `Erdos514.HallDeficit.lean` use; the two helper lemmas below
  (`order_zero_of_analytic_ne_zero`, `boundary_divisor_zero`,
  `exists_disk_canonical_factor`) are the same arguments, kept
  Mathlib-only here so this file stays self-contained.

No `sorry` in this file.
-/

@[expose] public section

namespace Erdos514.Hall123

open Complex MeasureTheory Set Topology Filter
open MeromorphicOn

/-- A holomorphic function which does not vanish at a point has order `0` there. -/
theorem order_zero_of_analytic_ne_zero {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hz : g z ≠ 0) :
    meromorphicOrderAt g z = 0 :=
  (MeromorphicNFAt.meromorphicOrderAt_eq_zero_iff hg.meromorphicNFAt).2 hz

/-- The divisor of `g` on the unit circle is zero if `g` never vanishes there. -/
theorem boundary_divisor_zero {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) 1, g z ≠ 0) :
    divisor g (Metric.sphere (0 : ℂ) 1) = 0 := by
  ext z
  by_cases hz : z ∈ Metric.sphere (0 : ℂ) 1
  · have ha := hg z (Metric.sphere_subset_closedBall hz)
    have hm : MeromorphicOn g (Metric.sphere (0 : ℂ) 1) :=
      fun w hw => hg.meromorphicOn w (Metric.sphere_subset_closedBall hw)
    rw [hm.divisor_apply hz, order_zero_of_analytic_ne_zero ha (hb z hz)]
    simp
  · exact (divisor g (Metric.sphere (0 : ℂ) 1)).apply_eq_zero_of_notMem hz

/-- Mathlib's extended canonical decomposition for a function analytic on the
closed disk with `g 0 ≠ 0`: `g` splits off its interior zeros as a canonical
factor, leaving a zero-free factor `h` analytic on the closed disk. -/
theorem exists_disk_canonical_factor {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1)) (h0 : g 0 ≠ 0) :
    ∃ h : ℂ → ℂ, ECanonicalDecomp g h 1 := by
  have hmer := hg.meromorphicOn
  have hz : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have horder := order_zero_of_analytic_ne_zero (hg 0 hz) h0
  have hconn : IsConnected (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, hz⟩
  have hfinite := (hmer.exists_meromorphicOrderAt_ne_top_iff_forall hconn).1
    ⟨⟨0, hz⟩, by simp [horder]⟩
  exact hmer.exists_ecanonicalDecomp hfinite

/-- A finite Blaschke product (with the given multiplicities) is analytic on
any set contained in the closed unit disk, provided every factor point lies
strictly inside the disk. The denominator `1 - conj a * z` cannot vanish
there, since `‖conj a * z‖ = ‖a‖ * ‖z‖ < 1`. -/
theorem analyticOnNhd_blaschkeProd {s : Finset ℂ} {m : ℂ → ℕ}
    (hs : ∀ a ∈ s, ‖a‖ < 1) {t : Set ℂ} (ht : t ⊆ Metric.closedBall (0 : ℂ) 1) :
    AnalyticOnNhd ℂ
      (fun z => ∏ a ∈ s, ((z - a) / (1 - (starRingEnd ℂ) a * z)) ^ (m a)) t := by
  apply Finset.analyticOnNhd_fun_prod
  intro a ha
  apply AnalyticOnNhd.pow
  apply AnalyticOnNhd.div
  · exact analyticOnNhd_id.sub analyticOnNhd_const
  · exact analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)
  · intro z hz
    have haz : ‖a‖ < 1 := hs a ha
    have hzz : ‖z‖ ≤ 1 := by
      have hz' := ht hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hz'
    intro hcon
    have h1 : (starRingEnd ℂ) a * z = 1 := by linear_combination -hcon
    have h2 : ‖(starRingEnd ℂ) a * z‖ = 1 := by rw [h1]; simp
    rw [norm_mul, RCLike.norm_conj] at h2
    have h3 : ‖a‖ * ‖z‖ < 1 := by
      calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hzz (norm_nonneg _)
        _ = ‖a‖ := mul_one _
        _ < 1 := haz
    exact absurd h2 (ne_of_lt h3)

/-- L2 (proved): finite Blaschke factorization of a holomorphic function on a
disk slightly larger than the closed unit disk, under the boundary-nonvanishing
hypothesis `hb` (discharged in practice by the L1 good radii).

The factor `B` is the finite product over the interior zeros, with the
multiplicity of `a` given by the divisor of `g` on the unit disk; the
zero-free factor `h` is analytic on the closed disk. -/
theorem exists_blaschke_factorization {g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (1 + ε)))
    (hg0 : g 0 ≠ 0)
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) 1, g z ≠ 0) :
    ∃ (s : Finset ℂ) (m : ℂ → ℕ),
      (∀ a ∈ s, ‖a‖ < 1 ∧ g a = 0 ∧ a ≠ 0) ∧
      ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.closedBall (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) 1, h z ≠ 0) ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
          g z = h z * ∏ a ∈ s,
            ((z - a) / (1 - (starRingEnd ℂ) a * z)) ^ (m a) := by
  -- Restrict the hypotheses to the closed disk / unit disk.
  have hg1 : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) :=
    hg.mono (Metric.closedBall_subset_ball (by linarith : (1 : ℝ) < 1 + ε))
  have hgball : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) :=
    hg.mono (Metric.ball_subset_ball (by linarith : (1 : ℝ) ≤ 1 + ε))
  have hmer := hg1.meromorphicOn
  have hmerball : MeromorphicOn g (Metric.ball (0 : ℂ) 1) := hgball.meromorphicOn
  -- The canonical decomposition.
  obtain ⟨h, D⟩ := exists_disk_canonical_factor hg1 hg0
  -- The divisor on the unit disk has finite support; take it as the zero set.
  have hfin : (divisor g (Metric.ball (0 : ℂ) 1)).support.Finite :=
    hmer.divisor_ball_support_finite
  classical
  set s := hfin.toFinset with hs_def
  have hs : ∀ a : ℂ, a ∈ s ↔ divisor g (Metric.ball (0 : ℂ) 1) a ≠ 0 := by
    intro a
    simp [hs_def, Function.mem_support]
  have hnonneg : 0 ≤ divisor g (Metric.ball (0 : ℂ) 1) := hgball.divisor_nonneg
  -- Every point of the support is an interior zero, distinct from `0`.
  have hsupp : ∀ a ∈ s, ‖a‖ < 1 ∧ g a = 0 ∧ a ≠ 0 := by
    intro a ha
    have hma : divisor g (Metric.ball (0 : ℂ) 1) a ≠ 0 := (hs a).mp ha
    have hab : a ∈ Metric.ball (0 : ℂ) 1 := by
      by_contra hab
      exact hma ((divisor g (Metric.ball (0 : ℂ) 1)).apply_eq_zero_of_notMem hab)
    have haz : g a = 0 := by
      by_contra hne
      exact hma (by
        rw [hmerball.divisor_apply hab,
          order_zero_of_analytic_ne_zero (hgball a hab) hne]
        simp)
    have ha0 : a ≠ 0 := by
      intro he
      exact hg0 (he ▸ haz)
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hab, haz, ha0⟩
  -- The multiplicity function.
  set m : ℂ → ℕ := fun a => (divisor g (Metric.ball (0 : ℂ) 1) a).toNat with hm_def
  have hm : ∀ a : ℂ, ((m a : ℤ)) = divisor g (Metric.ball (0 : ℂ) 1) a :=
    fun a => Int.toNat_of_nonneg (hnonneg a)
  refine ⟨s, m, hsupp, h, D.analyticOnNhd, D.ne_zero, ?_⟩
  -- The finite Blaschke product, as a function.
  set B : ℂ → ℂ := fun z => ∏ a ∈ s,
    ((z - a) / (1 - (starRingEnd ℂ) a * z)) ^ (m a) with hB_def
  -- Step A: the boundary finprod in the canonical decomposition is `1`.
  have hB1 : (∏ᶠ v, (· - v) ^ (divisor g (Metric.sphere (0 : ℂ) 1)) v) = 1 := by
    rw [boundary_divisor_zero hg1 hb]
    simp
  -- Step B: the interior finprod is exactly `B`.
  have hA : (∏ᶠ u, (canonicalFactor 1 u) ^ (-divisor g (Metric.ball (0 : ℂ) 1) u))
      = B := by
    have hsub : Function.mulSupport
        (fun u => (canonicalFactor 1 u) ^ (-divisor g (Metric.ball (0 : ℂ) 1) u))
        ⊆ ↑s := by
      intro u hu
      by_contra hnot
      apply hu
      have hmu : divisor g (Metric.ball (0 : ℂ) 1) u = 0 := by
        by_contra hne
        exact hnot ((hs u).mpr hne)
      simp [hmu]
    rw [finprod_eq_finsetProd_of_mulSupport_subset
      (fun u => (canonicalFactor 1 u) ^ (-divisor g (Metric.ball (0 : ℂ) 1) u)) hsub]
    funext z
    show (∏ u ∈ s, (canonicalFactor 1 u) ^ (-divisor g (Metric.ball (0 : ℂ) 1) u)) z
        = ∏ a ∈ s, ((z - a) / (1 - (starRingEnd ℂ) a * z)) ^ (m a)
    rw [Finset.prod_apply]
    apply Finset.prod_congr rfl
    intro a ha
    have hcf : (canonicalFactor 1 a z)⁻¹ =
        (z - a) / (1 - (starRingEnd ℂ) a * z) := by
      have h1 : canonicalFactor 1 a z = (1 - (starRingEnd ℂ) a * z) / (z - a) := by
        rw [canonicalFactor_apply]; simp
      rw [h1, inv_div]
    calc (canonicalFactor 1 a z) ^ (-divisor g (Metric.ball (0 : ℂ) 1) a)
        = ((canonicalFactor 1 a z)⁻¹) ^ (m a) := by
          rw [← hm a, zpow_neg, zpow_natCast, inv_pow]
      _ = ((z - a) / (1 - (starRingEnd ℂ) a * z)) ^ (m a) := by rw [hcf]
  -- Step C: rewrite the canonical decomposition as `g =ᶠ B * h` on the closed disk.
  have hev : g =ᶠ[codiscreteWithin (Metric.closedBall (0 : ℂ) 1)]
      (fun z => B z * h z) := by
    have h1 := D.eventuallyEq
    rw [hB1, hA, mul_one] at h1
    have h2 : (B • h) = fun z => B z * h z := by
      funext z
      simp only [Pi.mul_apply, smul_eq_mul]
    rwa [h2] at h1
  -- Step D: `B * h` is analytic on the unit disk, so the identity upgrades to
  -- the whole disk by the identity theorem.
  have hB_an : AnalyticOnNhd ℂ B (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_blaschkeProd (fun a ha => (hsupp a ha).1)
      Metric.ball_subset_closedBall
  have hF_an : AnalyticOnNhd ℂ (fun z => B z * h z) (Metric.ball (0 : ℂ) 1) :=
    hB_an.mul (D.analyticOnNhd.mono Metric.ball_subset_closedBall)
  have hfreq : ∃ᶠ y in 𝓝[≠] (0 : ℂ), g y = (fun z => B z * h z) y := by
    have hev0 := (eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hev) 0
      (by simp : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1)
    have hball : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ∈ Metric.ball (0 : ℂ) 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1))
    have hev' : ∀ᶠ y in 𝓝[≠] (0 : ℂ), g y = (fun z => B z * h z) y := by
      filter_upwards [hev0, hball] with y hy1 hy2
      exact hy1 (Metric.ball_subset_closedBall hy2)
    exact hev'.frequently
  have hEqBall : Set.EqOn g (fun z => B z * h z) (Metric.ball (0 : ℂ) 1) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hgball hF_an
      (convex_ball (0 : ℂ) 1).isPreconnected
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)) hfreq
  -- Step E: extend from the open disk to the closed disk by continuity,
  -- approaching boundary points radially from inside.
  have hB_an_closed : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) 1) :=
    analyticOnNhd_blaschkeProd (fun a ha => (hsupp a ha).1) (Set.Subset.refl _)
  have hF_an_closed : AnalyticOnNhd ℂ (fun z => B z * h z)
      (Metric.closedBall (0 : ℂ) 1) :=
    hB_an_closed.mul D.analyticOnNhd
  intro z hz
  rw [mul_comm]
  show g z = B z * h z
  by_cases hz1 : ‖z‖ < 1
  · exact hEqBall (by rw [Metric.mem_ball, dist_zero_right]; exact hz1)
  · have hzn : ‖z‖ = 1 := le_antisymm
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) (not_lt.mp hz1)
    set u : ℕ → ℂ := fun n => ((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * z with hu_def
    have hu_ball : ∀ n, u n ∈ Metric.ball (0 : ℂ) 1 := by
      intro n
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      have hden : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hden]; linarith
      have h1 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 1) := by linarith
      have h2 : 1 - 1 / ((n : ℝ) + 1) < 1 := by linarith
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖u n‖ = (1 - 1 / ((n : ℝ) + 1)) * ‖z‖ := by
            simp only [hu_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg h1]
        _ = 1 - 1 / ((n : ℝ) + 1) := by rw [hzn, mul_one]
        _ < 1 := h2
    have hu_lim : Filter.Tendsto u Filter.atTop (𝓝 z) := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1))
          Filter.atTop (𝓝 (1 - 0)) := Filter.Tendsto.const_sub 1 h0
      have h3 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1))
          Filter.atTop (𝓝 1) := by simpa using h2
      have h4 : Filter.Tendsto
          (Complex.ofReal ∘ fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1))
          Filter.atTop (𝓝 1) := by
        have h5 := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h3
        simpa using h5
      have h6 := h4.mul (tendsto_const_nhds (x := z))
      simpa only [hu_def, Function.comp_apply, one_mul] using h6
    have hg_lim : Filter.Tendsto (fun n => g (u n)) Filter.atTop (𝓝 (g z)) :=
      ((hg1 z hz).continuousAt.tendsto).comp hu_lim
    have hF_lim : Filter.Tendsto (fun n => (fun z' => B z' * h z') (u n)) Filter.atTop
        (𝓝 (B z * h z)) :=
      ((hF_an_closed z hz).continuousAt.tendsto).comp hu_lim
    have heq_n : ∀ n, g (u n) = (fun z' => B z' * h z') (u n) :=
      fun n => hEqBall (hu_ball n)
    have hF_lim2 : Filter.Tendsto (fun n => g (u n)) Filter.atTop (𝓝 (B z * h z)) := by
      have h10 : (fun n => (fun z' => B z' * h z') (u n)) = fun n => g (u n) := by
        funext n
        exact (heq_n n).symm
      rwa [h10] at hF_lim
    exact tendsto_nhds_unique hg_lim hF_lim2

end Erdos514.Hall123
