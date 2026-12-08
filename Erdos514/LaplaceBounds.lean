module

public import Erdos514.LaplaceKernel

/-! Uniform quantitative estimates on Laplace spikes, using the exact
mass of the derivative of an exponential. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace Erdos514.LaplaceKernel

noncomputable def density (k : ℕ) (c t : ℝ) : ℝ :=
  ((k : ℝ) + 1) * t ^ k * Real.exp (-c * t ^ (k + 1))

theorem density_nonneg (k : ℕ) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ density k c t := by unfold density; positivity

theorem density_primitive (k : ℕ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun x : ℝ => -Real.exp (-c * x ^ (k + 1)) / c)
      (density k c t) t := by
  have hp : HasDerivAt (fun x : ℝ => x ^ (k + 1)) (((k : ℝ) + 1) * t ^ k) t := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) t
  have h := ((hp.const_mul (-c)).exp.neg).div_const c
  convert h using 1
  unfold density
  field_simp [hc.ne']
  <;> ring


theorem density_primitive_tendsto (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => -Real.exp (-c * t ^ (k + 1)) / c) atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => t ^ (k + 1)) atTop atTop := by
    simpa only [Real.rpow_natCast] using
      (tendsto_rpow_atTop (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity))
  have hneg : Tendsto (fun t : ℝ => -c * t ^ (k + 1)) atTop atBot :=
    hp.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
  simpa using ((Real.tendsto_exp_atBot.comp hneg).neg.div_const c)

theorem density_integrable (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (density k c) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ => density_primitive k hc t)
    (fun t ht => density_nonneg k c ht.le) (density_primitive_tendsto k hc)

theorem density_mass (k : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ t in Ioi (0 : ℝ), density k c t) = 1 / c := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := (0 : ℝ)) (fun t _ => density_primitive k hc t)
    (fun t ht => density_nonneg k c ht.le) (density_primitive_tendsto k hc)
  simpa [zero_pow (Nat.succ_ne_zero k), neg_div] using h

/-- All upper estimates reduce to one pointwise inequality between
real polynomial exponents. -/
theorem scaled_laplace_bound (k : ℕ) {a b : ℂ} (ha : 0 < a.re)
    {c D : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, 0 ≤ t →
      -a.re * t ^ (k + 2) + b.re * t ^ (k + 1) ≤ D - c * t ^ (k + 1)) :
    ‖((k : ℂ) + 1) * laplace (k + 1) k a b‖ ≤ Real.exp D / c := by
  have hi := kernel_integrable (k + 1) k ha b
  let K : ℝ := (k : ℝ) + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      K * ‖kernel (k + 1) k a b t‖ ≤ Real.exp D * density k c t := by
    rw [norm_kernel (k + 1) k a b ht.le]
    unfold majorant density
    dsimp [K]
    have he' : Real.exp (-a.re * t ^ (k + 2) + b.re * t ^ (k + 1)) ≤
        Real.exp D * Real.exp (-c * t ^ (k + 1)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      convert h t ht.le using 1 <;> ring
    calc
      _ ≤ ((k : ℝ) + 1) * (t ^ k * (Real.exp D * Real.exp (-c * t ^ (k + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' (pow_nonneg ht.le k)) hK
      _ = _ := by ring
  have hmono := setIntegral_mono_on
    (hi.norm.const_mul K) ((density_integrable k hc).const_mul (Real.exp D))
    measurableSet_Ioi hpoint
  rw [integral_const_mul, integral_const_mul, density_mass k hc] at hmono
  rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_of_nonneg hK]
  unfold laplace
  calc
    _ ≤ K * (∫ t in Ioi (0 : ℝ), ‖kernel (k + 1) k a b t‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hK
    _ ≤ Real.exp D * (1 / c) := hmono
    _ = _ := by ring

/-- Uniform bound on every smaller unit disk, independent of degree. -/
theorem spike_compact_bound (k : ℕ) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hz : ‖z‖ ≤ 1 - δ) :
    ‖spike k z‖ ≤ Real.exp 1 / δ := by
  unfold spike
  apply scaled_laplace_bound k (by norm_num : 0 < (1 : ℂ).re) hδ
  intro t ht
  have hzre : z.re ≤ 1 - δ := (Complex.re_le_norm z).trans hz
  have hpow : 0 ≤ t ^ (k + 1) := pow_nonneg ht _
  rw [Complex.one_re, show t ^ (k + 2) = t ^ (k + 1) * t by exact pow_succ _ _ ]
  have h := mul_le_mul_of_nonneg_right hzre hpow
  by_cases h1 : 1 ≤ t
  · have h' := mul_le_mul_of_nonneg_left h1 hpow
    nlinarith
  · have hle : t ^ (k + 1) ≤ 1 := by
      simpa using pow_le_pow_left₀ ht (le_of_not_ge h1) (k + 1)
    have hprod := mul_nonneg hpow ht
    nlinarith

/-- Uniform bound for a rotated Laplace integral with positive decay
and nonpositive real linear coefficient. -/
theorem rotated_bound (k : ℕ) {a b : ℂ} {c : ℝ}
    (hc : 0 < c) (ha : c ≤ a.re) (hb : b.re ≤ 0) :
    ‖((k : ℂ) + 1) * laplace (k + 1) k a b‖ ≤ Real.exp c / c := by
  apply scaled_laplace_bound k (hc.trans_le ha) hc
  intro t ht
  have hp : 0 ≤ t ^ (k + 1) := pow_nonneg ht _
  have h1 := mul_le_mul_of_nonneg_right ha (pow_nonneg ht (k + 2))
  have h2 := mul_nonpos_of_nonpos_of_nonneg hb hp
  rw [show t ^ (k + 2) = t ^ (k + 1) * t by exact pow_succ _ _ ] at h1 ⊢
  by_cases ht1 : 1 ≤ t
  · have hh := mul_le_mul_of_nonneg_left ht1 hp
    nlinarith [mul_le_mul_of_nonneg_left hh hc.le]
  · have hp1 : t ^ (k + 1) ≤ 1 := by
      simpa using pow_le_pow_left₀ ht (le_of_not_ge ht1) (k + 1)
    have h3 := mul_nonneg (hc.trans_le ha).le (mul_nonneg hp ht)
    nlinarith [mul_le_mul_of_nonneg_left hp1 hc.le]

/-- A finite-order bound with explicit constants for each fixed degree. -/
theorem spike_global_bound (k : ℕ) (z : ℂ) :
    ‖spike k z‖ ≤ Real.exp ((‖z‖ + 1) ^ (k + 2)) := by
  unfold spike
  have h := scaled_laplace_bound k (a := 1) (b := z)
    (by norm_num : 0 < (1 : ℂ).re) (c := 1) (D := (‖z‖ + 1) ^ (k + 2))
    zero_lt_one (by
      intro t ht
      have hp := pow_nonneg ht (k + 1)
      have hz := mul_le_mul_of_nonneg_right (Complex.re_le_norm z) hp
      rw [Complex.one_re, one_mul,
        show t ^ (k + 2) = t ^ (k + 1) * t by rw [← pow_succ],
        show (‖z‖ + 1) ^ (k + 2) = (‖z‖ + 1) ^ (k + 1) * (‖z‖ + 1) by exact pow_succ _ _ ]
      by_cases hlarge : ‖z‖ + 1 ≤ t
      · have hprod := mul_le_mul_of_nonneg_left hlarge hp
        have hpos : 0 ≤ (‖z‖ + 1) ^ (k + 1) * (‖z‖ + 1) := by positivity
        nlinarith
      · have hpow := pow_le_pow_left₀ ht (le_of_not_ge hlarge) (k + 1)
        have hprod := mul_le_mul_of_nonneg_right hpow
          (show 0 ≤ ‖z‖ + 1 by positivity)
        have hneg := mul_nonneg hp ht
        nlinarith)
  simpa only [div_one] using h

end Erdos514.LaplaceKernel
