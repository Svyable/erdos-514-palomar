module

public import Erdos514.LaplaceBounds
public import Erdos514.ArcRotation

/-! Applying the generic rotation lemma to the actual Laplace kernel,
and deriving the arbitrarily large peak on the positive real axis. -/

@[expose] public section

open Filter Set MeasureTheory Asymptotics
open scoped Topology Interval

namespace Erdos514.LaplaceKernel

open ArcRotation RayRotation

noncomputable def polynomialKernel (k : ℕ) (z w : ℂ) : ℂ :=
  w ^ k * Complex.exp (-w ^ (k + 2) + z * w ^ (k + 1))

theorem differentiable_polynomialKernel (k : ℕ) (z : ℂ) :
    Differentiable ℂ (polynomialKernel k z) := by
  unfold polynomialKernel
  fun_prop

theorem ray_polynomialKernel (k : ℕ) (z a : ℂ) (t : ℝ) :
    rayIntegrand (polynomialKernel k z) a t =
      a ^ (k + 1) * kernel (k + 1) k (a ^ (k + 2)) (z * a ^ (k + 1)) t := by
  unfold rayIntegrand polynomialKernel kernel
  simp only [mul_pow]
  have he : -( (t : ℂ) ^ (k + 2) * a ^ (k + 2)) +
      z * ((t : ℂ) ^ (k + 1) * a ^ (k + 1)) =
      -(a ^ (k + 2)) * (t : ℂ) ^ (k + 1 + 1) +
      z * a ^ (k + 1) * (t : ℂ) ^ (k + 1) := by ring
  rw [he, pow_succ a k]
  ring

theorem majorant_tendsto_zero (k m : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    Tendsto (majorant k m c B) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(c / 4) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact majorant_nonneg k m c B ht
  · have hpoly := (isLittleO_pow_exp_pos_mul_atTop m
      (show 0 < c / 4 by positivity)).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [eventually_ge_atTop (max 1 (2 * B / c)), hpoly] with t ht hp
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    have hB : 2 * B ≤ c * t := by
      have h := (div_le_iff₀ hc).mp ((le_max_right _ _).trans ht)
      linarith
    have hp' : t ^ m ≤ Real.exp ((c / 4) * t) := by
      simpa [Real.norm_of_nonneg (pow_nonneg ht0 m),
        Real.norm_of_nonneg (Real.exp_pos _).le] using hp
    unfold majorant
    calc
      _ ≤ Real.exp ((c / 4) * t) * Real.exp (-(c / 2) * t) :=
        mul_le_mul hp' (Real.exp_le_exp.mpr (exponent_tail k hc ht1 hB))
          (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem norm_arc_polynomialKernel (k : ℕ) (z : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (u : ℝ) :
    ‖arcIntegrand (polynomialKernel k z) R u‖ =
      majorant (k + 1) (k + 1) (phase u ^ (k + 2)).re
        (z * phase u ^ (k + 1)).re R := by
  have he : polynomialKernel k z ((R : ℂ) * phase u) =
      phase u ^ k * kernel (k + 1) k (phase u ^ (k + 2))
        (z * phase u ^ (k + 1)) R := by
    unfold polynomialKernel kernel
    simp only [mul_pow]
    have h : -((R : ℂ) ^ (k + 2) * phase u ^ (k + 2)) +
        z * ((R : ℂ) ^ (k + 1) * phase u ^ (k + 1)) =
        -(phase u ^ (k + 2)) * (R : ℂ) ^ (k + 1 + 1) +
        z * phase u ^ (k + 1) * (R : ℂ) ^ (k + 1) := by ring
    rw [h]
    ring
  simp only [arcIntegrand, he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR,
    Complex.norm_I, norm_phase, norm_pow, one_pow, mul_one, one_mul,
    norm_kernel (k + 1) k _ _ hR]
  unfold majorant
  rw [pow_succ]
  ring

/-- Exact rotation of the spike. The entire arc stays in a positive
decay sector, so no contour-specific integrability assumption remains. -/
theorem laplace_rotate (k : ℕ) (z : ℂ) {θ α : ℝ}
    (hα : 0 ≤ α) (hα' : α < Real.pi / 2)
    (hθ : ((k + 2 : ℕ) : ℝ) * |θ| ≤ α) :
    spike k z =
      phase θ ^ (k + 1) *
        (((k : ℂ) + 1) * laplace (k + 1) k
          (phase θ ^ (k + 2)) (z * phase θ ^ (k + 1))) := by
  let c := Real.cos α
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα'⟩
  have hpow := phase_power_lower (k + 2) hα hα' hθ
  have hend : c ≤ (phase θ ^ (k + 2)).re := hpow θ (right_mem_uIcc)
  have ha : IntegrableOn (rayIntegrand (polynomialKernel k z) 1) (Ioi 0) := by
    convert kernel_integrable (k + 1) k (a := 1) (by norm_num) z using 1
    funext t
    rw [ray_polynomialKernel]
    simp
  have hb : IntegrableOn (rayIntegrand (polynomialKernel k z) (phase θ)) (Ioi 0) := by
    have he : rayIntegrand (polynomialKernel k z) (phase θ) =
        fun t => phase θ ^ (k + 1) * kernel (k + 1) k (phase θ ^ (k + 2))
          (z * phase θ ^ (k + 1)) t := funext (ray_polynomialKernel k z (phase θ))
    rw [he]
    exact (kernel_integrable (k + 1) k (hc.trans_le hend)
      (z * phase θ ^ (k + 1))).const_mul _
  have hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      ∀ u ∈ uIcc 0 θ, ‖arcIntegrand (polynomialKernel k z) R u‖ ≤ ε := by
    intro ε hε
    have hlim := Metric.tendsto_nhds.1 (majorant_tendsto_zero (k + 1) (k + 1) hc ‖z‖) ε hε
    filter_upwards [eventually_ge_atTop (0 : ℝ), hlim] with R hR hsmall
    intro u hu
    have hre : (z * phase u ^ (k + 1)).re ≤ ‖z‖ := by
      calc
        _ ≤ ‖z * phase u ^ (k + 1)‖ := Complex.re_le_norm _
        _ = _ := by rw [norm_mul, norm_pow, norm_phase, one_pow, mul_one]
    rw [norm_arc_polynomialKernel k z hR]
    have hbnd : majorant (k + 1) (k + 1) (phase u ^ (k + 2)).re
        (z * phase u ^ (k + 1)).re R ≤ majorant (k + 1) (k + 1) c ‖z‖ R := by
      rw [← norm_kernel (k + 1) (k + 1) _ _ hR]
      exact norm_kernel_le (k + 1) (k + 1) hR (hpow u hu) hre
    have hsmall' : majorant (k + 1) (k + 1) c ‖z‖ R < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (majorant_nonneg _ _ _ _ hR)] using hsmall
    exact hbnd.trans hsmall'.le
  have hrot := rotate_to_phase (differentiable_polynomialKernel k z) θ ha hb hclose
  simp_rw [ray_polynomialKernel] at hrot
  simp only [one_pow, one_mul, mul_one] at hrot
  rw [integral_const_mul] at hrot
  unfold spike laplace
  rw [← hrot]
  ring

theorem spike_exterior_of_angle (k : ℕ) (z : ℂ) {θ α : ℝ}
    (hα : 0 ≤ α) (hα' : α < Real.pi / 2)
    (hθ : ((k + 2 : ℕ) : ℝ) * |θ| ≤ α)
    (hz : (z * phase θ ^ (k + 1)).re ≤ 0) :
    ‖spike k z‖ ≤ Real.exp (Real.cos α) / Real.cos α := by
  rw [laplace_rotate k z hα hα' hθ, norm_mul, norm_pow, norm_phase, one_pow, one_mul]
  have hc : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα'⟩
  exact rotated_bound k hc (phase_power_lower (k + 2) hα hα' hθ θ right_mem_uIcc) hz

/-- At a real input the integrand is real and nonnegative. -/
theorem kernel_real (k m : ℕ) (x t : ℝ) :
    kernel k m 1 (x : ℂ) t = (majorant k m 1 x t : ℂ) := by
  unfold kernel majorant
  push_cast <;> rfl

/-- Every interval [1,b] with b ≤ x contributes at least b^(k+1)-1.
This lower bound diverges with k for any fixed b>1. -/
theorem spike_peak_lower (k : ℕ) {x b : ℝ} (hb : 1 ≤ b) (hbx : b ≤ x) :
    b ^ (k + 1) - 1 ≤ ‖spike k (x : ℂ)‖ := by
  let f : ℝ → ℝ := fun t => ((k : ℝ) + 1) * majorant (k + 1) k 1 x t
  have hi : IntegrableOn f (Ioi 0) :=
    (majorant_integrable (k + 1) k zero_lt_one x).const_mul _
  have hs : Ioc (1 : ℝ) b ⊆ Ioi 0 := fun t ht => zero_lt_one.trans ht.1
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := by
    intro t ht
    exact mul_nonneg (by positivity) (majorant_nonneg _ _ _ _ ht.le)
  have hrestrict := setIntegral_mono_set hi
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnonneg))
    (Filter.Eventually.of_forall hs)
  have hpoly : IntegrableOn (fun t : ℝ => ((k : ℝ) + 1) * t ^ k) (Ioc 1 b) :=
    ((show Continuous (fun t : ℝ => ((k : ℝ) + 1) * t ^ k) by fun_prop).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hbound := setIntegral_mono_on hpoly (hi.mono_set hs) measurableSet_Ioc (fun t ht => by
    dsimp [f]
    unfold majorant
    have ht0 : 0 ≤ t := zero_le_one.trans ht.1.le
    have hp : 0 ≤ t ^ (k + 1) := pow_nonneg ht0 _
    have he : 0 ≤ -(1 : ℝ) * t ^ (k + 1 + 1) + x * t ^ (k + 1) := by
      rw [pow_succ t (k + 1)]
      nlinarith [mul_le_mul_of_nonneg_left (ht.2.trans hbx) hp]
    have h1 := Real.one_le_exp he
    calc
      _ = ((k : ℝ) + 1) * (t ^ k * 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1 (pow_nonneg ht0 _)) (by positivity))
  have hmass : (∫ t in Ioc (1 : ℝ) b, ((k : ℝ) + 1) * t ^ k) =
      b ^ (k + 1) - 1 := by
    rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow]
    field_simp
  rw [hmass] at hbound
  have hf : spike k (x : ℂ) = ((∫ t in Ioi (0 : ℝ), f t) : ℂ) := by
    unfold spike laplace
    simp_rw [kernel_real]
    simp only [integral_complex_ofReal, f, integral_const_mul, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  rw [hf]
  simp only [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact hbound.trans (hrestrict.trans (le_abs_self _))

theorem spike_peak_tendsto {x : ℝ} (hx : 1 < x) :
    Tendsto (fun k : ℕ => ‖spike k (x : ℂ)‖) atTop atTop := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt hx
  apply tendsto_atTop.2
  intro L
  filter_upwards [hp.eventually_ge_atTop (L + 1)] with k hk
  have hpow : x ^ k ≤ x ^ (k + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg (zero_lt_one.trans hx).le _) hx.le
  linarith [spike_peak_lower k hx.le le_rfl]

end Erdos514.LaplaceKernel
