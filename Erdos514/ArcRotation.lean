module

public import Erdos514.RayRotation

/-! Circular-arc rotation avoids having to estimate the argument of
a point on a closing chord. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace Erdos514.ArcRotation

open RayRotation

noncomputable def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem norm_phase (θ : ℝ) : ‖phase θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_pow (θ : ℝ) (n : ℕ) :
    phase θ ^ n = phase ((n : ℝ) * θ) := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem phase_pow_re (θ : ℝ) (n : ℕ) :
    (phase θ ^ n).re = Real.cos ((n : ℝ) * θ) := by
  rw [phase_pow]
  exact Complex.exp_ofReal_mul_I_re _

/-- A whole closing arc has a uniform positive real power whenever
its largest absolute angle lies strictly inside the decay sector. -/
theorem phase_power_lower {θ α : ℝ} (n : ℕ)
    (hα : 0 ≤ α) (hα' : α < Real.pi / 2)
    (hθ : (n : ℝ) * |θ| ≤ α) :
    ∀ u ∈ uIcc 0 θ, Real.cos α ≤ (phase u ^ n).re := by
  intro u hu
  have huabs : |u| ≤ |θ| := by
    rcases le_total 0 θ with hp | hp
    · rw [uIcc_of_le hp] at hu
      rw [abs_of_nonneg hu.1, abs_of_nonneg hp]
      exact hu.2
    · rw [uIcc_of_ge hp] at hu
      rw [abs_of_nonpos hu.2, abs_of_nonpos hp]
      linarith [hu.1]
  rw [phase_pow_re, ← Real.cos_abs ((n : ℝ) * u), abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith [Real.pi_pos]) ((mul_le_mul_of_nonneg_left huabs (by positivity)).trans hθ)

noncomputable def arcIntegrand (F : ℂ → ℂ) (R u : ℝ) : ℂ :=
  ((R : ℂ) * Complex.I * phase u) * F ((R : ℂ) * phase u)

theorem arc_integral_eq_of_primitive {F P : ℂ → ℂ}
    (hF : Continuous F) (hP : ∀ z, HasDerivAt P (F z) z) (R θ : ℝ) :
    (∫ u in (0 : ℝ)..θ, arcIntegrand F R u) =
      P ((R : ℂ) * phase θ) - P (R : ℂ) := by
  have hderiv (u : ℝ) :
      HasDerivAt (fun u : ℝ => P ((R : ℂ) * phase u)) (arcIntegrand F R u) u := by
    have hi : HasDerivAt (fun x : ℂ => (R : ℂ) * Complex.exp (x * Complex.I))
        ((R : ℂ) * Complex.I * phase u) (u : ℂ) := by
      have h := (((hasDerivAt_id (u : ℂ)).mul_const Complex.I).cexp).const_mul (R : ℂ)
      simpa [phase, id_eq, mul_assoc, mul_comm, mul_left_comm] using h
    have h := ((hP ((R : ℂ) * phase u)).comp (u : ℂ) hi).comp_ofReal
    simpa [arcIntegrand, phase, mul_comm] using h
  have hc : Continuous (arcIntegrand F R) := by
    unfold arcIntegrand phase
    fun_prop
  simpa only [phase_zero, mul_one] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hderiv u) (hc.intervalIntegrable 0 θ))

/-- Rotate to a unit ray by integrating over an expanding circular arc.
Only real-interval integration and an entire primitive are used. -/
theorem rotate_to_phase {F : ℂ → ℂ} (hF : Differentiable ℂ F) (θ : ℝ)
    (ha : IntegrableOn (rayIntegrand F 1) (Ioi (0 : ℝ)))
    (hb : IntegrableOn (rayIntegrand F (phase θ)) (Ioi (0 : ℝ)))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      ∀ u ∈ uIcc 0 θ, ‖arcIntegrand F R u‖ ≤ ε) :
    (∫ t in Ioi (0 : ℝ), rayIntegrand F (phase θ) t) =
      ∫ t in Ioi (0 : ℝ), rayIntegrand F 1 t := by
  obtain ⟨P, hP'⟩ := hF.isExactOn_univ
  have hP : ∀ z, HasDerivAt P (F z) z := fun z => hP' z (mem_univ _)
  have hFTC (R : ℝ) :
      (∫ t in (0 : ℝ)..R, rayIntegrand F (phase θ) t) -
      (∫ t in (0 : ℝ)..R, rayIntegrand F 1 t) =
      ∫ u in (0 : ℝ)..θ, arcIntegrand F R u := by
    rw [ray_integral_eq_of_primitive hF.continuous hP,
      ray_integral_eq_of_primitive hF.continuous hP,
      arc_integral_eq_of_primitive hF.continuous hP, mul_one]
    abel
  have hlim := (intervalIntegral_tendsto_integral_Ioi 0 hb tendsto_id).sub
    (intervalIntegral_tendsto_integral_Ioi 0 ha tendsto_id)
  have hzero : Tendsto (fun R : ℝ =>
      (∫ t in (0 : ℝ)..R, rayIntegrand F (phase θ) t) -
      (∫ t in (0 : ℝ)..R, rayIntegrand F 1 t)) atTop (𝓝 (0 : ℂ)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let C : ℝ := ε / (2 * (|θ| + 1))
    have hC : 0 < C := by dsimp [C]; positivity
    filter_upwards [hclose C hC] with R hR
    rw [dist_zero_right, hFTC]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := θ) (C := C)
      (f := arcIntegrand F R) (fun u hu => hR u (uIoc_subset_uIcc hu))
    have hbound' : ‖∫ u in (0 : ℝ)..θ, arcIntegrand F R u‖ ≤ C * |θ| := by
      simpa only [sub_zero] using hbound
    have hmul : C * (2 * (|θ| + 1)) = ε := by
      dsimp [C]
      apply div_mul_cancel₀
      positivity
    have hcsmall : C * |θ| < ε := by
      nlinarith [abs_nonneg θ]
    exact hbound'.trans_lt hcsmall
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim hzero)

end Erdos514.ArcRotation
