module

public import Mathlib

/-!
# Ray rotation using an entire primitive and a closing line segment

A generic elementary integration lemma. In applications the rays are
bounded by a narrow decay sector and the closing segment has small
integral. No unbounded contour theorem or residue theorem is used.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace Erdos514.RayRotation

noncomputable def rayIntegrand (F : ℂ → ℂ) (a : ℂ) (t : ℝ) : ℂ :=
  a * F ((t : ℂ) * a)

noncomputable def closingIntegrand (F : ℂ → ℂ) (a b : ℂ) (r u : ℝ) : ℂ :=
  ((r : ℂ) * (b - a)) * F ((r : ℂ) * (a + (u : ℂ) * (b - a)))

theorem ray_integral_eq_of_primitive {F P : ℂ → ℂ}
    (hF : Continuous F) (hP : ∀ z, HasDerivAt P (F z) z)
    (a : ℂ) (R : ℝ) :
    (∫ t in (0 : ℝ)..R, rayIntegrand F a t) = P ((R : ℂ) * a) - P 0 := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun t : ℝ => P ((t : ℂ) * a)) (rayIntegrand F a t) t := by
    have hi : HasDerivAt (fun x : ℂ => x * a) a (t : ℂ) := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (t : ℂ)).mul_const a
    have h := ((hP ((t : ℂ) * a)).comp (t : ℂ) hi).comp_ofReal
    simpa [rayIntegrand, mul_comm] using h
  have hc : Continuous (rayIntegrand F a) := by
    unfold rayIntegrand
    fun_prop
  simpa only [Complex.ofReal_zero, zero_mul] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv t) (hc.intervalIntegrable 0 R))

theorem closing_integral_eq_of_primitive {F P : ℂ → ℂ}
    (hF : Continuous F) (hP : ∀ z, HasDerivAt P (F z) z)
    (a b : ℂ) (R : ℝ) :
    (∫ u in (0 : ℝ)..1, closingIntegrand F a b R u) =
      P ((R : ℂ) * b) - P ((R : ℂ) * a) := by
  have hderiv (u : ℝ) :
      HasDerivAt (fun u : ℝ => P ((R : ℂ) * (a + (u : ℂ) * (b - a))))
        (closingIntegrand F a b R u) u := by
    have hi : HasDerivAt (fun x : ℂ => (R : ℂ) * (a + x * (b - a)))
        ((R : ℂ) * (b - a)) (u : ℂ) := by
      simpa only [id_eq, one_mul] using
        (((hasDerivAt_id (u : ℂ)).mul_const (b - a)).const_add a).const_mul (R : ℂ)
    have h := ((hP ((R : ℂ) * (a + (u : ℂ) * (b - a)))).comp (u : ℂ) hi).comp_ofReal
    simpa [closingIntegrand, mul_comm] using h
  have hc : Continuous (closingIntegrand F a b R) := by
    unfold closingIntegrand
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hderiv u) (hc.intervalIntegrable 0 1)
  simpa only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
    add_zero, show a + (b - a) = b by abel] using h

/-- If the integrands on both infinite rays are integrable and the
closing segment tends uniformly to zero, the two ray integrals agree. -/
theorem ray_rotation {F : ℂ → ℂ} (hF : Differentiable ℂ F) (a b : ℂ)
    (ha : IntegrableOn (rayIntegrand F a) (Ioi (0 : ℝ)))
    (hb : IntegrableOn (rayIntegrand F b) (Ioi (0 : ℝ)))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      ∀ u ∈ Icc (0 : ℝ) 1, ‖closingIntegrand F a b R u‖ ≤ ε) :
    (∫ t in Ioi (0 : ℝ), rayIntegrand F b t) =
      ∫ t in Ioi (0 : ℝ), rayIntegrand F a t := by
  obtain ⟨P, hP'⟩ := hF.isExactOn_univ
  have hP : ∀ z, HasDerivAt P (F z) z := fun z => hP' z (mem_univ _)
  have hFTC (R : ℝ) :
      (∫ t in (0 : ℝ)..R, rayIntegrand F b t) -
      (∫ t in (0 : ℝ)..R, rayIntegrand F a t) =
      ∫ u in (0 : ℝ)..1, closingIntegrand F a b R u := by
    rw [ray_integral_eq_of_primitive hF.continuous hP,
      ray_integral_eq_of_primitive hF.continuous hP,
      closing_integral_eq_of_primitive hF.continuous hP]
    abel
  have hlim := (intervalIntegral_tendsto_integral_Ioi 0 hb tendsto_id).sub
    (intervalIntegral_tendsto_integral_Ioi 0 ha tendsto_id)
  have hzero : Tendsto (fun R : ℝ =>
      (∫ t in (0 : ℝ)..R, rayIntegrand F b t) -
      (∫ t in (0 : ℝ)..R, rayIntegrand F a t)) atTop (𝓝 (0 : ℂ)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hclose (ε / 2) (by linarith)] with R hR
    rw [dist_zero_right, hFTC]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := ε / 2)
      (f := closingIntegrand F a b R) (fun u hu =>
        hR u (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
          (Set.uIoc_subset_uIcc hu)))
    have hle : ‖∫ u in (0 : ℝ)..1, closingIntegrand F a b R u‖ ≤ ε / 2 := by
      simpa using hbound
    linarith
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim hzero)

end Erdos514.RayRotation
