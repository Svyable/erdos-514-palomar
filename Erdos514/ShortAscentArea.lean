module

public import Mathlib
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Independent pieces of the truncated-annulus proof of short ascent.
The area budget uses the actual real Jacobian change-of-variables theorem;
the specialized polar/radial inequalities and Hall lemma remain to prove. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace Erdos514.ShortAscent

/-- If the two exceptional sets have combined angular measure strictly
less than the good-ray set, a direction survives both. This abstract
statement does not require measurability of the sets. -/
theorem exists_good_direction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G A B : Set X)
    (h : μ A + μ B < μ G) :
    ∃ x ∈ G, x ∉ A ∧ x ∉ B := by
  classical
  by_contra hn
  have hs : G ⊆ A ∪ B := by
    intro x hx
    by_contra hnot
    have ha : x ∉ A := fun hA => hnot (Or.inl hA)
    have hb : x ∉ B := fun hB => hnot (Or.inr hB)
    exact hn ⟨x, hx, ha, hb⟩
  exact (not_le_of_gt h) ((measure_mono hs).trans (measure_union_le A B))

/-- The injective Jacobian formula gives the precise area budget for a
nonnegative metric in the image. Unlike a maximal-function estimate,
this applies to arbitrary truncated metrics, including annular weights
and disk indicators. Real derivatives are explicit. -/
theorem injective_area_budget {f : ℂ → ℂ} {f' : ℂ → ℂ →L[ℝ] ℂ}
    {s t : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hi : InjOn f s) (hst : f '' s ⊆ t) (g : ℂ → ℝ≥0∞) :
    (∫⁻ x in s, ENNReal.ofReal |(f' x).det| * g (f x) ∂volume) ≤
      ∫⁻ y in t, g y ∂volume := by
  rw [← MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure ℂ) hs hd hi g]
  exact lintegral_mono_set hst

end Erdos514.ShortAscent
