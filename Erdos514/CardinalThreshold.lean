module

public import Erdos514.DominatingThreshold

/-! Exact cardinal formulation of the dominating-family classification.
The upper bound is unconditional. Equality and the lower bound take the
radial-envelope theorem as a hypothesis, not an axiom. -/

@[expose] public section

open Filter Set
open scoped Cardinal

namespace Erdos514.DominatingThreshold

/-- Feasible sizes of dominating families, using the representative type
of each small cardinal. Repetition of functions in an indexing family
does not alter the least possible cardinal. -/
def dominatingSizes : Set Cardinal.{0} :=
  {c | ∃ H : c.out → ℕ → ℕ, Dominating H}

def universalSizes : Set Cardinal.{0} :=
  {c | ∃ F : c.out → ℝ → ℝ, UniversalMenu F}

noncomputable def dominatingNumber : Cardinal.{0} := sInf dominatingSizes

noncomputable def universalNumber : Cardinal.{0} := sInf universalSizes

theorem dominatingSizes_nonempty : dominatingSizes.Nonempty := by
  refine ⟨Cardinal.mk (ℕ → ℕ), ?_⟩
  let e : (Cardinal.mk (ℕ → ℕ)).out ≃ (ℕ → ℕ) := Cardinal.outMkEquiv
  refine ⟨fun i => e i, ?_⟩
  intro g
  refine ⟨e.symm g, Eventually.of_forall fun n => ?_⟩
  simp only [Equiv.apply_symm_apply, le_refl]

theorem dominatingSizes_subset_universalSizes : dominatingSizes ⊆ universalSizes := by
  rintro c ⟨H, hH⟩
  exact ⟨fun i => stepComparison (H i), universal_of_dominating H hH⟩

theorem universalSizes_nonempty : universalSizes.Nonempty :=
  dominatingSizes_nonempty.mono dominatingSizes_subset_universalSizes

theorem dominatingNumber_isLeast : IsLeast dominatingSizes dominatingNumber :=
  ⟨csInf_mem dominatingSizes_nonempty, fun _ h => csInf_le' h⟩

theorem universalNumber_isLeast : IsLeast universalSizes universalNumber :=
  ⟨csInf_mem universalSizes_nonempty, fun _ h => csInf_le' h⟩

/-- The upper bound on the minimum is unconditional. -/
theorem universalNumber_le_dominatingNumber : universalNumber ≤ dominatingNumber :=
  universalNumber_isLeast.2 (dominatingSizes_subset_universalSizes dominatingNumber_isLeast.1)

/-- Each feasible cardinal agrees exactly, given the radial-envelope theorem. -/
theorem feasible_sizes_eq (hayman : HaymanEnvelope) :
    universalSizes = dominatingSizes := by
  apply Subset.antisymm _ dominatingSizes_subset_universalSizes
  rintro c ⟨F, hF⟩
  exact ⟨fun i n => threshold (F i) (hF.1 i) (Real.exp ((n : ℝ) ^ (n : ℝ))),
    dominating_of_universal F hF hayman⟩

/-- The minimum cardinal of a universal comparison menu is the
dominating number, provided the explicit radial-envelope theorem. -/
theorem exact_cardinal_threshold (hayman : HaymanEnvelope) :
    universalNumber = dominatingNumber := by
  unfold universalNumber dominatingNumber
  rw [feasible_sizes_eq hayman]

end Erdos514.DominatingThreshold
