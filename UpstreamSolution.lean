module

public import Mathlib
public import CardinalSolution

/-! Exact upstream wrappers of the externally verified construction. -/

@[expose] public section

open Filter Polynomial Set
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514

/-- The dominating number: the least cardinality of an eventually dominating family of
sequences of natural numbers. -/
noncomputable def minimumDominatingCardinal : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ H : c.out → ℕ → ℕ,
    ∀ g : ℕ → ℕ, ∃ i : c.out, ∀ᶠ n in atTop, g n ≤ H i n}

/-- The least cardinality of a fixed family of divergent comparisons such that for every
transcendental entire function one member admits a path with divergent quotient. -/
noncomputable def minimumUniversalComparisonCardinal : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ F : c.out → ℝ → ℝ,
    (∀ i, Tendsto (F i) atTop atTop) ∧
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ i : c.out, ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) atTop atTop}

/-- Boas's superpolynomial path theorem. -/
theorem erdos_514.parts.i :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ, IsPathToInfinity γ ∧
        ∀ n : ℕ, Tendsto (fun t ↦ ‖f (γ t) / γ t ^ n‖) atTop atTop := by
  intro f hf ht
  obtain ⟨γ, hγ, hn, _⟩ := adaptive_comparison f hf ht
  exact ⟨γ, hγ, hn⟩

/-- Hayman's finite-order asymptotic-path property with infinite global order. -/
theorem erdos_514.variants.hayman :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧ IsOfInfiniteOrder f ∧
      HasFiniteOrderOnAsymptoticPaths f := by
  let g : ℕ → ℕ := fun n => ⌈Real.exp ((n : ℝ) ^ (n : ℝ))⌉₊ + 1
  obtain ⟨f, hf, ht, hM, hfin, henv⟩ := SectorSpikes.haymanEnvelope g
  refine ⟨f, hf, ht, hM, ?_, hfin⟩
  intro C
  rw [frequently_atTop]
  intro R
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (max C R))
  obtain ⟨n, hn, hnN⟩ := (henv.and (eventually_ge_atTop N)).exists
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  have hbig := hN.trans hcast
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hbig
  have hnC : C ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hbig)
  have hnR : R ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hbig)
  refine ⟨(n : ℝ), hnR, ?_⟩
  have hceil : Real.exp ((n : ℝ) ^ (n : ℝ)) ≤
      (⌈Real.exp ((n : ℝ) ^ (n : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
  have hstrict : Real.exp ((n : ℝ) ^ (n : ℝ)) < (g n : ℝ) := by
    dsimp [g]
    push_cast
    linarith
  exact ((Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hn1 hnC)).trans_lt hstrict).trans_le hn

/-- Negative answer to the power version of part (iii). -/
theorem erdos_514.parts.iii :
    ¬ ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop := not_parts_iii

/-- Negative answer when a divergent comparison is fixed for all entire functions. -/
theorem erdos_514.variants.fixed_comparison :
    ¬ ∃ Φ : ℝ → ℝ, Tendsto Φ atTop atTop ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
        ∃ γ, IsPathToInfinity γ ∧
          Tendsto (fun t ↦ ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)) atTop atTop := not_exists_universal_comparison

/-- The least universal menu cardinal is the dominating number; an extension of part (iii). -/
theorem erdos_514.variants.cardinal_threshold :
    minimumUniversalComparisonCardinal = minimumDominatingCardinal := CardinalPublication.exact_cardinal_threshold

end Erdos514
