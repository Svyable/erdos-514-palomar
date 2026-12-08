module

public import Mathlib

/-! Exact proposed Formal Conjectures statements. This challenge imports only Mathlib; the definitions and statements are independently compared. -/

@[expose] public section

open Filter Polynomial Set
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514

/-- A continuous path escaping to infinity. -/
def IsPathToInfinity (γ : ℝ → ℂ) : Prop :=
  Continuous γ ∧ Tendsto (fun t ↦ ‖γ t‖) atTop atTop

/-- Maximum modulus on the circle of radius r. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖

/-- Infinite order, expressed by arbitrarily large maximum-modulus values. -/
def IsOfInfiniteOrder (f : ℂ → ℂ) : Prop :=
  ∀ C : ℝ, ∃ᶠ r in atTop, Real.exp (r ^ C) < maxModulus f r

/-- Finite order along each escaping path on which the modulus tends to infinity. -/
def HasFiniteOrderOnAsymptoticPaths (f : ℂ → ℂ) : Prop :=
  ∀ γ, IsPathToInfinity γ → Tendsto (fun t ↦ ‖f (γ t)‖) atTop atTop →
    ∃ C : ℝ, ∀ᶠ t in atTop, ‖f (γ t)‖ ≤ Real.exp (‖γ t‖ ^ C)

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
  sorry

/-- Hayman's finite-order asymptotic-path property with infinite global order. -/
theorem erdos_514.variants.hayman :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧ IsOfInfiniteOrder f ∧
      HasFiniteOrderOnAsymptoticPaths f := by
  sorry

/-- Negative answer to the power version of part (iii). -/
theorem erdos_514.parts.iii :
    ¬ ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop := by
  sorry

/-- Negative answer when a divergent comparison is fixed for all entire functions. -/
theorem erdos_514.variants.fixed_comparison :
    ¬ ∃ Φ : ℝ → ℝ, Tendsto Φ atTop atTop ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
        ∃ γ, IsPathToInfinity γ ∧
          Tendsto (fun t ↦ ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)) atTop atTop := by
  sorry

/-- The least universal menu cardinal is the dominating number; an extension of part (iii). -/
theorem erdos_514.variants.cardinal_threshold :
    minimumUniversalComparisonCardinal = minimumDominatingCardinal := by
  sorry

end Erdos514
