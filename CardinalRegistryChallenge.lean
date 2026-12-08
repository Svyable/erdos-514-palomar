module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Algebraic.Pi
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Universal growth comparisons for entire functions

Statement-only registry challenge. The definitions are copied verbatim from
Erdos514/Defs.lean and Erdos514/CardinalStatement.lean, with project imports
removed so the mathematical statement depends only on Mathlib. The original
proof development is in CardinalSolution.lean and Erdos514/SectorSpikes.lean.
The cardinality classification is an extension of Erdős Problem 514, not the
classical negative fixed-comparison theorem of Hayman.
-/

@[expose] public section


open Filter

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

end Erdos514


open Filter Set Polynomial
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.CardinalPublication

/-- The minimum size of a family of integer sequences eventually
dominating all integer sequences. -/
noncomputable def minimumDominatingCardinal : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ H : c.out → ℕ → ℕ,
    ∀ g : ℕ → ℕ, ∃ i : c.out, ∀ᶠ n in atTop, g n ≤ H i n}

/-- The minimum size of a fixed family of divergent comparisons from
which a comparison and an escaping path may be selected after f. -/
noncomputable def minimumUniversalComparisonCardinal : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ F : c.out → ℝ → ℝ,
    (∀ i, Tendsto (F i) atTop atTop) ∧
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ i : c.out, ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
        Tendsto (fun t => ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) atTop atTop}

/-- Shared, fully expanded specification of the radial envelope.
Elaborate the proposition once, in a proof-free module, so the two
replay environments cannot select different definitionally equal
typeclass instances. Its body is itself a Comparator target. -/
def RadialEnvelopeStatement : Prop :=
  ∀ g : ℕ → ℕ, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    Transcendental ℂ[X] f ∧ Tendsto (maxModulus f) atTop atTop ∧
    HasFiniteOrderOnAsymptoticPaths f ∧
    ∀ᶠ n : ℕ in atTop, (g n : ℝ) ≤ maxModulus f (n : ℝ)

def CardinalEqualityStatement : Prop :=
  minimumUniversalComparisonCardinal = minimumDominatingCardinal

/-- The same witness works for every index and every escaping path.
The quotient is below every positive bound at arbitrarily late times. This
is stated directly rather than as `Filter.liminf q atTop = 0`, which in `ℝ`
also holds when `q` tends to infinity (the `sSup` junk value). -/
def SmallMenuStatement : Prop :=
  ∀ (ι : Type) (F : ι → ℝ → ℝ), (∀ i, Tendsto (F i) atTop atTop) →
    Cardinal.mk ι < minimumDominatingCardinal →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧
      ∀ i : ι, ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
        ∀ η : ℝ, 0 < η → ∃ᶠ t in atTop, ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖) < η

def CardinalBoundsStatement : Prop :=
  ℵ₀ < minimumUniversalComparisonCardinal ∧ minimumUniversalComparisonCardinal ≤ 𝔠

/-- A single counterexample defeats a small menu and every positive real power. -/
def SmallMenuAndPowersStatement : Prop :=
  ∀ (ι : Type) (F : ι → ℝ → ℝ), (∀ i, Tendsto (F i) atTop atTop) →
    Cardinal.mk ι < minimumDominatingCardinal →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧
      (∀ i : ι, ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
        ∀ η : ℝ, 0 < η → ∃ᶠ t in atTop, ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖) < η) ∧
      ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
        ∀ η : ℝ, 0 < η → ∃ᶠ t in atTop, ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε < η

end Erdos514.CardinalPublication

namespace Erdos514.CardinalPublication

/-- The least size of a universal family of divergent comparisons is the dominating number. -/
theorem exact_cardinal_threshold : CardinalEqualityStatement := by
  sorry

/-- One transcendental entire function defeats every member of a smaller family. -/
theorem small_menu_exact_liminf : SmallMenuStatement := by
  sorry

/-- The same counterexample also defeats every positive real power of the maximum modulus. -/
theorem small_menu_and_all_powers : SmallMenuAndPowersStatement := by
  sorry

end Erdos514.CardinalPublication
