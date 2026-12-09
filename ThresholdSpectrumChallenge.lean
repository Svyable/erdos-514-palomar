module

public import Mathlib

/-! Independent statement surface for the four growth-comparison cardinal
thresholds and their full feasible-cardinal spectra. Definition bodies
are copied from the proof modules at 3082e9dd49b1c2ba7b35d08385a0171f198d20dedea1a10acfefb4175887405d.
The Challenge imports Mathlib alone; its placeholders are not proofs. -/

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal BigOperators
attribute [local instance] Polynomial.algebraPi

namespace Erdos514

def IsPathToInfinity (γ : ℝ → ℂ) : Prop :=
  Continuous γ ∧ Tendsto (fun t ↦ ‖γ t‖) atTop atTop

noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖

end Erdos514

namespace Erdos514.DominatingThreshold
universe u

def Dominating {ι : Type u} (H : ι → ℕ → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, ∃ i : ι, ∀ᶠ n in atTop, g n ≤ H i n

def UniversalMenu {ι : Type u} (F : ι → ℝ → ℝ) : Prop :=
  (∀ i, Tendsto (F i) atTop atTop) ∧
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
    ∃ i : ι, ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
      Tendsto (fun t => ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) atTop atTop

end Erdos514.DominatingThreshold

namespace Erdos514.DominatingThreshold
universe u

def dominatingSizes : Set Cardinal.{0} :=
  {c | ∃ H : c.out → ℕ → ℕ, Dominating H}

def universalSizes : Set Cardinal.{0} :=
  {c | ∃ F : c.out → ℝ → ℝ, UniversalMenu F}

noncomputable def dominatingNumber : Cardinal.{0} := sInf dominatingSizes

noncomputable def universalNumber : Cardinal.{0} := sInf universalSizes

end Erdos514.DominatingThreshold

namespace Erdos514.GrowthThreshold
open DominatingThreshold

def UnboundedFamily {ι : Type} (H : ι → ℕ → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, ∃ i : ι, ∃ᶠ n : ℕ in atTop, g n < H i n

def WeakMenu {ι : Type} (F : ι → ℝ → ℝ) : Prop :=
  (∀ i, Tendsto (F i) atTop atTop) ∧
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
    ∃ i : ι, ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
      Tendsto (fun t => ‖f (γ t)‖) atTop atTop ∧
      ∀ L T : ℝ, ∃ t : ℝ, T ≤ t ∧
        L ≤ ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)

def unboundedSizes : Set Cardinal.{0} :=
  {c | ∃ H : c.out → ℕ → ℕ, UnboundedFamily H}

def weakSizes : Set Cardinal.{0} :=
  {c | ∃ F : c.out → ℝ → ℝ, WeakMenu F}

noncomputable def boundingNumber : Cardinal.{0} := sInf unboundedSizes

noncomputable def weakNumber : Cardinal.{0} := sInf weakSizes

end Erdos514.GrowthThreshold

namespace Erdos514.TukeyThreshold
open DominatingThreshold GrowthThreshold

def StrongSuccess (f : ℂ → ℂ) (Φ : ℝ → ℝ) : Prop :=
  ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
    Tendsto (fun t => ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)) atTop atTop

def WeakSuccess (f : ℂ → ℂ) (Φ : ℝ → ℝ) : Prop :=
  ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧ Tendsto (fun t => ‖f (γ t)‖) atTop atTop ∧
    ∀ L T : ℝ, ∃ t : ℝ, T ≤ t ∧ L ≤ ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)

def StrongResistant {ι : Type} (f : ι → ℂ → ℂ) : Prop :=
  (∀ j, Differentiable ℂ (f j) ∧ Transcendental ℂ[X] (f j)) ∧
  ∀ Φ : ℝ → ℝ, Tendsto Φ atTop atTop → ∃ j, ¬ StrongSuccess (f j) Φ

def WeakResistant {ι : Type} (f : ι → ℂ → ℂ) : Prop :=
  (∀ j, Differentiable ℂ (f j) ∧ Transcendental ℂ[X] (f j)) ∧
  ∀ Φ : ℝ → ℝ, Tendsto Φ atTop atTop → ∃ j, ¬ WeakSuccess (f j) Φ

def strongResistSizes : Set Cardinal.{0} :=
  {c | ∃ f : c.out → ℂ → ℂ, StrongResistant f}

def weakResistSizes : Set Cardinal.{0} :=
  {c | ∃ f : c.out → ℂ → ℂ, WeakResistant f}

noncomputable def strongResistNumber : Cardinal.{0} := sInf strongResistSizes

noncomputable def weakResistNumber : Cardinal.{0} := sInf weakResistSizes

end Erdos514.TukeyThreshold

namespace Erdos514.SmallMenu
open DominatingThreshold

theorem feasible_sizes_eq :
    universalSizes = dominatingSizes := by
  sorry

end Erdos514.SmallMenu

namespace Erdos514.GrowthThreshold
open DominatingThreshold

theorem weak_sizes_eq :
    weakSizes = unboundedSizes := by
  sorry

end Erdos514.GrowthThreshold

namespace Erdos514.TukeyThreshold
open DominatingThreshold GrowthThreshold

theorem strongResist_sizes_eq :
    strongResistSizes = unboundedSizes := by
  sorry

end Erdos514.TukeyThreshold

namespace Erdos514.TukeyThreshold
open DominatingThreshold GrowthThreshold

theorem weakResist_sizes_eq :
    weakResistSizes = dominatingSizes := by
  sorry

end Erdos514.TukeyThreshold

namespace Erdos514.TukeyThreshold
open DominatingThreshold GrowthThreshold

theorem four_thresholds :
    weakNumber = boundingNumber ∧ universalNumber = dominatingNumber ∧
      strongResistNumber = boundingNumber ∧ weakResistNumber = dominatingNumber := by
  sorry

end Erdos514.TukeyThreshold
