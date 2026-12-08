module

public import Erdos514.GrowthThreshold

/-! Function-side thresholds, completing the comparison-side pair
`(weakNumber, universalNumber) = (𝔟, 𝔡)`.

On the function side we ask how many transcendental entire functions are
needed so that no single divergent comparison succeeds for all of them.
For sustained success (quotient tending to infinity along some path) the
answer is `𝔟`; for intermittent success (quotient frequently large along
some path on which `|f|` tends to infinity) it is `𝔡`. Together with the
comparison side this is the pattern of a Galois–Tukey equivalence between
the growth-comparison relation and eventual domination on `ℕ → ℕ`; the
four theorems below are the four cardinal consequences of that
equivalence. No new analytic input is used: only the adaptive comparison,
the step comparison, the radial envelope and the localized spikes. -/

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.TukeyThreshold

open DominatingThreshold GrowthThreshold

/-- Sustained success: the quotient tends to infinity along some path
to infinity. -/
def StrongSuccess (f : ℂ → ℂ) (Φ : ℝ → ℝ) : Prop :=
  ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
    Tendsto (fun t => ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)) atTop atTop

/-- Intermittent success: along some path on which `|f|` tends to
infinity, the quotient is above every bound at arbitrarily late times. -/
def WeakSuccess (f : ℂ → ℂ) (Φ : ℝ → ℝ) : Prop :=
  ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧ Tendsto (fun t => ‖f (γ t)‖) atTop atTop ∧
    ∀ L T : ℝ, ∃ t : ℝ, T ≤ t ∧ L ≤ ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)

/-- A family of transcendental entire functions that no single divergent
comparison handles with sustained success. -/
def StrongResistant {ι : Type} (f : ι → ℂ → ℂ) : Prop :=
  (∀ j, Differentiable ℂ (f j) ∧ Transcendental ℂ[X] (f j)) ∧
  ∀ Φ : ℝ → ℝ, Tendsto Φ atTop atTop → ∃ j, ¬ StrongSuccess (f j) Φ

/-- A family of transcendental entire functions that no single divergent
comparison handles even with intermittent success. -/
def WeakResistant {ι : Type} (f : ι → ℂ → ℂ) : Prop :=
  (∀ j, Differentiable ℂ (f j) ∧ Transcendental ℂ[X] (f j)) ∧
  ∀ Φ : ℝ → ℝ, Tendsto Φ atTop atTop → ∃ j, ¬ WeakSuccess (f j) Φ

def strongResistSizes : Set Cardinal.{0} :=
  {c | ∃ f : c.out → ℂ → ℂ, StrongResistant f}

def weakResistSizes : Set Cardinal.{0} :=
  {c | ∃ f : c.out → ℂ → ℂ, WeakResistant f}

noncomputable def strongResistNumber : Cardinal.{0} := sInf strongResistSizes
noncomputable def weakResistNumber : Cardinal.{0} := sInf weakResistSizes

/-- Coding for sustained success: each function has an integer threshold
sequence, and every eventual upper bound of it yields a step comparison
with sustained success. -/
theorem strong_success_of_dominates {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : Transcendental ℂ[X] f) :
    ∃ θ : ℕ → ℕ, ∀ h : ℕ → ℕ, (∀ᶠ n in atTop, θ n ≤ h n) →
      StrongSuccess f (stepComparison h) := by
  obtain ⟨γ, hγ, _, Φ, _, hpos, hΦ, hratio⟩ := adaptive_comparison f hf ht
  refine ⟨fun n => threshold Φ hΦ (n : ℝ), fun h hi => ?_⟩
  obtain ⟨K, hK, hb⟩ := stepComparison_bound h Φ hΦ hpos hi
  refine ⟨γ, hγ, ?_⟩
  apply tendsto_atTop.2
  intro L
  filter_upwards [hratio.eventually_ge_atTop (max 0 L * K)] with t ht'
  let B := maxModulus f ‖γ t‖
  have hP : 0 < stepComparison h B :=
    zero_lt_one.trans_le (stepComparison_one_le h B)
  have hφ : 0 < Φ B := zero_lt_one.trans_le (hpos B)
  have hnum : max 0 L * K * Φ B ≤ ‖f (γ t)‖ :=
    (le_div_iff₀ hφ).mp ht'
  apply (le_div_iff₀ hP).2
  calc
    L * stepComparison h B ≤ max 0 L * stepComparison h B :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le
    _ ≤ max 0 L * (K * Φ B) :=
      mul_le_mul_of_nonneg_left (hb B) (le_max_left _ _)
    _ = max 0 L * K * Φ B := by ring
    _ ≤ _ := hnum

/-- Obstruction to sustained success: a function with a large radial
envelope and finite order on asymptotic paths forces the comparison's
thresholds to dominate the envelope eventually. -/
theorem threshold_ge_of_strong_success {f : ℂ → ℂ} {g : ℕ → ℕ}
    (hM : Tendsto (maxModulus f) atTop atTop)
    (hfin : HasFiniteOrderOnAsymptoticPaths f)
    (henv : ∀ᶠ n : ℕ in atTop, (g n : ℝ) ≤ maxModulus f (n : ℝ))
    {Φ : ℝ → ℝ} (hΦ : Tendsto Φ atTop atTop) (hs : StrongSuccess f Φ) :
    ∀ᶠ n in atTop, g n ≤ threshold Φ hΦ (Real.exp ((n : ℝ) ^ (n : ℝ))) := by
  obtain ⟨γ, hγ, hratio⟩ := hs
  have hden : Tendsto (fun t => Φ (maxModulus f ‖γ t‖)) atTop atTop :=
    hΦ.comp (hM.comp hγ.2)
  have hescape : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    refine (hratio.atTop_mul_atTop₀ hden).congr' ?_
    filter_upwards [hden.eventually_gt_atTop 0] with t ht'
    exact div_mul_cancel₀ _ ht'.ne'
  obtain ⟨C, hC⟩ := hfin γ hγ hescape
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hC.and (hratio.eventually_ge_atTop 2))
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (max C ‖γ T‖))
  filter_upwards [henv, eventually_ge_atTop N] with n hn hnN
  by_contra hnot
  have hncast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  have hnall := hN.trans hncast
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hnall
  have hnC : C ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hnall)
  have hnT : ‖γ T‖ ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hnall)
  have hgth : (threshold Φ hΦ (Real.exp ((n : ℝ) ^ (n : ℝ))) : ℝ) ≤
      (g n : ℝ) := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hnot))
  have hFbig := threshold_spec Φ hΦ (Real.exp ((n : ℝ) ^ (n : ℝ)))
    (maxModulus f (n : ℝ)) (hgth.trans hn)
  obtain ⟨t, htT, htr⟩ := intermediate_value_Ici hγ.1.norm.continuousOn hγ.2 hnT
  obtain ⟨hnum, htwo⟩ := hT t htT
  simp only at htr
  rw [htr] at hnum htwo
  have hpos : 0 < Φ (maxModulus f (n : ℝ)) :=
    (Real.exp_pos _).trans_le hFbig
  have hnum' : ‖f (γ t)‖ ≤ Φ (maxModulus f (n : ℝ)) :=
    hnum.trans ((Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hn1 hnC)).trans hFbig)
  have htwo' := (le_div_iff₀ hpos).mp htwo
  linarith

theorem strongResist_of_unbounded {ι : Type} (H : ι → ℕ → ℕ)
    (hH : UnboundedFamily H) : ∃ f : ι → ℂ → ℂ, StrongResistant f := by
  choose f hf ht hM hfin henv using fun i => SectorSpikes.haymanEnvelope (H i)
  refine ⟨f, fun j => ⟨hf j, ht j⟩, fun Φ hΦ => ?_⟩
  obtain ⟨j, hj⟩ := hH (fun n => threshold Φ hΦ (Real.exp ((n : ℝ) ^ (n : ℝ))))
  refine ⟨j, fun hs => ?_⟩
  have hev := threshold_ge_of_strong_success (hM j) (hfin j) (henv j) hΦ hs
  obtain ⟨n, hn1, hn2⟩ := (hj.and_eventually hev).exists
  exact (not_le_of_gt hn1) hn2

theorem unbounded_of_strongResist {ι : Type} (f : ι → ℂ → ℂ)
    (hf : StrongResistant f) : ∃ H : ι → ℕ → ℕ, UnboundedFamily H := by
  choose θ hθ using fun j => strong_success_of_dominates (hf.1 j).1 (hf.1 j).2
  refine ⟨θ, ?_⟩
  by_contra hnot
  obtain ⟨g, hg⟩ := common_bound_of_not_unbounded θ hnot
  obtain ⟨j, hj⟩ := hf.2 (stepComparison g) (stepComparison_tendsto g)
  exact hj (hθ j g (hg j))

theorem strongResist_sizes_eq : strongResistSizes = unboundedSizes := by
  ext c
  constructor
  · rintro ⟨f, hf⟩
    exact unbounded_of_strongResist f hf
  · rintro ⟨H, hH⟩
    exact strongResist_of_unbounded H hH

/-- Coding for intermittent success: each function has an integer
sequence such that any sequence frequently above it yields a step
comparison with intermittent success. -/
theorem weak_success_of_frequently {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : Transcendental ℂ[X] f) :
    ∃ θ : ℕ → ℕ, ∀ h : ℕ → ℕ, (∃ᶠ n in atTop, θ n < h n) →
      WeakSuccess f (stepComparison (hull h)) := by
  obtain ⟨γ, hγ, hpoly, _⟩ := adaptive_comparison f hf ht
  have hA : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    simpa using hpoly 0
  have hex (n : ℕ) : ∃ t : ℝ, (n : ℝ) ≤ t ∧ (n : ℝ)^2 ≤ ‖f (γ t)‖ := by
    obtain ⟨t, ht1, ht2⟩ := ((eventually_ge_atTop (n : ℝ)).and
      (hA.eventually_ge_atTop ((n : ℝ)^2))).exists
    exact ⟨t, ht1, ht2⟩
  choose t htn ha using hex
  choose g hg using fun n => exists_nat_ge (maxModulus f ‖γ (t n)‖)
  refine ⟨g, fun h hi => ⟨γ, hγ, hA, fun L T => ?_⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (max L T))
  obtain ⟨n, hn, hnN⟩ := (hi.and_eventually (eventually_ge_atTop N)).exists
  have hncast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  have hlarge := hN.trans hncast
  have hn1' : (1 : ℝ) ≤ n := (le_max_left _ _).trans hlarge
  have hn1 : 1 ≤ n := by exact_mod_cast hn1'
  have hL : L ≤ (n : ℝ) := (le_max_left L T).trans ((le_max_right _ _).trans hlarge)
  have hT : T ≤ (n : ℝ) := (le_max_right L T).trans ((le_max_right _ _).trans hlarge)
  have hlt : (g n : ℝ) < (h n : ℝ) := by exact_mod_cast hn
  have hp := step_hull_le (h := h) hn1 ((hg n).trans_lt hlt)
  have hpos : 0 < stepComparison (hull h) (maxModulus f ‖γ (t n)‖) :=
    zero_lt_one.trans_le (stepComparison_one_le _ _)
  refine ⟨t n, hT.trans (htn n), (le_div_iff₀ hpos).2 ?_⟩
  calc
    L * stepComparison (hull h) (maxModulus f ‖γ (t n)‖) ≤
        (n : ℝ) * stepComparison (hull h) (maxModulus f ‖γ (t n)‖) :=
      mul_le_mul_of_nonneg_right hL hpos.le
    _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ ‖f (γ (t n))‖ := by simpa only [pow_two] using ha n

/-- Obstruction to intermittent success, uniformly in the comparison:
one function defeats, with quotient tending to zero along every path on
which it tends to infinity, every comparison whose thresholds are
eventually below `g`. -/
theorem eventual_zero_of_dominated (g : ℕ → ℕ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      ∀ Φ : ℝ → ℝ, ∀ hΦ : Tendsto Φ atTop atTop,
        (∀ᶠ n in atTop, shiftedThreshold Φ hΦ n ≤ g n) → ¬ WeakSuccess f Φ := by
  let ι := {p : (Φ : ℝ → ℝ) ×' Tendsto Φ atTop atTop //
    ∀ᶠ n in atTop, shiftedThreshold p.1 p.2 n ≤ g n}
  obtain ⟨f, hf, ht, -, hs⟩ := eventual_zero_of_bounded_thresholds (ι := ι)
    (fun i => i.1.1) (fun i => i.1.2) ⟨g, fun i => i.2⟩
  refine ⟨f, hf, ht, fun Φ hΦ hle hw => ?_⟩
  obtain ⟨γ, hγ, he, hi⟩ := hw
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hs ⟨⟨Φ, hΦ⟩, hle⟩ γ hγ he 1 zero_lt_one)
  obtain ⟨t, htt, htq⟩ := hi 1 T
  exact (not_lt_of_ge htq) (hT t htt).2

theorem weakResist_of_dominating {ι : Type} (H : ι → ℕ → ℕ)
    (hH : Dominating H) : ∃ f : ι → ℂ → ℂ, WeakResistant f := by
  choose f hf ht hfail using fun i => eventual_zero_of_dominated (H i)
  refine ⟨f, fun j => ⟨hf j, ht j⟩, fun Φ hΦ => ?_⟩
  obtain ⟨j, hj⟩ := hH (fun n => shiftedThreshold Φ hΦ n)
  exact ⟨j, hfail j Φ hΦ hj⟩

theorem dominating_of_weakResist {ι : Type} (f : ι → ℂ → ℂ)
    (hf : WeakResistant f) : ∃ H : ι → ℕ → ℕ, Dominating H := by
  choose θ hθ using fun j => weak_success_of_frequently (hf.1 j).1 (hf.1 j).2
  refine ⟨θ, fun h => ?_⟩
  by_contra hnot
  obtain ⟨j, hj⟩ := hf.2 (stepComparison (hull h)) (stepComparison_tendsto _)
  apply hj (hθ j h ?_)
  have hj' : ¬ ∀ᶠ n in atTop, h n ≤ θ j n := fun hev => hnot ⟨j, hev⟩
  exact (not_eventually.mp hj').mono fun n hn => lt_of_not_ge hn

theorem weakResist_sizes_eq : weakResistSizes = dominatingSizes := by
  ext c
  constructor
  · rintro ⟨f, hf⟩
    exact dominating_of_weakResist f hf
  · rintro ⟨H, hH⟩
    exact weakResist_of_dominating H hH

theorem strongResistNumber_eq : strongResistNumber = boundingNumber := by
  unfold strongResistNumber boundingNumber
  rw [strongResist_sizes_eq]

theorem weakResistNumber_eq : weakResistNumber = dominatingNumber := by
  unfold weakResistNumber
  rw [weakResist_sizes_eq]
  rfl

/-- The four thresholds: comparison side `(𝔟, 𝔡)`, function side `(𝔟, 𝔡)`. -/
theorem four_thresholds :
    weakNumber = boundingNumber ∧ universalNumber = dominatingNumber ∧
      strongResistNumber = boundingNumber ∧ weakResistNumber = dominatingNumber :=
  ⟨exact_weak_threshold, SectorSpikes.exact_threshold_unconditional,
    strongResistNumber_eq, weakResistNumber_eq⟩

end Erdos514.TukeyThreshold
