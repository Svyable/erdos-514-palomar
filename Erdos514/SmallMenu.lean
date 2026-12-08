module

public import Erdos514.SectorSpikes

/-!
# Small menus are defeated by a single entire function

Strengthening of the cardinal threshold. For a comparison menu of size
below the dominating number, one transcendental entire function defeats
every comparison of the menu on every escaping path, with each quotient
having lower limit zero. The universal-menu lower bound is the special
case in which an index and a path would make a quotient diverge.

We also record that the dominating number is uncountable, so the
countable-menu theorem is a consequence, and the unconditional equality
of the two sets of feasible sizes.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.SmallMenu

open DominatingThreshold

/-- A dominating family indexed by any small type witnesses its size. -/
theorem mk_mem_dominatingSizes {ι : Type} (H : ι → ℕ → ℕ) (hH : Dominating H) :
    Cardinal.mk ι ∈ dominatingSizes := by
  let e : (Cardinal.mk ι).out ≃ ι := Cardinal.outMkEquiv
  refine ⟨fun j => H (e j), fun g => ?_⟩
  obtain ⟨i, hi⟩ := hH g
  exact ⟨e.symm i, by simpa using hi⟩

/-- A universal menu indexed by any small type witnesses its size. -/
theorem mk_mem_universalSizes {ι : Type} (F : ι → ℝ → ℝ) (hF : UniversalMenu F) :
    Cardinal.mk ι ∈ universalSizes := by
  let e : (Cardinal.mk ι).out ≃ ι := Cardinal.outMkEquiv
  refine ⟨fun j => F (e j), fun j => hF.1 (e j), fun f hf ht => ?_⟩
  obtain ⟨i, γ, hγ, hi⟩ := hF.2 f hf ht
  exact ⟨e.symm i, γ, hγ, by simpa using hi⟩

theorem not_dominating_of_lt {ι : Type} (H : ι → ℕ → ℕ)
    (h : Cardinal.mk ι < dominatingNumber) : ¬ Dominating H := fun hH =>
  (dominatingNumber_isLeast.2 (mk_mem_dominatingSizes H hH)).not_gt h

/-- Elementary arithmetic behind the lower-limit estimate. -/
theorem exp_rpow_le {x C : ℝ} (hx : 1 ≤ x) (hC : C ≤ x - 1) :
    Real.exp (x ^ C) ≤ Real.exp (x ^ x) * (1 / x) := by
  have hx0 : x ≠ 0 := by positivity
  have hpowC : x ^ C ≤ x ^ (x - 1) := Real.rpow_le_rpow_of_exponent_le hx hC
  have hsplit : x ^ x = x ^ (x - 1) * x := by
    have h := Real.rpow_add_one hx0 (x - 1)
    rwa [sub_add_cancel] at h
  have hge : 1 ≤ x ^ (x - 1) := Real.one_le_rpow hx (by linarith)
  have hgap : x ^ C ≤ x ^ x + (1 - x) := by nlinarith
  have hinv : Real.exp (1 - x) ≤ 1 / x := by
    have h : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
    rw [show 1 - x = -(x - 1) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) h
  calc
    Real.exp (x ^ C) ≤ Real.exp (x ^ x + (1 - x)) := Real.exp_le_exp.mpr hgap
    _ = Real.exp (x ^ x) * Real.exp (1 - x) := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le

/-- **One function defeats a whole small menu.** If a family of divergent
comparisons has fewer members than the dominating number, a single
transcendental entire function has, for every member and every escaping
path, quotients below any positive bound at arbitrarily late times. -/
theorem small_menu_liminf {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) (hsmall : Cardinal.mk ι < dominatingNumber) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧
      ∀ i : ι, ∀ γ : ℝ → ℂ, IsPathToInfinity γ → ∀ η : ℝ, 0 < η → ∀ T : ℝ,
        ∃ t : ℝ, T ≤ t ∧ ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖) < η := by
  let a : ι → ℕ → ℕ := fun i n => threshold (F i) (hF i) (Real.exp ((n : ℝ) ^ (n : ℝ)))
  have hnd := not_dominating_of_lt a hsmall
  simp only [Dominating, not_forall, not_exists] at hnd
  obtain ⟨g, hg⟩ := hnd
  obtain ⟨f, hf, ht, hM, hfin, henv⟩ := SectorSpikes.haymanEnvelope g
  refine ⟨f, hf, ht, hM, ?_⟩
  intro i γ hγ η hη T
  have hfreq : ∃ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ (n : ℝ)) ≤ F i (maxModulus f (n : ℝ)) := by
    have h1 : ∃ᶠ n in atTop, a i n < g n :=
      (not_eventually.mp (hg i)).mono fun n hn => lt_of_not_ge hn
    refine (h1.and_eventually henv).mono fun n hn => ?_
    have hcast : (a i n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast hn.1.le
    exact threshold_spec (F i) (hF i) _ _ (hcast.trans hn.2)
  have hden : Tendsto (fun t => F i (maxModulus f ‖γ t‖)) atTop atTop :=
    (hF i).comp (hM.comp hγ.2)
  by_cases hesc : Tendsto (fun t => ‖f (γ t)‖) atTop atTop
  · -- On an escaping path the growth is of finite order; cross a good radius.
    obtain ⟨C, hC⟩ := hfin γ hγ hesc
    obtain ⟨T0, hT0⟩ := eventually_atTop.1 hC
    let T1 := max T T0
    obtain ⟨N, hN⟩ := exists_nat_ge (max (max ‖γ T1‖ (C + 1)) (1 / η + 1))
    obtain ⟨n, hgood, hnN⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
    have hncast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
    have hnall := hN.trans hncast
    have hnT : ‖γ T1‖ ≤ (n : ℝ) :=
      (le_max_left _ _).trans ((le_max_left _ _).trans hnall)
    have hnC : C ≤ (n : ℝ) - 1 := by
      have := (le_max_right _ _).trans ((le_max_left _ _).trans hnall); linarith
    have hnη : 1 / η + 1 ≤ (n : ℝ) := (le_max_right _ _).trans hnall
    have hn1 : (1 : ℝ) ≤ n := by
      have : 0 < 1 / η := by positivity
      linarith
    obtain ⟨t, htT, htr⟩ := intermediate_value_Ici hγ.1.norm.continuousOn hγ.2 hnT
    simp only at htr
    have hTt : T0 ≤ t := (le_max_right _ _).trans htT
    have hnum := hT0 t hTt
    rw [htr] at hnum
    refine ⟨t, (le_max_left _ _).trans htT, ?_⟩
    rw [htr]
    have hEpos : 0 < Real.exp ((n : ℝ) ^ (n : ℝ)) := Real.exp_pos _
    have hFpos : 0 < F i (maxModulus f (n : ℝ)) := hEpos.trans_le hgood
    have hkey := exp_rpow_le hn1 hnC
    have hinv : 1 / (n : ℝ) < η := by
      rw [div_lt_iff₀ (by linarith)]
      have h := (div_le_iff₀' hη).mp ((le_add_of_nonneg_right zero_le_one).trans hnη)
      nlinarith [(div_lt_iff₀ hη).mp (lt_add_one (1 / η))]
    calc
      ‖f (γ t)‖ / F i (maxModulus f (n : ℝ))
          ≤ Real.exp ((n : ℝ) ^ C) / Real.exp ((n : ℝ) ^ (n : ℝ)) :=
        div_le_div₀ (Real.exp_pos _).le hnum hEpos hgood
      _ ≤ 1 / (n : ℝ) := by
        rw [div_le_iff₀ hEpos]; linarith [hkey]
      _ < η := hinv
  · -- Otherwise the values stay bounded at arbitrarily late times.
    rw [tendsto_atTop] at hesc
    simp only [not_forall] at hesc
    obtain ⟨B, hB⟩ := hesc
    have hBf : ∃ᶠ t in atTop, ‖f (γ t)‖ < B :=
      (not_eventually.mp hB).mono fun t ht => lt_of_not_ge ht
    obtain ⟨t, ⟨htB, hbig⟩, hT⟩ :=
      ((hBf.and_eventually (hden.eventually_gt_atTop (max B 1 / η))).and_eventually
        (eventually_ge_atTop T)).exists
    refine ⟨t, hT, ?_⟩
    have hq : 0 < max B 1 / η := by positivity
    have hFpos : 0 < F i (maxModulus f ‖γ t‖) := hq.trans hbig
    rw [div_lt_iff₀ hFpos]
    have h := (div_lt_iff₀ hη).mp hbig
    nlinarith [le_max_left B 1]

/-- No menu smaller than the dominating number is universal. -/
theorem not_universal_of_lt {ι : Type} (F : ι → ℝ → ℝ)
    (hsmall : Cardinal.mk ι < dominatingNumber) : ¬ UniversalMenu F := by
  intro hU
  obtain ⟨f, hf, ht, -, hsmall'⟩ := small_menu_liminf F hU.1 hsmall
  obtain ⟨i, γ, hγ, hratio⟩ := hU.2 f hf ht
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hratio.eventually_ge_atTop 1)
  obtain ⟨t, htT, hlt⟩ := hsmall' i γ hγ 1 zero_lt_one T
  exact (hT t htT).not_gt hlt

/-- The feasible sizes agree exactly, with no hypothesis. -/
theorem feasible_sizes_eq : universalSizes = dominatingSizes :=
  DominatingThreshold.feasible_sizes_eq SectorSpikes.haymanEnvelope

/-- A countable family never dominates. -/
theorem not_dominating_of_countable {ι : Type} [Countable ι] (H : ι → ℕ → ℕ) :
    ¬ Dominating H := by
  intro hH
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨i, _⟩ := hH 0
    exact hι.elim i
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    obtain ⟨i, hi⟩ := hH (fun n => ∑ k ∈ Finset.range (n + 1), H (e k) n + 1)
    obtain ⟨k, rfl⟩ := he i
    obtain ⟨n, hn, hkn⟩ := (hi.and (eventually_ge_atTop k)).exists
    have hle : H (e k) n ≤ ∑ j ∈ Finset.range (n + 1), H (e j) n :=
      Finset.single_le_sum (f := fun j => H (e j) n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))
    omega

/-- The dominating number is uncountable. -/
theorem aleph0_lt_dominatingNumber : ℵ₀ < dominatingNumber := by
  obtain ⟨H, hH⟩ := dominatingNumber_isLeast.1
  by_contra hle
  have hc : Countable dominatingNumber.out := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_out]
    exact le_of_not_gt hle
  exact not_dominating_of_countable H hH

/-- Hence no countable menu is universal, recovering the countable theorem. -/
theorem aleph0_lt_universalNumber : ℵ₀ < universalNumber := by
  rw [SectorSpikes.exact_threshold_unconditional]
  exact aleph0_lt_dominatingNumber

theorem dominatingNumber_le_continuum : dominatingNumber ≤ 𝔠 := by
  have hid : Dominating (fun h : ℕ → ℕ => h) := fun g =>
    ⟨g, Eventually.of_forall fun _ => le_rfl⟩
  have h := dominatingNumber_isLeast.2 (mk_mem_dominatingSizes _ hid)
  simpa [Cardinal.mk_arrow, Cardinal.aleph0_power_aleph0] using h

theorem universalNumber_le_continuum : universalNumber ≤ 𝔠 :=
  universalNumber_le_dominatingNumber.trans dominatingNumber_le_continuum

end Erdos514.SmallMenu
