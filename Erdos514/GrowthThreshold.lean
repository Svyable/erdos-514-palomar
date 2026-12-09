module

public import Erdos514.SmallMenu

/-! Proposed weak threshold refinement. All statements use explicit
tail quantifiers instead of real-valued limsup junk values.
No new analytic existence axiom is introduced. -/

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal BigOperators
attribute [local instance] Polynomial.algebraPi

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

def hull (h : ℕ → ℕ) (k : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), h j

theorem le_hull {h : ℕ → ℕ} {n k : ℕ} (hnk : n ≤ k) : h n ≤ hull h k := by
  unfold hull
  exact Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))

theorem step_hull_le {h : ℕ → ℕ} {n : ℕ} {u : ℝ}
    (hn : 1 ≤ n) (hu : u < (h n : ℝ)) :
    stepComparison (hull h) u ≤ (n : ℝ) := by
  apply csSup_le (stepCandidates_nonempty _ _)
  intro y hy
  rcases Set.mem_insert_iff.mp hy with hy | hy
  · rw [hy]
    exact_mod_cast hn
  · obtain ⟨k, hk, rfl⟩ := hy
    have hkn : k ≤ n := by
      by_contra hkn
      have hh : h n ≤ max k (hull h k) :=
        (le_hull (h := h) (show n ≤ k by omega)).trans (le_max_right _ _)
      have hh' : (h n : ℝ) ≤ ((max k (hull h k) : ℕ) : ℝ) := by
        exact_mod_cast hh
      exact (not_le_of_gt hu) (hh'.trans hk)
    exact_mod_cast hkn

/-- The weak upper bound is purely a selection lemma, valid for any
diverging numerator and arbitrary real comparison input. -/
theorem weak_of_unbounded_on_path {ι : Type} (H : ι → ℕ → ℕ)
    (hH : UnboundedFamily H) (A B : ℝ → ℝ) (hA : Tendsto A atTop atTop) :
    ∃ i : ι, ∀ L T : ℝ, ∃ t : ℝ, T ≤ t ∧
      L ≤ A t / stepComparison (hull (H i)) (B t) := by
  have hex (n : ℕ) : ∃ t : ℝ, (n : ℝ) ≤ t ∧ (n : ℝ)^2 ≤ A t := by
    obtain ⟨t, ht, ha⟩ := ((eventually_ge_atTop (n : ℝ)).and
      (hA.eventually_ge_atTop ((n : ℝ)^2))).exists
    exact ⟨t, ht, ha⟩
  choose t ht ha using hex
  choose g hg using fun n => exists_nat_ge (B (t n))
  obtain ⟨i, hi⟩ := hH g
  refine ⟨i, fun L T => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (max L T))
  obtain ⟨n, hn, hnN⟩ := (hi.and_eventually (eventually_ge_atTop N)).exists
  have hncast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  have hlarge := hN.trans hncast
  have hn1' : (1 : ℝ) ≤ n := (le_max_left _ _).trans hlarge
  have hn1 : 1 ≤ n := by exact_mod_cast hn1'
  have hL : L ≤ (n : ℝ) := (le_max_left L T).trans ((le_max_right _ _).trans hlarge)
  have hT : T ≤ (n : ℝ) := (le_max_right L T).trans ((le_max_right _ _).trans hlarge)
  have hlt : (g n : ℝ) < (H i n : ℝ) := by exact_mod_cast hn
  have hp := step_hull_le (h := H i) hn1 ((hg n).trans_lt hlt)
  have hpos : 0 < stepComparison (hull (H i)) (B (t n)) :=
    zero_lt_one.trans_le (stepComparison_one_le _ _)
  refine ⟨t n, hT.trans (ht n), (le_div_iff₀ hpos).2 ?_⟩
  calc
    L * stepComparison (hull (H i)) (B (t n)) ≤
        (n : ℝ) * stepComparison (hull (H i)) (B (t n)) :=
      mul_le_mul_of_nonneg_right hL hpos.le
    _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ A (t n) := by simpa only [pow_two] using ha n

theorem weak_menu_of_unbounded {ι : Type} (H : ι → ℕ → ℕ)
    (hH : UnboundedFamily H) : WeakMenu (fun i => stepComparison (hull (H i))) := by
  refine ⟨fun i => stepComparison_tendsto _, ?_⟩
  intro f hf htrans
  obtain ⟨γ, hγ, hpoly, _⟩ := adaptive_comparison f hf htrans
  have hescape : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    simpa using hpoly 0
  obtain ⟨i, hi⟩ := weak_of_unbounded_on_path H hH
    (fun t => ‖f (γ t)‖) (fun t => maxModulus f ‖γ t‖) hescape
  exact ⟨i, γ, hγ, hescape, hi⟩

theorem common_bound_of_not_unbounded {ι : Type} (H : ι → ℕ → ℕ)
    (h : ¬ UnboundedFamily H) : ∃ g : ℕ → ℕ, ∀ i, ∀ᶠ n in atTop, H i n ≤ g n := by
  by_contra hn
  apply h
  intro g
  by_contra hnone
  apply hn
  refine ⟨g, fun i => ?_⟩
  by_contra hi
  exact hnone ⟨i, (not_eventually.mp hi).mono fun n hn => lt_of_not_ge hn⟩

noncomputable def shiftedThreshold (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop)
    (n : ℕ) : ℕ := threshold Φ hΦ (Real.exp (((n : ℝ) + 1) ^ ((n : ℝ) + 1)))

/-- If thresholds have a common eventual upper bound, one entire
function forces eventual smallness along every admissible path.
Use the actual localized spike family to extend the integer
envelope to the intervening real radii. -/
theorem eventual_zero_of_bounded_thresholds {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop)
    (hb : ∃ g : ℕ → ℕ, ∀ i, ∀ᶠ n in atTop, shiftedThreshold (F i) (hF i) n ≤ g n) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧
      ∀ i : ι, ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
        Tendsto (fun t => ‖f (γ t)‖) atTop atTop →
        ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop,
          0 ≤ ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖) ∧
          ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖) < η := by
  obtain ⟨g, hg⟩ := hb
  obtain ⟨U, ho, hd, hex⟩ := SectorSpikes.localized_spikes
  let S : LocalizedEnvelope.SpikeFamily g :=
    ⟨U, ho, hd, fun n => Classical.choice (hex n _)⟩
  refine ⟨S.sum, S.differentiable_sum, S.transcendental_sum, S.maxModulus_tendsto, ?_⟩
  intro i γ hγ hesc η hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg i)
  obtain ⟨C, hC⟩ := S.finite_order_on_paths γ hγ hesc
  obtain ⟨K, hK⟩ := exists_nat_ge (max (N : ℝ) (max 2 (max C (1 / η))))
  filter_upwards [hC, hγ.2.eventually_ge_atTop (K : ℝ)] with t ht hr
  let r : ℝ := ‖γ t‖
  let n : ℕ := ⌊r⌋₊
  have hnr : (n : ℝ) ≤ r := Nat.floor_le (norm_nonneg _)
  have hrn : r < (n : ℝ) + 1 := Nat.lt_floor_add_one r
  have hKn : K ≤ n := by
    by_contra h
    have hle : n + 1 ≤ K := by omega
    have hle' : (n : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hle
    exact (not_lt_of_ge (hle'.trans hr)) hrn
  have hcast : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKn
  have hall := hK.trans hcast
  have hNN : N ≤ n := by exact_mod_cast (le_max_left (N : ℝ) _).trans hall
  have hn2' : (2 : ℝ) ≤ n :=
    (le_max_left (2 : ℝ) _).trans ((le_max_right _ _).trans hall)
  have hn2 : 2 ≤ n := by exact_mod_cast hn2'
  have hCn : C ≤ (n : ℝ) :=
    (le_max_left C _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hall))
  have hηn : 1 / η ≤ (n : ℝ) :=
    (le_max_right C _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hall))
  have hr1 : 1 ≤ r := by linarith
  have hpeak : (g n : ℝ) ≤ maxModulus S.sum r := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    have hpoint : ‖S.point k‖ ≤ r := by
      rw [S.point_norm]
      rw [hk] at hnr
      push_cast at hnr
      exact hnr
    have hlow := S.peak_lower k
    rw [hk]
    exact (show (g (k + 2) : ℝ) ≤ ‖S.sum (S.point k)‖ by
      linarith [Real.exp_pos ((k : ℝ) + 2)]).trans
      (S.le_maxModulus_of_norm_le (by linarith : 0 < r) hpoint)
  have hthreshold : (shiftedThreshold (F i) (hF i) n : ℝ) ≤ (g n : ℝ) := by
    exact_mod_cast hN n hNN
  let x : ℝ := (n : ℝ) + 1
  have hbig : Real.exp (x ^ x) ≤ F i (maxModulus S.sum r) :=
    threshold_spec (F i) (hF i) _ _ (hthreshold.trans hpeak)
  have hden : 0 < F i (maxModulus S.sum r) := (Real.exp_pos _).trans_le hbig
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hpow : r ^ C ≤ x ^ (x - 1) := by
    calc
      _ ≤ r ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hCn
      _ ≤ x ^ (n : ℝ) := Real.rpow_le_rpow (by linarith : 0 ≤ r) hrn.le (by positivity)
      _ = x ^ (x - 1) := by congr 1; dsimp [x]; ring
  have hnum : ‖S.sum (γ t)‖ ≤ Real.exp (x ^ (x - 1)) :=
    ht.trans (Real.exp_le_exp.mpr hpow)
  have hxpos : 0 < x := by linarith
  have hinv : 1 / x < η := by
    have hlt : 1 / η < x := by dsimp [x]; linarith
    apply (div_lt_iff₀ hxpos).2
    nlinarith [(div_lt_iff₀ hη).mp hlt]
  refine ⟨div_nonneg (norm_nonneg _) hden.le, ?_⟩
  calc
    ‖S.sum (γ t)‖ / F i (maxModulus S.sum r)
        ≤ Real.exp (x ^ (x - 1)) / Real.exp (x ^ x) :=
      div_le_div₀ (Real.exp_pos _).le hnum (Real.exp_pos _) hbig
    _ ≤ 1 / x := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith [SmallMenu.exp_rpow_le hx (le_refl (x - 1))]
    _ < η := hinv

theorem unbounded_thresholds_of_weak {ι : Type} (F : ι → ℝ → ℝ) (hF : WeakMenu F) :
    UnboundedFamily (fun i => shiftedThreshold (F i) (hF.1 i)) := by
  by_contra h
  obtain ⟨f, hf, ht, _, hs⟩ := eventual_zero_of_bounded_thresholds F hF.1
    (common_bound_of_not_unbounded _ h)
  obtain ⟨i, γ, hγ, he, hi⟩ := hF.2 f hf ht
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hs i γ hγ he 1 zero_lt_one)
  obtain ⟨t, htt, htq⟩ := hi 1 T
  exact (not_lt_of_ge htq) (hT t htt).2

theorem weak_sizes_eq : weakSizes = unboundedSizes := by
  apply Set.Subset.antisymm
  · rintro c ⟨F, hF⟩
    exact ⟨fun i => shiftedThreshold (F i) (hF.1 i), unbounded_thresholds_of_weak F hF⟩
  · rintro c ⟨H, hH⟩
    exact ⟨fun i => stepComparison (hull (H i)), weak_menu_of_unbounded H hH⟩

theorem exact_weak_threshold : weakNumber = boundingNumber := by
  unfold weakNumber boundingNumber
  rw [weak_sizes_eq]

theorem unbounded_of_dominating {ι : Type} (H : ι → ℕ → ℕ)
    (hH : Dominating H) : UnboundedFamily H := by
  intro g
  obtain ⟨i, hi⟩ := hH (fun n => g n + 1)
  exact ⟨i, hi.frequently.mono fun n hn => lt_of_lt_of_le (Nat.lt_succ_self _) hn⟩

theorem unboundedSizes_nonempty : unboundedSizes.Nonempty := by
  obtain ⟨c, H, hH⟩ := dominatingSizes_nonempty
  exact ⟨c, H, unbounded_of_dominating H hH⟩

theorem boundingNumber_isLeast : IsLeast unboundedSizes boundingNumber :=
  ⟨csInf_mem unboundedSizes_nonempty, fun _ h => csInf_le' h⟩

theorem weakNumber_isLeast : IsLeast weakSizes weakNumber := by
  rw [exact_weak_threshold, weak_sizes_eq]
  exact boundingNumber_isLeast

theorem boundingNumber_le_dominatingNumber : boundingNumber ≤ dominatingNumber := by
  obtain ⟨H, hH⟩ := dominatingNumber_isLeast.1
  exact boundingNumber_isLeast.2 ⟨H, unbounded_of_dominating H hH⟩

/-- Countable families have a common eventual bound by diagonal summation. -/
theorem not_unbounded_of_countable {ι : Type} [Countable ι] (H : ι → ℕ → ℕ) :
    ¬ UnboundedFamily H := by
  intro hH
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨i, _⟩ := hH 0
    exact hι.elim i
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    obtain ⟨i, hi⟩ := hH (fun n => ∑ k ∈ Finset.range (n + 1), H (e k) n)
    obtain ⟨k, rfl⟩ := he i
    obtain ⟨n, hn, hkn⟩ := (hi.and_eventually (eventually_ge_atTop k)).exists
    have hle : H (e k) n ≤ ∑ j ∈ Finset.range (n + 1), H (e j) n :=
      Finset.single_le_sum (f := fun j => H (e j) n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))
    exact (not_lt_of_ge hle) hn

theorem aleph0_lt_boundingNumber : ℵ₀ < boundingNumber := by
  obtain ⟨H, hH⟩ := boundingNumber_isLeast.1
  by_contra hle
  have hc : Countable boundingNumber.out := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_out]
    exact le_of_not_gt hle
  exact not_unbounded_of_countable H hH

end Erdos514.GrowthThreshold
