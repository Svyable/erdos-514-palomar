module

public import Erdos514.CardinalStatement
public import Erdos514.SmallMenu

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.CardinalPublication

theorem radial_envelope : RadialEnvelopeStatement :=
  SectorSpikes.haymanEnvelope

theorem exact_cardinal_threshold : CardinalEqualityStatement :=
  SectorSpikes.exact_threshold_unconditional

theorem small_menu_exact_liminf : SmallMenuStatement := by
  intro ι F hF hsmall
  obtain ⟨f, hf, ht, hM, hsmall'⟩ := SmallMenu.small_menu_liminf F hF hsmall
  refine ⟨f, hf, ht, hM, ?_⟩
  intro i γ hγ
  exact Liminf.frequently_small (hsmall' i γ hγ)

theorem cardinal_bounds : CardinalBoundsStatement :=
  ⟨SmallMenu.aleph0_lt_universalNumber, SmallMenu.universalNumber_le_continuum⟩

/-- Adjoin a countable coinitial set of positive exponents. No regularity
of the dominating cardinal is required, only its uncountability. -/
theorem small_menu_and_all_powers : SmallMenuAndPowersStatement := by
  intro ι F hF hsmall
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hepos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  let G : ι ⊕ ℕ → ℝ → ℝ :=
    Sum.elim F (fun n u => u ^ e n)
  have hG (j : ι ⊕ ℕ) : Tendsto (G j) atTop atTop := by
    cases j with
    | inl i => exact hF i
    | inr n => exact tendsto_rpow_atTop (hepos n)
  have hd : ℵ₀ < minimumDominatingCardinal :=
    SmallMenu.aleph0_lt_dominatingNumber
  have hGsmall : Cardinal.mk (ι ⊕ ℕ) < minimumDominatingCardinal := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
    exact Cardinal.add_lt_of_lt hd.le hsmall hd
  obtain ⟨f, hf, ht, hM, hcounter⟩ := SmallMenu.small_menu_liminf G hG hGsmall
  refine ⟨f, hf, ht, hM, ?_, ?_⟩
  · intro i γ hγ
    exact Liminf.frequently_small (hcounter (Sum.inl i) γ hγ)
  · intro ε hε γ hγ
    obtain ⟨n, hn⟩ := exists_nat_ge (1 / ε)
    have hεn : e n ≤ ε := by
      dsimp [e]
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      have h := (div_le_iff₀ hε).mp hn
      nlinarith
    have hMγ := hM.comp hγ.2
    apply Liminf.frequently_small
    intro η hη T
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hMγ.eventually_ge_atTop 1)
    obtain ⟨t, ht, hlt⟩ := hcounter (Sum.inr n) γ hγ η hη (max T T₀)
    have hbase : 1 ≤ maxModulus f ‖γ t‖ := hT₀ t ((le_max_right _ _).trans ht)
    have hpow := Real.rpow_le_rpow_of_exponent_le hbase hεn
    have hpos := Real.rpow_pos_of_pos (zero_lt_one.trans_le hbase) (e n)
    refine ⟨t, (le_max_left _ _).trans ht, ?_⟩
    change ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ e n < η at hlt
    exact (div_le_div₀ (norm_nonneg _) le_rfl hpos hpow).trans_lt hlt

end Erdos514.CardinalPublication
