module

public import Erdos514.LaplaceRotation
public import Erdos514.LocalizedEnvelope
public import Erdos514.CardinalThreshold

/-! Unconditional closure of the local spike problem. The dyadic
sectors are fixed; only the degree depends on the desired peak. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace Erdos514.SectorSpikes

open ArcRotation LaplaceKernel LocalizedEnvelope

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_ne_zero (x : ℝ) : phase x ≠ 0 := by
  exact norm_ne_zero_iff.mp (by rw [norm_phase]; exact one_ne_zero)

theorem arg_phase {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    (phase θ).arg = θ := by
  unfold phase
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I hθ

theorem re_mul_phase (z : ℂ) (θ : ℝ) :
    (z * phase θ).re = ‖z‖ * Real.cos (z.arg + θ) := by
  have hp : (‖z‖ : ℂ) * phase z.arg = z :=
    Complex.norm_mul_exp_arg_mul_I z
  conv_lhs => rw [← hp, mul_assoc, ← phase_add]
  rw [Complex.re_ofReal_mul]
  exact congrArg (fun x : ℝ => ‖z‖ * x) (Complex.exp_ofReal_mul_I_re _)

/-- Outside a cone of half-width beta, either no rotation is needed
or rotation in the sign of the argument makes the linear exponent
nonpositive. Its absolute angle is uniformly bounded away from pi/2. -/
theorem exists_rotation {β : ℝ} (hβ : 0 < β) (hβ' : β < Real.pi / 2)
    (z : ℂ) (hz : z = 0 ∨ β ≤ |z.arg|) :
    ∃ τ : ℝ, |τ| ≤ Real.pi / 2 - β / 2 ∧ (z * phase τ).re ≤ 0 := by
  have hσ : 0 ≤ Real.pi / 2 - β / 2 := by linarith
  by_cases hre : z.re ≤ 0
  · exact ⟨0, by simpa only [abs_zero] using hσ, by simpa [phase_zero] using hre⟩
  have hzn : z ≠ 0 := by
    intro he
    exact hre (by simp [he])
  have ha : β ≤ |z.arg| := hz.resolve_left hzn
  have hab : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (lt_of_not_ge hre))
  let σ : ℝ := Real.pi / 2 - β / 2
  by_cases hsign : 0 ≤ z.arg
  · refine ⟨σ, by simpa [σ, abs_of_nonneg hσ], ?_⟩
    rw [re_mul_phase]
    apply mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · rw [abs_of_nonneg hsign] at ha
      dsimp [σ]
      linarith
    · rw [abs_of_nonneg hsign] at hab
      dsimp [σ]
      linarith [Real.pi_pos]
  · refine ⟨-σ, by rw [abs_neg, abs_of_nonneg (show 0 ≤ σ from hσ)], ?_⟩
    rw [re_mul_phase]
    apply mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
    rw [← Real.cos_neg (z.arg + -σ)]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · rw [abs_of_nonpos (le_of_not_ge hsign)] at ha
      dsimp [σ]
      linarith
    · rw [abs_of_nonpos (le_of_not_ge hsign)] at hab
      dsimp [σ]
      linarith [Real.pi_pos]

/-- One degree threshold works uniformly outside the whole cone. -/
theorem eventually_exterior_bound {β : ℝ} (hβ : 0 < β) (hβ' : β < Real.pi / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ z : ℂ,
      (z = 0 ∨ β ≤ |z.arg|) → ‖spike k z‖ ≤ C := by
  let σ := Real.pi / 2 - β / 2
  let α := Real.pi / 2 - β / 4
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hα' : α < Real.pi / 2 := by dsimp [α]; linarith
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα'⟩
  refine ⟨Real.exp (Real.cos α) / Real.cos α, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * σ / β)
  filter_upwards [eventually_ge_atTop N] with k hk z hz
  obtain ⟨τ, hτ, hzτ⟩ := exists_rotation hβ hβ' z hz
  let θ : ℝ := τ / ((k : ℝ) + 1)
  have hK : 0 < (k : ℝ) + 1 := by positivity
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hsize : 4 * σ ≤ β * ((k : ℝ) + 1) := by
    have h := (div_le_iff₀ hβ).mp (hN.trans hk')
    nlinarith
  have hθ : ((k + 2 : ℕ) : ℝ) * |θ| ≤ α := by
    dsimp [θ]
    rw [abs_div, abs_of_pos hK]
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hτ (show 0 ≤ (k : ℝ) + 2 by positivity)
    have haux : ((k : ℝ) + 2) * σ ≤ α * ((k : ℝ) + 1) := by
      dsimp [α, σ] at *
      nlinarith
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hK).2 (hmul.trans haux)
  have hp : phase θ ^ (k + 1) = phase τ := by
    rw [phase_pow]
    congr 1
    push_cast
    dsimp [θ]
    field_simp
  apply spike_exterior_of_angle k z hα hα' hθ
  simpa only [hp] using hzτ

noncomputable def center (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)
noncomputable def width (n : ℕ) : ℝ := center n / 8

theorem center_pos (n : ℕ) : 0 < center n := by unfold center; positivity
theorem center_le_half (n : ℕ) : center n ≤ 1 / 2 := by
  unfold center
  rw [pow_succ]
  have hp : (1 / 2 : ℝ) ^ n ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem center_separated {i j : ℕ} (h : i < j) : center j ≤ center i / 2 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
  rw [hd]
  unfold center
  have he : i + 1 + d + 1 = (i + 1 + 1) + d := by omega
  rw [he, pow_add (1 / 2 : ℝ) (i + 1 + 1) d, pow_succ (1 / 2 : ℝ) (i + 1)]
  have hp : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnon : 0 ≤ (1 / 2 : ℝ) ^ (i + 1) * (1 / 2) := by positivity
  calc
    _ ≤ (1 / 2 : ℝ) ^ (i + 1) * (1 / 2) * 1 :=
      mul_le_mul_of_nonneg_left hp hnon
    _ = _ := by ring

/-- Open angular intervals within the slit plane. -/
def region (n : ℕ) : Set ℂ :=
  {z | z ∈ Complex.slitPlane ∧ center n - width n < z.arg ∧ z.arg < center n + width n}

theorem region_open (n : ℕ) : IsOpen (region n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨hs, hl, hu⟩ := hz
  have harg := Complex.continuousAt_arg hs
  exact Filter.inter_mem (Complex.isOpen_slitPlane.mem_nhds hs)
    (Filter.inter_mem (harg (Ioi_mem_nhds hl)) (harg (Iio_mem_nhds hu)))

theorem region_disjoint (i j : ℕ) (hij : i ≠ j) : Disjoint (region i) (region j) := by
  apply Set.disjoint_left.2
  intro z hi hj
  obtain ⟨hil, hiu⟩ : center i - width i < z.arg ∧ z.arg < center i + width i := hi.2
  obtain ⟨hjl, hju⟩ : center j - width j < z.arg ∧ z.arg < center j + width j := hj.2
  rcases lt_or_gt_of_ne hij with h | h
  · have hc := center_separated h
    unfold width at hil hiu hjl hju
    linarith [center_pos i, center_pos j]
  · have hc := center_separated h
    unfold width at hil hiu hjl hju
    linarith [center_pos i, center_pos j]

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) + 3 / 2

noncomputable def normalize (n : ℕ) (z : ℂ) : ℂ :=
  ((scale n)⁻¹ : ℝ) * (phase (-center n) * z)

noncomputable def peakPoint (n : ℕ) : ℂ := ((n : ℝ) + 2 : ℝ) * phase (center n)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem norm_normalize (n : ℕ) (z : ℂ) : ‖normalize n z‖ = ‖z‖ / scale n := by
  unfold normalize
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (scale_pos n).le),
    norm_phase, one_mul]
  ring

theorem peak_norm (n : ℕ) : ‖peakPoint n‖ = (n : ℝ) + 2 := by
  unfold peakPoint
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_phase, mul_one]

theorem normalized_peak (n : ℕ) :
    normalize n (peakPoint n) = (((n : ℝ) + 2) / scale n : ℝ) := by
  have hp : phase (-center n) * phase (center n) = 1 := by
    rw [← phase_add, neg_add_cancel, phase_zero]
  unfold normalize peakPoint
  push_cast
  calc
    _ = ((scale n : ℂ)⁻¹ * ((n : ℂ) + 2)) *
        (phase (-center n) * phase (center n)) := by ring
    _ = _ := by rw [hp, mul_one]; ring

theorem peak_mem (n : ℕ) : peakPoint n ∈ region n := by
  have hπ : Real.pi > 1 := by linarith [Real.pi_gt_three]
  have hc := center_pos n
  have hch := center_le_half n
  have harg : (peakPoint n).arg = center n := by
    unfold peakPoint
    rw [Complex.arg_real_mul _ (by positivity)]
    exact arg_phase ⟨by linarith, by linarith⟩
  have hne : peakPoint n ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [peak_norm]
    positivity
  refine ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨by rw [harg]; linarith, hne⟩, ?_, ?_⟩
  · rw [harg]
    unfold width
    linarith
  · rw [harg]
    unfold width
    linarith

/-- If the normalized point is inside the small cone, the original
point lies in its dyadic sector. Prove this direction to avoid any
branch-cut ambiguity for points outside the cone. -/
theorem mem_region_of_normalized (n : ℕ) {z : ℂ} (hz : normalize n z ≠ 0)
    (harg : |(normalize n z).arg| < width n) : z ∈ region n := by
  let w := normalize n z
  have hπ : Real.pi > 1 := by linarith [Real.pi_gt_three]
  have hc := center_pos n
  have hch := center_le_half n
  have hp : phase (center n) * phase (-center n) = 1 := by
    rw [← phase_add, add_neg_cancel, phase_zero]
  have hrew : z = (scale n : ℂ) * (phase (center n) * w) := by
    dsimp [w, normalize]
    push_cast
    calc
      _ = z * 1 := by ring
      _ = z * (phase (center n) * phase (-center n)) := by rw [hp]
      _ = _ := by
        have hsc : (scale n : ℂ) ≠ 0 := by exact_mod_cast (scale_pos n).ne'
        field_simp [hsc] <;> ring
  have hθ : (phase (center n)).arg = center n := arg_phase ⟨by linarith, by linarith⟩
  have hbounds : -width n < w.arg ∧ w.arg < width n := abs_lt.mp harg
  have hsum : (phase (center n)).arg + w.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [hθ]
    unfold width at hbounds
    exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩
  have ha : z.arg = center n + w.arg := by
    rw [hrew, Complex.arg_real_mul _ (scale_pos n),
      Complex.arg_mul (phase_ne_zero _) hz hsum, hθ]
  have hne : z ≠ 0 := by
    rw [hrew]
    exact mul_ne_zero (by exact_mod_cast (scale_pos n).ne') (mul_ne_zero (phase_ne_zero _) hz)
  unfold width at hbounds
  refine ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨by rw [ha]; linarith [hbounds.2], hne⟩, ?_, ?_⟩
  · rw [ha]
    unfold width
    linarith [hbounds.1]
  · rw [ha]
    unfold width
    linarith [hbounds.2]

theorem normalized_outside (n : ℕ) {z : ℂ} (hz : z ∉ region n) :
    normalize n z = 0 ∨ width n ≤ |(normalize n z).arg| := by
  by_cases h : normalize n z = 0
  · exact Or.inl h
  · right
    by_contra hn
    exact hz (mem_region_of_normalized n h (lt_of_not_ge hn))

/-- The fixed-degree global bound absorbs the scaling and the total
summable error into a finite power of the radius. -/
theorem scaled_finite_order (n k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, ∀ z : ℂ, ‖z‖ = r →
      ‖(a : ℂ) * spike k (normalize n z)‖ + error ≤ Real.exp (r ^ C) := by
  let m : ℕ := k + 2
  let D : ℝ := a + |error| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨((m + 1 : ℕ) : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 ((2 : ℝ) ^ m + D))] with r hr z hz
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hscale : 1 ≤ scale n := by unfold scale; linarith [show 0 ≤ (n : ℝ) by positivity]
  have hn : ‖normalize n z‖ ≤ r := by
    rw [norm_normalize, hz]
    apply (div_le_iff₀ (scale_pos n)).2
    nlinarith
  have hpow : (‖normalize n z‖ + 1) ^ m ≤ (2 * r) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  rw [mul_pow] at hpow
  have he : ‖spike k (normalize n z)‖ ≤ Real.exp ((2 : ℝ) ^ m * r ^ m) :=
    (spike_global_bound k _).trans (Real.exp_le_exp.mpr hpow)
  have hmono : (2 : ℝ) ^ m * r ^ m + D ≤ r ^ (m + 1) := by
    rw [pow_succ r m]
    have hr' : (2 : ℝ) ^ m + D ≤ r := (le_max_right _ _).trans hr
    calc
      _ ≤ (2 : ℝ) ^ m * r ^ m + D * r ^ m :=
        add_le_add le_rfl (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (one_le_pow₀ hr1 : 1 ≤ r ^ m) hD.le)
      _ = ((2 : ℝ) ^ m + D) * r ^ m := by ring
      _ ≤ r * r ^ m := mul_le_mul_of_nonneg_right hr' (pow_nonneg hr0 m)
      _ = r ^ m * r := mul_comm _ _
  have hE : 1 ≤ Real.exp ((2 : ℝ) ^ m * r ^ m) := Real.one_le_exp (by positivity)
  have hDexp : a + |error| ≤ Real.exp D := by
    linarith [Real.add_one_le_exp D]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.rpow_natCast]
  calc
    _ ≤ a * Real.exp ((2 : ℝ) ^ m * r ^ m) + error :=
      add_le_add (mul_le_mul_of_nonneg_left he ha.le) le_rfl
    _ ≤ (a + |error|) * Real.exp ((2 : ℝ) ^ m * r ^ m) := by
      nlinarith [mul_le_mul_of_nonneg_left hE (abs_nonneg error), le_abs_self error]
    _ ≤ Real.exp D * Real.exp ((2 : ℝ) ^ m * r ^ m) :=
      mul_le_mul_of_nonneg_right hDexp (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

/-- The degree can now be chosen after the desired peak height. -/
theorem local_spike (n : ℕ) (A : ℝ) : Nonempty (LocalSpike (region n) n A) := by
  have hβ : 0 < width n := div_pos (center_pos n) (by norm_num)
  have hβ' : width n < Real.pi / 2 := by
    unfold width
    linarith [center_le_half n, Real.pi_gt_three]
  obtain ⟨C, hC, houter⟩ := eventually_exterior_bound hβ hβ'
  let δ : ℝ := 1 - (((n : ℝ) + 1) / scale n)
  have hδ : 0 < δ := by
    dsimp [δ]
    have h : ((n : ℝ) + 1) / scale n < 1 := (div_lt_iff₀ (scale_pos n)).2 (by unfold scale; linarith)
    linarith
  let B : ℝ := Real.exp 1 / δ
  let a : ℝ := weight n / (B + C + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have ha : 0 < a := by dsimp [a, weight]; positivity
  have haB : a * B ≤ weight n := by
    dsimp [a]
    have hden : 0 < B + C + 1 := by positivity
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).2
    have hw := weight_nonneg n
    nlinarith [mul_nonneg hw hB.le, mul_nonneg hw hC.le]
  have haC : a * C ≤ weight n := by
    dsimp [a]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < B + C + 1)).2
    have hw := weight_nonneg n
    nlinarith [mul_nonneg hw hB.le, mul_nonneg hw hC.le]
  have hx : 1 < ((n : ℝ) + 2) / scale n :=
    (lt_div_iff₀ (scale_pos n)).2 (by unfold scale; linarith)
  obtain ⟨k, hkout, hkpeak⟩ := (houter.and
    ((spike_peak_tendsto hx).eventually_ge_atTop (A / a))).exists
  let term : ℂ → ℂ := fun z => (a : ℂ) * spike k (normalize n z)
  refine ⟨{
    term := term
    point := peakPoint n
    entire := ?_
    small_disk := ?_
    small_off := ?_
    point_mem := peak_mem n
    point_norm := peak_norm n
    point_large := ?_
    finite_order := scaled_finite_order n k ha }⟩
  · have hnorm : Differentiable ℂ (normalize n) := by unfold normalize; fun_prop
    exact ((differentiable_spike k).comp hnorm).const_mul _
  · intro z hz
    have hsub : ‖normalize n z‖ ≤ 1 - δ := by
      rw [norm_normalize]
      dsimp [δ]
      rw [sub_sub_cancel]
      exact div_le_div_of_nonneg_right hz (scale_pos n).le
    have hb := spike_compact_bound k hδ hsub
    dsimp [term]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left hb ha.le).trans haB
  · intro z hz
    have hb := hkout (normalize n z) (normalized_outside n hz)
    dsimp [term]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left hb ha.le).trans haC
  · dsimp [term]
    rw [normalized_peak, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have h := (div_le_iff₀ ha).mp hkpeak
    linarith

theorem localized_spikes : LocalizedSpikeExistence :=
  ⟨region, region_open, region_disjoint, local_spike⟩

theorem haymanEnvelope : DominatingThreshold.HaymanEnvelope :=
  envelope_of_localized_spikes localized_spikes

theorem exact_threshold_unconditional :
    DominatingThreshold.universalNumber = DominatingThreshold.dominatingNumber :=
  DominatingThreshold.exact_cardinal_threshold haymanEnvelope

end Erdos514.SectorSpikes
