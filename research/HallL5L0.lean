module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Hall L0 + L5 scaffold for Erdős 514(ii)

Research-only file. Nothing here is imported by `Solution.lean`,
`CardinalSolution.lean`, or `UpstreamSolution.lean`, and nothing here
changes the Comparator or Palomar metadata.

Contents (see `research/HallFormalizationPlan.md`):

* L0: the bad/good angle sets in strict modulus-inequality form
  (`‖g z‖ < B * exp (-L)`), avoiding `Real.log 0` at zeros of `g`;
  measurability via rational radial times; the log-form equivalence
  away from zeros.
* L5: the exact Green kernel identity
  `log ‖(1 - conj a * z)/(z - a)‖
     = (1/2) * log (1 + (1-‖z‖²)(1-‖a‖²)/‖z-a‖²)`,
  proved from the algebraic norm identity underneath it, plus the
  polar form `‖z-a‖² = (x-y)² + 2rq(1 - cos d)` with `x = 1-r`,
  `y = 1-q` and `d` the circular distance defined below.

No `sorry` in this file.
-/

@[expose] public section

namespace Erdos514.Hall

open Complex MeasureTheory Set Topology

/-! ## Circular distance (pinned at L0) -/

/-- Circular distance between two angles, in `[0, π]`, defined via
`arccos (cos (θ - φ))` so that `cos (dcirc θ φ) = cos (θ - φ)` holds
by definition-level lemmas. -/
noncomputable def dcirc (θ φ : ℝ) : ℝ := Real.arccos (Real.cos (θ - φ))

theorem dcirc_mem_Icc (θ φ : ℝ) : dcirc θ φ ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem cos_dcirc (θ φ : ℝ) : Real.cos (dcirc θ φ) = Real.cos (θ - φ) :=
  Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)

/-! ## L0: extended deficit in modulus-inequality form -/

/-- The point `r • exp(θi)` on the ray at angle `θ`. -/
noncomputable def rayPoint (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (θ * Complex.I)

/-- Extended deficit event at `z`, phrased as a strict modulus
inequality so that zeros of `g` need no `Real.log 0` junk value:
mathematically this is `log (B / ‖g z‖) > L` with `log (B/0) = +∞`. -/
def deficitGt (g : ℂ → ℂ) (B L : ℝ) (z : ℂ) : Prop :=
  ‖g z‖ < B * Real.exp (-L)

/-- Away from zeros, the modulus form agrees with the logarithmic
deficit. -/
theorem deficitGt_iff {g : ℂ → ℂ} {B L : ℝ} {z : ℂ} (hB : 0 < B)
    (hg : g z ≠ 0) :
    deficitGt g B L z ↔ L < Real.log (B / ‖g z‖) := by
  have hnorm : 0 < ‖g z‖ := norm_pos_iff.mpr hg
  have hdiv : 0 < B / ‖g z‖ := div_pos hB hnorm
  unfold deficitGt
  rw [Real.lt_log_iff_exp_lt hdiv, lt_div_iff₀ hnorm]
  have hexp : Real.exp L * Real.exp (-L) = 1 := by
    rw [← Real.exp_add]; simp
  constructor
  · intro h
    have h2 := mul_lt_mul_of_pos_left h (Real.exp_pos L)
    have hrw : Real.exp L * (B * Real.exp (-L)) = B := by
      calc Real.exp L * (B * Real.exp (-L))
          = B * (Real.exp L * Real.exp (-L)) := by ring
        _ = B := by rw [hexp, mul_one]
    rwa [hrw] at h2
  · intro h
    have h2 := mul_lt_mul_of_pos_right h (Real.exp_pos (-L))
    have hrw : Real.exp L * ‖g z‖ * Real.exp (-L) = ‖g z‖ := by
      calc Real.exp L * ‖g z‖ * Real.exp (-L)
          = ‖g z‖ * (Real.exp L * Real.exp (-L)) := by ring
        _ = ‖g z‖ := by rw [hexp, mul_one]
    rwa [hrw] at h2

/-- Bad angles: some point on the ray has extended deficit `> L`. -/
def Bad (g : ℂ → ℂ) (B L : ℝ) : Set ℝ :=
  {θ | ∃ r ∈ Set.Ico (0 : ℝ) 1, deficitGt g B L (rayPoint r θ)}

/-- Good angles: every point on the ray has deficit `≤ L`, i.e.
`B * exp (-L) ≤ ‖g‖` along the whole ray. This is the interface form
consumed by L13 in the plan. -/
def Good (g : ℂ → ℂ) (B L : ℝ) : Set ℝ :=
  {θ | ∀ r ∈ Set.Ico (0 : ℝ) 1, B * Real.exp (-L) ≤ ‖g (rayPoint r θ)‖}

theorem good_eq_compl_bad (g : ℂ → ℂ) (B L : ℝ) :
    Good g B L = (Bad g B L)ᶜ := by
  ext θ
  simp only [Good, Bad, deficitGt, mem_ofPred_eq, mem_compl_iff, not_exists,
    not_and, not_lt]

/-- Bad angles detected at rational radial times only. -/
def BadRat (g : ℂ → ℂ) (B L : ℝ) : Set ℝ :=
  {θ | ∃ q : ℚ, (q : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
    deficitGt g B L (rayPoint (q : ℝ) θ)}

theorem badRat_subset_bad (g : ℂ → ℂ) (B L : ℝ) :
    BadRat g B L ⊆ Bad g B L := by
  intro θ hθ
  obtain ⟨q, hq, hdef⟩ := hθ
  exact ⟨(q : ℝ), hq, hdef⟩

theorem norm_rayPoint (r θ : ℝ) : ‖rayPoint r θ‖ = |r| := by
  have h : Complex.normSq (rayPoint r θ) = r ^ 2 := by
    simp only [rayPoint, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have hcs := Real.sin_sq_add_cos_sq θ
    linear_combination (r ^ 2) * hcs
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg r),
    ← Complex.normSq_eq_norm_sq, h, sq_abs]

theorem rayPoint_mem_ball {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (θ : ℝ) :
    rayPoint r θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_rayPoint, abs_of_nonneg hr.1]
  exact hr.2

theorem continuous_rayPoint_angle (r : ℝ) :
    Continuous fun θ : ℝ => rayPoint r θ := by
  unfold rayPoint
  fun_prop

theorem continuous_rayPoint_radius (θ : ℝ) :
    Continuous fun r : ℝ => rayPoint r θ := by
  unfold rayPoint
  fun_prop

theorem continuous_norm_g_ray_angle {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous fun θ : ℝ => ‖g (rayPoint r θ)‖ := by
  apply Continuous.norm
  apply ContinuousOn.comp_continuous hg (continuous_rayPoint_angle r)
  intro θ
  exact rayPoint_mem_ball hr θ

theorem measurableSet_badRat {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) (B L : ℝ) :
    MeasurableSet (BadRat g B L) := by
  have hEq : BadRat g B L =
      ⋃ q : ℚ, ⋃ _ : (q : ℝ) ∈ Set.Ico (0 : ℝ) 1,
        {θ : ℝ | ‖g (rayPoint (q : ℝ) θ)‖ < B * Real.exp (-L)} := by
    ext θ
    simp [BadRat, deficitGt]
  rw [hEq]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro hq
  exact measurableSet_lt (continuous_norm_g_ray_angle hg hq).measurable
    measurable_const

theorem bad_subset_badRat {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) (B L : ℝ) :
    Bad g B L ⊆ BadRat g B L := by
  intro θ hθ
  obtain ⟨r, hr, hdef⟩ := hθ
  have hmem : rayPoint r θ ∈ Metric.ball (0 : ℂ) 1 := rayPoint_mem_ball hr θ
  have hcont : ContinuousAt (fun s : ℝ => ‖g (rayPoint s θ)‖) r := by
    apply ContinuousAt.norm
    exact ContinuousAt.comp (f := fun s : ℝ => rayPoint s θ) (x := r)
      (hg.continuousAt (Metric.isOpen_ball.mem_nhds hmem))
      (continuous_rayPoint_radius θ).continuousAt
  have hnhds : {s : ℝ | ‖g (rayPoint s θ)‖ < B * Real.exp (-L)} ∈ 𝓝 r :=
    hcont.tendsto (Iio_mem_nhds hdef)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  set a : ℝ := max (r - δ / 2) (r / 2) with ha
  set b : ℝ := min (r + δ / 2) 1 with hb
  have hab : a < b := by
    rw [ha, hb]
    apply max_lt <;> apply lt_min <;> linarith [hr.1, hr.2]
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by
    have : r / 2 ≤ a := le_max_right _ _
    have : (0 : ℝ) ≤ r / 2 := by linarith [hr.1]
    linarith
  have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le hqb (min_le_right _ _)
  have ha1 : r - δ / 2 ≤ a := by rw [ha]; exact le_max_left _ _
  have hb1 : b ≤ r + δ / 2 := by rw [hb]; exact min_le_left _ _
  have hqball : (q : ℝ) ∈ Metric.ball r δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  exact ⟨q, ⟨hq0, hq1⟩, hball hqball⟩

theorem bad_eq_badRat {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) (B L : ℝ) :
    Bad g B L = BadRat g B L :=
  Set.Subset.antisymm (bad_subset_badRat hg B L) (badRat_subset_bad g B L)

theorem measurableSet_bad {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) (B L : ℝ) :
    MeasurableSet (Bad g B L) := by
  rw [bad_eq_badRat hg B L]
  exact measurableSet_badRat hg B L

/-! ## L5: Green kernel exact identity -/

/-- Green kernel `G z a = log ‖(1 - conj a * z)/(z - a)‖`. Only used
where `z ≠ a`; at `z = a` the division is junk and the identity below
is stated with `z ≠ a` as a hypothesis. -/
noncomputable def greenKernel (z a : ℂ) : ℝ :=
  Real.log ‖(1 - (starRingEnd ℂ) a * z) / (z - a)‖

/-- Algebraic core of L5: `‖1 - conj a * z‖² = ‖z - a‖² + (1-‖z‖²)(1-‖a‖²)`
in `normSq` form. -/
theorem normSq_one_sub_conj_mul (z a : ℂ) :
    Complex.normSq (1 - (starRingEnd ℂ) a * z)
      = Complex.normSq (z - a)
        + (1 - Complex.normSq z) * (1 - Complex.normSq a) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Algebraic core of L5 in norm form. -/
theorem norm_sq_one_sub_conj_mul (z a : ℂ) :
    ‖1 - (starRingEnd ℂ) a * z‖ ^ 2
      = ‖z - a‖ ^ 2 + (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
  have h := normSq_one_sub_conj_mul z a
  rwa [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h

/-- In particular `‖z - a‖ ≤ ‖1 - conj a * z‖` on the closed disk,
so `G z a ≥ 0` wherever it is formed with `z ≠ a`. -/
theorem norm_sub_le_norm_one_sub_conj_mul {z a : ℂ}
    (hz : ‖z‖ ≤ 1) (ha : ‖a‖ ≤ 1) :
    ‖z - a‖ ≤ ‖1 - (starRingEnd ℂ) a * z‖ := by
  have h := norm_sq_one_sub_conj_mul z a
  have hnn : (0 : ℝ) ≤ (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
    apply mul_nonneg <;> nlinarith [norm_nonneg z, norm_nonneg a]
  nlinarith [sq_nonneg ‖z - a‖, sq_nonneg ‖1 - (starRingEnd ℂ) a * z‖,
    norm_nonneg (z - a), norm_nonneg (1 - (starRingEnd ℂ) a * z)]

/-- L5: the exact Green kernel identity. -/
theorem greenKernel_eq {z a : ℂ} (hz : ‖z‖ < 1) (ha : ‖a‖ < 1)
    (hza : z ≠ a) :
    greenKernel z a
      = (1 / 2) * Real.log
          (1 + (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) / ‖z - a‖ ^ 2) := by
  have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
  have hprod : ‖(starRingEnd ℂ) a * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 :=
          mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)
      _ = ‖a‖ := mul_one _
      _ < 1 := ha
  have hne : (1 : ℂ) - (starRingEnd ℂ) a * z ≠ 0 := by
    intro h
    have : (starRingEnd ℂ) a * z = 1 := by linear_combination -h
    rw [this] at hprod
    simp at hprod
  have hpos : 0 < ‖(1 - (starRingEnd ℂ) a * z) / (z - a)‖ := by
    rw [norm_div]
    exact div_pos (norm_pos_iff.mpr hne) (norm_pos_iff.mpr hza')
  have hsq : ‖(1 - (starRingEnd ℂ) a * z) / (z - a)‖ ^ 2
      = 1 + (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) / ‖z - a‖ ^ 2 := by
    rw [norm_div, div_pow, norm_sq_one_sub_conj_mul]
    field_simp
  unfold greenKernel
  have hlog : Real.log ‖(1 - (starRingEnd ℂ) a * z) / (z - a)‖
      = (1 / 2) * Real.log (‖(1 - (starRingEnd ℂ) a * z) / (z - a)‖ ^ 2) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [hlog, hsq]

/-- Polar form of `‖z - a‖²`. -/
theorem norm_sq_polar_sub (r q θ φ : ℝ) :
    ‖rayPoint r θ - rayPoint q φ‖ ^ 2
      = r ^ 2 + q ^ 2 - 2 * r * q * Real.cos (θ - φ) := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [rayPoint, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.cos_sub]
  have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h2 : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  nlinarith [h1, h2]

/-- Polar form in the `(x-y)² + 2rq(1 - cos d)` shape used by L7,
with `x = 1 - r`, `y = 1 - q`, `d = dcirc θ φ`. -/
theorem norm_sq_polar_sub' (r q θ φ : ℝ) :
    ‖rayPoint r θ - rayPoint q φ‖ ^ 2
      = ((1 - r) - (1 - q)) ^ 2
        + 2 * r * q * (1 - Real.cos (dcirc θ φ)) := by
  rw [norm_sq_polar_sub, cos_dcirc]
  ring

end Erdos514.Hall

#print axioms Erdos514.Hall.deficitGt_iff
#print axioms Erdos514.Hall.measurableSet_bad
#print axioms Erdos514.Hall.greenKernel_eq
#print axioms Erdos514.Hall.norm_sq_polar_sub
#print axioms Erdos514.Hall.norm_sq_polar_sub'
