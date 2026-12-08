module

public import Erdos514.RayRotation

/-! Polynomial-exponential Laplace kernels. The variable degree is a
natural number, not a real power of a complex variable. All integrals
are ordinary Bochner integrals on the positive real axis. -/

@[expose] public section

open Filter Set MeasureTheory Asymptotics
open scoped Topology Interval

namespace Erdos514.LaplaceKernel

noncomputable def majorant (k m : ℕ) (c B : ℝ) (t : ℝ) : ℝ :=
  t ^ m * Real.exp (-c * t ^ (k + 1) + B * t ^ k)

theorem majorant_nonneg (k m : ℕ) (c B : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ majorant k m c B t := by
  unfold majorant
  positivity

theorem majorant_continuous (k m : ℕ) (c B : ℝ) :
    Continuous (majorant k m c B) := by
  unfold majorant
  fun_prop

/-- The polynomial exponent is dominated by a negative linear exponent
on the tail, uniformly for a fixed upper bound B. -/
theorem exponent_tail (k : ℕ) {c B t : ℝ} (hc : 0 < c)
    (ht : 1 ≤ t) (hB : 2 * B ≤ c * t) :
    -c * t ^ (k + 1) + B * t ^ k ≤ -(c / 2) * t := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hp : 1 ≤ t ^ k := one_le_pow₀ ht
  have hmul := mul_le_mul_of_nonneg_right
    (show B - c * t ≤ -(c / 2) * t by linarith)
    (pow_nonneg ht0 k)
  have hmul' := mul_le_mul_of_nonpos_left hp
    (mul_nonpos_of_nonpos_of_nonneg (by linarith : -(c / 2) ≤ 0) ht0)
  rw [pow_succ]
  calc
    -c * (t ^ k * t) + B * t ^ k = (B - c * t) * t ^ k := by ring
    _ ≤ -(c / 2) * t * t ^ k := hmul
    _ ≤ -(c / 2) * t := by simpa only [mul_one] using hmul'

theorem majorant_integrable (k m : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    IntegrableOn (majorant k m c B) (Ioi 0) := by
  apply integrable_of_isBigO_exp_neg (show 0 < c / 4 by positivity)
    (majorant_continuous k m c B).continuousOn
  apply IsBigO.of_bound'
  have hpoly := (isLittleO_pow_exp_pos_mul_atTop m (show 0 < c / 4 by positivity)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (max 1 (2 * B / c)), hpoly] with t ht hp
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hB : 2 * B ≤ c * t := by
    have h := (div_le_iff₀ hc).mp ((le_max_right _ _).trans ht)
    linarith
  have hp' : t ^ m ≤ Real.exp ((c / 4) * t) := by
    simpa [Real.norm_of_nonneg (pow_nonneg ht0 m),
      Real.norm_of_nonneg (Real.exp_pos _).le] using hp
  rw [Real.norm_of_nonneg (majorant_nonneg k m c B ht0),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold majorant
  calc
    t ^ m * Real.exp (-c * t ^ (k + 1) + B * t ^ k) ≤
        Real.exp ((c / 4) * t) * Real.exp (-(c / 2) * t) :=
      mul_le_mul hp' (Real.exp_le_exp.mpr (exponent_tail k hc ht1 hB))
        (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-(c / 4) * t) := by rw [← Real.exp_add]; congr 1; ring

/-- A complex polynomial-exponential kernel with an arbitrary positive
real decay coefficient and a separate complex linear parameter. -/
noncomputable def kernel (k m : ℕ) (a b : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ m * Complex.exp (-a * (t : ℂ) ^ (k + 1) + b * (t : ℂ) ^ k)

theorem kernel_continuous (k m : ℕ) (a b : ℂ) :
    Continuous (kernel k m a b) := by
  unfold kernel
  fun_prop

theorem norm_kernel (k m : ℕ) (a b : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖kernel k m a b t‖ = majorant k m a.re b.re t := by
  unfold kernel majorant
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
    Complex.norm_exp]
  congr 2
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem norm_kernel_le (k m : ℕ) {a b : ℂ} {c B t : ℝ}
    (ht : 0 ≤ t) (ha : c ≤ a.re) (hb : b.re ≤ B) :
    ‖kernel k m a b t‖ ≤ majorant k m c B t := by
  rw [norm_kernel k m a b ht]
  unfold majorant
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht m)
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_right ha (pow_nonneg ht (k + 1))
  have h2 := mul_le_mul_of_nonneg_right hb (pow_nonneg ht k)
  linarith

theorem kernel_integrable (k m : ℕ) {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    IntegrableOn (kernel k m a b) (Ioi 0) := by
  apply (majorant_integrable k m ha b.re).mono'
    (kernel_continuous k m a b).aestronglyMeasurable
  exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
    (norm_kernel k m a b (le_of_lt ht)).le)

noncomputable def laplace (k m : ℕ) (a b : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), kernel k m a b t

/-- Differentiating in the second parameter only increases the
polynomial degree of the kernel. -/
theorem hasDerivAt_kernel (k m : ℕ) (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun z => kernel k m a z t) (kernel k (m + k) a b t) b := by
  unfold kernel
  have h : HasDerivAt (fun z : ℂ => -a * (t : ℂ) ^ (k + 1) + z * (t : ℂ) ^ k)
      ((t : ℂ) ^ k) b := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id b).mul_const ((t : ℂ) ^ k)).const_add (-a * (t : ℂ) ^ (k + 1))
  convert h.cexp.const_mul ((t : ℂ) ^ m) using 1 <;> simp only [pow_add] <;> ring

/-- Holomorphicity of every Laplace integral with positive decay.
The dominating derivative bound is uniform on the unit neighborhood
of the parameter. -/
theorem hasDerivAt_laplace (k m : ℕ) {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    HasDerivAt (laplace k m a) (laplace k (m + k) a b) b := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let s : Set ℂ := Metric.ball b 1
  let B : ℝ := ‖b‖ + 1
  have hs : s ∈ 𝓝 b := Metric.ball_mem_nhds _ zero_lt_one
  have hbound : ∀ᵐ t ∂μ, ∀ z ∈ s,
      ‖kernel k (m + k) a z t‖ ≤ majorant k (m + k) a.re B t := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Eventually.of_forall fun t ht z hz => ?_
    have hz' : ‖z - b‖ < 1 := by
      simpa [s, Metric.mem_ball, dist_eq_norm] using hz
    have hzr : z.re ≤ B := by
      have hnorm := norm_sub_le z b
      have htri := norm_add_le (z - b) b
      rw [sub_add_cancel] at htri
      have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
      dsimp [B]
      linarith
    exact norm_kernel_le k (m + k) (le_of_lt ht) le_rfl hzr
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun z t => kernel k m a z t)
    (F' := fun z t => kernel k (m + k) a z t)
    (bound := majorant k (m + k) a.re B) hs
    (Eventually.of_forall fun z => (kernel_continuous k m a z).aestronglyMeasurable)
    (kernel_integrable k m ha b)
    (kernel_continuous k (m + k) a b).aestronglyMeasurable
    hbound (majorant_integrable k (m + k) ha B)
    (Eventually.of_forall fun t z _ => hasDerivAt_kernel k m a z t)
  exact h.2

theorem differentiable_laplace (k m : ℕ) {a : ℂ} (ha : 0 < a.re) :
    Differentiable ℂ (laplace k m a) :=
  fun b => (hasDerivAt_laplace k m ha b).differentiableAt

/-- The local spike indexed by k+1 in the manuscript. -/
noncomputable def spike (k : ℕ) (z : ℂ) : ℂ :=
  ((k : ℂ) + 1) * laplace (k + 1) k 1 z

theorem differentiable_spike (k : ℕ) : Differentiable ℂ (spike k) := by
  unfold spike
  exact (differentiable_laplace (k + 1) k (by norm_num : 0 < (1 : ℂ).re)).const_mul _

end Erdos514.LaplaceKernel
