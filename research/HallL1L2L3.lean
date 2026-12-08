module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.MetricSpace.Basic
public import Erdos514.HallDeficit

/-!
# Hall L1 + L2 + L3 for Erdős 514(ii)

Research-only file. Nothing here is imported by `Solution.lean`,
`CardinalSolution.lean`, or `UpstreamSolution.lean`, and nothing here
changes the Comparator or Palomar metadata.

Contents (see `research/HallFormalizationPlan.md`):

* L1: truncation radii with no boundary zero — bad radii are countable
  (isolated zeros + compact exhaustion), and a strictly monotone
  sequence of good radii tending to 1 exists. Note the plan states L1
  for `DifferentiableOn` `g`; discreteness of zeros genuinely needs
  analyticity, so the lemmas below take `AnalyticOnNhd` hypotheses.
  The zeros of the truncated function `gⱼ z = g (tⱼ * z)` in the
  closed disk are finite.
* L2: finite Blaschke factors have modulus 1 on the unit circle
  (single factor and finite products), and the norm transfer along a
  factorization `g = h * B`. The *existence* of the zero-free factor
  `h` is proved in `research/HallBlaschkeFactorization.lean`
  (`exists_blaschke_factorization`, via Mathlib's extended canonical
  decomposition; it needs a boundary-nonvanishing hypothesis, which
  the L1 good radii discharge).
* L4 assembly (`hall_assembly_good_radius`): at each L1 good radius
  the rescaled function admits the Blaschke factorization, the
  zero-free factor has the same modulus as the rescaled function on
  the unit circle, the logarithmic center identity holds for the
  Blaschke factor, and the canonical-side center budget
  (`exists_hall_center_budget`) holds too. The factorization itself
  is taken as a hypothesis (research files cannot import each other);
  it is exactly `exists_blaschke_factorization`, so the assembly
  applies to it directly once both files are in scope. The
  identification `‖h 0‖ = ‖h' 0‖` between the Blaschke factor and
  the canonical factor is proved here by the mean-value shortcut
  (`norm_at_zero_eq_of_circle_norm_eq`): equal boundary moduli give
  equal circle averages, hence equal values at `0` — no comparison
  of zero sets is needed. The center budget is also proved directly
  from the Blaschke factor alone
  (`log_norm_center_nonneg_of_circle_bound`): `0 ≤ deficit B h 0`
  from nonnegativity of `log (B / ‖h‖)` on the circle plus the
  mean-value property at `0`. Together this is the assembled Hall
  estimate at good radii: factorization + circle norm transfer +
  center identity + center budget.
* L3: the Poisson kernel on the unit circle and its polar form, plus
  the Poisson representation for a harmonic function on the closed
  disk (direct application of Mathlib's
  `HarmonicOnNhd.circleAverage_poissonKernel_smul`). Harmonicity of
  the specific candidate `H z = log (B / ‖h z‖)` for zero-free
  holomorphic `h` is also proved here, via Mathlib's
  `AnalyticAt.harmonicAt_log_norm` plus the constant `log B`.

This file is elaborated standalone (`lake env lean research/HallL1L2L3.lean`)
like the other `research/*.lean` files; it cannot import
`research/HallL5L0.lean`, so the few small helpers it needs
(`rayPoint`, `norm_rayPoint`, `dcirc`, the norm-square identities)
are duplicated here and marked as such.

No `sorry` in this file.
-/

@[expose] public section

namespace Erdos514.Hall123

open Complex MeasureTheory Set Topology

/-! ## Shared helpers (duplicated from `HallL5L0.lean`) -/

/-- The point `r • exp(θi)` on the ray at angle `θ`. -/
noncomputable def rayPoint (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (θ * Complex.I)

theorem norm_rayPoint (r θ : ℝ) : ‖rayPoint r θ‖ = |r| := by
  have h : Complex.normSq (rayPoint r θ) = r ^ 2 := by
    simp only [rayPoint, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have hcs := Real.sin_sq_add_cos_sq θ
    linear_combination (r ^ 2) * hcs
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg r),
    ← Complex.normSq_eq_norm_sq, h, sq_abs]

/-- Circular distance between two angles, in `[0, π]`. -/
noncomputable def dcirc (θ φ : ℝ) : ℝ := Real.arccos (Real.cos (θ - φ))

theorem cos_dcirc (θ φ : ℝ) : Real.cos (dcirc θ φ) = Real.cos (θ - φ) :=
  Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)

/-! ## L1: truncation radii with no boundary zero -/

/-- Bad radii: radii at which `g` vanishes somewhere on the circle. -/
def badRadii (g : ℂ → ℂ) : Set ℝ :=
  {r | r ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ θ, g (rayPoint r θ) = 0}

/-- Isolation of zeros: a non-identically-zero analytic function on
the disk does not vanish in a punctured neighborhood of any point of
the disk. The `≡ 0 near z₀` alternative is ruled out by the identity
theorem. -/
theorem analytic_isolated_zero {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hne : ∃ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 := by
  rcases (hg z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hev : g =ᶠ[𝓝 z₀] (0 : ℂ → ℂ) := h
    have hpre : IsPreconnected (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).isPreconnected
    have hEq : Set.EqOn g 0 (Metric.ball (0 : ℂ) 1) :=
      hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hz₀ hev
    obtain ⟨w, hw, hwne⟩ := hne
    exact hwne (hEq hw)
  · exact h

/-- Zeros of a non-identically-zero analytic function in a closed
subdisk are finite (compact + discrete). -/
theorem finite_zeros_closedBall {g : ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hne : ∃ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0) :
    (Metric.closedBall (0 : ℂ) r ∩ g ⁻¹' {0}).Finite := by
  have hcont : ContinuousOn g (Metric.ball (0 : ℂ) 1) := hg.continuousOn
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by linarith)
  have hclosed : IsClosed (Metric.closedBall (0 : ℂ) r ∩ g ⁻¹' {0}) :=
    (hcont.mono hsub).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      isClosed_singleton
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) r ∩ g ⁻¹' {0}) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) r) hclosed
      Set.inter_subset_left
  have hdisc : IsDiscrete (Metric.closedBall (0 : ℂ) r ∩ g ⁻¹' {0}) := by
    rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
    rintro ⟨z₀, hz₀⟩
    have hz₀' : z₀ ∈ Metric.ball (0 : ℂ) 1 := hsub hz₀.1
    have h' : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → g z ≠ 0 := by
      have h := analytic_isolated_zero hg hne hz₀'
      simpa only [eventually_nhdsWithin_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff] using h
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp h'
    have hopen : IsOpen ((fun z : ↥(Metric.closedBall (0 : ℂ) r ∩ g ⁻¹' {0}) =>
        (z : ℂ)) ⁻¹' Metric.ball z₀ δ) :=
      Metric.isOpen_ball.preimage continuous_subtype_val
    have hEq : (fun z : ↥(Metric.closedBall (0 : ℂ) r ∩ g ⁻¹' {0}) =>
        (z : ℂ)) ⁻¹' Metric.ball z₀ δ = {⟨z₀, hz₀⟩} := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
      constructor
      · intro hzball
        by_contra hne'
        exact hδ hzball hne' (Set.mem_singleton_iff.mp hz.2)
      · intro hzz
        rw [hzz]
        exact Metric.mem_ball_self hδpos
    rwa [hEq] at hopen
  exact hcomp.finite hdisc

/-- The bad radii are countable: each bad radius is the norm of a zero
in some closed subdisk, and there are only finitely many zeros in
each closed subdisk. -/
theorem countable_badRadii {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hne : ∃ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0) :
    (badRadii g).Countable := by
  have hsub : badRadii g ⊆ ⋃ n : ℕ,
      (fun z : ℂ => ‖z‖) ''
        (Metric.closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ∩ g ⁻¹' {0}) := by
    intro r hr
    obtain ⟨⟨hr0, hr1⟩, θ, hθ⟩ := hr
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - r))
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    refine ⟨rayPoint r θ, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_rayPoint,
        abs_of_nonneg hr0.le]
      have h1r : (0 : ℝ) < 1 - r := by linarith
      have hN2 : (1 : ℝ) / (1 - r) < (N : ℝ) + 2 := by linarith
      have hdiv : (1 : ℝ) / ((N : ℝ) + 2) < 1 - r := by
        have h := one_div_lt_one_div_of_lt
          (show (0 : ℝ) < 1 / (1 - r) by positivity) hN2
        rwa [one_div_one_div] at h
      linarith
    · exact Set.mem_singleton_iff.mpr hθ
    · show ‖rayPoint r θ‖ = r
      rw [norm_rayPoint, abs_of_nonneg hr0.le]
  exact (Set.countable_iUnion fun n =>
    ((finite_zeros_closedBall (by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith) hg hne).image _).countable).mono hsub

/-- From a countable set of bad radii, a strictly monotone sequence
of good radii tending to 1 exists. Pure real analysis: the complement
of a countable set is dense. -/
theorem exists_good_radii_seq {S : Set ℝ} (hS : S.Countable) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ (∀ n, t n ∈ Set.Ioo 0 1) ∧ (∀ n, t n ∉ S) ∧
      Filter.Tendsto t Filter.atTop (𝓝 1) := by
  have hd : Dense Sᶜ := hS.dense_compl ℝ
  have key : ∀ a : ℝ, a < 1 → ∃ r, a < r ∧ r < 1 ∧ r ∉ S := by
    intro a ha
    have hne : (Set.Ioo a 1 ∩ Sᶜ).Nonempty :=
      hd.inter_open_nonempty (Set.Ioo a 1) isOpen_Ioo
        ⟨(a + 1) / 2, by constructor <;> linarith⟩
    obtain ⟨r, hr, hrS⟩ := hne
    exact ⟨r, hr.1, hr.2, hrS⟩
  choose u hu using key
  classical
  -- The sequence, packaged with the bound `< 1` in a subtype so the
  -- recursion is well-formed.
  let T : ℕ → {r : ℝ // r < 1} := fun n =>
    Nat.rec (motive := fun _ => {r : ℝ // r < 1})
      ⟨u 0 (by norm_num), (hu 0 (by norm_num)).2.1⟩
      (fun n ih =>
        ⟨u (max ih.1 (1 - 1 / ((n : ℝ) + 2))) (by
          apply max_lt_iff.mpr
          constructor
          · exact ih.2
          · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith),
        (hu _ _).2.1⟩) n
  have hT_zero : (T 0).1 = u 0 (by norm_num) := rfl
  have hT_succ : ∀ n, (T (n + 1)).1
      = u (max (T n).1 (1 - 1 / ((n : ℝ) + 2))) (by
          apply max_lt_iff.mpr
          constructor
          · exact (T n).2
          · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith) := fun _ => rfl
  have hTpos : ∀ n, 0 < (T n).1 := by
    intro n
    induction n with
    | zero => rw [hT_zero]; exact (hu 0 (by norm_num)).1
    | succ n ih =>
      rw [hT_succ]
      exact lt_trans ih (lt_of_le_of_lt (le_max_left _ _) (hu _ _).1)
  have hTnot : ∀ n, (T n).1 ∉ S := by
    intro n
    cases n with
    | zero => rw [hT_zero]; exact (hu 0 (by norm_num)).2.2
    | succ n => rw [hT_succ]; exact (hu _ _).2.2
  have hTmono : StrictMono (fun n => (T n).1) := by
    apply strictMono_nat_of_lt_succ
    intro n
    show (T n).1 < (T (n + 1)).1
    rw [hT_succ]
    exact lt_of_le_of_lt (le_max_left _ _) (hu _ _).1
  have hTlow : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) < (T n).1 := by
    intro n
    induction n with
    | zero =>
      rw [hT_zero]
      have h0 := (hu 0 (by norm_num)).1
      simpa using h0
    | succ n _ =>
      rw [hT_succ]
      push_cast
      have h2 : (1 : ℝ) - 1 / ((n : ℝ) + 1 + 1) = 1 - 1 / ((n : ℝ) + 2) := by
        ring_nf
      rw [h2]
      exact lt_of_le_of_lt (le_max_right _ _) (hu _ _).1
  have hlim : Filter.Tendsto (fun n => (T n).1) Filter.atTop (𝓝 1) := by
    have hlow : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1))
        Filter.atTop (𝓝 1) := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1))
          Filter.atTop (𝓝 (1 - 0)) :=
        Filter.Tendsto.const_sub 1 h0
      simpa using h1
    apply Filter.Tendsto.squeeze hlow tendsto_const_nhds
    · intro n
      exact (hTlow n).le
    · intro n
      exact (T n).2.le
  exact ⟨fun n => (T n).1, hTmono, fun n => ⟨hTpos n, (T n).2⟩, hTnot, hlim⟩

/-- L1 (main statement): for analytic `g` with `g 0 ≠ 0` there is a
strictly monotone sequence of good radii tending to 1, on whose
circles `g` never vanishes. -/
theorem exists_good_truncation_radii {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hg0 : g 0 ≠ 0) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ (∀ n, t n ∈ Set.Ioo 0 1) ∧
      (∀ n θ, g (rayPoint (t n) θ) ≠ 0) ∧ Filter.Tendsto t Filter.atTop (𝓝 1) := by
  have hne : ∃ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0 :=
    ⟨0, Metric.mem_ball_self (by norm_num), hg0⟩
  obtain ⟨t, hmono, hIoo, hnot, hlim⟩ :=
    exists_good_radii_seq (countable_badRadii hg hne)
  refine ⟨t, hmono, hIoo, ?_, hlim⟩
  intro n θ hbad
  exact hnot n ⟨hIoo n, θ, hbad⟩

/-- The truncated function `gⱼ z = g (t * z)` has finitely many zeros
in the closed unit disk (they are the rescaled zeros of `g` in the
closed subdisk of radius `t`). -/
theorem finite_zeros_truncated {g : ℂ → ℂ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hne : ∃ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0) :
    (Metric.closedBall (0 : ℂ) 1 ∩ (fun z => g ((t : ℂ) * z)) ⁻¹' {0}).Finite := by
  have hfin := finite_zeros_closedBall ht1 hg hne
  have hnorm : ‖(t : ℂ)‖ = |t| := RCLike.norm_ofReal t
  have hEq : Metric.closedBall (0 : ℂ) 1 ∩ (fun z => g ((t : ℂ) * z)) ⁻¹' {0}
      = (fun w => (t : ℂ)⁻¹ * w) ''
        (Metric.closedBall (0 : ℂ) t ∩ g ⁻¹' {0}) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Metric.mem_closedBall, dist_zero_right, Set.mem_image]
    constructor
    · intro ⟨hz, hgz⟩
      refine ⟨(t : ℂ) * z, ⟨?_, hgz⟩, ?_⟩
      · rw [norm_mul, hnorm, abs_of_pos ht0]
        calc t * ‖z‖ ≤ t * 1 := by
              apply mul_le_mul_of_nonneg_left hz ht0.le
          _ = t := mul_one t
      · calc (t : ℂ)⁻¹ * ((t : ℂ) * z) = ((t : ℂ)⁻¹ * (t : ℂ)) * z := by
              rw [mul_assoc]
          _ = z := by
            rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)), one_mul]
    · intro ⟨w, ⟨hw, hgw⟩, hzw⟩
      constructor
      · rw [← hzw, norm_mul, norm_inv, hnorm, abs_of_pos ht0]
        calc t⁻¹ * ‖w‖ ≤ t⁻¹ * t := by
              apply mul_le_mul_of_nonneg_left hw (inv_pos.mpr ht0).le
          _ = 1 := by rw [inv_mul_cancel₀ (ne_of_gt ht0)]
      · have htw : (t : ℂ) * z = w := by
          rw [← hzw]
          calc (t : ℂ) * ((t : ℂ)⁻¹ * w) = ((t : ℂ) * (t : ℂ)⁻¹) * w := by
                  rw [mul_assoc]
            _ = w := by
              rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)), one_mul]
        rw [htw]
        exact hgw
  rw [hEq]
  exact hfin.image _

/-! ## L2: finite Blaschke factorization -/

/-- Norm-square identity (duplicated from `HallL5L0.lean`):
for `‖z‖ = 1`, `‖1 - conj a * z‖² = ‖z - a‖²`. -/
theorem normSq_one_sub_conj_mul (z a : ℂ) :
    Complex.normSq (1 - (starRingEnd ℂ) a * z)
      = Complex.normSq (z - a)
        + (1 - Complex.normSq z) * (1 - Complex.normSq a) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem norm_sq_one_sub_conj_mul (z a : ℂ) :
    ‖1 - (starRingEnd ℂ) a * z‖ ^ 2
      = ‖z - a‖ ^ 2 + (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
  have h := normSq_one_sub_conj_mul z a
  rwa [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h

/-- A single finite Blaschke factor has modulus 1 on the unit circle. -/
theorem blaschkeFactor_norm_eq_one {z a : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ < 1) :
    ‖(z - a) / (1 - (starRingEnd ℂ) a * z)‖ = 1 := by
  have hne : (1 : ℂ) - (starRingEnd ℂ) a * z ≠ 0 := by
    intro hcon
    have h1 : (starRingEnd ℂ) a * z = 1 := by linear_combination -hcon
    have h2 : ‖(starRingEnd ℂ) a * z‖ = 1 := by rw [h1]; simp
    rw [norm_mul, RCLike.norm_conj, hz, mul_one] at h2
    exact absurd h2 (ne_of_lt ha)
  have hsq : ‖z - a‖ ^ 2 = ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := by
    have h := norm_sq_one_sub_conj_mul z a
    rw [hz] at h
    simpa using h.symm
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hne)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A finite Blaschke product has modulus 1 on the unit circle. -/
theorem blaschkeProd_norm_eq_one {s : Finset ℂ} {z : ℂ} (hz : ‖z‖ = 1)
    (ha : ∀ a ∈ s, ‖a‖ < 1) :
    ‖∏ a ∈ s, (z - a) / (1 - (starRingEnd ℂ) a * z)‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one (fun a has => blaschkeFactor_norm_eq_one hz (ha a has))

/-- Norm transfer along a Blaschke factorization `g = h * B` on the
unit circle, where the Blaschke factor has modulus 1. -/
theorem norm_eq_on_circle_of_blaschke_factorization {g h B : ℂ → ℂ} {z : ℂ}
    (hfac : g z = h z * B z) (hB : ‖B z‖ = 1) :
    ‖h z‖ = ‖g z‖ := by
  rw [hfac, norm_mul, hB, mul_one]

/-! ## L3: Poisson representation of the harmonic part -/

/-- Norm-square identity in polar coordinates (duplicated from
`HallL5L0.lean`). -/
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

theorem norm_sq_polar_sub' (r q θ φ : ℝ) :
    ‖rayPoint r θ - rayPoint q φ‖ ^ 2
      = ((1 - r) - (1 - q)) ^ 2 + 2 * r * q * (1 - Real.cos (dcirc θ φ)) := by
  rw [norm_sq_polar_sub, cos_dcirc]
  ring

/-- The Poisson kernel on the unit circle: for `‖z‖ = 1`,
`poissonKernel 0 w z = (1 - ‖w‖²) / ‖z - w‖²`. -/
theorem poissonKernel_circle {w z : ℂ} (hz : ‖z‖ = 1) :
    poissonKernel 0 w z = (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 := by
  -- Use Mathlib's `poissonKernel_def` equation lemma: in a `module`
  -- file the definition body is not exposed to `simp`/`unfold`/`show`.
  rw [poissonKernel_def]
  simp only [sub_zero]
  rw [hz]
  norm_num

/-- Polar form of the Poisson kernel on the unit circle. -/
theorem poissonKernel_polar {r θ φ : ℝ} (hr : 0 ≤ r) :
    poissonKernel 0 (rayPoint r θ) (rayPoint 1 φ)
      = (1 - r ^ 2) / ((1 - r) ^ 2 + 2 * r * (1 - Real.cos (dcirc θ φ))) := by
  have hz1 : ‖rayPoint 1 φ‖ = 1 := by rw [norm_rayPoint]; simp
  rw [poissonKernel_circle hz1, norm_rayPoint, abs_of_nonneg hr]
  have hnorm : ‖rayPoint 1 φ - rayPoint r θ‖ ^ 2
      = ((1 - 1) - (1 - r)) ^ 2 + 2 * 1 * r * (1 - Real.cos (dcirc φ θ)) :=
    norm_sq_polar_sub' 1 r φ θ
  rw [hnorm]
  have hcos : Real.cos (dcirc φ θ) = Real.cos (dcirc θ φ) := by
    rw [cos_dcirc, cos_dcirc, Real.cos_sub, Real.cos_sub]
    ring_nf
  rw [hcos]
  congr 1
  ring_nf

/-- L3 (main statement): the Poisson representation for a harmonic
function on the closed unit disk. This is a direct application of
Mathlib's `HarmonicOnNhd.circleAverage_poissonKernel_smul`; the
substance of L3 for the Hall estimate is therefore the harmonicity
of the specific candidate `H`, which is the remaining gap (see the
draft file). -/
theorem poisson_representation {H : ℂ → ℝ}
    (hH : InnerProductSpace.HarmonicOnNhd H (Metric.closedBall (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Real.circleAverage (poissonKernel 0 w • H) 0 1 = H w :=
  InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hH hw

/-- The harmonic candidate `H z = log (B / ‖h z‖)` is nonnegative
where `‖h‖ ≤ B`. -/
theorem harmonicCandidate_nonneg {h : ℂ → ℂ} {B : ℝ} {z : ℂ}
    (hh : h z ≠ 0) (hle : ‖h z‖ ≤ B) :
    0 ≤ Real.log (B / ‖h z‖) := by
  apply Real.log_nonneg
  rw [le_div_iff₀ (norm_pos_iff.mpr hh)]
  simpa using hle

/-- The harmonic candidate `H z = log (B / ‖h z‖)` is continuous on
the closed disk where `h` is continuous and zero-free. -/
theorem harmonicCandidate_continuousOn {h : ℂ → ℂ} {B : ℝ}
    (hB : 0 < B)
    (hcont : ContinuousOn h (Metric.closedBall (0 : ℂ) 1))
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, h z ≠ 0) :
    ContinuousOn (fun z => Real.log (B / ‖h z‖))
      (Metric.closedBall (0 : ℂ) 1) := by
  apply ContinuousOn.log
  · exact continuousOn_const.div hcont.norm
      (fun z hz => norm_ne_zero_iff.mpr (hne z hz))
  · intro z hz
    exact div_ne_zero (ne_of_gt hB) (norm_ne_zero_iff.mpr (hne z hz))

/-- L3b: the harmonic candidate `H z = log (B / ‖h z‖)` is harmonic
on the closed disk for zero-free holomorphic `h`. This is Mathlib's
`AnalyticAt.harmonicAt_log_norm` (log of the norm of a zero-free
analytic function is harmonic) plus the constant `log B`. -/
theorem harmonicOnNhd_log_norm_of_holomorphic {h : ℂ → ℂ} {B : ℝ} {ε : ℝ}
    (hε : 0 < ε) (hB : 0 < B)
    (hh : AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) (1 + ε)))
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, h z ≠ 0) :
    InnerProductSpace.HarmonicOnNhd (fun z => Real.log (B / ‖h z‖))
      (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  have hz1 : ‖z‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hz' : z ∈ Metric.ball (0 : ℂ) (1 + ε) := by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖z‖ ≤ 1 := hz1
      _ < 1 + ε := by linarith
  have hcont : ContinuousAt h z := (hh z hz').continuousAt
  have hne' : ∀ᶠ x in 𝓝 z, h x ≠ 0 := hcont.eventually_ne (hne z hz)
  have heq : (fun z => Real.log (B / ‖h z‖)) =ᶠ[𝓝 z]
      ((fun _ => Real.log B) - fun z => Real.log ‖h z‖) := by
    filter_upwards [hne'] with x hx
    simp only [Pi.sub_apply]
    rw [Real.log_div (ne_of_gt hB) (norm_ne_zero_iff.mpr hx)]
  apply (InnerProductSpace.harmonicAt_congr_nhds heq).mpr
  exact (InnerProductSpace.harmonicAt_const (Real.log B)).sub
    ((hh z hz').harmonicAt_log_norm (hne z hz))

/-- L3 for the Hall candidate: the Poisson representation of
`H z = log (B / ‖h z‖)`. -/
theorem poisson_representation_log_norm {h : ℂ → ℂ} {B : ℝ} {ε : ℝ}
    (hε : 0 < ε) (hB : 0 < B)
    (hh : AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) (1 + ε)))
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, h z ≠ 0)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Real.circleAverage (poissonKernel 0 w • (fun z => Real.log (B / ‖h z‖))) 0 1
      = Real.log (B / ‖h w‖) :=
  InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
    (harmonicOnNhd_log_norm_of_holomorphic hε hB hh hne) hw

/-- L3b (closed-disk version): the harmonic candidate
`H z = log (B / ‖h z‖)` is harmonic on the closed disk for `h`
holomorphic and zero-free on the closed disk. This is the form the
Hall assembly needs: the Blaschke factor is analytic on the closed
disk, not on a larger ball. Same proof as
`harmonicOnNhd_log_norm_of_holomorphic`, with the closed disk in
place of the larger ball. -/
theorem harmonicOnNhd_log_norm_closedBall {h : ℂ → ℂ} {B : ℝ}
    (hB : 0 < B)
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall (0 : ℂ) 1))
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, h z ≠ 0) :
    InnerProductSpace.HarmonicOnNhd (fun z => Real.log (B / ‖h z‖))
      (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  have hcont : ContinuousAt h z := (hh z hz).continuousAt
  have hne' : ∀ᶠ x in 𝓝 z, h x ≠ 0 := hcont.eventually_ne (hne z hz)
  have heq : (fun z => Real.log (B / ‖h z‖)) =ᶠ[𝓝 z]
      ((fun _ => Real.log B) - fun z => Real.log ‖h z‖) := by
    filter_upwards [hne'] with x hx
    simp only [Pi.sub_apply]
    rw [Real.log_div (ne_of_gt hB) (norm_ne_zero_iff.mpr hx)]
  apply (InnerProductSpace.harmonicAt_congr_nhds heq).mpr
  exact (InnerProductSpace.harmonicAt_const (Real.log B)).sub
    ((hh z hz).harmonicAt_log_norm (hne z hz))

/-- L4 budget from the Blaschke factor alone: the center value
`log (B / ‖h 0‖)` is nonnegative whenever `‖h‖ ≤ B` on the unit
circle. The log-modulus is harmonic, so its value at `0` is its
circle average, and the circle average of a nonnegative boundary
function is nonnegative. No canonical factor is needed for the
budget. -/
theorem log_norm_center_nonneg_of_circle_bound {h : ℂ → ℂ} {B : ℝ}
    (hB : 0 < B)
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall (0 : ℂ) 1))
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, h z ≠ 0)
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖h z‖ ≤ B) :
    0 ≤ Real.log (B / ‖h 0‖) := by
  have hH := harmonicOnNhd_log_norm_closedBall hB hh hne
  have havg : Real.circleAverage (fun z => Real.log (B / ‖h z‖)) 0 1
      = Real.log (B / ‖h 0‖) := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    simpa only [abs_one] using hH
  rw [← havg]
  apply Real.circleAverage_nonneg_of_nonneg
  intro z hz
  have hz' : z ∈ Metric.sphere (0 : ℂ) 1 := by
    simpa only [abs_one] using hz
  exact harmonicCandidate_nonneg (hne z (Metric.sphere_subset_closedBall hz'))
    (hbound z hz')

/-- Identification of the two zero-free factors at the center: if
`h` and `h'` are holomorphic and zero-free on the closed disk and
have the same modulus on the unit circle, then `‖h 0‖ = ‖h' 0‖`.
Both log-moduli are harmonic, so their values at `0` are their
circle averages; the circle averages agree because the boundary
values agree. No comparison of zero sets is needed. -/
theorem norm_at_zero_eq_of_circle_norm_eq {h h' : ℂ → ℂ} {B : ℝ}
    (hB : 0 < B)
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall (0 : ℂ) 1))
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, h z ≠ 0)
    (hh' : AnalyticOnNhd ℂ h' (Metric.closedBall (0 : ℂ) 1))
    (hne' : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, h' z ≠ 0)
    (hcirc : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖h z‖ = ‖h' z‖) :
    ‖h 0‖ = ‖h' 0‖ := by
  have hH := harmonicOnNhd_log_norm_closedBall hB hh hne
  have hH' := harmonicOnNhd_log_norm_closedBall hB hh' hne'
  have havg : Real.circleAverage (fun z => Real.log (B / ‖h z‖)) 0 1
      = Real.log (B / ‖h 0‖) := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    simpa only [abs_one] using hH
  have havg' : Real.circleAverage (fun z => Real.log (B / ‖h' z‖)) 0 1
      = Real.log (B / ‖h' 0‖) := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    simpa only [abs_one] using hH'
  have hcongr : Real.circleAverage (fun z => Real.log (B / ‖h z‖)) 0 1
      = Real.circleAverage (fun z => Real.log (B / ‖h' z‖)) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz' : z ∈ Metric.sphere (0 : ℂ) 1 := by
      simpa only [abs_one] using hz
    show Real.log (B / ‖h z‖) = Real.log (B / ‖h' z‖)
    rw [hcirc z hz']
  rw [havg, havg'] at hcongr
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  rw [Real.log_div (ne_of_gt hB) (norm_ne_zero_iff.mpr (hne 0 h0)),
    Real.log_div (ne_of_gt hB) (norm_ne_zero_iff.mpr (hne' 0 h0))] at hcongr
  have hlog : Real.log ‖h 0‖ = Real.log ‖h' 0‖ := by linarith
  exact Real.log_injOn_pos (norm_pos_iff.mpr (hne 0 h0))
    (norm_pos_iff.mpr (hne' 0 h0)) hlog

/-! ## L4 assembly: L1 good radii + L2 factorization + L4 center budget -/

/-- L1 + L2 + L4 assembly (proved): at each L1 good radius `t n`, the
rescaled function `gⱼ z = g (t n * z)` admits a finite Blaschke
factorization (the `hfact` hypothesis is exactly
`Erdos514.Hall123.exists_blaschke_factorization`, proved in
`research/HallBlaschkeFactorization.lean`; it is taken as a hypothesis
here because research files cannot import each other), the zero-free
factor has the same modulus as `gⱼ` on the unit circle, the
logarithmic center identity holds for the Blaschke factor, and the
canonical-side center budget (`exists_hall_center_budget`) holds for
`gⱼ` as well.

This is the assembled Hall estimate at good radii. In addition, the
identification `‖h 0‖ = ‖h' 0‖` between the Blaschke factor `h` and
the canonical factor `h'` is proved here by the mean-value shortcut
(`norm_at_zero_eq_of_circle_norm_eq`): equal boundary moduli give
equal circle averages, hence equal values at `0` — no comparison of
zero sets is needed. And the center budget is proved directly from
the Blaschke factor alone
(`log_norm_center_nonneg_of_circle_bound`): `0 ≤ deficit B h 0`
from nonnegativity of `log (B / ‖h‖)` on the circle plus the
mean-value property at `0`. -/
theorem hall_assembly_good_radius {g : ℂ → ℂ} {B : ℝ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hg0 : g 0 ≠ 0)
    (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ B)
    (hfact : ∀ {g' : ℂ → ℂ} {ε : ℝ}, 0 < ε →
      AnalyticOnNhd ℂ g' (Metric.ball (0 : ℂ) (1 + ε)) → g' 0 ≠ 0 →
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, g' z ≠ 0) →
      ∃ (s : Finset ℂ) (m : ℂ → ℕ),
        (∀ a ∈ s, ‖a‖ < 1 ∧ g' a = 0 ∧ a ≠ 0) ∧
        ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.closedBall (0 : ℂ) 1) ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) 1, h z ≠ 0) ∧
          ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
            g' z = h z * ∏ a ∈ s,
              ((z - a) / (1 - (starRingEnd ℂ) a * z)) ^ (m a)) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ (∀ n, t n ∈ Set.Ioo 0 1) ∧
      Filter.Tendsto t Filter.atTop (𝓝 1) ∧
      ∀ n, ∃ (s : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
        (∀ a ∈ s, ‖a‖ < 1 ∧ g ((t n : ℂ) * a) = 0 ∧ a ≠ 0) ∧
        AnalyticOnNhd ℂ h (Metric.closedBall (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) 1, h z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
          g ((t n : ℂ) * z) = h z * ∏ a ∈ s,
            ((z - a) / (1 - (starRingEnd ℂ) a * z)) ^ (m a)) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖h z‖ = ‖g ((t n : ℂ) * z)‖) ∧
        Real.log (B / ‖g ((t n : ℂ) * 0)‖) =
          Real.log (B / ‖h 0‖) +
            ∑ a ∈ s, (m a : ℝ) * Real.log (1 / ‖a‖) ∧
        ∃ h' : ℂ → ℂ, ECanonicalDecomp (fun z => g ((t n : ℂ) * z)) h' 1 ∧
          0 ≤ Erdos514.HallCanonical.deficit B h' 0 ∧
          ‖h 0‖ = ‖h' 0‖ ∧
          0 ≤ Erdos514.HallCanonical.deficit B h 0 := by
  obtain ⟨t, hmono, hIoo, hgood, hlim⟩ := exists_good_truncation_radii hg hg0
  refine ⟨t, hmono, hIoo, hlim, ?_⟩
  intro n
  set τ : ℝ := t n with hτ_def
  have hτ0 : 0 < τ := (hIoo n).1
  have hτ1 : τ < 1 := (hIoo n).2
  have hτne : τ ≠ 0 := ne_of_gt hτ0
  have h1τ : (1 : ℝ) < 1 / τ := by
    rw [lt_div_iff₀ hτ0]
    simpa using hτ1
  -- The rescaled function and its analyticity on a disk larger than the closed unit disk.
  set gⱼ : ℂ → ℂ := fun z => g ((τ : ℂ) * z) with hgⱼ_def
  have hε : (0 : ℝ) < 1 / τ - 1 := by linarith
  have hgj_an : AnalyticOnNhd ℂ gⱼ (Metric.ball (0 : ℂ) (1 / τ)) := by
    have hmaps : Set.MapsTo (fun z => (τ : ℂ) * z) (Metric.ball (0 : ℂ) (1 / τ))
        (Metric.ball (0 : ℂ) 1) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      calc ‖(τ : ℂ) * z‖ = τ * ‖z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ0.le]
        _ < τ * (1 / τ) := mul_lt_mul_of_pos_left hz hτ0
        _ = 1 := mul_one_div_cancel hτne
    have hcomp := hg.comp (analyticOnNhd_const.mul analyticOnNhd_id) hmaps
    exact hcomp
  -- Rewrite the ball radius as `1 + ε` to match the factorization hypothesis.
  have hball_eq : Metric.ball (0 : ℂ) (1 / τ)
      = Metric.ball (0 : ℂ) (1 + (1 / τ - 1)) := by
    congr 1
    ring
  have hgj_an' : AnalyticOnNhd ℂ gⱼ (Metric.ball (0 : ℂ) (1 + (1 / τ - 1))) := by
    rwa [hball_eq] at hgj_an
  have hgj0_eq : gⱼ 0 = g 0 := by
    show g ((τ : ℂ) * 0) = g 0
    rw [mul_zero]
  have hgj0 : gⱼ 0 ≠ 0 := by
    rw [hgj0_eq]; exact hg0
  -- The rescaled function never vanishes on the unit circle (L1 good radius).
  have hgjb : ∀ z ∈ Metric.sphere (0 : ℂ) 1, gⱼ z ≠ 0 := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hexp : Complex.exp (Complex.arg z * Complex.I) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hz1] at h
      simpa using h
    have hray : g (rayPoint τ (Complex.arg z)) ≠ 0 := hgood n (Complex.arg z)
    have heq : rayPoint τ (Complex.arg z) = (τ : ℂ) * z := by
      simp only [rayPoint, hexp]
    rw [heq] at hray
    exact hray
  -- Apply the factorization to the rescaled function.
  obtain ⟨s, m, hsupp, h, hh_an, hh_ne, hfac⟩ := hfact hε hgj_an' hgj0 hgjb
  -- The Blaschke product has modulus 1 on the unit circle.
  have hBnorm : ∀ z : ℂ, ‖z‖ = 1 →
      ‖∏ a ∈ s, ((z - a) / (1 - (starRingEnd ℂ) a * z)) ^ (m a)‖ = 1 := by
    intro z hz
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro a ha
    rw [norm_pow, blaschkeFactor_norm_eq_one hz ((hsupp a ha).1), one_pow]
  -- Norm transfer on the unit circle.
  have hnorm_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖h z‖ = ‖gⱼ z‖ := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hfac_z := hfac z (Metric.sphere_subset_closedBall hz)
    have hB1 := hBnorm z hz1
    exact norm_eq_on_circle_of_blaschke_factorization
      (B := fun w => ∏ a ∈ s, ((w - a) / (1 - (starRingEnd ℂ) a * w)) ^ (m a))
      hfac_z hB1
  -- Center identity for the Blaschke factor, by log algebra at 0.
  have hfac0 : gⱼ 0 = h 0 * ∏ a ∈ s, (-a) ^ (m a) := by
    have h0 := hfac 0 (by simp)
    have hprod : ∏ a ∈ s, ((0 - a) / (1 - (starRingEnd ℂ) a * 0)) ^ (m a)
        = ∏ a ∈ s, (-a) ^ (m a) := by
      apply Finset.prod_congr rfl
      intro a ha
      congr 1
      simp
    rw [hprod] at h0
    exact h0
  have hnorm0 : ‖gⱼ 0‖ = ‖h 0‖ * ∏ a ∈ s, ‖a‖ ^ (m a) := by
    rw [hfac0, norm_mul, norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    rw [norm_pow, norm_neg]
  have hpowne : ∀ a ∈ s, (‖a‖ ^ (m a)) ≠ 0 := by
    intro a ha
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ((hsupp a ha).2.2))
  have hlog0 : Real.log ‖gⱼ 0‖
      = Real.log ‖h 0‖ + ∑ a ∈ s, (m a : ℝ) * Real.log ‖a‖ := by
    have hh0ne : ‖h 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hh_ne 0 (by simp))
    have hprodne : (∏ a ∈ s, ‖a‖ ^ (m a)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hpowne
    rw [hnorm0, Real.log_mul hh0ne hprodne, Real.log_prod hpowne]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [Real.log_pow]
  have hident : Real.log (B / ‖gⱼ 0‖)
      = Real.log (B / ‖h 0‖) + ∑ a ∈ s, (m a : ℝ) * Real.log (1 / ‖a‖) := by
    have hg0ne : ‖gⱼ 0‖ ≠ 0 := by
      rw [hgj0_eq]; exact norm_ne_zero_iff.mpr hg0
    have hh0ne : ‖h 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hh_ne 0 (by simp))
    have hsum : ∑ a ∈ s, (m a : ℝ) * Real.log (1 / ‖a‖)
        = -∑ a ∈ s, (m a : ℝ) * Real.log ‖a‖ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [one_div, Real.log_inv]
      ring
    rw [Real.log_div (ne_of_gt hB) hg0ne, Real.log_div (ne_of_gt hB) hh0ne, hlog0, hsum]
    ring
  -- Canonical-side center budget for the rescaled function (L4, lib).
  have hgj_closed : AnalyticOnNhd ℂ gⱼ (Metric.closedBall (0 : ℂ) 1) := by
    apply hgj_an.mono
    exact Metric.closedBall_subset_ball h1τ
  have hgj_bound : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖gⱼ z‖ ≤ B := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hmem : (τ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖(τ : ℂ) * z‖ = τ * ‖z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ0.le]
        _ = τ := by rw [hz1, mul_one]
        _ < 1 := hτ1
    exact hbound _ hmem
  obtain ⟨h', s', D', hs', hdec', hnonneg', hcenter'⟩ :=
    Erdos514.HallCanonical.exists_hall_center_budget hgj_closed hgj0 hgjb hgj_bound
  -- The two zero-free factors have the same modulus on the circle:
  -- the Blaschke factor by norm transfer, the canonical factor by
  -- `log_norm_boundary_eq`. Hence the same value at `0` (mean-value
  -- shortcut, no zero comparison).
  have hcirc : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖h z‖ = ‖h' z‖ := by
    intro z hz
    have h1 : Real.log ‖h z‖ = Real.log ‖h' z‖ := by
      have h2 := Erdos514.HallCanonical.log_norm_boundary_eq
        hgj_closed hgjb D' hz
      rw [hnorm_sphere z hz, h2]
    exact Real.log_injOn_pos
      (norm_pos_iff.mpr (hh_ne z (Metric.sphere_subset_closedBall hz)))
      (norm_pos_iff.mpr (D'.ne_zero z (Metric.sphere_subset_closedBall hz))) h1
  have hident_norm : ‖h 0‖ = ‖h' 0‖ :=
    norm_at_zero_eq_of_circle_norm_eq hB hh_an hh_ne D'.analyticOnNhd
      (fun z hz => D'.ne_zero z hz) hcirc
  -- The budget from the Blaschke factor alone (no canonical factor needed).
  have hbud : 0 ≤ Real.log (B / ‖h 0‖) :=
    log_norm_center_nonneg_of_circle_bound hB hh_an hh_ne
      (fun z hz => by rw [hnorm_sphere z hz]; exact hgj_bound z hz)
  have hbud_deficit : 0 ≤ Erdos514.HallCanonical.deficit B h 0 := by
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    rw [Real.log_div (ne_of_gt hB) (norm_ne_zero_iff.mpr (hh_ne 0 h0))] at hbud
    show 0 ≤ Real.log B - Real.log ‖h 0‖
    exact hbud
  exact ⟨s, m, h, hsupp, hh_an, hh_ne, hfac, hnorm_sphere, hident, h', D', hnonneg',
    hident_norm, hbud_deficit⟩

end Erdos514.Hall123

#print axioms Erdos514.Hall123.exists_good_truncation_radii
#print axioms Erdos514.Hall123.finite_zeros_truncated
#print axioms Erdos514.Hall123.blaschkeProd_norm_eq_one
#print axioms Erdos514.Hall123.poisson_representation
#print axioms Erdos514.Hall123.harmonicOnNhd_log_norm_of_holomorphic
#print axioms Erdos514.Hall123.poisson_representation_log_norm
#print axioms Erdos514.Hall123.harmonicOnNhd_log_norm_closedBall
#print axioms Erdos514.Hall123.log_norm_center_nonneg_of_circle_bound
#print axioms Erdos514.Hall123.norm_at_zero_eq_of_circle_norm_eq
#print axioms Erdos514.Hall123.hall_assembly_good_radius
