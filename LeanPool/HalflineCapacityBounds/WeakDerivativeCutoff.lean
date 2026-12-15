/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.WeakDerivativeMollification
public import LeanPool.HalflineCapacityBounds.GaussianGraphMembership

/-! Weak Derivative Cutoff for the accepted finite-energy statements. -/

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace CXS6105f.DirichletCore

/-- The weak product rule is proved by testing the original weak identity
against the compact C1 product φχ; pairing integrability comes from local L1. -/
theorem fullLineWeakDerivative_smul
    {U V : ℝ → ℂ} (hU : LocallyIntegrable U volume)
    (hV : LocallyIntegrable V volume) (hweak : FullLineWeakDerivative U V)
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (hdχ : Continuous (deriv χ)) :
    FullLineWeakDerivative (fun x => χ x • U x)
      (fun x => χ x • V x + deriv χ x • U x) := by
  intro φ hφ hdφ hcφ
  have hprod : Differentiable ℝ (fun x => φ x * χ x) := hφ.mul hχ
  have hdprod : deriv (fun x => φ x * χ x) =
      fun x => deriv φ x * χ x + φ x * deriv χ x := by
    funext x
    exact ((hφ x).hasDerivAt.mul (hχ x).hasDerivAt).deriv
  have hcprod : HasCompactSupport (fun x => φ x * χ x) := hcφ.mul_right
  have hdpcont : Continuous (deriv (fun x => φ x * χ x)) := by
    rw [hdprod]
    exact (hdφ.mul hχ.continuous).add (hφ.continuous.mul hdχ)
  have hw := hweak _ hprod hdpcont hcprod
  have hi0 := hV.integrable_smul_left_of_hasCompactSupport
    (hφ.continuous.mul hχ.continuous) hcprod
  have hi1 := hU.integrable_smul_left_of_hasCompactSupport
    (hφ.continuous.mul hdχ) (hcφ.mul_right (f' := deriv χ))
  have hi2 := hU.integrable_smul_left_of_hasCompactSupport
    (hdφ.mul hχ.continuous) (hcφ.deriv.mul_right (f' := χ))
  refine ⟨?_, ?_, ?_⟩
  · convert hi0.add hi1 using 1
    ext x
    simp only [Pi.add_apply, Pi.mul_apply, smul_add, mul_smul]
  · convert hi2 using 1
    ext x
    exact (mul_smul _ _ _).symm
  · have he : (∫ x, φ x • (χ x • V x + deriv χ x • U x)) =
        (∫ x, (φ x * χ x) • V x) + ∫ x, (φ x * deriv χ x) • U x := by
      simp only [smul_add, ← mul_smul]
      exact integral_add hi0 hi1
    have he' : (∫ x, deriv (fun x => φ x * χ x) x • U x) =
        (∫ x, (deriv φ x * χ x) • U x) + ∫ x, (φ x * deriv χ x) • U x := by
      rw [hdprod]
      simp only [add_smul]
      exact integral_add hi2 hi1
    rw [he, hw.2.2, he']
    simp only [← mul_smul]
    abel

/-- Symmetric infinity cutoff. It leaves every fixed support gap untouched. -/
def infinityCutoff (R x : ℝ) : ℝ :=
  Real.smoothTransition (2-x/R) * Real.smoothTransition (2+x/R)

lemma infinityCutoff_bounds (R x : ℝ) :
    0 ≤ infinityCutoff R x ∧ infinityCutoff R x ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (2-x/R)
  have h1 := Real.smoothTransition.nonneg (2+x/R)
  have h2 := Real.smoothTransition.le_one (2-x/R)
  have h3 := Real.smoothTransition.le_one (2+x/R)
  exact ⟨mul_nonneg h0 h1, by dsimp [infinityCutoff]; nlinarith⟩

lemma infinityCutoff_hasDerivAt (R x : ℝ) :
    HasDerivAt (infinityCutoff R)
      (-(deriv Real.smoothTransition (2-x/R)/R) * Real.smoothTransition (2+x/R) +
        Real.smoothTransition (2-x/R) * (deriv Real.smoothTransition (2+x/R)/R)) x := by
  have hl := (transition_differentiable (2-x/R)).hasDerivAt.comp x
    ((hasDerivAt_const x (2:ℝ)).sub ((hasDerivAt_id x).div_const R))
  have hr := (transition_differentiable (2+x/R)).hasDerivAt.comp x
    ((hasDerivAt_const x (2:ℝ)).add ((hasDerivAt_id x).div_const R))
  convert hl.mul hr using 1
  · rfl
  · dsimp; ring

lemma infinityCutoff_contDiff (R : ℝ) : ContDiff ℝ ∞ (infinityCutoff R) := by
  unfold infinityCutoff
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const R))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.div_const R)))

lemma infinityCutoff_differentiable (R : ℝ) : Differentiable ℝ (infinityCutoff R) :=
  fun x => (infinityCutoff_hasDerivAt R x).differentiableAt
lemma infinityCutoff_continuous (R : ℝ) : Continuous (infinityCutoff R) :=
  (infinityCutoff_differentiable R).continuous
lemma infinityCutoff_deriv_continuous (R : ℝ) : Continuous (deriv (infinityCutoff R)) := by
  rw [show deriv (infinityCutoff R) = _ from funext fun x => (infinityCutoff_hasDerivAt R x).deriv]
  have ht := Real.smoothTransition.continuous
  have hd := transition_deriv_continuous
  fun_prop

lemma infinityCutoff_eq_one {R x : ℝ} (hR : 0 < R) (hx : x ∈ Icc (-R) R) :
    infinityCutoff R x = 1 := by
  have hl : 1 ≤ 2-x/R := by
    have := (div_le_one hR).mpr hx.2
    linarith
  have hr : 1 ≤ 2+x/R := by
    have := (le_div_iff₀ hR).mpr (show (-1:ℝ)*R ≤ x by linarith [hx.1])
    linarith
  simp [infinityCutoff, Real.smoothTransition.one_of_one_le hl,
    Real.smoothTransition.one_of_one_le hr]

lemma infinityCutoff_zero_outside {R x : ℝ} (hR : 0 < R)
    (hx : x ∉ Ioo (-2 * R) (2 * R)) : infinityCutoff R x = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · have hz : 2+x/R ≤ 0 := by
      have := (div_le_iff₀ hR).mpr hx
      linarith
    simp [infinityCutoff, Real.smoothTransition.zero_of_nonpos hz]
  · have hz : 2-x/R ≤ 0 := by
      have := (le_div_iff₀ hR).mpr hx
      linarith
    simp [infinityCutoff, Real.smoothTransition.zero_of_nonpos hz]

lemma infinityCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (infinityCutoff R) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -2 * R) (b := 2 * R))
  intro x hx
  by_contra hn
  exact hx (infinityCutoff_zero_outside hR (fun hi => hn ⟨hi.1.le, hi.2.le⟩))

lemma infinityCutoff_preserves_gap (R a : ℝ) (U : ℝ → ℂ)
    (hgap : ∀ x, x ≤ a → U x = 0) :
    ∀ x, x ≤ a → infinityCutoff R x • U x = 0 := by
  intro x hx
  rw [hgap x hx, smul_zero]

lemma infinityCutoff_state_compact_gap {R : ℝ} (hR : 0 < R) (a : ℝ) (U : ℝ → ℂ)
    (hgap : ∀ x, x ≤ a → U x = 0) :
    ∀ x, x ∉ Ioo a (2*R) → infinityCutoff R x • U x = 0 := by
  intro x hx
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · rw [hgap x hx, smul_zero]
  · rw [infinityCutoff_zero_outside hR (fun hi => not_lt_of_ge hx hi.2), zero_smul]

lemma infinityCutoff_deriv_bound {C R : ℝ} (_hC : 0 ≤ C) (hR : 0 < R)
    (hb : ∀ y, |deriv Real.smoothTransition y| ≤ C) (x : ℝ) :
    |deriv (infinityCutoff R) x| ≤ 2*C/R := by
  rw [(infinityCutoff_hasDerivAt R x).deriv]
  calc
    |-(deriv Real.smoothTransition (2-x/R)/R) * Real.smoothTransition (2+x/R) +
      Real.smoothTransition (2-x/R) * (deriv Real.smoothTransition (2+x/R)/R)|
      ≤ |-(deriv Real.smoothTransition (2-x/R)/R) * Real.smoothTransition (2+x/R)| +
        |Real.smoothTransition (2-x/R) * (deriv Real.smoothTransition (2+x/R)/R)| := abs_add_le _ _
    _ ≤ C/R + C/R := by
      rw [abs_mul, abs_mul, abs_neg, abs_div, abs_div, abs_of_pos hR,
        abs_of_nonneg (Real.smoothTransition.nonneg _),
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact add_le_add
        (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hR.le)
          (Real.smoothTransition.le_one _) |>.trans (div_le_div_of_nonneg_right (hb _) hR.le))
        (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hR.le)
          (Real.smoothTransition.le_one _) |>.trans (div_le_div_of_nonneg_right (hb _) hR.le))
    _ = 2*C/R := by ring

lemma infinityCutoff_eventually_flat (x : ℝ) :
    ∀ᶠ n in atTop, infinityCutoff (cutoffScale n) x = 1 ∧
      deriv (infinityCutoff (cutoffScale n)) x = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hx : |x| < cutoffScale n := by dsimp [cutoffScale]; linarith
  have hx1 : x/cutoffScale n < 1 :=
    (div_lt_one (cutoffScale_pos n)).mpr ((le_abs_self x).trans_lt hx)
  have hx2 : -1 < x/cutoffScale n := by
    apply (lt_div_iff₀ (cutoffScale_pos n)).mpr
    have := neg_abs_le x
    linarith
  have hl : 1 < 2-x/cutoffScale n := by linarith
  have hr : 1 < 2+x/cutoffScale n := by linarith
  constructor
  · simp [infinityCutoff, Real.smoothTransition.one_of_one_le hl.le,
      Real.smoothTransition.one_of_one_le hr.le]
  · rw [(infinityCutoff_hasDerivAt _ x).deriv,
      transition_deriv_zero_right hl, transition_deriv_zero_right hr]
    simp

/-- Full-line L2 norm identity, for the actual complex L2 element. -/
lemma fullLine_l2_norm_squared (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖F‖^2 = ∫ x, ‖F x‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) F, L2.inner_def (𝕜 := ℂ),
    ← integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) F F)]
  simp only [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [] with x
  change Complex.re (((‖F x‖ : ℝ) : ℂ)^2) = ‖F x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma fullLine_l2_tendsto_of_dominated {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {B : ℝ → ℝ}
    (hF : ∀ n, MemLp (F n) 2 volume) (hf : MemLp f 2 volume)
    (hB : MemLp B 2 volume)
    (hbound : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ B x)
    (hboundf : ∀ᵐ x ∂volume, ‖f x‖ ≤ B x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  have hbInt : Integrable (fun x => 4*(B x)^2) volume :=
    ((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mp hB).const_mul 4
  have he : Tendsto (fun n => ∫ x, ‖F n x-f x‖^2) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun n x => ‖F n x-f x‖^2) (f := fun _ => (0:ℝ)) (fun x => 4*(B x)^2)
      (fun n => ((hF n).aestronglyMeasurable.sub hf.aestronglyMeasurable).norm.pow 2)
      hbInt (fun n => ?_) (ht.mono fun x hx => ?_)
    · simpa using h
    · filter_upwards [hbound n,hboundf] with x hx hy
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hb := le_trans (norm_nonneg _) hy
      have hd : ‖F n x-f x‖ ≤ 2*B x := by
        have h := norm_sub_le (F n x) (f x)
        linarith
      nlinarith [norm_nonneg (F n x-f x)]
    · simpa using (hx.sub (tendsto_const_nhds (x := f x))).norm.pow 2
  have hn : Tendsto (fun n => ‖(hF n).toLp (F n)-hf.toLp f‖^2) atTop (𝓝 0) := by
    convert he using 1
    ext n
    rw [fullLine_l2_norm_squared]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hF n).toLp (F n)) (hf.toLp f),
      MemLp.coeFn_toLp (hF n),MemLp.coeFn_toLp hf] with x hx hy hz
    rw [hx]
    change ‖((hF n).toLp (F n)) x-(hf.toLp f) x‖^2 = _
    rw [hy,hz]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hn
  convert hs using 1
  · ext n
    dsimp
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · simp

lemma infinityCutoff_smul_norm_le (R x : ℝ) (z : ℂ) :
    ‖infinityCutoff R x • z‖ ≤ ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (infinityCutoff_bounds R x).1]
  exact mul_le_of_le_one_left (norm_nonneg z) (infinityCutoff_bounds R x).2

lemma infinityCutoff_smul_memLp {U : ℝ → ℂ} (hU : MemLp U 2 volume) (R : ℝ) :
    MemLp (fun x => infinityCutoff R x • U x) 2 volume := by
  apply hU.of_le_mul
    ((infinityCutoff_continuous R).aestronglyMeasurable.smul hU.aestronglyMeasurable)
    (c := 1)
  filter_upwards [] with x
  simpa using infinityCutoff_smul_norm_le R x (U x)

/-- Multiplication by the infinity cutoff converges strongly on full-line L2. -/
theorem infinityCutoff_smul_tendsto {U : ℝ → ℂ} (hU : MemLp U 2 volume) :
    Tendsto (fun n => (infinityCutoff_smul_memLp hU (cutoffScale n)).toLp
      (fun x => infinityCutoff (cutoffScale n) x • U x)) atTop (𝓝 (hU.toLp U)) := by
  apply fullLine_l2_tendsto_of_dominated _ hU hU.norm
  · intro n
    filter_upwards [] with x
    exact infinityCutoff_smul_norm_le _ x _
  · filter_upwards [] with x
    exact le_rfl
  · filter_upwards [] with x
    apply tendsto_const_nhds.congr'
    filter_upwards [infinityCutoff_eventually_flat x] with n hn
    simp [hn.1]

lemma infinityCutoff_deriv_uniform_bound {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y, |deriv Real.smoothTransition y| ≤ C) (n : ℕ) (x : ℝ) :
    |deriv (infinityCutoff (cutoffScale n)) x| ≤ 2*C := by
  exact (infinityCutoff_deriv_bound hC (cutoffScale_pos n) hb x).trans
    ((div_le_iff₀ (cutoffScale_pos n)).mpr (by
      have h := mul_le_mul_of_nonneg_left (cutoffScale_ge_one n) (show 0 ≤ 2*C by positivity)
      simpa using h))

lemma infinityCutoff_deriv_smul_memLp {U : ℝ → ℂ} (hU : MemLp U 2 volume) (R : ℝ)
    (hR : 0 < R) : MemLp (fun x => deriv (infinityCutoff R) x • U x) 2 volume := by
  obtain ⟨C,hC,hb⟩ := transition_deriv_bound
  apply hU.of_le_mul
    ((infinityCutoff_deriv_continuous R).aestronglyMeasurable.smul hU.aestronglyMeasurable)
    (c := 2*C/R)
  filter_upwards [] with x
  simp only [Pi.smul_apply', norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (infinityCutoff_deriv_bound hC hR hb x) (norm_nonneg _)

/-- The cutoff derivative error has the quantitative inverse-radius bound. -/
lemma infinityCutoff_deriv_smul_norm_bound {U : ℝ → ℂ} (hU : MemLp U 2 volume)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hb : ∀ y, |deriv Real.smoothTransition y| ≤ C) :
    ‖(infinityCutoff_deriv_smul_memLp hU R hR).toLp
      (fun x => deriv (infinityCutoff R) x • U x)‖ ≤ (2*C/R)*‖hU.toLp U‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [MemLp.coeFn_toLp (infinityCutoff_deriv_smul_memLp hU R hR),
    MemLp.coeFn_toLp hU] with x hx hy
  rw [hx, hy, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (infinityCutoff_deriv_bound hC hR hb x) (norm_nonneg _)

/-- The genuine derivative error χ'_n U converges to zero in full-line L2. -/
theorem infinityCutoff_deriv_smul_tendsto_zero {U : ℝ → ℂ} (hU : MemLp U 2 volume) :
    Tendsto (fun n => (infinityCutoff_deriv_smul_memLp hU (cutoffScale n) (cutoffScale_pos n)).toLp
      (fun x => deriv (infinityCutoff (cutoffScale n)) x • U x)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := transition_deriv_bound
  have hB : MemLp (fun x => (2*C)*‖U x‖) 2 volume := hU.norm.const_mul (2*C)
  have hz : MemLp (fun _ : ℝ => (0:ℂ)) 2 volume := MemLp.zero
  convert fullLine_l2_tendsto_of_dominated
    (fun n => infinityCutoff_deriv_smul_memLp hU (cutoffScale n) (cutoffScale_pos n)) hz hB
    (fun n => ?_) ?_ ?_ using 1
  · exact congrArg nhds (hz.toLp_zero).symm
  · filter_upwards [] with x
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (infinityCutoff_deriv_uniform_bound hC hb n x) (norm_nonneg _)
  · filter_upwards [] with x
    simp only [norm_zero]
    positivity
  · filter_upwards [] with x
    apply tendsto_const_nhds.congr'
    filter_upwards [infinityCutoff_eventually_flat x] with n hn
    simp [hn.2]

/-- Exact cutoff weak derivative; the χ'U term is retained. -/
def infinityCutoffDerivative (R : ℝ) (U V : ℝ → ℂ) : ℝ → ℂ :=
  fun x => infinityCutoff R x • V x + deriv (infinityCutoff R) x • U x

lemma infinityCutoffDerivative_memLp {U V : ℝ → ℂ}
    (hU : MemLp U 2 volume) (hV : MemLp V 2 volume) (R : ℝ) (hR : 0 < R) :
    MemLp (infinityCutoffDerivative R U V) 2 volume :=
  (infinityCutoff_smul_memLp hV R).add (infinityCutoff_deriv_smul_memLp hU R hR)

theorem infinityCutoff_fullLineWeakDerivative {U V : ℝ → ℂ}
    (hU : MemLp U 2 volume) (hV : MemLp V 2 volume) (hweak : FullLineWeakDerivative U V)
    (R : ℝ) : FullLineWeakDerivative (fun x => infinityCutoff R x • U x)
      (infinityCutoffDerivative R U V) :=
  fullLineWeakDerivative_smul (hU.locallyIntegrable (by norm_num))
    (hV.locallyIntegrable (by norm_num)) hweak (infinityCutoff_differentiable R)
    (infinityCutoff_deriv_continuous R)

theorem infinityCutoffDerivative_tendsto {U V : ℝ → ℂ}
    (hU : MemLp U 2 volume) (hV : MemLp V 2 volume) :
    Tendsto (fun n =>
      (infinityCutoffDerivative_memLp hU hV (cutoffScale n) (cutoffScale_pos n)).toLp
      (infinityCutoffDerivative (cutoffScale n) U V)) atTop (𝓝 (hV.toLp V)) := by
  have h := (infinityCutoff_smul_tendsto hV).add (infinityCutoff_deriv_smul_tendsto_zero hU)
  apply (show Tendsto _ atTop (𝓝 (hV.toLp V)) by simpa only [add_zero] using h).congr'
  filter_upwards [] with n
  exact (MemLp.toLp_add (infinityCutoff_smul_memLp hV (cutoffScale n))
    (infinityCutoff_deriv_smul_memLp hU (cutoffScale n) (cutoffScale_pos n))).symm

/-- Coordinate-weighted convergence uses the actual xU representative; no
boundedness or separate approximation hypothesis for the coordinate is assumed. -/
lemma infinityCutoff_weighted_memLp {U : ℝ → ℂ}
    (hW : MemLp (fun x => x • U x) 2 volume) (R : ℝ) :
    MemLp (fun x => x • (infinityCutoff R x • U x)) 2 volume := by
  convert infinityCutoff_smul_memLp hW R using 1
  ext x
  exact smul_comm _ _ _

theorem infinityCutoff_weighted_tendsto {U : ℝ → ℂ}
    (hW : MemLp (fun x => x • U x) 2 volume) :
    Tendsto (fun n => (infinityCutoff_weighted_memLp hW (cutoffScale n)).toLp
      (fun x => x • (infinityCutoff (cutoffScale n) x • U x))) atTop
      (𝓝 (hW.toLp (fun x => x • U x))) := by
  apply (infinityCutoff_smul_tendsto hW).congr'
  filter_upwards [] with n
  apply MemLp.toLp_congr
  filter_upwards [] with x
  exact (smul_comm x (infinityCutoff (cutoffScale n) x) (U x)).symm

end CXS6105f.DirichletCore
