/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.DirichletGraphClosure
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Gaussian Graph Membership for the accepted finite-energy statements. -/

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace CXS6105f.DirichletCore
open HalflineGround

/-- The scale used in the actual positive-half-line compact approximants. -/
def cutoffScale (n : ℕ) : ℝ := n+1
/-- Smooth cutoffs vanish on x≤1/s and x≥2s and equal one on [2/s,s]. -/
def cutoffMultiplier (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (cutoffScale n*x-1)*Real.smoothTransition (2-x/cutoffScale n)
/-- The half-line ground orbital multiplied by the smooth interior cutoff at index n. -/
def cutoffOrbital (n : ℕ) (x : ℝ) : ℂ :=
  cutoffMultiplier n x • (psi x : ℂ)

lemma cutoffScale_pos (n : ℕ) : 0 < cutoffScale n := by
  dsimp [cutoffScale]; positivity
lemma cutoffScale_ge_one (n : ℕ) : 1 ≤ cutoffScale n := by
  dsimp [cutoffScale]; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
lemma transition_differentiable : Differentiable ℝ Real.smoothTransition :=
  (Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable (by norm_num)
lemma transition_deriv_continuous : Continuous (deriv Real.smoothTransition) := by
  exact (Real.smoothTransition.contDiff : ContDiff ℝ 2 Real.smoothTransition).continuous_deriv
    (by norm_cast)
lemma transition_deriv_zero_left {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  rw [h.deriv_eq]
  simp
lemma transition_deriv_zero_right {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  rw [h.deriv_eq]
  simp
lemma transition_deriv_hasCompactSupport : HasCompactSupport (deriv Real.smoothTransition) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  intro x hx
  by_contra hn
  simp only [mem_Icc, not_and_or, not_le] at hn
  rcases hn with hn | hn
  · exact hx (transition_deriv_zero_left hn)
  · exact hx (transition_deriv_zero_right hn)
lemma transition_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    |deriv Real.smoothTransition x| ≤ C := by
  obtain ⟨C,hC⟩ := transition_deriv_continuous.bounded_above_of_compact_support
    transition_deriv_hasCompactSupport
  refine ⟨C,le_trans (norm_nonneg _) (hC 0),?_⟩
  simpa only [Real.norm_eq_abs] using hC

lemma cutoffMultiplier_bounds (n : ℕ) (x : ℝ) :
    0 ≤ cutoffMultiplier n x ∧ cutoffMultiplier n x ≤ 1 := by
  dsimp [cutoffMultiplier]
  have h0 := Real.smoothTransition.nonneg (cutoffScale n*x-1)
  have h1 := Real.smoothTransition.nonneg (2-x/cutoffScale n)
  have h2 := Real.smoothTransition.le_one (cutoffScale n*x-1)
  have h3 := Real.smoothTransition.le_one (2-x/cutoffScale n)
  exact ⟨mul_nonneg h0 h1,by nlinarith⟩

lemma cutoffMultiplier_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (cutoffMultiplier n)
      ((deriv Real.smoothTransition (cutoffScale n*x-1)*cutoffScale n)*
          Real.smoothTransition (2-x/cutoffScale n)+
        Real.smoothTransition (cutoffScale n*x-1)*
          (-(deriv Real.smoothTransition (2-x/cutoffScale n)/cutoffScale n))) x := by
  have hn := (transition_differentiable (cutoffScale n*x-1)).hasDerivAt.comp x
    (((hasDerivAt_id x).const_mul (cutoffScale n)).sub_const 1)
  have hf := (transition_differentiable (2-x/cutoffScale n)).hasDerivAt.comp x
    ((hasDerivAt_const x (2:ℝ)).sub ((hasDerivAt_id x).div_const (cutoffScale n)))
  convert hn.mul hf using 1
  · rfl
  · dsimp; ring

lemma cutoffOrbital_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (cutoffOrbital n)
      (deriv (cutoffMultiplier n) x • (psi x : ℂ)+
       cutoffMultiplier n x • (dpsi x : ℂ)) x := by
  have h := (cutoffMultiplier_hasDerivAt n x).smul ((hasDerivAt_psi x).ofReal_comp)
  rw [← (cutoffMultiplier_hasDerivAt n x).deriv] at h
  convert h using 1
  · rfl
  · exact add_comm _ _

lemma cutoffOrbital_differentiable (n : ℕ) : Differentiable ℝ (cutoffOrbital n) :=
  fun x => (cutoffOrbital_hasDerivAt n x).differentiableAt

lemma cutoffMultiplier_deriv_continuous (n : ℕ) : Continuous (deriv (cutoffMultiplier n)) := by
  rw [show deriv (cutoffMultiplier n) = _ from
    funext (fun x => (cutoffMultiplier_hasDerivAt n x).deriv)]
  have hc := transition_deriv_continuous
  have ht := Real.smoothTransition.continuous
  fun_prop
lemma cutoffMultiplier_continuous (n : ℕ) : Continuous (cutoffMultiplier n) :=
  (fun x => (cutoffMultiplier_hasDerivAt n x).differentiableAt) |> Differentiable.continuous
lemma cutoffOrbital_deriv_continuous (n : ℕ) : Continuous (deriv (cutoffOrbital n)) := by
  rw [show deriv (cutoffOrbital n) = _ from
    funext (fun x => (cutoffOrbital_hasDerivAt n x).deriv)]
  have hc := cutoffMultiplier_deriv_continuous n
  have ht := cutoffMultiplier_continuous n
  have hp : Continuous psi :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_psi x).continuousAt)
  have hd : Continuous dpsi :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_dpsi x).continuousAt)
  fun_prop

lemma cutoffOrbital_zero_outside (n : ℕ) (x : ℝ)
    (hx : x ∉ Ioo (1 / cutoffScale n) (2 * cutoffScale n)) : cutoffOrbital n x = 0 := by
  have hs := cutoffScale_pos n
  simp only [mem_Ioo,not_and_or,not_lt] at hx
  rcases hx with hx | hx
  · have hc : cutoffScale n*x-1 ≤ 0 := by
      have := (le_div_iff₀ hs).mp hx
      nlinarith
    simp [cutoffOrbital,cutoffMultiplier,Real.smoothTransition.zero_of_nonpos hc]
  · have hc : 2-x/cutoffScale n ≤ 0 := by
      have := (le_div_iff₀ hs).mpr hx
      linarith
    simp [cutoffOrbital,cutoffMultiplier,Real.smoothTransition.zero_of_nonpos hc]

lemma cutoffOrbital_memLp (n : ℕ) :
    MemLp (cutoffOrbital n) 2 halfline ∧
    MemLp (fun x => x • cutoffOrbital n x) 2 halfline ∧
    MemLp (deriv (cutoffOrbital n)) 2 halfline := by
  apply smooth_core_memLp (1/cutoffScale n) (2*cutoffScale n)
    (by exact div_pos zero_lt_one (cutoffScale_pos n)) (by
      apply (div_le_iff₀ (cutoffScale_pos n)).mpr
      have hs := cutoffScale_ge_one n
      nlinarith)
  · exact cutoffOrbital_differentiable n
  · exact cutoffOrbital_deriv_continuous n
  · exact cutoffOrbital_zero_outside n

/-- Actual compact-core graph triples, with all square integrabilities derived. -/
def cutoffGraphPoint (n : ℕ) : GraphPoint :=
  ((cutoffOrbital_memLp n).1.toLp (cutoffOrbital n),
   (cutoffOrbital_memLp n).2.1.toLp (fun x => x • cutoffOrbital n x),
   (cutoffOrbital_memLp n).2.2.toLp (deriv (cutoffOrbital n)))

lemma cutoffGraphPoint_mem_core (n : ℕ) : cutoffGraphPoint n ∈ smoothCoreGraph := by
  refine ⟨1/cutoffScale n,2*cutoffScale n,by exact div_pos zero_lt_one (cutoffScale_pos n),?_,
    cutoffOrbital n,cutoffOrbital_differentiable n,cutoffOrbital_deriv_continuous n,
    cutoffOrbital_zero_outside n,?_,?_,?_⟩
  · apply (div_le_iff₀ (cutoffScale_pos n)).mpr
    have hs := cutoffScale_ge_one n
    nlinarith
  · exact MemLp.coeFn_toLp (cutoffOrbital_memLp n).1
  · exact MemLp.coeFn_toLp (cutoffOrbital_memLp n).2.1
  · exact MemLp.coeFn_toLp (cutoffOrbital_memLp n).2.2

lemma ae_halfline_pos : ∀ᵐ x ∂halfline, 0 < x := by
  exact ae_restrict_mem measurableSet_Ioi

lemma cutoff_eventually_flat {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n in atTop, 2 < cutoffScale n*x ∧ x < cutoffScale n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2/x) x)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hs : max (2/x) x < cutoffScale n := by dsimp [cutoffScale]; linarith
  refine ⟨?_,lt_of_le_of_lt (le_max_right _ _) hs⟩
  have hi := lt_of_le_of_lt (le_max_left _ _) hs
  exact (div_lt_iff₀ hx).mp hi

lemma cutoff_eventually_equal {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n in atTop, cutoffOrbital n x = (psi x : ℂ) ∧
      deriv (cutoffOrbital n) x = (dpsi x : ℂ) := by
  filter_upwards [cutoff_eventually_flat hx] with n hn
  have hn1 : 1 < cutoffScale n*x-1 := by linarith [hn.1]
  have hn2 : 1 < 2-x/cutoffScale n := by
    have h := (div_lt_one (cutoffScale_pos n)).mpr hn.2
    linarith
  have hm : cutoffMultiplier n x = 1 := by
    simp [cutoffMultiplier,Real.smoothTransition.one_of_one_le hn1.le,
      Real.smoothTransition.one_of_one_le hn2.le]
  have hdm : deriv (cutoffMultiplier n) x = 0 := by
    rw [(cutoffMultiplier_hasDerivAt n x).deriv,
      transition_deriv_zero_right hn1,transition_deriv_zero_right hn2]
    simp
  constructor
  · simp [cutoffOrbital,hm]
  · rw [(cutoffOrbital_hasDerivAt n x).deriv,hm,hdm]
    simp

/-- An elementary L2 dominated-convergence interface for genuine representatives.
The bound is square integrable and controls both approximants and their limit. -/
lemma l2_tendsto_of_dominated {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {B : ℝ → ℝ}
    (hF : ∀ n, MemLp (F n) 2 halfline) (hf : MemLp f 2 halfline)
    (hB : MemLp B 2 halfline)
    (hbound : ∀ n, ∀ᵐ x ∂halfline, ‖F n x‖ ≤ B x)
    (hboundf : ∀ᵐ x ∂halfline, ‖f x‖ ≤ B x)
    (ht : ∀ᵐ x ∂halfline, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  have hbInt : Integrable (fun x => 4*(B x)^2) halfline :=
    ((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mp hB).const_mul 4
  have he : Tendsto (fun n => ∫ x, ‖F n x-f x‖^2 ∂halfline) atTop (𝓝 0) := by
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
    rw [l2_norm_squared]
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

lemma cutoffOrbital_norm_le (n : ℕ) (x : ℝ) : ‖cutoffOrbital n x‖ ≤ |psi x| := by
  rw [cutoffOrbital,norm_smul,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (cutoffMultiplier_bounds n x).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (cutoffMultiplier_bounds n x).2

lemma near_cutoff_derivative_bound {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y, |deriv Real.smoothTransition y| ≤ C) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |deriv Real.smoothTransition (cutoffScale n*x-1)*cutoffScale n| * |psi x| ≤
      2*C* |coeff| *Real.exp (-x^2/2) := by
  by_cases hd : deriv Real.smoothTransition (cutoffScale n*x-1) = 0
  · simp only [hd,zero_mul,abs_zero]
    positivity
  · have hsx : cutoffScale n*x ≤ 2 := by
      by_contra hn
      have hz := transition_deriv_zero_right (x := cutoffScale n*x-1) (by linarith)
      exact hd hz
    rw [abs_mul,abs_of_pos (cutoffScale_pos n)]
    have hp : |psi x| = |coeff| *x*Real.exp (-x^2/2) := by
      rw [psi,abs_mul,abs_mul,abs_of_pos hx,abs_of_pos (Real.exp_pos _)]
    rw [hp]
    have he0 := (Real.exp_pos (-x^2/2)).le
    have hs0 := (cutoffScale_pos n).le
    have hc0 := abs_nonneg coeff
    have h := mul_le_mul_of_nonneg_right (hC (cutoffScale n*x-1))
      (show 0 ≤ cutoffScale n*(|coeff| *x*Real.exp (-x^2/2)) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hsx (show 0 ≤ C* |coeff| *Real.exp (-x^2/2) by positivity)
    nlinarith

lemma far_cutoff_derivative_bound {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y, |deriv Real.smoothTransition y| ≤ C) (n : ℕ) (x : ℝ) :
    |-(deriv Real.smoothTransition (2-x/cutoffScale n)/cutoffScale n)| ≤ C := by
  rw [abs_neg,abs_div,abs_of_pos (cutoffScale_pos n)]
  apply (div_le_iff₀ (cutoffScale_pos n)).mpr
  exact (hC _).trans (by nlinarith [cutoffScale_ge_one n])

/-- The scale factor at the zero boundary is canceled by psi(x)=O(x).
This uniform Gaussian L2 bound controls the literal classical derivatives. -/
lemma cutoffOrbital_deriv_norm_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y, |deriv Real.smoothTransition y| ≤ C) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖deriv (cutoffOrbital n) x‖ ≤
      2*C* |coeff| *Real.exp (-x^2/2)+C* |psi x|+|dpsi x| := by
  rw [(cutoffOrbital_hasDerivAt n x).deriv]
  have hmain : ‖cutoffMultiplier n x • (dpsi x : ℂ)‖ ≤ |dpsi x| := by
    rw [norm_smul,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (cutoffMultiplier_bounds n x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (cutoffMultiplier_bounds n x).2
  have hdm : |deriv (cutoffMultiplier n) x| * |psi x| ≤
      2*C* |coeff| *Real.exp (-x^2/2)+C* |psi x| := by
    rw [(cutoffMultiplier_hasDerivAt n x).deriv]
    have ht0 := Real.smoothTransition.nonneg (cutoffScale n*x-1)
    have ht1 := Real.smoothTransition.nonneg (2-x/cutoffScale n)
    have ht2 := Real.smoothTransition.le_one (cutoffScale n*x-1)
    have ht3 := Real.smoothTransition.le_one (2-x/cutoffScale n)
    have ha := abs_add_le
      ((deriv Real.smoothTransition (cutoffScale n*x-1)*cutoffScale n)*
        Real.smoothTransition (2-x/cutoffScale n))
      (Real.smoothTransition (cutoffScale n*x-1)*
        (-(deriv Real.smoothTransition (2-x/cutoffScale n)/cutoffScale n)))
    simp only [abs_mul,abs_of_nonneg ht0,abs_of_nonneg ht1,abs_of_pos (cutoffScale_pos n)] at ha
    have hnear := near_cutoff_derivative_bound hC0 hC n hx
    have hfar := far_cutoff_derivative_bound hC0 hC n x
    have h1 : |deriv Real.smoothTransition (cutoffScale n*x-1)*cutoffScale n| *
        Real.smoothTransition (2-x/cutoffScale n)* |psi x| ≤
        2*C* |coeff| *Real.exp (-x^2/2) := by
      have h := mul_le_of_le_one_right
        (show 0 ≤ |deriv Real.smoothTransition (cutoffScale n*x-1)*cutoffScale n| * |psi x|
          by positivity) ht3
      nlinarith
    have h2 : Real.smoothTransition (cutoffScale n*x-1)*
        |-(deriv Real.smoothTransition (2-x/cutoffScale n)/cutoffScale n)| * |psi x|
          ≤ C * |psi x| := by
      have h := mul_le_of_le_one_left (abs_nonneg
        (-(deriv Real.smoothTransition (2-x/cutoffScale n)/cutoffScale n))) ht2
      exact mul_le_mul_of_nonneg_right (h.trans hfar) (abs_nonneg _)
    rw [abs_mul,abs_of_pos (cutoffScale_pos n)] at h1
    have ha2 := mul_le_mul_of_nonneg_right ha (abs_nonneg (psi x))
    nlinarith
  have hnorm := norm_add_le (deriv (cutoffMultiplier n) x • (psi x : ℂ))
    (cutoffMultiplier n x • (dpsi x : ℂ))
  rw [norm_smul,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at hnorm
  linarith

lemma memLp_exp_half : MemLp (fun x : ℝ => Real.exp (-x^2/2)) 2 halfline := by
  apply (memLp_two_iff_integrable_sq
    (show Continuous (fun x : ℝ => Real.exp (-x^2/2)) by fun_prop).aestronglyMeasurable).mpr
  simpa only [exp_half_square] using
    (show Integrable (fun x : ℝ => Real.exp (-x^2)) halfline by
      simpa using gaussian_moment_integrable 0)

lemma memLp_derivativeBound (C : ℝ) :
    MemLp (fun x : ℝ => 2*C* |coeff| *Real.exp (-x^2/2)+C* |psi x|+|dpsi x|) 2 halfline := by
  convert ((memLp_exp_half.const_mul (2*C* |coeff|)).add (memLp_psi.norm.const_mul C)).add
    memLp_dpsi.norm using 1

lemma memLp_base_gaussian_weighted : MemLp (fun x => x • (psi x : ℂ)) 2 halfline := by
  apply (memLp_two_iff_integrable_sq_norm ?_).mpr
  · convert energy_integrable using 1
    ext x
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    simp [Complex.norm_real]
  · exact (continuous_id.smul (continuous_iff_continuousAt.mpr
      (fun x => (hasDerivAt_psi x).ofReal_comp.continuousAt))).aestronglyMeasurable

/-- The a=1 odd Gaussian, coordinate-weighted Gaussian, and its actual classical
 derivative as genuine L2 representatives. No closure membership is built into it. -/
def gaussianGraphPoint : GraphPoint :=
  ((memLp_psi.ofReal (K := ℂ)).toLp (fun x => (psi x : ℂ)),
   memLp_base_gaussian_weighted.toLp (fun x => x • (psi x : ℂ)),
   (memLp_dpsi.ofReal (K := ℂ)).toLp (fun x => (dpsi x : ℂ)))

lemma cutoff_state_L2_tendsto :
    Tendsto (fun n => (cutoffOrbital_memLp n).1.toLp (cutoffOrbital n)) atTop
      (𝓝 ((memLp_psi.ofReal (K := ℂ)).toLp (fun x => (psi x : ℂ)))) := by
  apply l2_tendsto_of_dominated (B := fun x => |psi x|)
    (fun n => (cutoffOrbital_memLp n).1) (memLp_psi.ofReal (K := ℂ))
    (by simpa only [Real.norm_eq_abs] using memLp_psi.norm)
  · exact fun n => Eventually.of_forall (cutoffOrbital_norm_le n)
  · exact Eventually.of_forall (fun x => by simp [Complex.norm_real])
  · filter_upwards [ae_halfline_pos] with x hx
    exact (tendsto_congr' ((cutoff_eventually_equal hx).mono fun n hn => hn.1)).mpr
      tendsto_const_nhds

lemma cutoff_weighted_L2_tendsto :
    Tendsto (fun n => (cutoffOrbital_memLp n).2.1.toLp (fun x => x • cutoffOrbital n x)) atTop
      (𝓝 (memLp_base_gaussian_weighted.toLp (fun x => x • (psi x : ℂ)))) := by
  apply l2_tendsto_of_dominated (B := fun x => |x*psi x|)
    (fun n => (cutoffOrbital_memLp n).2.1) memLp_base_gaussian_weighted
    (by simpa only [Real.norm_eq_abs] using memLp_u_psi.norm)
  · intro n
    apply Eventually.of_forall
    intro x
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (cutoffOrbital_norm_le n x) (abs_nonneg _)
  · apply Eventually.of_forall
    intro x
    simp [Complex.norm_real,Real.norm_eq_abs,abs_mul]
  · filter_upwards [ae_halfline_pos] with x hx
    have ht : Tendsto (fun n => cutoffOrbital n x) atTop (𝓝 (psi x : ℂ)) :=
      (tendsto_congr' ((cutoff_eventually_equal hx).mono fun n hn => hn.1)).mpr tendsto_const_nhds
    exact ht.const_smul x

lemma cutoff_derivative_L2_tendsto :
    Tendsto (fun n => (cutoffOrbital_memLp n).2.2.toLp (deriv (cutoffOrbital n))) atTop
      (𝓝 ((memLp_dpsi.ofReal (K := ℂ)).toLp (fun x => (dpsi x : ℂ)))) := by
  obtain ⟨C,hC0,hC⟩ := transition_deriv_bound
  apply l2_tendsto_of_dominated
    (B := fun x => 2*C* |coeff| *Real.exp (-x^2/2)+C* |psi x|+|dpsi x|)
    (fun n => (cutoffOrbital_memLp n).2.2) (memLp_dpsi.ofReal (K := ℂ)) (memLp_derivativeBound C)
  · intro n
    filter_upwards [ae_halfline_pos] with x hx
    exact cutoffOrbital_deriv_norm_le hC0 hC n hx
  · apply Eventually.of_forall
    intro x
    rw [RCLike.norm_ofReal]
    have h0 : 0 ≤ 2*C* |coeff| *Real.exp (-x^2/2) := by positivity
    have h1 : 0 ≤ C* |psi x| := by positivity
    linarith
  · filter_upwards [ae_halfline_pos] with x hx
    exact (tendsto_congr' ((cutoff_eventually_equal hx).mono fun n hn => hn.2)).mpr
      tendsto_const_nhds

/-- Simultaneous L2 convergence of actual state, x*state, and classical derivative
 of compact functions whose support stays strictly inside the positive half-line. -/
theorem cutoffGraphPoint_tendsto_gaussian :
    Tendsto cutoffGraphPoint atTop (𝓝 gaussianGraphPoint) :=
  cutoff_state_L2_tendsto.prodMk_nhds
    (cutoff_weighted_L2_tendsto.prodMk_nhds cutoff_derivative_L2_tendsto)

/-- The actual odd Gaussian belongs to the literal weighted Dirichlet graph
 closure. Membership is proved from compact approximants, never assumed. -/
theorem gaussian_mem_dirichletGraph : gaussianGraphPoint ∈ dirichletGraph :=
  mem_closure_of_tendsto cutoffGraphPoint_tendsto_gaussian
    (Eventually.of_forall cutoffGraphPoint_mem_core)

lemma gaussianGraphPoint_representatives :
    (∀ᵐ x ∂halfline, gaussianGraphPoint.1 x = (psi x : ℂ)) ∧
    (∀ᵐ x ∂halfline, gaussianGraphPoint.2.1 x = x • (psi x : ℂ)) ∧
    (∀ᵐ x ∂halfline, gaussianGraphPoint.2.2 x = (dpsi x : ℂ)) :=
  ⟨MemLp.coeFn_toLp (memLp_psi.ofReal (K := ℂ)),MemLp.coeFn_toLp memLp_base_gaussian_weighted,
    MemLp.coeFn_toLp (memLp_dpsi.ofReal (K := ℂ))⟩

lemma gaussianGraphPoint_state_norm : ‖gaussianGraphPoint.1‖ = 1 := by
  have he : ‖gaussianGraphPoint.1‖^2 = 1 := by
    rw [l2_norm_squared]
    convert normalized using 1
    apply integral_congr_ae
    filter_upwards [gaussianGraphPoint_representatives.1] with x hx
    rw [hx]
    simp [Complex.norm_real]
  have hp := norm_nonneg gaussianGraphPoint.1
  nlinarith

lemma gaussianGraphPoint_coordinate_norm_sq : ‖gaussianGraphPoint.2.1‖^2 = 3/2 := by
  rw [l2_norm_squared]
  convert energy using 1
  apply integral_congr_ae
  filter_upwards [gaussianGraphPoint_representatives.2.1] with x hx
  rw [hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  simp [Complex.norm_real]

lemma gaussianGraphPoint_derivative_norm_sq : ‖gaussianGraphPoint.2.2‖^2 = 3/2 := by
  rw [l2_norm_squared]
  convert derivative_resource using 1
  apply integral_congr_ae
  filter_upwards [gaussianGraphPoint_representatives.2.2] with x hx
  rw [hx,deriv_psi]
  simp [Complex.norm_real]

/-- A nonzero normalized inhabitant and exact attainment for this verified
 weighted graph relation at scale a=1. No Fourier-domain identification follows. -/
theorem gaussian_graph_attainment :
    gaussianGraphPoint ∈ dirichletGraph ∧ ‖gaussianGraphPoint.1‖ = 1 ∧
    gaussianGraphPoint.1 ≠ 0 ∧
    ‖gaussianGraphPoint.2.1‖^2 = 3/2 ∧ ‖gaussianGraphPoint.2.2‖^2 = 3/2 ∧
    ‖gaussianGraphPoint.2.1‖^2*‖gaussianGraphPoint.2.2‖^2 = 9/4 := by
  refine ⟨gaussian_mem_dirichletGraph,gaussianGraphPoint_state_norm,?_,
    gaussianGraphPoint_coordinate_norm_sq,gaussianGraphPoint_derivative_norm_sq,?_⟩
  · intro hz
    have hn := gaussianGraphPoint_state_norm
    simp [hz] at hn
  · rw [gaussianGraphPoint_coordinate_norm_sq,gaussianGraphPoint_derivative_norm_sq]
    norm_num

/-- The existing graph lower bound is sharp on its own literal relation,
 witnessed by the concrete a=1 odd Gaussian now known to belong to it. -/
theorem normalized_dirichletGraph_sharp :
    (∀ g : GraphPoint, g ∈ dirichletGraph → ‖g.1‖ = 1 →
      (9:ℝ)/4 ≤ ‖g.2.1‖^2*‖g.2.2‖^2) ∧
    (∃ g : GraphPoint, g ∈ dirichletGraph ∧ ‖g.1‖ = 1 ∧
      ‖g.2.1‖^2*‖g.2.2‖^2 = 9/4) := by
  refine ⟨fun g hg hn => (normalized_graph_resource_product hg hn).2,?_,⟩
  exact ⟨gaussianGraphPoint,gaussian_mem_dirichletGraph,gaussianGraphPoint_state_norm,
    gaussian_graph_attainment.2.2.2.2.2⟩

/-- The representatives are exactly the already verified source orbital at a=1
 and its derivative; this is not a separate Gaussian relation. -/
theorem gaussianGraphPoint_source_scale_one :
    (∀ᵐ x ∂halfline, gaussianGraphPoint.1 x = psiComplex 1 x) ∧
    (∀ᵐ x ∂halfline, gaussianGraphPoint.2.1 x = x • psiComplex 1 x) ∧
    (∀ᵐ x ∂halfline, gaussianGraphPoint.2.2 x = deriv (psiComplex 1) x) := by
  have hpsi : psiComplex 1 = fun x => (psi x : ℂ) := by
    ext x
    simp [psiComplex,psiA]
  have hd : deriv (psiComplex 1) = fun x => (dpsi x : ℂ) := by
    ext x
    rw [(hasDerivAt_psiComplex 1 x).deriv]
    simp [dpsiA]
  refine ⟨?_,?_,?_⟩
  · simpa only [hpsi] using gaussianGraphPoint_representatives.1
  · simpa only [hpsi] using gaussianGraphPoint_representatives.2.1
  · simpa only [hd] using gaussianGraphPoint_representatives.2.2

end CXS6105f.DirichletCore
