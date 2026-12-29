/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Tactic

/-! # Weighted means, variance and covariance on finite types -/

@[expose] public section
namespace FourierBank

namespace WeakVarianceCore
open scoped BigOperators

variable {ι τ σ : Type*} [Fintype ι] [Fintype τ] [Fintype σ]

/-- The `p`-weighted mean of a complex-valued function on a finite type. -/
def cmean (p : τ → ℝ) (X : τ → ℂ) : ℂ :=
  ∑ t, (p t : ℂ) * X t

/-- The `p`-weighted mean squared distance of `X` from its mean. -/
def variance (p : τ → ℝ) (X : τ → ℂ) : ℝ :=
  ∑ t, p t * Complex.normSq (X t - cmean p X)

theorem cmean_re (p : τ → ℝ) (X : τ → ℂ) :
    (cmean p X).re = ∑ t, p t * (X t).re := by
  simp [cmean, Complex.mul_re]

theorem cmean_im (p : τ → ℝ) (X : τ → ℂ) :
    (cmean p X).im = ∑ t, p t * (X t).im := by
  simp [cmean, Complex.mul_im]

theorem real_second_moment (p X : τ → ℝ) (hp : ∑ t, p t = 1) :
    (∑ t, p t * (X t - ∑ r, p r * X r)^2) =
      (∑ t, p t * (X t)^2) - (∑ r, p r * X r)^2 := by
  let m := ∑ r, p r * X r
  change (∑ t, p t * (X t-m)^2) = (∑ t, p t * (X t)^2)-m^2
  calc
    _ = ∑ t, (p t*(X t)^2-2*m*(p t*X t)+p t*m^2) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hp]
      change _ - 2*m*m+1*m^2 = _
      ring

/-- Exact centered complex second-moment identity. -/
theorem variance_second_moment (p : τ → ℝ) (X : τ → ℂ) (hp : ∑ t, p t = 1) :
    variance p X = (∑ t, p t * Complex.normSq (X t)) - Complex.normSq (cmean p X) := by
  unfold variance
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, cmean_re, cmean_im]
  simp only [← pow_two, mul_add, Finset.sum_add_distrib]
  rw [real_second_moment p (fun t => (X t).re) hp, real_second_moment p (fun t => (X t).im) hp]
  ring

/-- The joint weights `q s * p s t` on pairs, from a marginal `q` and conditional weights `p`. -/
def joint (q : σ → ℝ) (p : σ → τ → ℝ) : σ × τ → ℝ :=
  fun st => q st.1 * p st.1 st.2

theorem joint_sum_one (q : σ → ℝ) (p : σ → τ → ℝ)
    (hq : ∑ s, q s = 1) (hp : ∀ s, ∑ t, p s t = 1) :
    ∑ st, joint q p st = 1 := by
  rw [Fintype.sum_prod_type]
  simp [joint, ← Finset.mul_sum, hp, hq]

theorem joint_mean (q : σ → ℝ) (p : σ → τ → ℝ) (X : σ → τ → ℂ) :
    cmean (joint q p) (fun st => X st.1 st.2) =
      cmean q (fun s => cmean (p s) (X s)) := by
  unfold cmean joint
  rw [Fintype.sum_prod_type]
  simp only [Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

theorem joint_second_moment (q : σ → ℝ) (p : σ → τ → ℝ) (X : σ → τ → ℂ) :
    (∑ st, joint q p st * Complex.normSq (X st.1 st.2)) =
      ∑ s, q s * ∑ t, p s t * Complex.normSq (X s t) := by
  rw [Fintype.sum_prod_type]
  simp only [joint, Finset.mul_sum, mul_assoc]

/-- Finite law of total variance, allowing a different conditional law at each branch. -/
theorem variance_mixture_identity (q : σ → ℝ) (p : σ → τ → ℝ) (X : σ → τ → ℂ)
    (hq : ∑ s, q s = 1) (hp : ∀ s, ∑ t, p s t = 1) :
    variance (joint q p) (fun st => X st.1 st.2) =
      (∑ s, q s * variance (p s) (X s)) +
      variance q (fun s => cmean (p s) (X s)) := by
  rw [variance_second_moment _ _ (joint_sum_one q p hq hp), joint_mean, joint_second_moment]
  rw [variance_second_moment _ _ hq]
  simp only [variance_second_moment _ _ (hp _), mul_sub, Finset.sum_sub_distrib]
  ring

/-- Finite linear test, using positive spectral weights; a polar measure factor
can equivalently be absorbed into the bounded test. -/
def lin (w : ι → ℝ) (h a : ι → ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * h i * a i

/-- The coordinatewise `p`-mean of a family of complex vectors. -/
def vecMean (p : τ → ℝ) (a : τ → ι → ℂ) (i : ι) : ℂ :=
  cmean p (fun t => a t i)

/-- Every test bounded by one gives a linear functional of the family `a` with variance at most `V`.
-/
def weakVariance (w : ι → ℝ) (p : τ → ℝ) (a : τ → ι → ℂ) (V : ℝ) : Prop :=
  ∀ h : ι → ℂ, (∀ i, ‖h i‖ ≤ 1) →
    variance p (fun t => lin w h (a t)) ≤ V

theorem lin_mean (w : ι → ℝ) (h : ι → ℂ) (p : τ → ℝ) (a : τ → ι → ℂ) :
    cmean p (fun t => lin w h (a t)) = lin w h (vecMean p a) := by
  simp only [cmean, lin, vecMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem lin_mul_left (w : ι → ℝ) (h a b : ι → ℂ) :
    lin w h (fun i => a i * b i) = lin w (fun i => h i * b i) a := by
  unfold lin
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem lin_mul_right (w : ι → ℝ) (h a b : ι → ℂ) :
    lin w h (fun i => a i * b i) = lin w (fun i => h i * a i) b := by
  unfold lin
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem lin_sub (w : ι → ℝ) (h a b : ι → ℂ) :
    lin w h (fun i => a i - b i) = lin w h a - lin w h b := by
  simp [lin, mul_sub, Finset.sum_sub_distrib]

theorem variance_linear_centered (w : ι → ℝ) (h : ι → ℂ)
    (p : τ → ℝ) (a : τ → ι → ℂ) :
    variance p (fun t => lin w h (a t)) =
      ∑ t, p t * Complex.normSq (lin w h (fun i => a t i - vecMean p a i)) := by
  unfold variance
  rw [lin_mean]
  simp only [lin_sub]

omit [Fintype ι] in
theorem vecMean_bound (p : τ → ℝ) (a : τ → ι → ℂ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ha : ∀ t i, ‖a t i‖ ≤ 1) (i : ι) :
    ‖vecMean p a i‖ ≤ 1 := by
  unfold vecMean cmean
  calc
    ‖∑ t, (p t : ℂ) * a t i‖ ≤ ∑ t, ‖(p t : ℂ) * a t i‖ := norm_sum_le _ _
    _ ≤ ∑ t, p t := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp t)]
      simpa using mul_le_mul_of_nonneg_left (ha t i) (hp t)
    _ = 1 := hp1

omit [Fintype ι] in
theorem bounded_test_mul (h a : ι → ℂ)
    (hh : ∀ i, ‖h i‖ ≤ 1) (ha : ∀ i, ‖a i‖ ≤ 1) (i : ι) :
    ‖h i * a i‖ ≤ 1 := by
  rw [norm_mul]
  simpa using mul_le_mul (hh i) (ha i) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

/-- Addition of exact weak second-moment budgets under independent products. -/
theorem weakVariance_product (w : ι → ℝ) (p : τ → ℝ) (q : σ → ℝ)
    (a : τ → ι → ℂ) (b : σ → ι → ℂ) (V W : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (ha : ∀ t i, ‖a t i‖ ≤ 1) (hb : ∀ s i, ‖b s i‖ ≤ 1)
    (hV : weakVariance w p a V) (hW : weakVariance w q b W) :
    weakVariance w (joint q (fun _ => p))
      (fun st i => a st.2 i * b st.1 i) (V+W) := by
  intro h hh
  let X : σ → τ → ℂ := fun s t => lin w h (fun i => a t i * b s i)
  change variance (joint q (fun _ => p)) (fun st => X st.1 st.2) ≤ V+W
  rw [variance_mixture_identity q (fun _ => p) X hq1 (fun _ => hp1)]
  have hinner (s : σ) : variance p (X s) ≤ V := by
    have heq : X s = fun t => lin w (fun i => h i * b s i) (a t) := by
      funext t
      exact lin_mul_left w h (a t) (b s)
    rw [heq]
    exact hV _ (bounded_test_mul h (b s) hh (hb s))
  have houter : variance q (fun s => cmean p (X s)) ≤ W := by
    have heq : (fun s => cmean p (X s)) =
        fun s => lin w (fun i => h i * vecMean p a i) (b s) := by
      funext s
      have heq2 : X s = fun t => lin w (fun i => h i * b s i) (a t) := by
        funext t
        exact lin_mul_left w h (a t) (b s)
      rw [heq2, lin_mean]
      unfold lin
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq]
    exact hW _ (bounded_test_mul h (vecMean p a) hh
      (vecMean_bound p a hp hp1 ha))
  have hsum : (∑ s, q s * variance p (X s)) ≤ V := by
    calc
      _ ≤ ∑ s, q s * V := Finset.sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_left (hinner s) (hq s))
      _ = V := by rw [← Finset.sum_mul, hq1, one_mul]
  exact add_le_add hsum houter

/-- Mixture of exact witnesses adds the variance of the family of means. -/
theorem weakVariance_mixture (w : ι → ℝ) (q : σ → ℝ) (p : σ → τ → ℝ)
    (a : σ → τ → ι → ℂ) (V W : ℝ)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hp1 : ∀ s, ∑ t, p s t = 1)
    (hV : ∀ s, weakVariance w (p s) (a s) V)
    (hW : weakVariance w q (fun s => vecMean (p s) (a s)) W) :
    weakVariance w (joint q p) (fun st i => a st.1 st.2 i) (V+W) := by
  intro h hh
  let X : σ → τ → ℂ := fun s t => lin w h (a s t)
  change variance (joint q p) (fun st => X st.1 st.2) ≤ V+W
  rw [variance_mixture_identity q p X hq1 hp1]
  have hi : (∑ s, q s * variance (p s) (X s)) ≤ V := by
    calc
      _ ≤ ∑ s, q s * V := Finset.sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_left (hV s h hh) (hq s))
      _ = V := by rw [← Finset.sum_mul, hq1, one_mul]
  have ho : variance q (fun s => cmean (p s) (X s)) ≤ W := by
    have he : (fun s => cmean (p s) (X s)) =
        fun s => lin w h (vecMean (p s) (a s)) := by
      funext s
      exact lin_mean w h (p s) (a s)
    rw [he]
    exact hW h hh
  exact add_le_add hi ho

theorem cmean_conj (p : τ → ℝ) (X : τ → ℂ) :
    cmean p (fun t => (starRingEnd ℂ) (X t)) =
      (starRingEnd ℂ) (cmean p X) := by
  simp [cmean, map_sum, map_mul, Complex.conj_ofReal]

theorem variance_conj (p : τ → ℝ) (X : τ → ℂ) :
    variance p (fun t => (starRingEnd ℂ) (X t)) = variance p X := by
  unfold variance
  rw [cmean_conj]
  simp only [← map_sub, Complex.normSq_conj]

theorem lin_conj (w : ι → ℝ) (h a : ι → ℂ) :
    lin w h (fun i => (starRingEnd ℂ) (a i)) =
      (starRingEnd ℂ) (lin w (fun i => (starRingEnd ℂ) (h i)) a) := by
  simp [lin, map_sum, map_mul, Complex.conj_ofReal]

theorem weakVariance_conjugate (w : ι → ℝ) (p : τ → ℝ) (a : τ → ι → ℂ) (V : ℝ)
    (hV : weakVariance w p a V) :
    weakVariance w p (fun t i => (starRingEnd ℂ) (a t i)) V := by
  intro h hh
  have he : (fun t => lin w h (fun i => (starRingEnd ℂ) (a t i))) =
      (fun t => (starRingEnd ℂ) (lin w (fun i => (starRingEnd ℂ) (h i)) (a t))) := by
    funext t
    exact lin_conj w h (a t)
  rw [he, variance_conj]
  exact hV (fun i => (starRingEnd ℂ) (h i)) (fun i => by simpa using hh i)

/-- Unit-valued witness: exact second moment one, no proxy mean discrepancy. -/
theorem unitary_mean_good (w : ι → ℝ) (p : τ → ℝ) (a : τ → ι → ℂ)
    (V : ℝ) (hV : weakVariance w p a V) (hp1 : ∑ t, p t = 1)
    (h : ι → ℂ) (hh : ∀ i, ‖h i‖ ≤ 1)
    (hunit : ∀ t, Complex.normSq (lin w h (a t)) = 1) :
    1 - Complex.normSq (lin w h (vecMean p a)) ≤ V := by
  have he := hV h hh
  rw [variance_second_moment _ _ hp1, lin_mean] at he
  simp only [hunit, mul_one, hp1] at he
  exact he

/-- Weighted Cauchy–Schwarz, converting a second moment to a first. -/
theorem weighted_first_from_second (p X : τ → ℝ) (V : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hX : ∀ t, 0 ≤ X t) (hV : 0 ≤ V)
    (h2 : ∑ t, p t * (X t) ^ 2 ≤ V) :
    ∑ t, p t * X t ≤ Real.sqrt V := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset τ)
    (fun t => Real.sqrt (p t)) (fun t => Real.sqrt (p t) * X t)
  have hs (t : τ) : Real.sqrt (p t)^2 = p t := Real.sq_sqrt (hp t)
  have hl (t : τ) : Real.sqrt (p t) * (Real.sqrt (p t) * X t) = p t * X t := by
    rw [← mul_assoc, ← pow_two, hs]
  have hr (t : τ) : (Real.sqrt (p t) * X t)^2 = p t * (X t)^2 := by
    rw [mul_pow, hs]
  simp only [hl, hs, hr, hp1, one_mul] at hcs
  have h0 : 0 ≤ ∑ t, p t * X t :=
    Finset.sum_nonneg (fun t _ => mul_nonneg (hp t) (hX t))
  apply (sq_le_sq₀ h0 (Real.sqrt_nonneg V)).mp
  rw [Real.sq_sqrt hV]
  exact hcs.trans h2

/-- The covariance `E[(a_i - mean a_i) * conj a_j]` of coordinates `i` and `j` under `p`. -/
def covResidual (p : τ → ℝ) (a : τ → ι → ℂ) (i j : ι) : ℂ :=
  cmean p (fun t => (a t i - vecMean p a i) * (starRingEnd ℂ) (a t j))

omit [Fintype ι] in
theorem covResidual_center (p : τ → ℝ) (a : τ → ι → ℂ) (i j : ι) :
    covResidual p a i j =
      cmean p (fun t => a t i * (starRingEnd ℂ) (a t j)) -
      vecMean p a i * (starRingEnd ℂ) (vecMean p a j) := by
  simp only [covResidual, sub_mul, cmean, vecMean, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [map_sum]
  simp only [map_mul, Complex.conj_ofReal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem lin_covResidual_swap (w : ι → ℝ) (h : ι → ℂ)
    (p : τ → ℝ) (a : τ → ι → ℂ) (j : ι) :
    lin w h (fun i => covResidual p a i j) =
      ∑ t, (p t : ℂ) *
        lin w h (fun i => a t i - vecMean p a i) *
        (starRingEnd ℂ) (a t j) := by
  simp only [lin, covResidual, cmean, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  ring

private noncomputable def polar (z : ℂ) : ℂ :=
  if z = 0 then 0 else (starRingEnd ℂ) z / (‖z‖ : ℂ)

private theorem polar_norm (z : ℂ) : ‖polar z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [polar, hz]
  · rw [polar, ite_eq_right hz, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

private theorem polar_mul (z : ℂ) : polar z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [polar, hz]
  · rw [polar, ite_eq_right hz]
    have hnorm : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    calc
      (starRingEnd ℂ) z / (‖z‖ : ℂ) * z =
          z * (starRingEnd ℂ) z / (‖z‖ : ℂ) := by ring
      _ = (‖z‖ : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        field_simp

/-- Direct polar duality, linear in the weak RMS tolerance, for each column.
No Hilbert–Schmidt intermediate or square-root loss is used. -/
theorem direct_polar_column (w : ι → ℝ) (p : τ → ℝ) (a : τ → ι → ℂ)
    (V : ℝ) (hV0 : 0 ≤ V) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ha : ∀ t i, ‖a t i‖ ≤ 1) (hV : weakVariance w p a V) (j : ι) :
    ∑ i, w i * ‖covResidual p a i j‖ ≤ Real.sqrt V := by
  let h : ι → ℂ := fun i => polar (covResidual p a i j)
  let X : τ → ℂ := fun t => lin w h (fun i => a t i - vecMean p a i)
  have hh : ∀ i, ‖h i‖ ≤ 1 := fun i => polar_norm _
  have he : lin w h (fun i => covResidual p a i j) =
      ((∑ i, w i * ‖covResidual p a i j‖ : ℝ) : ℂ) := by
    unfold lin
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc]
    change (w i : ℂ) * (polar _ * _) = _
    rw [polar_mul]
  have hnon : 0 ≤ ∑ i, w i * ‖covResidual p a i j‖ :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (norm_nonneg _))
  have hx2 : ∑ t, p t * ‖X t‖^2 ≤ V := by
    have htmp := hV h hh
    rw [variance_linear_centered] at htmp
    simpa only [X, Complex.normSq_eq_norm_sq] using htmp
  have hx1 := weighted_first_from_second p (fun t => ‖X t‖)
      V hp hp1 (fun t => norm_nonneg _) hV0 hx2
  calc
    (∑ i, w i * ‖covResidual p a i j‖) =
        ‖lin w h (fun i => covResidual p a i j)‖ := by
          rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]
    _ = ‖∑ t, (p t : ℂ) * X t * (starRingEnd ℂ) (a t j)‖ := by
      rw [lin_covResidual_swap]
    _ ≤ ∑ t, ‖(p t : ℂ) * X t * (starRingEnd ℂ) (a t j)‖ := norm_sum_le _ _
    _ ≤ ∑ t, p t * ‖X t‖ := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hp t)]
      simpa using mul_le_mul_of_nonneg_left (ha t j)
        (mul_nonneg (hp t) (norm_nonneg (X t)))
    _ ≤ Real.sqrt V := hx1

/-- Integrated atomic residual, exactly M κ for weak variance budget κ². -/
theorem direct_polar_pair (w : ι → ℝ) (p : τ → ℝ) (a : τ → ι → ℂ)
    (M κ : ℝ) (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i)
    (hwM : ∑ i, w i ≤ M) (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ha : ∀ t i, ‖a t i‖ ≤ 1) (hV : weakVariance w p a (κ ^ 2)) :
    ∑ j, w j * (∑ i, w i * ‖covResidual p a i j‖) ≤ M * κ := by
  calc
    _ ≤ ∑ j, w j * Real.sqrt (κ^2) := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left
        (direct_polar_column w p a (κ^2) (sq_nonneg _) hw hp hp1 ha hV j) (hw j))
    _ = (∑ j, w j) * κ := by rw [Real.sqrt_sq hκ, ← Finset.sum_mul]
    _ ≤ M * κ := mul_le_mul_of_nonneg_right hwM hκ

/-- Finite weighted Cauchy–Schwarz without probability normalization. -/
theorem weighted_CS (p X : τ → ℝ) (hp : ∀ t, 0 ≤ p t) :
    (∑ t, p t * X t)^2 ≤ (∑ t, p t) * (∑ t, p t * (X t)^2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset τ)
    (fun t => Real.sqrt (p t)) (fun t => Real.sqrt (p t) * X t)
  have hs (t : τ) : Real.sqrt (p t)^2 = p t := Real.sq_sqrt (hp t)
  have hl (t : τ) : Real.sqrt (p t) * (Real.sqrt (p t) * X t) = p t * X t := by
    rw [← mul_assoc, ← pow_two, hs]
  have hr (t : τ) : (Real.sqrt (p t) * X t)^2 = p t * (X t)^2 := by
    rw [mul_pow, hs]
  simpa only [hl, hs, hr] using hcs

/-- The total weight of the outcomes where `X` is at most `d`. -/
noncomputable def lowMass (p X : τ → ℝ) (d : ℝ) : ℝ :=
  ∑ t, if X t ≤ d then p t else 0

/-- The `p`-weighted average of the square root of `X`. -/
noncomputable def avgRoot (p X : τ → ℝ) : ℝ :=
  ∑ t, p t * Real.sqrt (X t)

/-- The `p`-weighted average of `X`. -/
def avgValue (p X : τ → ℝ) : ℝ :=
  ∑ t, p t * X t

theorem lowMass_bounds (p X : τ → ℝ) (d : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) :
    0 ≤ lowMass p X d ∧ lowMass p X d ≤ 1 := by
  unfold lowMass
  constructor
  · apply Finset.sum_nonneg
    intro t _
    split_ifs
    · exact hp t
    · exact le_rfl
  · rw [← hp1]
    apply Finset.sum_le_sum
    intro t _
    split_ifs
    · exact le_rfl
    · exact hp t

/-- Finite Jensen for square root via weighted Cauchy–Schwarz. -/
theorem avgRoot_le_sqrt (p X : τ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hX : ∀ t, 0 ≤ X t) :
    avgRoot p X ≤ Real.sqrt (avgValue p X) := by
  have hCS := weighted_CS p (fun t => Real.sqrt (X t)) hp
  simp only [Real.sq_sqrt (hX _), hp1, one_mul] at hCS
  have h0 : 0 ≤ avgRoot p X := Finset.sum_nonneg (fun t _ =>
    mul_nonneg (hp t) (Real.sqrt_nonneg _))
  have h1 : 0 ≤ avgValue p X := Finset.sum_nonneg (fun t _ =>
    mul_nonneg (hp t) (hX t))
  apply (sq_le_sq₀ h0 (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt h1]
  exact hCS

/-- Low-sector square-root splitting, the exact inequality in compression. -/
theorem low_root_split (p X : τ → ℝ) (d : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hX : ∀ t, 0 ≤ X t) (_hd : 0 ≤ d) :
    avgRoot p X ≤ lowMass p X d * Real.sqrt d +
      Real.sqrt ((1-lowMass p X d) * avgValue p X) := by
  let lo : τ → ℝ := fun t => if X t ≤ d then p t else 0
  let hi : τ → ℝ := fun t => if X t ≤ d then 0 else p t
  have hlo (t : τ) : 0 ≤ lo t := by
    unfold lo
    split_ifs
    · exact hp t
    · exact le_rfl
  have hhi (t : τ) : 0 ≤ hi t := by
    unfold hi
    split_ifs
    · exact le_rfl
    · exact hp t
  have hsplit (t : τ) : p t = lo t + hi t := by
    simp only [lo, hi]
    split_ifs <;> ring
  have hmass : (∑ t, hi t) = 1-lowMass p X d := by
    change _ = 1-(∑ t, lo t)
    rw [← hp1]
    have hsum : (∑ t, p t) = ∑ t, (lo t + hi t) :=
      Finset.sum_congr rfl (fun t _ => hsplit t)
    rw [hsum, Finset.sum_add_distrib]
    ring
  have hlow : ∑ t, lo t * Real.sqrt (X t) ≤ lowMass p X d * Real.sqrt d := by
    change _ ≤ (∑ t, lo t) * Real.sqrt d
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro t _
    unfold lo
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (hp t)
    · simp
  have hhigh2 : (∑ t, hi t * Real.sqrt (X t))^2 ≤
      (1-lowMass p X d) * avgValue p X := by
    have hcs := weighted_CS hi (fun t => Real.sqrt (X t)) hhi
    simp only [Real.sq_sqrt (hX _)] at hcs
    rw [hmass] at hcs
    refine hcs.trans ?_
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (lowMass_bounds p X d hp hp1).2)
    unfold avgValue
    apply Finset.sum_le_sum
    intro t _
    apply mul_le_mul_of_nonneg_right _ (hX t)
    unfold hi
    split_ifs
    · exact hp t
    · exact le_rfl
  have hhigh0 : 0 ≤ ∑ t, hi t * Real.sqrt (X t) :=
    Finset.sum_nonneg (fun t _ => mul_nonneg (hhi t) (Real.sqrt_nonneg _))
  have hval0 : 0 ≤ avgValue p X := Finset.sum_nonneg (fun t _ =>
    mul_nonneg (hp t) (hX t))
  have hprod0 : 0 ≤ (1-lowMass p X d) * avgValue p X :=
    mul_nonneg (sub_nonneg.mpr (lowMass_bounds p X d hp hp1).2) hval0
  have hhigh : ∑ t, hi t * Real.sqrt (X t) ≤
      Real.sqrt ((1-lowMass p X d) * avgValue p X) := by
    apply (sq_le_sq₀ hhigh0 (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hprod0]
    exact hhigh2
  have hs : avgRoot p X =
      (∑ t, lo t * Real.sqrt (X t)) + (∑ t, hi t * Real.sqrt (X t)) := by
    unfold avgRoot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [← add_mul, ← hsplit]
  rw [hs]
  exact add_le_add hlow hhigh

theorem one_sub_sqrt_ge_half (h : ℝ) (_h0 : 0 ≤ h) (h1 : h ≤ 1) :
    h/2 ≤ 1 - Real.sqrt (1-h) := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr h1)
  have hleft : 0 ≤ 1-h/2 := by linarith
  have hp : Real.sqrt (1-h) ≤ 1-h/2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hleft).mp
    rw [hs]
    nlinarith [sq_nonneg h]
  linarith

/-- Pointwise compression gain in the square-root potential. -/
theorem root_potential_gain (p X : τ → ℝ) (d : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hX : ∀ t, 0 ≤ X t) (hd : 0 ≤ d) :
    lowMass p X d / 2 * Real.sqrt (avgValue p X) -
      lowMass p X d * Real.sqrt d ≤
      Real.sqrt (avgValue p X) - avgRoot p X := by
  have hs := low_root_split p X d hp hp1 hX hd
  have hv0 : 0 ≤ avgValue p X := Finset.sum_nonneg (fun t _ =>
    mul_nonneg (hp t) (hX t))
  rw [Real.sqrt_mul (sub_nonneg.mpr (lowMass_bounds p X d hp hp1).2)] at hs
  have hhalf := one_sub_sqrt_ge_half (lowMass p X d)
    (lowMass_bounds p X d hp hp1).1 (lowMass_bounds p X d hp hp1).2
  have hm := mul_le_mul_of_nonneg_left hhalf (Real.sqrt_nonneg (avgValue p X))
  nlinarith

/-- The exact fraction of ordered distinct pairs in a finite ordered list. -/
theorem ordered_pair_count (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then (1:ℝ) else 0) =
      (n:ℝ) * ((n:ℝ)-1) / 2 := by
  let S := ∑ i : Fin n, ∑ j : Fin n, if i < j then (1:ℝ) else 0
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, if j < i then (1:ℝ) else 0) = S := by
    unfold S
    exact Finset.sum_comm
  have hdiag :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (1:ℝ) else 0) = (n:ℝ) := by
    simp
  have hpoint (i j : Fin n) :
      (if i < j then (1:ℝ) else 0) + (if j < i then 1 else 0) +
        (if i = j then 1 else 0) = 1 := by
    rcases lt_trichotomy i j with hij | heq | hji
    · simp [hij, not_lt_of_ge hij.le, ne_of_lt hij]
    · subst j
      simp
    · simp [hji, not_lt_of_ge hji.le, ne_of_gt hji]
  have htotal :
      (∑ i : Fin n, ∑ j : Fin n,
        ((if i < j then (1:ℝ) else 0) + (if j < i then 1 else 0) +
        (if i = j then 1 else 0))) = (n:ℝ)^2 := by
    simp only [hpoint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [Finset.sum_add_distrib] at htotal
  change S + _ + _ = _ at htotal
  rw [hswap, hdiag] at htotal
  change S = _
  linarith

/-- The uniform weight `1 / n` on `Fin n`. -/
noncomputable def uniformProb (n : ℕ) (_ : Fin n) : ℝ := 1 / (n:ℝ)

theorem uniformProb_nonneg (n : ℕ) (i : Fin n) : 0 ≤ uniformProb n i := by
  unfold uniformProb
  positivity

theorem uniformProb_sum (n : ℕ) (hn : 0 < n) :
    ∑ t, uniformProb n t = 1 := by
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp [uniformProb, Finset.sum_const, nsmul_eq_mul, hnR]

theorem ordered_pair_probability (n : ℕ) (hn : 20 ≤ n) :
    (19/40:ℝ) ≤
      ∑ i : Fin n, ∑ j : Fin n, if i < j then uniformProb n i * uniformProb n j else 0 := by
  have hnR : (20:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have he :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then uniformProb n i * uniformProb n j else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then (1:ℝ) else 0) * ((1/(n:ℝ))^2) := by
    simp only [uniformProb, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [he, ordered_pair_count]
  have hsq : 0 < (n:ℝ)^2 := sq_pos_of_pos hn0
  have he2 : ((n:ℝ)*((n:ℝ)-1)/2)*(1/(n:ℝ))^2 = ((n:ℝ)-1)/(2*(n:ℝ)) := by
    field_simp
  rw [he2]
  apply (le_div_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr
  linarith

/-- Expand the old-low charge as the exact independent pair average. -/
theorem novelty_charge_identity (w : ι → ℝ) (p : τ → ℝ) (a : τ → ι → ℝ) (d : ℝ) :
    (∑ i, w i * lowMass p (fun t => a t i) d * avgRoot p (fun t => a t i)) =
      ∑ b, ∑ t, p b * p t *
        (∑ i, if a b i ≤ d then w i * Real.sqrt (a t i) else 0) := by
  simp only [lowMass, avgRoot, Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ i, ∑ t, ∑ b, (w i * (if a b i ≤ d then p b else 0)) *
        (p t * Real.sqrt (a t i))) =
      ∑ i, ∑ b, ∑ t, (w i * (if a b i ≤ d then p b else 0)) *
        (p t * Real.sqrt (a t i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ b, ∑ i, ∑ t, (w i * (if a b i ≤ d then p b else 0)) *
        (p t * Real.sqrt (a t i)) := Finset.sum_comm
    _ = ∑ b, ∑ t, ∑ i, (w i * (if a b i ≤ d then p b else 0)) *
        (p t * Real.sqrt (a t i)) := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring

/-- Ordered old-low novelty gives the (19/40) averaged charge. -/
theorem uniform_novelty_charge {n : ℕ} (hn : 20 ≤ n)
    (w : ι → ℝ) (a : Fin n → ι → ℝ) (d c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ c)
    (hN : ∀ b t, b < t →
      c ≤ ∑ i, if a b i ≤ d then w i * Real.sqrt (a t i) else 0) :
    (19/40:ℝ)*c ≤
      ∑ i, w i * lowMass (uniformProb n) (fun t => a t i) d *
        avgRoot (uniformProb n) (fun t => a t i) := by
  rw [novelty_charge_identity]
  have hord := ordered_pair_probability n hn
  calc
    (19/40:ℝ)*c ≤
        (∑ b : Fin n, ∑ t : Fin n, if b < t then uniformProb n b * uniformProb n t else 0)*c :=
      mul_le_mul_of_nonneg_right hord hc
    _ = ∑ b : Fin n, ∑ t : Fin n, if b<t then uniformProb n b * uniformProb n t*c else 0 := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro t _
      split_ifs <;> ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro t _
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (hN b t h)
          (mul_nonneg (uniformProb_nonneg n b) (uniformProb_nonneg n t))
      · apply mul_nonneg (mul_nonneg (uniformProb_nonneg n b) (uniformProb_nonneg n t))
        apply Finset.sum_nonneg
        intro i _
        split_ifs
        · exact mul_nonneg (hw i) (Real.sqrt_nonneg _)
        · exact le_rfl

/-- Full finite level gain for the exact square-root compression potential.
The bound uses only the old-mask ordered novelty, positive measure weights,
and a uniform subfamily of at least 20 masks. -/
theorem uniform_compression_gain {n : ℕ} (hn : 20 ≤ n)
    (w : ι → ℝ) (a : Fin n → ι → ℝ) (d c M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwM : ∑ i, w i ≤ M)
    (ha : ∀ t i, 0 ≤ a t i) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hN : ∀ b t, b < t →
      c ≤ ∑ i, if a b i ≤ d then w i * Real.sqrt (a t i) else 0) :
    (19/80:ℝ)*c - M * Real.sqrt d ≤
      (∑ i, w i * Real.sqrt (avgValue (uniformProb n) (fun t => a t i))) -
      (∑ t, uniformProb n t * (∑ i, w i * Real.sqrt (a t i))) := by
  let p := uniformProb n
  let L : ι → ℝ := fun i => lowMass p (fun t => a t i) d
  let R : ι → ℝ := fun i => avgRoot p (fun t => a t i)
  let B : ι → ℝ := fun i => Real.sqrt (avgValue p (fun t => a t i))
  have hp : ∀ t, 0 ≤ p t := fun t => uniformProb_nonneg _ t
  have hp1 : ∑ t, p t = 1 := uniformProb_sum n (by omega)
  have hnov := uniform_novelty_charge hn w a d c hw hc hN
  change (19/40:ℝ)*c ≤ ∑ i, w i * L i * R i at hnov
  have hL (i : ι) : 0 ≤ L i ∧ L i ≤ 1 := lowMass_bounds p _ d hp hp1
  have hjensen (i : ι) : R i ≤ B i := avgRoot_le_sqrt p _ hp hp1 (fun t => ha t i)
  have hnovB : (19/40:ℝ)*c ≤ ∑ i, w i * L i * B i := by
    refine hnov.trans ?_
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hjensen i) (mul_nonneg (hw i) (hL i).1))
  have hmass : ∑ i, w i * L i ≤ M := by
    calc
      _ ≤ ∑ i, w i * 1 := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hL i).2 (hw i))
      _ = ∑ i, w i := by simp
      _ ≤ M := hwM
  have hpoint (i : ι) : L i /2 * B i - L i * Real.sqrt d ≤ B i - R i :=
    root_potential_gain p _ d hp hp1 (fun t => ha t i) hd
  have hsum :
      (∑ i, w i * (L i/2*B i-L i*Real.sqrt d)) ≤
        ∑ i, w i * (B i-R i) := Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (hpoint i) (hw i))
  have hm1 := mul_le_mul_of_nonneg_right hmass (Real.sqrt_nonneg d)
  have hn1 := mul_le_mul_of_nonneg_left hnovB (by norm_num : (0:ℝ) ≤ 1/2)
  have hl :
      (∑ i, w i * (L i/2*B i-L i*Real.sqrt d)) =
        (1/2:ℝ)*(∑ i, w i*L i*B i) - (∑ i, w i*L i)*Real.sqrt d := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  have hr :
      (∑ i, w i * (B i-R i)) =
        (∑ i, w i*B i) - ∑ t, p t * (∑ i, w i * Real.sqrt (a t i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    unfold R avgRoot
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hl, hr] at hsum
  change (19/80:ℝ)*c-M*Real.sqrt d ≤ (∑ i, w i*B i) -
    ∑ t, p t*(∑ i, w i*Real.sqrt (a t i))
  linarith

/-- The precise constants of the optimized mask level gain. -/
theorem optimized_level_arithmetic (M : ℝ) (hM : 1 ≤ M) :
    (19/80:ℝ)*(1/(400*M)) -
      M * Real.sqrt (1/(100000000*M^4)) ≥ 1/(3000*M) := by
  have hM0 : 0 < M := by linarith
  have hs : 1/(100000000*M^4) = (1/(10000*M^2))^2 := by
    field_simp
    ring
  rw [hs, Real.sqrt_sq (by positivity : 0 ≤ 1/(10000*M^2))]
  have he : (19/80:ℝ)*(1/(400*M)) - M*(1/(10000*M^2)) =
      79/(160000*M) := by
    field_simp
    ring
  rw [he]
  apply (div_le_div_iff₀ (by positivity : 0 < 3000*M)
    (by positivity : 0 < 160000*M)).2
  nlinarith

end WeakVarianceCore

end FourierBank
