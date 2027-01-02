/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.DTConvolution
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Properties of discrete-time LTI systems

For convolution operators on two-sided sequences, time invariance holds
unconditionally while memorylessness and causality correspond to vanishing of
the impulse response away from zero or on negative indices. Associativity holds
for `ℓ¹` impulse responses (via Young's inequality and Fubini) and for
right-sided sequences, but fails without convergence hypotheses (Oppenheim
Problem 2.43). BIBO stability is equivalent to absolute summability of the
impulse response.
-/

@[expose] public section

namespace SignalProcessingLib

section Associativity

open scoped BigOperators

private lemma norm_dtConv_le {K : Type*} [NormedRing K] [CompleteSpace K]
    {h₁ h₂ : DTSignal K} (n : ℤ) (hs : Summable (fun k => ‖h₁ k‖ * ‖h₂ (n - k)‖)) :
    ‖dtConv h₁ h₂ n‖ ≤ ∑' k, ‖h₁ k‖ * ‖h₂ (n - k)‖ := by
  have hsum : Summable (fun k => h₁ k * h₂ (n - k)) :=
    Summable.of_norm_bounded hs fun k => norm_mul_le _ _
  refine le_of_tendsto hsum.hasSum.norm ?_
  filter_upwards with s
  refine (norm_sum_le s _).trans ?_
  refine (Finset.sum_le_sum fun k _ => norm_mul_le _ _).trans ?_
  exact hs.sum_le_tsum s fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Young's `ℓ¹` inequality for discrete-time convolution. -/
theorem summable_dtConv_norm {K : Type*} [NormedRing K] [CompleteSpace K]
    {h₁ h₂ : DTSignal K} (hh₁ : Summable (fun k => ‖h₁ k‖))
    (hh₂ : Summable (fun k => ‖h₂ k‖)) :
    HasDTConv h₁ h₂ (dtConv h₁ h₂) ∧
      Summable (fun n => ‖dtConv h₁ h₂ n‖) ∧
      ∑' n, ‖dtConv h₁ h₂ n‖ ≤ (∑' k, ‖h₁ k‖) * ∑' m, ‖h₂ m‖ := by
  have hprod : Summable (fun p : ℤ × ℤ => ‖h₁ p.1‖ * ‖h₂ p.2‖) := by
    refine (summable_prod_of_nonneg (f := fun p : ℤ × ℤ => ‖h₁ p.1‖ * ‖h₂ p.2‖)
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ⟨?_, ?_⟩
    · intro k
      dsimp only
      exact hh₂.mul_left ‖h₁ k‖
    · dsimp only
      have hts : (fun k => ∑' m, ‖h₁ k‖ * ‖h₂ m‖) = fun k => ‖h₁ k‖ * ∑' m, ‖h₂ m‖ :=
        funext fun k => hh₂.tsum_mul_left ‖h₁ k‖
      rw [hts]
      exact hh₁.mul_right (∑' m, ‖h₂ m‖)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun q => (q.2, q.1 - q.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  have heq_prod : (fun q : ℤ × ℤ => ‖h₁ q.2‖ * ‖h₂ (q.1 - q.2)‖) ∘ e =
      fun p : ℤ × ℤ => ‖h₁ p.1‖ * ‖h₂ p.2‖ := by
    funext p
    simp only [Function.comp_def, e, Equiv.coe_fn_mk, add_sub_cancel_left]
  have hconv_prod : Summable (fun q : ℤ × ℤ => ‖h₁ q.2‖ * ‖h₂ (q.1 - q.2)‖) :=
    e.summable_iff.mp (heq_prod.symm ▸ hprod)
  have hsplit := (summable_prod_of_nonneg
    (f := fun q : ℤ × ℤ => ‖h₁ q.2‖ * ‖h₂ (q.1 - q.2)‖)
    fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)).mp hconv_prod
  have hconv : HasDTConv h₁ h₂ (dtConv h₁ h₂) := fun n =>
    (Summable.of_norm_bounded (hsplit.1 n) fun k => norm_mul_le _ _).hasSum
  have hnorm_sum : Summable (fun n => ‖dtConv h₁ h₂ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => norm_dtConv_le n (hsplit.1 n)) hsplit.2
  have htsum_eq : (∑' n, ∑' k, ‖h₁ k‖ * ‖h₂ (n - k)‖) =
      (∑' k, ‖h₁ k‖) * ∑' m, ‖h₂ m‖ := by
    calc
      ∑' n, ∑' k, ‖h₁ k‖ * ‖h₂ (n - k)‖
        = ∑' q : ℤ × ℤ, ‖h₁ q.2‖ * ‖h₂ (q.1 - q.2)‖ :=
          (hconv_prod.tsum_prod' hsplit.1).symm
      _ = ∑' p : ℤ × ℤ, ‖h₁ p.1‖ * ‖h₂ p.2‖ := by
          rw [← e.tsum_eq (fun q : ℤ × ℤ => ‖h₁ q.2‖ * ‖h₂ (q.1 - q.2)‖)]
          change (∑' p : ℤ × ℤ, ((fun q : ℤ × ℤ => ‖h₁ q.2‖ * ‖h₂ (q.1 - q.2)‖) ∘ e) p) = _
          rw [heq_prod]
      _ = (∑' k, ‖h₁ k‖) * ∑' m, ‖h₂ m‖ :=
          (hh₁.tsum_mul_tsum hh₂ hprod).symm
  refine ⟨hconv, hnorm_sum, ?_⟩
  rw [← htsum_eq]
  exact hnorm_sum.tsum_le_tsum (fun n => norm_dtConv_le n (hsplit.1 n)) hsplit.2

/-- Associativity of discrete convolution for bounded input and `ℓ¹` filters. -/
theorem dtConv_assoc_of_bounded_summable {K : Type*} [NormedRing K] [CompleteSpace K]
    {x h₁ h₂ : DTSignal K} {B : ℝ} (hB : 0 ≤ B) (hx : ∀ j, ‖x j‖ ≤ B)
    (hh₁ : Summable (fun k => ‖h₁ k‖)) (hh₂ : Summable (fun m => ‖h₂ m‖)) :
    dtConv (dtConv x h₁) h₂ = dtConv x (dtConv h₁ h₂) := by
  have hy := summable_dtConv_norm hh₁ hh₂
  have hx₁ := hasDTConv_of_bounded_summable hB hx hh₁
  have hprod : Summable (fun p : ℤ × ℤ => B * (‖h₁ p.1‖ * ‖h₂ p.2‖)) := by
    refine (summable_prod_of_nonneg (f := fun p : ℤ × ℤ => B * (‖h₁ p.1‖ * ‖h₂ p.2‖))
      (fun _ => mul_nonneg hB (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr ⟨?_, ?_⟩
    · intro k
      dsimp only
      exact (hh₂.mul_left ‖h₁ k‖).mul_left B
    · dsimp only
      have hts : (fun k => ∑' m, B * (‖h₁ k‖ * ‖h₂ m‖)) =
          fun k => B * (‖h₁ k‖ * ∑' m, ‖h₂ m‖) :=
        funext fun k => by
          rw [(hh₂.mul_left ‖h₁ k‖).tsum_mul_left B, hh₂.tsum_mul_left ‖h₁ k‖]
      rw [hts]
      exact (hh₁.mul_right (∑' m, ‖h₂ m‖)).mul_left B
  funext n
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (n - p.1 - p.2, n - p.2)
      invFun := fun q => (q.2 - q.1, n - q.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  have hfun : (fun q : ℤ × ℤ => B * (‖h₁ (q.2 - q.1)‖ * ‖h₂ (n - q.2)‖)) ∘ e =
      fun p : ℤ × ℤ => B * (‖h₁ p.1‖ * ‖h₂ p.2‖) := by
    funext p
    have h1 : (e p).2 - (e p).1 = p.1 := by dsimp [e]; ring
    have h2 : n - (e p).2 = p.2 := by dsimp [e]; ring
    simp only [Function.comp_def, h1, h2]
  have hbound : Summable (fun q : ℤ × ℤ => B * (‖h₁ (q.2 - q.1)‖ * ‖h₂ (n - q.2)‖)) :=
    e.summable_iff.mp (hfun.symm ▸ hprod)
  let F : ℤ × ℤ → K := fun q => x q.1 * h₁ (q.2 - q.1) * h₂ (n - q.2)
  have hF : Summable F := by
    refine Summable.of_norm_bounded hbound fun q => ?_
    calc
      ‖F q‖ ≤ ‖x q.1 * h₁ (q.2 - q.1)‖ * ‖h₂ (n - q.2)‖ := norm_mul_le _ _
      _ ≤ (‖x q.1‖ * ‖h₁ (q.2 - q.1)‖) * ‖h₂ (n - q.2)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (B * ‖h₁ (q.2 - q.1)‖) * ‖h₂ (n - q.2)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hx q.1) (norm_nonneg _)) (norm_nonneg _)
      _ = B * (‖h₁ (q.2 - q.1)‖ * ‖h₂ (n - q.2)‖) := mul_assoc _ _ _
  have hcomm := hF.tsum_comm (f := fun j k => F (j, k))
  have hleft : dtConv (dtConv x h₁) h₂ n = ∑' k, ∑' j, F (j, k) := by
    change (∑' k : ℤ, (∑' j : ℤ, x j * h₁ (k - j)) * h₂ (n - k)) = _
    refine tsum_congr fun k => ?_
    exact ((hx₁.1 k).mul_right (h₂ (n - k))).tsum_eq.symm
  have hright : dtConv x (dtConv h₁ h₂) n = ∑' j, ∑' k, F (j, k) := by
    change (∑' j : ℤ, x j * ∑' m : ℤ, h₁ m * h₂ (n - j - m)) = _
    refine tsum_congr fun j => ?_
    have hshift : (∑' m : ℤ, h₁ m * h₂ (n - j - m)) = ∑' k : ℤ, h₁ (k - j) * h₂ (n - k) := by
      have he := (Equiv.subRight j).tsum_eq (fun m => h₁ m * h₂ (n - j - m))
      refine he.symm.trans ?_
      refine tsum_congr fun k => ?_
      simp [sub_sub, add_comm j]
    rw [hshift]
    have hsum_k : Summable (fun k => h₁ (k - j) * h₂ (n - k)) := by
      have he := (Equiv.subRight j).summable_iff (f := fun m => h₁ m * h₂ (n - j - m))
      simpa only [Function.comp_def, Equiv.subRight_apply, sub_sub_sub_cancel_right] using
        he.mpr (hy.1 (n - j)).summable
    simpa only [F, mul_assoc] using (hsum_k.hasSum.mul_left (x j)).tsum_eq.symm
  rw [hleft, hright, hcomm]

theorem hasDTConv_assoc_of_bounded_summable {K : Type*} [NormedRing K] [CompleteSpace K]
    {x h₁ h₂ : DTSignal K} {B : ℝ} (hB : 0 ≤ B) (hx : ∀ j, ‖x j‖ ≤ B)
    (hh₁ : Summable (fun k => ‖h₁ k‖)) (hh₂ : Summable (fun m => ‖h₂ m‖)) :
    HasDTConv (dtConv x h₁) h₂ (dtConv x (dtConv h₁ h₂)) := by
  rw [← dtConv_assoc_of_bounded_summable hB hx hh₁ hh₂]
  have hx₁ := hasDTConv_of_bounded_summable hB hx hh₁
  exact (hasDTConv_of_bounded_summable (mul_nonneg hB (tsum_nonneg fun _ => norm_nonneg _))
    hx₁.2 hh₂).1

/-- Right-sided sequences have unconditionally associative finite-sum convolution. -/
theorem hasDTConv_assoc_rightSided {K : Type*} [Semiring K] [TopologicalSpace K] [T2Space K]
    {x h₁ h₂ y h₁₂ : DTSignal K} {a b c : ℤ}
    (hx : ∀ k < a, x k = 0) (hh₁ : ∀ k < b, h₁ k = 0) (hh₂ : ∀ k < c, h₂ k = 0)
    (hy : HasDTConv x h₁ y) (h₁₂c : HasDTConv h₁ h₂ h₁₂) :
    ∃ z, HasDTConv y h₂ z ∧ HasDTConv x h₁₂ z := by
  have hy_val : y = fun k => ∑ j ∈ Finset.Icc a (k - b), x j * h₁ (k - j) :=
    (hy.unique (hasDTConv_of_rightSided hx hh₁))
  have hh_val : h₁₂ = fun m => ∑ k ∈ Finset.Icc b (m - c), h₁ k * h₂ (m - k) :=
    (h₁₂c.unique (hasDTConv_of_rightSided hh₁ hh₂))
  have hy_rs : ∀ k < a + b, y k = 0 := fun k hk => by
    rw [hy_val]
    exact rightSided_conv_zero_lt x h₁ hk
  have hh_rs : ∀ m < b + c, h₁₂ m = 0 := fun m hm => by
    rw [hh_val]
    exact rightSided_conv_zero_lt h₁ h₂ hm
  have hz₁ := hasDTConv_of_rightSided hy_rs hh₂
  have hz₂ := hasDTConv_of_rightSided hx hh_rs
  refine ⟨_, hz₁, ?_⟩
  convert hz₂ using 2
  rename_i n
  let J := Finset.Icc a (n - b - c)
  let Kset := Finset.Icc (a + b) (n - c)
  have hlhs : (∑ k ∈ Kset, y k * h₂ (n - k)) =
      ∑ k ∈ Kset, ∑ j ∈ J, x j * h₁ (k - j) * h₂ (n - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hy_val, Finset.sum_mul]
    dsimp only [Kset, J] at hk ⊢
    rw [Finset.mem_Icc] at hk
    have hsub : Finset.Icc a (k - b) ⊆ Finset.Icc a (n - b - c) :=
      Finset.Icc_subset_Icc_right (by omega)
    refine Finset.sum_subset hsub fun j hj hjn => ?_
    rw [Finset.mem_Icc] at hj hjn
    have hkj : k - j < b := by omega
    simp [hh₁ (k - j) hkj]
  have hrhs : (∑ j ∈ Finset.Icc a (n - (b + c)), x j * h₁₂ (n - j)) =
      ∑ j ∈ J, ∑ k ∈ Kset, x j * (h₁ (k - j) * h₂ (n - k)) := by
    rw [show n - (b + c) = n - b - c by omega]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hh_val, Finset.mul_sum]
    dsimp only [J, Kset] at hj ⊢
    rw [Finset.mem_Icc] at hj
    have hsum_img : (∑ m ∈ Finset.Icc b (n - j - c), x j * (h₁ m * h₂ (n - j - m))) =
        ∑ k ∈ (Finset.Icc (a + b) (n - c)).filter (fun k => j + b ≤ k),
          x j * (h₁ (k - j) * h₂ (n - k)) := by
      refine Finset.sum_nbij (fun m => m + j) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Icc] at hm
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      · intro m₁ _ m₂ _ h
        dsimp only at h
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
        exact ⟨k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro m _
        rw [add_sub_cancel_right, sub_add_eq_sub_sub, sub_right_comm]
    rw [hsum_img]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkn => ?_
    simp only [Finset.mem_Icc] at hk
    have hjk : ¬ j + b ≤ k := fun h => hkn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk, h⟩)
    have hkj : k - j < b := by omega
    simp [hh₁ (k - j) hkj]
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- Oppenheim Problem 2.43: without convergence conditions, convolution can fail associativity. -/
theorem dtConv_not_associative_counterexample :
    let x : DTSignal ℝ := 1
    let h₁ : DTSignal ℝ := (dtImpulse : DTSignal ℝ) - shift 1 dtImpulse
    let h₂ : DTSignal ℝ := dtStep
    HasDTConv x h₁ 0 ∧ HasDTConv 0 h₂ 0 ∧ HasDTConv h₁ h₂ dtImpulse ∧
      HasDTConv x dtImpulse 1 ∧ (0 : DTSignal ℝ) ≠ 1 := by
  intro x h₁ h₂
  refine ⟨?_, hasDTConv_zero_left _, ?_, hasDTConv_impulse_right _, ?_⟩
  · intro n
    have he : (fun k : ℤ => x k * h₁ (n - k)) =
        fun k => (dtImpulse : DTSignal ℝ) (n - k) - shift 1 (dtImpulse : DTSignal ℝ) (n - k) := by
      funext k
      simp [x, h₁]
    rw [HasDTConvAt, he]
    simpa only [Pi.one_apply, Pi.zero_apply, one_mul, shift, sub_self] using
      (hasDTConv_impulse_right (1 : DTSignal ℝ) n).sub
        (hasDTConv_shifted_impulse_right (1 : DTSignal ℝ) 1 n)
  · have hleft : HasDTConv h₁ h₂ ((dtStep : DTSignal ℝ) - shift 1 dtStep) := by
      have h1 := hasDTConv_impulse_left (dtStep : DTSignal ℝ)
      have h2 := hasDTConv_shifted_impulse_left (dtStep : DTSignal ℝ) 1
      intro n
      have he : (fun k : ℤ => h₁ k * h₂ (n - k)) =
          fun k => (dtImpulse : DTSignal ℝ) k * dtStep (n - k) -
            shift 1 (dtImpulse : DTSignal ℝ) k * dtStep (n - k) := by
        funext k
        simp only [h₁, h₂, Pi.sub_apply, sub_mul]
      rw [HasDTConvAt, he]
      exact (h1 n).sub (h2 n)
    have hstep : (dtStep : DTSignal ℝ) - shift 1 dtStep = dtImpulse := by
      funext n
      simpa only [Pi.sub_apply, shift] using dtStep_difference n
    rwa [hstep] at hleft
  · intro h
    exact zero_ne_one (congrFun h 0)

end Associativity

section Properties

theorem timeInvariant_dtConvSystem {K : Type*} [Mul K] [AddCommMonoid K] [TopologicalSpace K]
    (h : DTSignal K) : TimeInvariant (dtConvSystem h) := by
  intro d x
  funext n
  have he := (Equiv.subRight d).tsum_eq (fun k => x k * h (n - d - k))
  simpa only [dtConvSystem, dtConv, shift, Equiv.subRight_apply, sub_right_comm n _ d,
    sub_sub_sub_cancel_right] using he

theorem memoryless_dtConvSystem_iff {K : Type*} [Semiring K] [TopologicalSpace K] [T2Space K]
    (h : DTSignal K) :
    Memoryless (dtConvSystem h) ↔ ∀ n ≠ 0, h n = 0 := by
  constructor
  · intro hm n hn
    have he := hm dtImpulse 0 n (by simp [dtImpulse, hn])
    simp only [dtConvSystem] at he
    rw [dtConv_impulse_left, (hasDTConv_zero_left h).eq_dtConv] at he
    exact he
  · intro hz x y n hxy
    have hx : dtConv x h n = x n * h 0 := by
      have he : HasDTConvAt x h n (x n * h 0) := by
        have hfun : (fun k : ℤ => x k * h (n - k)) = fun k => if k = n then x n * h 0 else 0 := by
          funext k
          by_cases hk : k = n
          · subst k; simp
          · simp [hk, hz (n - k) (sub_ne_zero.mpr (Ne.symm hk))]
        rw [HasDTConvAt, hfun]
        exact hasSum_ite_eq n (x n * h 0)
      exact he.tsum_eq
    have hy : dtConv y h n = y n * h 0 := by
      have he : HasDTConvAt y h n (y n * h 0) := by
        have hfun : (fun k : ℤ => y k * h (n - k)) = fun k => if k = n then y n * h 0 else 0 := by
          funext k
          by_cases hk : k = n
          · subst k; simp
          · simp [hk, hz (n - k) (sub_ne_zero.mpr (Ne.symm hk))]
        rw [HasDTConvAt, hfun]
        exact hasSum_ite_eq n (y n * h 0)
      exact he.tsum_eq
    simp only [dtConvSystem]
    rw [hx, hy, hxy]

theorem causal_dtConvSystem_iff {K : Type*} [Semiring K] [TopologicalSpace K] [T2Space K]
    (h : DTSignal K) :
    Causal (dtConvSystem h) ↔ ∀ n < 0, h n = 0 := by
  constructor
  · intro hc n hn
    have he := hc dtImpulse 0 n fun k hk => by simp [dtImpulse, show k ≠ 0 by omega]
    simp only [dtConvSystem] at he
    rw [dtConv_impulse_left, (hasDTConv_zero_left h).eq_dtConv] at he
    exact he
  · intro hz x y n hxy
    have hfun : (fun k : ℤ => x k * h (n - k)) = fun k => y k * h (n - k) := by
      funext k
      by_cases hk : k ≤ n
      · rw [hxy k hk]
      · have hneg : n - k < 0 := by omega
        simp [hz (n - k) hneg]
    simp only [dtConvSystem, dtConv, hfun]

theorem Linear.causal_impulse_zero {K : Type*} [Semiring K] {S : System ℤ K}
    (hl : Linear S) (hc : Causal S) {n : ℤ} (hn : n < 0) :
    S dtImpulse n = 0 := by
  have he := hc dtImpulse 0 n fun k hk => by simp [dtImpulse, show k ≠ 0 by omega]
  rwa [hl.map_zero] at he

theorem HasDTConv.zero_before {K : Type*} [Semiring K] [TopologicalSpace K] [T2Space K]
    {x h y : DTSignal K} {a b : ℤ}
    (hx : ∀ k < a, x k = 0) (hh : ∀ k < b, h k = 0)
    (hy : HasDTConv x h y) {n : ℤ} (hn : n < a + b) : y n = 0 := by
  have he := congrFun (hy.unique (hasDTConv_of_rightSided hx hh)) n
  rw [he]
  exact rightSided_conv_zero_lt x h hn

end Properties

section Stability

theorem biboStable_dtConvSystem {K : Type*} [NormedRing K] [CompleteSpace K]
    {h : DTSignal K} (hh : Summable (fun k => ‖h k‖)) :
    BIBOStable (dtConvSystem h) := by
  rintro x ⟨B, hB, hx⟩
  exact ⟨B * ∑' k, ‖h k‖, mul_nonneg hB (tsum_nonneg fun _ => norm_nonneg _),
    (hasDTConv_of_bounded_summable hB hx hh).2⟩

/-- For real convolution operators, bounded-input existence forces `ℓ¹` impulse response. -/
theorem summable_of_hasDTConv_bounded {h : DTSignal ℝ}
    (H : ∀ x : DTSignal ℝ, AmplitudeBounded x → ∃ y, HasDTConv x h y) :
    Summable (fun k => ‖h k‖) := by
  let x : DTSignal ℝ := fun k => if 0 ≤ h (-k) then 1 else -1
  have hx : AmplitudeBounded x := ⟨1, zero_le_one, fun k => by
    by_cases hk : 0 ≤ h (-k) <;> simp [x, hk]⟩
  obtain ⟨y, hy⟩ := H x hx
  have hs : Summable (fun k => x k * h (-k)) := by
    simpa [HasDTConvAt] using (hy 0).summable
  have habs : (fun k : ℤ => x k * h (-k)) = fun k => ‖h (-k)‖ := by
    funext k
    by_cases hk : 0 ≤ h (-k)
    · simp [x, hk, Real.norm_eq_abs, abs_of_nonneg hk]
    · have hlt : h (-k) < 0 := lt_of_not_ge hk
      simp [x, hk, Real.norm_eq_abs, abs_of_neg hlt]
  rw [habs] at hs
  exact (Equiv.neg ℤ).summable_iff.mp hs

/-- Any LTI system with a uniform BIBO gain has an `ℓ¹` impulse response bounded by that gain. -/
theorem summable_impulse_of_uniform_bibo {K : Type*} [RCLike K] {S : System ℤ K}
    (hl : Linear S) (ht : TimeInvariant S) {M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ (x : DTSignal K) (B : ℝ), (∀ n, ‖x n‖ ≤ B) → ∀ n, ‖S x n‖ ≤ M * B) :
    Summable (fun k => ‖S dtImpulse k‖) ∧ ∑' k, ‖S dtImpulse k‖ ≤ M := by
  classical
  let sgn : ℤ → K := fun k =>
    if S dtImpulse (-k) = 0 then 0 else ((‖S dtImpulse (-k)‖ : ℝ) : K) / S dtImpulse (-k)
  have hsgn_norm (k : ℤ) : ‖sgn k‖ ≤ 1 := by
    by_cases hk : S dtImpulse (-k) = 0
    · simp [sgn, hk]
    · simp only [sgn, hk, ↓reduceIte, norm_div, RCLike.norm_ofReal, abs_norm]
      rw [div_self (norm_ne_zero_iff.mpr hk)]
  have hsgn_mul (k : ℤ) : sgn k * S dtImpulse (-k) = ((‖S dtImpulse (-k)‖ : ℝ) : K) := by
    by_cases hk : S dtImpulse (-k) = 0
    · simp [sgn, hk]
    · simp only [sgn, hk, ↓reduceIte]
      rw [div_mul_cancel₀ _ hk]
  have hfin : ∀ s : Finset ℤ, ∑ k ∈ s, ‖S dtImpulse k‖ ≤ M := by
    intro s
    let t := s.image Neg.neg
    let x : DTSignal K := fun k => if k ∈ t then sgn k else 0
    have hx_bound (k : ℤ) : ‖x k‖ ≤ 1 := by
      by_cases hk : k ∈ t
      · simp [x, hk, hsgn_norm]
      · simp [x, hk]
    have hsup : ∀ k ∉ t, x k = 0 := fun k hk => by simp [x, hk]
    have hresp := hl.finite_response ht x t hsup 0
    have hsum_eq : S x 0 = ((∑ k ∈ s, ‖S dtImpulse k‖ : ℝ) : K) := by
      rw [hresp]
      simp only [zero_sub]
      have hcongr : (∑ k ∈ t, x k * S dtImpulse (-k)) =
          ∑ k ∈ t, ((‖S dtImpulse (-k)‖ : ℝ) : K) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [x, hk, ↓reduceIte, hsgn_mul]
      rw [hcongr]
      have hbij : (∑ k ∈ s, ((‖S dtImpulse k‖ : ℝ) : K)) =
          ∑ k ∈ t, ((‖S dtImpulse (-k)‖ : ℝ) : K) := by
        refine Finset.sum_nbij Neg.neg ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_image_of_mem _ hk
        · intro a _ b _ hab; exact neg_inj.mp hab
        · intro k hk
          dsimp only [t] at hk
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
          exact ⟨m, hm, rfl⟩
        · intro k _; simp
      rw [← hbij]
      push_cast
      rfl
    have hnorm := hbound x 1 hx_bound 0
    rw [hsum_eq, mul_one, RCLike.norm_ofReal,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hnorm
    exact hnorm
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfin⟩

theorem summable_rightGeometric_iff (r : ℝ) :
    Summable (fun n => ‖rightGeometric r n‖) ↔ |r| < 1 := by
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := fun a b h => Int.natCast_inj.mp h
  have hiff := hinj.summable_iff (f := fun n : ℤ => ‖rightGeometric r n‖) fun n hn => by
    have hneg : ¬ 0 ≤ n := fun h0 => hn ⟨n.toNat, Int.toNat_of_nonneg h0⟩
    simp [rightGeometric, hneg]
  dsimp only [Function.comp_def] at hiff
  rw [← hiff]
  have he : (fun n : ℕ => ‖rightGeometric r n‖) = fun n => |r| ^ n := by
    funext n
    simp [rightGeometric, Real.norm_eq_abs]
  rw [he]
  exact summable_geometric_iff_norm_lt_one.trans (by simp)

theorem not_summable_dtStep : ¬ Summable (fun n => ‖(dtStep n : ℝ)‖) := by
  intro h
  have ht := h.tendsto_cofinite_zero
  have hat : Filter.Tendsto (fun n : ℤ => ‖(dtStep n : ℝ)‖) Filter.atTop (nhds 0) :=
    ht.mono_left Filter.atTop_le_cofinite
  have hconst : Filter.Tendsto (fun n : ℤ => ‖(dtStep n : ℝ)‖) Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℤ)] with n hn
    simp [dtStep, hn]
  exact zero_ne_one (tendsto_nhds_unique hat hconst)

end Stability

section Invertibility

theorem hasDTConv_shift_inverse {K : Type*} [Semiring K] [TopologicalSpace K] (d : ℤ) :
    HasDTConv (shift d (dtImpulse : DTSignal K)) (shift (-d) dtImpulse) dtImpulse := by
  simpa only [shift_cancel] using
    hasDTConv_shifted_impulse_right (shift d (dtImpulse : DTSignal K)) (-d)

theorem hasDTConv_firstDiff_step {K : Type*} [Ring K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] :
    HasDTConv ((dtImpulse : DTSignal K) - shift 1 (dtImpulse : DTSignal K)) dtStep dtImpulse := by
  intro n
  have h1 := hasDTConv_impulse_left (dtStep : DTSignal K) n
  have h2 := hasDTConv_shifted_impulse_left (dtStep : DTSignal K) 1 n
  have he : (fun k : ℤ => ((dtImpulse : DTSignal K) - shift 1 (dtImpulse : DTSignal K)) k *
        dtStep (n - k)) =
      fun k => (dtImpulse : DTSignal K) k * dtStep (n - k) -
        shift 1 (dtImpulse : DTSignal K) k * dtStep (n - k) := by
    funext k
    simp only [Pi.sub_apply, sub_mul]
  rw [HasDTConvAt, he, ← dtStep_difference n]
  exact h1.sub h2

theorem hasDTConv_firstOrder_inverse (α : ℝ) :
    HasDTConv ((dtImpulse : DTSignal ℝ) - α • shift 1 (dtImpulse : DTSignal ℝ))
      (rightGeometric α) dtImpulse := by
  intro n
  have h1 := hasDTConv_impulse_left (rightGeometric α) n
  have h2 := ((hasDTConv_shifted_impulse_left (rightGeometric α) 1).smul_left α) n
  have he : (fun k : ℤ =>
        ((dtImpulse : DTSignal ℝ) - α • shift 1 (dtImpulse : DTSignal ℝ)) k *
          rightGeometric α (n - k)) =
      fun k => (dtImpulse : DTSignal ℝ) k * rightGeometric α (n - k) -
        (α • shift 1 (dtImpulse : DTSignal ℝ)) k * rightGeometric α (n - k) := by
    funext k
    simp only [Pi.sub_apply, sub_mul]
  have hid : rightGeometric α n - (α • shift 1 (rightGeometric α)) n = dtImpulse n := by
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [Pi.smul_apply, smul_eq_mul, shift, rightGeometric, rightGeometric, dtImpulse,
        ite_eq_right (not_le.mpr hn), ite_eq_right (show ¬ 0 ≤ n - 1 by omega),
        ite_eq_right hn.ne]
      simp
    · subst n
      simp [rightGeometric, shift, dtImpulse]
    · have h1' : 0 ≤ n - 1 := by omega
      have hto : (n.toNat : ℕ) = (n - 1).toNat + 1 := by omega
      simp only [Pi.smul_apply, smul_eq_mul, shift, rightGeometric, dtImpulse, hn.le, h1',
        ↓reduceIte, hn.ne', hto, pow_succ', sub_self]
  rw [HasDTConvAt, he, ← hid]
  exact h1.sub h2

end Invertibility

end SignalProcessingLib
