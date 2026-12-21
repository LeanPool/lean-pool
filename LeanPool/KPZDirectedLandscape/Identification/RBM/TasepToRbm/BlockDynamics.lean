/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.GridPosition
public import LeanPool.KPZDirectedLandscape.TASEP.Config.Attempt
public import Mathlib.Analysis.Real.Sqrt

/-!
# TASEP over blocks of attempts (packet PK4d, step T2)

The attempts are grouped in consecutive blocks `ω 0, ω 1, …` (the rings in equal time steps).
Only the number of attempts of each particle in each block enters the min-plus recursion, up to an
error of one block. `abs_blockPosition_sub_rbmGridPosition_le` is the resulting deterministic
comparison of the rescaled TASEP position with the min-plus recursion on a coarse grid.
-/

@[expose] public section

open KPZDirectedLandscape

namespace KPZIdentification.RBM.TasepToRbm

/-- The number of attempts of particle `n` in a word. -/
def attemptCount {N : ℕ} (n : ℕ) (L : List (Fin N)) : ℕ := L.countP fun i => i.val = n

/-- The configuration after `k` blocks of attempts. -/
noncomputable def blockConfig {N : ℕ} (y : TASEP.Config N) (ω : ℕ → List (Fin N)) :
    ℕ → TASEP.Config N
  | 0 => y
  | k + 1 => (ω k).foldl TASEP.attempt (blockConfig y ω k)

/-- The number of attempts of particle `n` in the first `k` blocks. -/
def blockWalk {N : ℕ} (ω : ℕ → List (Fin N)) (n k : ℕ) : ℕ :=
  ∑ b ∈ Finset.range k, attemptCount n (ω b)

theorem blockWalk_succ {N : ℕ} (ω : ℕ → List (Fin N)) (n k : ℕ) :
    blockWalk ω n (k + 1) = blockWalk ω n k + attemptCount n (ω k) :=
  Finset.sum_range_succ _ _

private theorem attempt_cases {N : ℕ} (x : TASEP.Config N) (j n : Fin N) :
    (j = n ∧ (TASEP.attempt x j).val n = x.val n + 1) ∨
      ((TASEP.attempt x j).val n = x.val n ∧
        (j = n → ∃ n' : Fin N, n'.val + 1 = n.val ∧ x.val n' ≤ x.val n + 1)) := by
  by_cases hj : j = n
  · subst hj
    by_cases hs : (TASEP.attempt x j).val j = x.val j + 1
    · exact Or.inl ⟨rfl, hs⟩
    · right
      refine ⟨?_, fun _ => ?_⟩
      · unfold TASEP.attempt at hs ⊢
        dsimp only at hs ⊢
        split at hs
        · exact absurd (Function.update_self _ _ _) hs
        · rename_i h
          rw [dite_eq_right h]
      · rw [TASEP.attempt_succeeds_iff] at hs
        push Not at hs
        exact hs
  · right
    refine ⟨?_, fun h => absurd h hj⟩
    unfold TASEP.attempt
    dsimp only
    split
    · exact Function.update_of_ne (Ne.symm hj) _ _
    · rfl

private theorem fold_bounds {N : ℕ} (y : TASEP.Config N) (L : List (Fin N)) (n : Fin N) :
    y.val n ≤ (L.foldl TASEP.attempt y).val n ∧
      (L.foldl TASEP.attempt y).val n ≤ y.val n + attemptCount n L := by
  induction L using List.reverseRecOn with
  | nil => simp [attemptCount]
  | append_singleton L j ih =>
    rw [List.foldl_append, attemptCount, List.countP_append]
    simp only [List.foldl_cons, List.foldl_nil, List.countP_singleton]
    unfold attemptCount at ih
    rcases attempt_cases (L.foldl TASEP.attempt y) j n with ⟨hj, h⟩ | ⟨h, _⟩
    · subst hj
      rw [h]
      simp only [decide_true, ite_true]
      push_cast
      omega
    · rw [h]
      push_cast
      omega

private theorem fold_lower {N : ℕ} (y : TASEP.Config N) (L : List (Fin N)) (n : Fin N) :
    y.val n + attemptCount n L ≤ (L.foldl TASEP.attempt y).val n ∨
      ∃ n' : Fin N, n'.val + 1 = n.val ∧ y.val n' - 1 ≤ (L.foldl TASEP.attempt y).val n := by
  induction L using List.reverseRecOn with
  | nil => left; simp [attemptCount]
  | append_singleton L j ih =>
    rw [List.foldl_append, attemptCount, List.countP_append]
    simp only [List.foldl_cons, List.foldl_nil, List.countP_singleton]
    unfold attemptCount at ih
    rcases attempt_cases (L.foldl TASEP.attempt y) j n with ⟨hj, h⟩ | ⟨h, hb⟩
    · subst hj
      rw [h]
      simp only [decide_true, ite_true]
      push_cast
      rcases ih with ih | ⟨n', hn', ih⟩
      · left; omega
      · exact Or.inr ⟨n', hn', by omega⟩
    · rw [h]
      by_cases hj : j = n
      · obtain ⟨n', hn', hx⟩ := hb hj
        exact Or.inr ⟨n', hn', by have := (fold_bounds y L n').1; omega⟩
      · have hj' : j.val ≠ n.val := fun h => hj (Fin.ext h)
        simpa [hj'] using ih

theorem blockConfig_le_add {N : ℕ} (y : TASEP.Config N) (ω : ℕ → List (Fin N)) (n : Fin N)
    {k k' : ℕ} (hk : k ≤ k') :
    (blockConfig y ω k').val n + blockWalk ω n k ≤
      (blockConfig y ω k).val n + blockWalk ω n k' := by
  induction k', hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k' _ ih =>
    have h := (fold_bounds (blockConfig y ω k') (ω k') n).2
    rw [blockWalk_succ]
    simp only [blockConfig]
    push_cast
    omega

theorem blockConfig_decompose {N : ℕ} (y : TASEP.Config N) (ω : ℕ → List (Fin N)) (n : Fin N)
    (k : ℕ) :
    y.val n + blockWalk ω n k ≤ (blockConfig y ω k).val n ∨
      ∃ n' : Fin N, n'.val + 1 = n.val ∧ ∃ b < k,
        (blockConfig y ω b).val n' - 1 + blockWalk ω n k ≤
          (blockConfig y ω k).val n + blockWalk ω n (b + 1) := by
  induction k with
  | zero => left; simp [blockWalk, blockConfig]
  | succ k ih =>
    have h := fold_lower (blockConfig y ω k) (ω k) n
    rw [blockWalk_succ]
    simp only [blockConfig]
    push_cast
    rcases h with h | ⟨n', hn', h⟩
    · rcases ih with ih | ⟨n', hn', b, hb, ih⟩
      · left; omega
      · exact Or.inr ⟨n', hn', b, by omega, by omega⟩
    · refine Or.inr ⟨n', hn', k, by omega, ?_⟩
      rw [blockWalk_succ]
      push_cast
      omega

/-- The centred and rescaled attempt count of particle `n` after `k` blocks of mean `h`. -/
noncomputable def scaledWalk {N : ℕ} (κ : ℕ) (h : ℝ) (ω : ℕ → List (Fin N)) (n k : ℕ) : ℝ :=
  ((blockWalk ω n k : ℝ) - h * k) / Real.sqrt κ

/-- **Deterministic comparison** of TASEP after `M * κ` blocks with the min-plus recursion on the
coarse grid `0, κ, …, M κ`, in terms of the oscillation `w` of the rescaled walks. -/
theorem abs_blockPosition_sub_rbmGridPosition_le {N : ℕ} (y : TASEP.Config N)
    (ω : ℕ → List (Fin N)) {κ M : ℕ} (hκ : 0 < κ) {h w d : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w)
    (hd : 1 ≤ d) {x : ℕ → ℝ}
    (hx : ∀ n : Fin N, |(y.val n : ℝ) / Real.sqrt κ - x n| ≤ d / Real.sqrt κ)
    (hosc : ∀ n < N, ∀ m < M, ∀ j ≤ κ,
      |scaledWalk κ h ω n (m * κ + j) - scaledWalk κ h ω n (m * κ)| ≤ w) (n : Fin N) :
    |(((blockConfig y ω (M * κ)).val n : ℝ) - h * (M * κ : ℕ)) / Real.sqrt κ -
        rbmGridPosition x (fun n m => scaledWalk κ h ω n (m * κ)) n M| ≤
      (N + 2) * (6 * w + (h + d) / Real.sqrt κ) := by
  have hq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by exact_mod_cast hκ)
  set q := Real.sqrt κ with hq_def
  let ξ : ℕ → ℕ → ℝ := fun n k =>
    if hn : n < N then (((blockConfig y ω k).val ⟨n, hn⟩ : ℝ) - h * k) / q else 0
  have hξ (n : ℕ) (hn : n < N) (k : ℕ) :
      ξ n k = (((blockConfig y ω k).val ⟨n, hn⟩ : ℝ) - h * k) / q := dite_eq_left hn
  have hdq : 0 ≤ (h + d) / q := by positivity
  have hblock (n : ℕ) (hn : n < N) (r : ℕ) (hr : r < M * κ) (j : ℕ) (hj : j ≤ κ)
      (hj' : r % κ ≤ j) :
      |scaledWalk κ h ω n (r / κ * κ + j) - scaledWalk κ h ω n r| ≤ 2 * w := by
    have hm : r / κ < M := (Nat.div_lt_iff_lt_mul hκ).mpr hr
    have h1 := hosc n hn (r / κ) hm j hj
    have h2 := hosc n hn (r / κ) hm (r % κ) (Nat.mod_lt _ hκ).le
    rw [Nat.div_add_mod'] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have key := abs_sub_rbmGridPosition_le (N := N) (M := M) (ξ := ξ)
    (f := fun n k => scaledWalk κ h ω n k) (τ := fun m => m * κ)
    (fun a b hab => Nat.mul_le_mul_right κ hab) (x := x) (e := 2 * w + (h + d) / q) (w := 2 * w)
    (by positivity) ?_ ?_ ?_ ?_ ?_ n n.isLt M le_rfl
  · rw [hξ n n.isLt] at key
    refine key.trans ?_
    have hnN : ((n : ℕ) : ℝ) ≤ N := by exact_mod_cast n.isLt.le
    have : 0 ≤ 2 * w + (h + d) / q + 2 * (2 * w) := by positivity
    calc _ ≤ ((N : ℝ) + 2) * (2 * w + (h + d) / q + 2 * (2 * w)) := by gcongr
      _ = _ := by ring
  · intro n hn k k' _ hk
    have h1 : (((blockConfig y ω k').val ⟨n, hn⟩ : ℝ)) + blockWalk ω n k ≤
        (blockConfig y ω k).val ⟨n, hn⟩ + blockWalk ω n k' := by
      exact_mod_cast blockConfig_le_add y ω ⟨n, hn⟩ hk
    rw [hξ n hn, hξ n hn]
    simp only [scaledWalk, ← hq_def]
    rw [← sub_div, ← add_div, div_le_div_iff_of_pos_right hq]
    linarith
  · intro n hn k _
    rw [hξ _ hn, hξ n (by omega), div_le_div_iff_of_pos_right hq]
    have h1 : (blockConfig y ω k).val ⟨n + 1, hn⟩ < (blockConfig y ω k).val ⟨n, by omega⟩ :=
      (blockConfig y ω k).property (Fin.mk_lt_mk.mpr n.lt_succ_self)
    have h2 : ((blockConfig y ω k).val ⟨n + 1, hn⟩ : ℝ) ≤
        (blockConfig y ω k).val ⟨n, by omega⟩ := by exact_mod_cast h1.le
    linarith
  · intro n hn m hm
    simp only [zero_mul]
    rcases blockConfig_decompose y ω ⟨n, hn⟩ (m * κ) with h1 | ⟨n', hn', b, hb, h1⟩
    · left
      have h2 : ((y.val ⟨n, hn⟩ : ℝ)) + blockWalk ω n (m * κ) ≤
          (blockConfig y ω (m * κ)).val ⟨n, hn⟩ := by exact_mod_cast h1
      rw [hξ n hn, hξ n hn]
      simp only [scaledWalk, ← hq_def, blockConfig]
      have h3 : ((y.val ⟨n, hn⟩ : ℝ) - h * (0 : ℕ)) / q +
          ((blockWalk ω n (m * κ) - h * (m * κ : ℕ)) / q -
            ((blockWalk ω n 0 : ℕ) - h * (0 : ℕ)) / q) ≤
          (((blockConfig y ω (m * κ)).val ⟨n, hn⟩ : ℝ) - h * (m * κ : ℕ)) / q := by
        rw [← sub_div, ← add_div, div_le_div_iff_of_pos_right hq]
        simp only [blockWalk, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
        simp only [blockWalk] at h2
        linarith
      linarith
    · right
      refine ⟨n', hn'.symm, b, Nat.zero_le _, hb.le, ?_⟩
      have h2 : ((blockConfig y ω b).val n' : ℝ) - 1 + blockWalk ω n (m * κ) ≤
          (blockConfig y ω (m * κ)).val ⟨n, hn⟩ + blockWalk ω n (b + 1) := by exact_mod_cast h1
      have hbM : b < M * κ := hb.trans_le (Nat.mul_le_mul_right κ hm)
      have h3 := hblock n hn b hbM (b % κ + 1) (Nat.mod_lt _ hκ) (by omega)
      rw [← add_assoc, Nat.div_add_mod'] at h3
      have h3' := (abs_le.mp h3).2
      rw [hξ n hn, hξ n' n'.isLt]
      have h4 : (((blockConfig y ω b).val n' : ℝ) - h * b) / q +
          (scaledWalk κ h ω n (m * κ) - scaledWalk κ h ω n (b + 1)) - (h + 1) / q ≤
          (((blockConfig y ω (m * κ)).val ⟨n, hn⟩ : ℝ) - h * (m * κ : ℕ)) / q := by
        simp only [scaledWalk, ← hq_def]
        rw [← sub_div, ← add_div, ← sub_div, div_le_div_iff_of_pos_right hq]
        push_cast
        linarith
      have h5 : (h + 1) / q ≤ (h + d) / q := by gcongr
      have h6 : (⟨n'.val, n'.isLt⟩ : Fin N) = n' := rfl
      rw [h6]
      linarith
  · intro n hn
    rw [hξ n hn]
    simp only [zero_mul, blockConfig, Nat.cast_zero, mul_zero, sub_zero]
    have h1 := hx ⟨n, hn⟩
    have h2 : d / q ≤ (h + d) / q := by gcongr; linarith
    linarith
  · intro m hm r _ hr
    rcases Nat.lt_or_ge r (m * κ) with hlt | hge
    · by_cases hmod : r % κ = 0
      · refine ⟨r / κ, Nat.div_le_of_le_mul (by rwa [mul_comm]), ?_, fun n hn => ?_⟩
        · exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).ge
        · simp only [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod), sub_self, abs_zero]
          positivity
      · refine ⟨r / κ + 1, (Nat.div_lt_iff_lt_mul hκ).mpr hlt, ?_, fun n hn => ?_⟩
        · have h1 := Nat.div_add_mod' r κ
          have h2 := Nat.mod_lt r hκ
          rw [add_mul, one_mul]
          omega
        · have := hblock n hn r (hlt.trans_le (Nat.mul_le_mul_right κ hm)) κ le_rfl
            (Nat.mod_lt _ hκ).le
          simpa only [add_mul, one_mul] using this
    · refine ⟨m, le_rfl, hr, fun n hn => ?_⟩
      rw [le_antisymm hr hge, sub_self, abs_zero]
      positivity

end KPZIdentification.RBM.TasepToRbm

end
