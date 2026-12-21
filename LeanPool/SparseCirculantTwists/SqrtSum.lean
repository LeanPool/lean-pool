/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SqrtCount

/-! Sum over supports and missed-coordinate sizes, without an independence
assumption on the nonpositive - mode events. -/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower

variable {n : ℕ} [NeZero n]

private theorem size_class {s : Finset (ZMod n)} (hs : Separated s)
    {σ τ : ℝ} {Q j h : ℕ} (hτ0 : 0 < τ) (hτ : τ < 1 / 8) (hσ : σ * Q ≤ τ)
    (hd : 0 < s.card) (hhj : h ≤ j) (A : Finset (ZMod n))
    (hj : ∀ k ∈ A, (support s σ k).card = j)
    (hh : ∀ k ∈ A, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ (missed s τ ((q : ZMod n) * k)).card = h) :
    A.card ≤ 512 ^ j * s.card ^ h := by
  rcases lt_or_ge (8 ^ j) Q with hsmall | hlarge
  · exact (count_small hs hτ hσ A hj hsmall).trans
      ((Nat.pow_le_pow_left (by decide : 64 ≤ 512) j).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hd h)))
  refine (count_compressed hs hτ0 hτ hσ A hj hh).trans ?_
  apply Nat.mul_le_mul_right
  calc
    2 ^ j * Q ^ 2 * 4 ^ h ≤ 2 ^ j * (8 ^ j) ^ 2 * 4 ^ j :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge _))
        (Nat.pow_le_pow_right (by decide : 0 < 4) hhj)
    _ = 512 ^ j := by rw [sq, ← mul_pow, ← mul_pow, ← mul_pow]; norm_num

omit [NeZero n] in
private theorem sum_class {d j h : ℕ} (hd : 0 < d) (A : Finset (ZMod n)) (P : ZMod n → ℝ)
    (hc : A.card ≤ 512 ^ j * d ^ h)
    (hp : ∀ k ∈ A, P k * (d : ℝ) ^ h ≤ (1 / 8192 : ℝ) ^ j) :
    (∑ k ∈ A, P k) ≤ (1 / 16: ℝ) ^ j := by
  have hr : (0 : ℝ) < d := by exact_mod_cast hd
  have hc' : (A.card : ℝ) ≤ (512 : ℝ) ^ j * (d : ℝ) ^ h := by exact_mod_cast hc
  apply le_of_mul_le_mul_right _ (pow_pos hr h)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _k ∈ A, (1 / 8192 : ℝ) ^ j := Finset.sum_le_sum hp
    _ = (A.card : ℝ) * (1 / 8192 : ℝ) ^ j := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (512 : ℝ) ^ j * (d : ℝ) ^ h * (1 / 8192 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by rw [mul_right_comm, ← mul_pow]; norm_num

private theorem sum_size {s : Finset (ZMod n)} (hs : Separated s)
    {σ τ : ℝ} {Q j : ℕ} (hτ0 : 0 < τ) (hτ : τ < 1 / 8) (hσ : σ * Q ≤ τ)
    (hd : 0 < s.card) (H : ZMod n → ℕ) (hle : ∀ k, H k ≤ (support s σ k).card)
    (hreal : ∀ k, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ (missed s τ ((q : ZMod n) * k)).card = H k)
    (P : ZMod n → ℝ)
    (hP : ∀ k, k ≠ 0 → P k * (s.card : ℝ) ^ (H k) ≤ (1 / 8192 : ℝ) ^ (support s σ k).card)
    (A : Finset (ZMod n)) (hj : ∀ k ∈ A, k ≠ 0 ∧ (support s σ k).card = j) :
    (∑ k ∈ A, P k) ≤ (1 / 8: ℝ) ^ j := by
  calc
    _ = ∑ k ∈ A, ∑ h ∈ Finset.range (j + 1), if H k = h then P k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hm : H k ∈ Finset.range (j + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((hle k).trans_eq (hj k hk).2))
      rw [Finset.sum_eq_single_of_mem (H k) hm, ite_eq_left rfl]
      intro h _ hn
      exact ite_eq_right (Ne.symm hn)
    _ ≤ ∑ _h ∈ Finset.range (j + 1), (1 / 16: ℝ) ^ j := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun h hh => ?_
      rw [← Finset.sum_filter]
      apply sum_class (h:=h) hd
      · apply size_class hs hτ0 hτ hσ (Q:=Q) hd (Nat.le_of_lt_succ (Finset.mem_range.mp hh))
        · intro k hk
          exact (hj k (Finset.mem_filter.mp hk).1).2
        · intro k hk
          rw [← (Finset.mem_filter.mp hk).2]
          exact hreal k
      · intro k hk
        obtain ⟨hk, he⟩ := Finset.mem_filter.mp hk
        obtain ⟨hn, hk'⟩ := hj k hk
        rw [← he, ← hk']
        exact hP k hn
    _ = (↑(j + 1 : ℕ) : ℝ) * (1 / 16: ℝ) ^ j := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    _ ≤ (2 : ℝ) ^ j * (1 / 16: ℝ) ^ j := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show j + 1 ≤ (2 : ℕ) ^ j from Nat.lt_two_pow_self)
    _ = _ := by rw [← mul_pow]; norm_num

private theorem geometric (d : ℕ) :
    (∑ i ∈ Finset.range d, (1 / 8: ℝ) ^ (i + 1)) ≤ 1 / 3 := by
  have ht : (∑ i ∈ Finset.range d, (1 / 8: ℝ) ^ (i + 1)) + (1 / 8: ℝ) ^ d / 7 = 1 / 7 := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have hh : 0 ≤ (1 / 8: ℝ) ^ d := by positivity
  linarith

/-- The probability estimates indexed by the number of missed coordinates
are summable over all nonzero modes. The multiplier witnessing H may depend
on the mode. -/
theorem sum_compressed {s : Finset (ZMod n)} (hs : Separated s)
    {σ τ : ℝ} {Q : ℕ} (hσ0 : 0 < σ) (hτ0 : 0 < τ) (hτ : τ < 1 / 8)
    (hσ : σ * Q ≤ τ) (hQ : 1 ≤ Q) (H : ZMod n → ℕ)
    (hle : ∀ k, H k ≤ (support s σ k).card)
    (hreal : ∀ k, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ (missed s τ ((q : ZMod n) * k)).card = H k)
    (P : ZMod n → ℝ)
    (hP : ∀ k, k ≠ 0 → P k * (s.card : ℝ) ^ (H k) ≤ (1 / 8192 : ℝ) ^ (support s σ k).card) :
    (∑ k ∈ Finset.univ.erase 0, P k) ≤ 1 / 3 := by
  have hsτ : σ ≤ τ := by
    apply le_trans _ hσ
    exact le_mul_of_one_le_right hσ0.le (by exact_mod_cast hQ)
  let A := (Finset.univ : Finset (ZMod n)).erase 0
  have bound (k : ZMod n) (hk : k ∈ A) :
      1 ≤ (support s σ k).card ∧ (support s σ k).card ≤ s.card := by
    obtain ⟨a, ha, hl⟩ := hs k (Finset.mem_erase.mp hk).1
    exact ⟨Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, by linarith⟩⟩,
      Finset.card_le_card (Finset.filter_subset _ _)⟩
  change (∑ k ∈ A, P k) ≤ _
  by_cases hA : A.Nonempty
  · obtain ⟨u, hu⟩ := hA
    have hd : 0 < s.card := le_trans (bound u hu).1 (bound u hu).2
    calc
      _ = ∑ k ∈ A, ∑ i ∈ Finset.range s.card,
          if (support s σ k).card = i + 1 then P k else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨hl, hu'⟩ := bound k hk
        rw [Finset.sum_eq_single ((support s σ k).card - 1)]
        · rw [ite_eq_left (by omega)]
        · intro i _ hi
          exact ite_eq_right (by omega)
        · intro h
          exact (h (Finset.mem_range.mpr (by omega))).elim
      _ ≤ ∑ i ∈ Finset.range s.card, (1 / 8: ℝ) ^ (i + 1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_filter]
        apply sum_size hs hτ0 hτ hσ hd H hle hreal P hP
        intro k hk
        obtain ⟨hm, hj⟩ := Finset.mem_filter.mp hk
        exact ⟨(Finset.mem_erase.mp hm).1, hj⟩
      _ ≤ _ := geometric _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty]
    norm_num

end Twist.RootGap
