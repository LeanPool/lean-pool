/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Horizontal.Variation

/-! # Cutting a block into uniform time cells -/

@[expose] public noncomputable section

open Finset Polynomial
namespace Chowla.Horizontal

variable {J u h l r i : ℕ}

/-- Index of the subinterval containing `n` in the partition into `J` buckets. -/
def bucket (u h J n : ℕ) : ℕ := ((n - u) * J) / h

theorem bucket_mono (u h J : ℕ) : Monotone (bucket u h J) :=
  fun _ _ he => Nat.div_le_div_right (Nat.mul_le_mul_right J (Nat.sub_le_sub_right he u))

theorem bucket_lt {n : ℕ} (hJ : 0 < J) (hn : n ∈ Ico u (u + h)) :
    bucket u h J n < J := by
  obtain ⟨ha, hb⟩ := mem_Ico.mp hn
  rw [bucket, Nat.div_lt_iff_lt_mul (by omega : 0 < h), mul_comm J]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hJ

theorem bucket_width {n m : ℕ} (hn : n ∈ Ico u (u + h)) (hm : m ∈ Ico u (u + h))
    (he : bucket u h J n = bucket u h J m) :
    |(n : ℝ) - m| * J ≤ h := by
  obtain ⟨hna, hnb⟩ := mem_Ico.mp hn
  obtain ⟨hma, hmb⟩ := mem_Ico.mp hm
  have hh : 0 < h := by omega
  let i := bucket u h J n
  have aux (a : ℕ) (ha : u ≤ a) (hb : bucket u h J a = i) :
      (i : ℝ) * h ≤ ((a : ℝ) - u) * J ∧ ((a : ℝ) - u) * J < ((i : ℝ) + 1) * h := by
    rw [← Nat.cast_sub ha]
    constructor
    · exact_mod_cast (Nat.le_div_iff_mul_le hh).mp hb.ge
    · exact_mod_cast (Nat.div_lt_iff_lt_mul hh).mp (hb.trans_lt (Nat.lt_succ_self _))
  have h₁ := aux n hna rfl
  have h₂ := aux m hma he.symm
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) J), ← abs_mul, abs_le]
  constructor <;> linarith

theorem bucket_interval (hL : u ≤ l) (_hR : l ≤ r) (hT : r ≤ u + h) (J i : ℕ) :
    ∃ l' r' : ℕ, u ≤ l' ∧ l' ≤ r' ∧ r' ≤ u + h ∧
      ∀ n, n ∈ Ico l' r' ↔ n ∈ Ico l r ∧ bucket u h J n = i := by
  let I := (Ico l r).filter (fun n => bucket u h J n = i)
  by_cases hi : I.Nonempty
  · let a := I.min' hi
    let b := I.max' hi
    obtain ⟨ha, ha'⟩ := mem_filter.mp (show a ∈ I from min'_mem I hi)
    obtain ⟨hb, hb'⟩ := mem_filter.mp (show b ∈ I from max'_mem I hi)
    have hab : a ≤ b := min'_le I _ (max'_mem I hi)
    rw [mem_Ico] at ha hb
    refine ⟨a, b + 1, by omega, by omega, by omega, fun n => ?_⟩
    constructor
    · intro hn
      obtain ⟨h₁, h₂⟩ := mem_Ico.mp hn
      refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, le_antisymm ?_ ?_⟩
      · exact (bucket_mono u h J (Nat.le_of_lt_succ h₂)).trans_eq hb'
      · exact ha'.symm.trans_le (bucket_mono u h J h₁)
    · intro hn
      have hn' : n ∈ I := mem_filter.mpr hn
      exact mem_Ico.mpr ⟨min'_le I n hn', Nat.lt_succ_of_le (le_max' I n hn')⟩
  · refine ⟨u, u, le_rfl, le_rfl, Nat.le_add_right _ _, fun n => ?_⟩
    exact iff_of_false (by simp) (fun hn => hi ⟨n, mem_filter.mpr hn⟩)

theorem freeze {P : ℝ[X]} {A : ℕ} {V δ : ℝ} (hP : P.natDegree ≤ A)
    (hV : 0 ≤ V) (hv : ∀ n ∈ Ico u (u + h), |P.eval (n : ℝ)| ≤ V)
    (hδ : 0 < δ) (hcost : freezeCost A * V ≤ δ * J)
    (i : ℕ) :
    ∃ c : ℝ, |c| ≤ V ∧ ∀ n ∈ Ico u (u + h), bucket u h J n = i →
      |P.eval (n : ℝ) - c| ≤ δ := by
  by_cases hi : ∃ m ∈ Ico u (u + h), bucket u h J m = i
  · obtain ⟨m, hm, he⟩ := hi
    refine ⟨_, hv m hm, fun n hn hn' => ?_⟩
    have hw := bucket_width hn hm (hn'.trans he.symm)
    have hh : (0 : ℝ) < h := by
      rw [mem_Ico] at hm
      exact_mod_cast (by omega : 0 < h)
    apply le_of_mul_le_mul_right _ hh
    calc
      _ ≤ freezeCost A * V * |(n : ℝ) - m| := oscillation hP hV hv hn hm
      _ ≤ δ * J * |(n : ℝ) - m| :=
        mul_le_mul_of_nonneg_right hcost (abs_nonneg _)
      _ = δ * (|(n : ℝ) - m| * J) := by ring
      _ ≤ δ * h := mul_le_mul_of_nonneg_left hw hδ.le
  · exact ⟨0, by simpa using hV, fun n hn he => False.elim (hi ⟨n, hn, he⟩)⟩

end Chowla.Horizontal
