/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.LogDistance

/-!
# Local density gives a bounded sum against the decaying kernel

The index set may contain distinct indices at the same real position.
We sum over unit shells and telescope a reciprocal difference.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι : Type*} {S : Finset ι} {x : ι → ℝ} {M : ℝ}

/-- Every closed unit interval contains at most \(M\) indices. -/
def LocalBound (S : Finset ι) (x : ι → ℝ) (M : ℝ) : Prop :=
  ∀ a : ℝ, ((S.filter (fun i => a ≤ x i ∧ x i ≤ a + 1)).card : ℝ) ≤ M

theorem LocalBound.nonneg (h : LocalBound S x M) : 0 ≤ M :=
  (Nat.cast_nonneg _).trans (h 0)

theorem LocalBound.shell (h : LocalBound S x M) (a : ℝ) (n : ℕ) :
    ((S.filter (fun i => ⌊|a - x i|⌋₊ = n)).card : ℝ) ≤ 2 * M := by
  classical
  let U := S.filter (fun i => a + n ≤ x i ∧ x i ≤ a + n + 1)
  let V := S.filter (fun i => a - n - 1 ≤ x i ∧ x i ≤ a - n - 1 + 1)
  have sub : S.filter (fun i => ⌊|a - x i|⌋₊ = n) ⊆ U ∪ V := by
    intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    have hl := Nat.floor_le (abs_nonneg (a - x i))
    have hu := Nat.lt_floor_add_one |a - x i|
    rw [hn] at hl hu
    by_cases hx : a ≤ x i
    · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hl hu
      exact mem_union.mpr (.inl <| mem_filter.mpr ⟨hi, by constructor <;> linarith⟩)
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hx))] at hl hu
      exact mem_union.mpr (.inr <| mem_filter.mpr ⟨hi, by constructor <;> linarith⟩)
  have hc : ((S.filter (fun i => ⌊|a - x i|⌋₊ = n)).card : ℝ) ≤ (U.card : ℝ) + V.card :=
    by exact_mod_cast (card_le_card sub).trans (card_union_le U V)
  rw [two_mul]
  exact hc.trans (add_le_add (h (a + n)) (h (a - n - 1)))

theorem tail_sum_le_two (r : ℕ) : ∑ n ∈ range r, 1 / (1 + (n : ℝ)) ^ 2 ≤ 2 := by
  let f := fun n : ℕ => 1 / (1 + (n : ℝ))
  have hterm : ∀ n : ℕ, 1 / (1 + (n : ℝ)) ^ 2 ≤ 2 * (f n - f (n + 1)) := by
    intro n
    dsimp only [f]
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine (sum_le_sum (fun n _ => hterm n)).trans ?_
  rw [← mul_sum, sum_range_sub' f r]
  have h₀ : f 0 = 1 := by simp [f]
  have h₁ : 0 ≤ f r := by unfold f; positivity
  linarith

theorem LocalBound.sum_tail (h : LocalBound S x M) (a : ℝ) :
    ∑ i ∈ S, tailWeight (a - x i) ≤ 4 * M := by
  let shell := fun i => ⌊|a - x i|⌋₊
  let r := S.sup shell + 1
  have hM := h.nonneg
  have hmaps : ∀ i ∈ S, shell i ∈ range r := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := shell) hi))
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ n ∈ range r, 2 * M * (1 / (1 + (n : ℝ)) ^ 2) := by
      refine sum_le_sum fun n _ => ?_
      calc
        _ ≤ ∑ _i ∈ S.filter (fun i => shell i = n), 1 / (1 + (n : ℝ)) ^ 2 := by
          refine sum_le_sum fun i hi => ?_
          have hni : (n : ℝ) ≤ |a - x i| := by
            rw [← (mem_filter.mp hi).2]
            exact Nat.floor_le (abs_nonneg _)
          exact one_div_le_one_div_of_le (by positivity) (by gcongr)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (h.shell a n) (by positivity)
    _ ≤ 4 * M := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (tail_sum_le_two r) (by positivity : 0 ≤ 2 * M)).trans
        (le_of_eq (by ring))

theorem range_localBound (m : ℕ) : LocalBound (range m) (fun i => (i : ℝ)) 2 := by
  intro a
  have hsub : (range m).filter (fun i : ℕ => a ≤ (i : ℝ) ∧ (i : ℝ) ≤ a + 1) ⊆
      (Icc ⌈a⌉₊ (⌈a⌉₊ + 1) : Finset ℕ) := by
    intro i hi
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hi
    refine mem_Icc.mpr ⟨Nat.ceil_le.mpr h₁, ?_⟩
    have : (i : ℝ) ≤ (⌈a⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil a]
    exact_mod_cast this
  have h := card_le_card hsub
  rw [Nat.card_Icc] at h
  exact_mod_cast (show ((range m).filter
    (fun i : ℕ => a ≤ (i : ℝ) ∧ (i : ℝ) ≤ a + 1)).card ≤ 2 by omega)

theorem grid_tail (m : ℕ) : ∑ z ∈ grid m, tailWeight (time z) ≤ 131072 * (m : ℝ) := by
  rw [grid, sum_product]
  calc
    _ ≤ ∑ _k ∈ range m, (131072 : ℝ) := by
      refine sum_le_sum fun k _ => ?_
      calc
        _ ≤ ∑ l ∈ range m, 16384 * tailWeight ((k : ℝ) - l) := by
          refine sum_le_sum fun l _ => ?_
          dsimp only [time, tailWeight]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128), ← mul_div_assoc, mul_one,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [abs_nonneg ((k : ℝ) - l)]
        _ ≤ 131072 := by
          rw [← mul_sum]
          linarith [(range_localBound m).sum_tail (k : ℝ)]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

end Chowla.PrimeTwist.Spectrum
