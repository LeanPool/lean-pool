/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.DyadicRanges

/-! # Intervals bounded by dyadic ranges -/

@[expose] public section

namespace Halving.Forks

open Finset Real

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

theorem straddleR_le_one (p : ℝ) :
    (Finset.univ.filter (fun t : Fin C.m => C.u t ≤ p ∧ p < C.v t)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := C.disj t t' h; linarith [ht.2, ht'.1]
  · have := C.disj t' t h; linarith [ht.1, ht'.2]

end FlagConfig

theorem inDyadicRange_pos {s₀ : ℝ} {i : ℤ} {x : ℝ} :
    inDyadicRange s₀ true i x ↔ s₀ + 2 ^ i ≤ x ∧ x < s₀ + 2 ^ (i + 1) := by
  unfold inDyadicRange
  simp only [ite_true]
  have h0 : (0 : ℝ) < 2 ^ i := by positivity
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [abs_of_pos h1] at h2 h3
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hp : 0 < x - s₀ := by linarith
    refine ⟨hp, ?_, ?_⟩ <;> rw [abs_of_pos hp] <;> linarith

theorem inDyadicRange_neg {s₀ : ℝ} {i : ℤ} {x : ℝ} :
    inDyadicRange s₀ false i x ↔ s₀ - 2 ^ (i + 1) < x ∧ x ≤ s₀ - 2 ^ i := by
  unfold inDyadicRange
  simp only [Bool.false_eq_true, ite_false]
  have h0 : (0 : ℝ) < 2 ^ i := by positivity
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [abs_of_neg h1] at h2 h3
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hp : x - s₀ < 0 := by linarith
    refine ⟨hp, ?_, ?_⟩ <;> rw [abs_of_neg hp] <;> linarith

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

open Classical in
/-- The uniform condition on lemma4 1 interval used in the flag config argument. -/
def Lemma41Itv (act : ℝ → ℝ → ℝ) (b : ℝ) (CL : ℝ → ℕ → ℝ) : Prop :=
  ∀ ξ, 0 < ξ → ∀ b1 : ℕ, ∀ (α β s₀ : ℝ) (W : Finset (Fin C.m)),
    (∀ t ∈ W, α ≤ C.u t ∧ C.v t ≤ β ∧ (C.v t < s₀ ∨ s₀ < C.u t)) →
    (∀ pos i, ((W.image C.u ∪ W.image C.v).filter (fun e => inDyadicRange s₀ pos i e)).card ≤ b1) →
    (W.card : ℝ) * b ≤ CL ξ b1 * (2 * W.card : ℝ) ^ ξ * act α β
end FlagConfig

end Halving.Forks
