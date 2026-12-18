/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.PolyStatement

/-! # A common polynomial denominator and a logarithmic approximation -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]}
  {P : Finset ℕ} {k b : ℕ} {S V : Finset α} {Y h T M M' L : ℝ}

/-- Approximation on a window by a constant, a rational polynomial and a logarithmic term. -/
def Approx (p : ℝ[X]) (k b : ℕ) (z h T K : ℝ) : Prop :=
  ∃ (c : ℝ) (R : ℤ[X]), R.natDegree ≤ k ∧
    ∀ t : ℝ, |t - z| ≤ h →
      |p.eval t - (c + (integerPart R).eval t / b + T * Real.log (t / z))| ≤ K

/-- The input L bounds the edge error. M measures the accumulated losses. -/
def Result (E : Edges α) (x : α → ℝ) (f : α → ℝ[X]) (P : Finset ℕ)
    (k : ℕ) (Y h L M : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (T : ℝ), Y * (P.card : ℝ) ^ 2 / M ≤ countEdges E S S ∧
    0 < b ∧ (b : ℝ) ≤ M ∧ |T| ≤ M * L * Y ^ (k + 1) ∧
    ∀ a ∈ S, Approx (f a) k b (h * x a) h T (M * L)

theorem Result.mono (hr : Result E x f P k Y h L M) (hy : 0 < Y)
    (hl : 0 < L) (hm : 0 < M) (hle : M ≤ M') : Result E x f P k Y h L M' := by
  obtain ⟨S, b, T, hc, hb, hb', ht, hf⟩ := hr
  refine ⟨S, b, T, (div_le_div_of_nonneg_left (by positivity) hm hle).trans hc, hb,
    hb'.trans hle, ht.trans ?_, ?_⟩
  · gcongr
  intro a ha
  obtain ⟨c, R, hR, h⟩ := hf a ha
  exact ⟨c, R, hR, fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_right hle hl.le)⟩

theorem count_induced [DecidableEq α] (E : Edges α) (S V : Finset α) :
    countEdges (induced E S) V V = countEdges E (V ∩ S) (V ∩ S) := by
  have hx : V ∩ S = V.filter fun z => z ∈ S := by ext z; simp
  rw [countEdges, countEdges, hx]
  congr 1
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ S
  · rw [sum_filter, ite_eq_left h]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ S <;> simp [induced, h, hy]
  simp [induced, h]

theorem count_mono {S' V' : Finset α} (E : Edges α) (hs : S ⊆ S') (hv : V ⊆ V') :
    countEdges E S V ≤ countEdges E S' V' := by
  unfold countEdges
  apply Nat.cast_le.mpr
  exact (sum_le_sum (fun x _ => sum_le_sum_of_subset hv)).trans
    (sum_le_sum_of_subset hs)

theorem next_density [Fintype α] [DecidableEq α]
    (hsize : (Fintype.card α : ℝ) ≤ 2 * Y) (hm : 0 < M)
    (hedge : Y * (P.card : ℝ) ^ 2 / M ≤ countEdges E S S) :
    (1 / (2 * M)) * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤
      countEdges (induced E S) univ univ := by
  rw [count_induced, univ_inter]
  apply le_trans _ hedge
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 1 / (2 * M)))
    (sq_nonneg _)).trans (le_of_eq (by field_simp))

end Poly
end
end Chowla.Lift
