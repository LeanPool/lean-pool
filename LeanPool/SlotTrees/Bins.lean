/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Ring.RingNF

/-!
# Ordinary one-dimensional bin packing and its two configuration LPs

A common integer denominator C describes the rational sizes w i / C.
Each physical item has unit demand. We index an LP solution by any finite
type of columns (duplicate columns amount to splitting a variable).
The LP uses equality constraints; see ExactCover.lean for equivalence
with the covering formulation.
-/
@[expose] public section

namespace SlotTree
namespace Bins
open Finset
noncomputable section

variable {I B : Type} [Fintype I] [Fintype B] {w v : I → ℕ} {C : ℕ}

open scoped Classical in
/-- Whether configurations use each physical item at most once or permit repeated copies. -/
inductive Model
  | BP
  | CS

open scoped Classical in
/-- A pattern fits the capacity and respects the chosen bound on item multiplicities. -/
def Allowed (M : Model) (C : ℕ) (w : I → ℕ) (p : I → ℕ) :=
  (∑ i, p i * w i) ≤ C ∧ (M = .BP → ∀ i, p i ≤ 1)

open scoped Classical in
/-- The objective values of nonnegative weighted patterns meeting each unit demand exactly. -/
def Costs (M : Model) (C : ℕ) (w : I → ℕ) : Set ℝ :=
  {z | ∃ (B : Type) (_ : Fintype B) (p : B → I → ℕ) (x : B → ℝ),
    (∀ b, Allowed M C w (p b)) ∧ (∀ b, 0 ≤ x b) ∧
    (∀ i, ∑ b, x b * (p b i : ℝ) = 1) ∧ ∑ b, x b = z}

open scoped Classical in
/-- No restriction on bin contents apart from the sum of the sizes. -/
def Fits (C : ℕ) (w : I → ℕ) (f : I → B) :=
  ∀ b, (∑ i, if f i = b then w i else 0) ≤ C

open scoped Classical in
/-- An assignment of all labelled items to the given number of capacity-constrained bins. -/
def Packs (C : ℕ) (w : I → ℕ) (b : ℕ) := ∃ f : I → Fin b, Fits C w f

open scoped Classical in
/-- Every size lies strictly between one quarter and one half of the capacity. -/
def TwoThree (C : ℕ) (w : I → ℕ) := ∀ i, C < 4 * w i ∧ 2 * w i < C

open scoped Classical in
theorem at_most_three (range : TwoThree C w) {p : I → ℕ}
    (h : (∑ i, p i * w i) ≤ C) : (∑ i, p i) ≤ 3 := by
  have hh : (C + 1) * (∑ i, p i) ≤ 4 * (∑ i, p i * w i) := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro i _
    exact (Nat.mul_le_mul_right (p i) (show C + 1 ≤ 4 * w i from (range i).1)).trans_eq
      (by ring)
  by_contra! h'
  have := Nat.mul_le_mul_left (C + 1) (show 4 ≤ ∑ i, p i from h')
  omega

open scoped Classical in
theorem lp_lower (range : TwoThree C w) {M : Model} {z : ℝ} (hz : z ∈ Costs M C w) :
    (Fintype.card I : ℝ) / 3 ≤ z := by
  obtain ⟨B, hB, p, x, hp, hx, hs, rfl⟩ := hz
  have h := sum_congr (s₁ := univ) rfl (fun i _ => hs i)
  rw [sum_comm (f := fun i b => x b * (p b i : ℝ))] at h
  have h' : (∑ b, ∑ i, x b * (p b i : ℝ)) ≤ ∑ b, x b * 3 := by
    apply sum_le_sum
    intro b _
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hx b)
    exact_mod_cast at_most_three range (hp b).1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [← sum_mul] at h'
  linarith

open scoped Classical in
/-- A BP fractional solution of cost n/3 is also optimal with repetitions. -/
def Full (C : ℕ) (w : I → ℕ) := (Fintype.card I : ℝ) / 3 ∈ Costs .BP C w

open scoped Classical in
theorem Full.optimal (hw : Full C w) (range : TwoThree C w) (M : Model) :
    IsLeast (Costs M C w) ((Fintype.card I : ℝ) / 3) := by
  refine ⟨?_, fun _ hz => lp_lower range hz⟩
  obtain ⟨B, hB, p, x, hp, hx, hs, hc⟩ := hw
  exact ⟨B, hB, p, x, fun b => ⟨(hp b).1, fun _ => (hp b).2 rfl⟩, hx, hs, hc⟩

open scoped Classical in
omit [Fintype B] in
theorem Fits.mono {f : I → B} (h : Fits C w f) (small : ∀ i, v i ≤ w i) :
    Fits C v f := by
  intro b
  apply le_trans _ (h b)
  apply sum_le_sum
  intro i _
  split <;> simp [small]

open scoped Classical in
theorem Full.mono (h : Full C w) (small : ∀ i, v i ≤ w i) : Full C v := by
  obtain ⟨B, hB, p, x, hp, hx, hs, hc⟩ := h
  exact ⟨B, hB, p, x, fun b => ⟨(sum_le_sum fun i _ =>
    Nat.mul_le_mul_left (p b i) (small i)).trans (hp b).1, (hp b).2⟩, hx, hs, hc⟩

end
end Bins
end SlotTree
