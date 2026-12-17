/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Phases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FieldSimp

/-! # From a large sliding average to separated high-correlation blocks -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {P U : Finset ℕ} {Q ε : ℝ} {X h j : ℕ} {f : ℕ → ℕ → ℂ}

theorem norm_score (hf : UnitTest (f x)) :
    ‖score P U j h x (f x)‖ ≤ blockMass P U j h x := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, F, mul_assoc, mul_comm (mark U n),
    abs_mul, ← weight, abs_of_nonneg (weight_nonneg P U j n)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (weight_nonneg ..)) (hf n)).trans
    (mul_le_of_le_one_left (weight_nonneg P U j n) (Law.abs_L n))

/-- The block has a large marked score and at most twice its length in marked mass. -/
def Good (P U : Finset ℕ) (j h : ℕ) (f : ℕ → ℕ → ℂ) (ε : ℝ) (x : ℕ) : Prop :=
  (ε / 4) * h ≤ ‖score P U j h x (f x)‖ ∧ blockMass P U j h x ≤ 2 * h

open scoped Classical in
theorem score_dom {x : ℕ} (hf : UnitTest (f x)) (he : 0 < ε) :
    ‖score P U j h x (f x)‖ ≤
      (ε / 4) * h + (if Good P U j h f ε x then 2 * (h : ℝ) else 0) +
        2 * |blockMass P U j h x - h| := by
  have h₁ : 0 ≤ (ε / 4) * h := by positivity
  have h₂ := abs_nonneg (blockMass P U j h x - h)
  split
  · next hy => linarith only [norm_score (P := P) (U := U) (j := j) (h := h) hf, hy.2, h₁, h₂]
  · next hy =>
    unfold Good at hy
    push Not at hy
    by_cases hsmall : (ε / 4) * h ≤ ‖score P U j h x (f x)‖
    · linarith only [hy hsmall, norm_score (P := P) (U := U) (j := j) (h := h) hf, h₁,
        le_abs_self (blockMass P U j h x - h)]
    · linarith only [le_of_not_ge hsmall, h₂]

open scoped Classical in
theorem good_many (hh : 0 < h) (he : 0 < ε)
    (hf : ∀ x ∈ Ico X (2 * X), UnitTest (f x))
    (hc : ε * X * h ≤ ∑ x ∈ Ico X (2 * X), ‖score P U j h x (f x)‖)
    (hm : (∑ x ∈ Ico X (2 * X), |blockMass P U j h x - h|) ≤ ε * X * h / 8) :
    (ε / 4) * X ≤ (((Ico X (2 * X)).filter (Good P U j h f ε)).card : ℝ) := by
  have hu := hc.trans (sum_le_sum (fun x hx => score_dom (P := P) (U := U) (j := j)
    (h := h) (hf x hx) he))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const,
    sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.card_Ico, show 2 * X - X=X by omega] at hu
  rw [← mul_sum] at hu
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hh)
  linarith only [hu, hm]

theorem residue_sep {x y k : ℕ} (hne : x ≠ y) (he : x % k = y % k) :
    x + k ≤ y ∨ y + k ≤ x := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp he)
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp he.symm)
    omega

theorem separate (hh : 0 < h) {S : Finset ℕ} (hs : S ⊆ Ico X (2 * X))
    (hc : ε * X ≤ S.card) :
    ∃ V ⊆ S, ε * height X h ≤ V.card ∧ Blocks X h (fun x : V => x.val) := by
  have hh' : 0 < 100 * h := Nat.mul_pos (by decide) hh
  have hm : ∀ x ∈ S, x % (100 * h) ∈ range (100 * h) := fun _ _ =>
    mem_range.mpr (Nat.mod_lt _ hh')
  have h₁ : (range (100 * h)).card • (ε * height X h) ≤ (S.card : ℝ) := by
    rw [card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, height, position]
    apply le_trans _ hc
    exact le_of_eq (by field_simp)
  obtain ⟨r, _, hr⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm
    (nonempty_range_iff.mpr hh'.ne') h₁
  refine ⟨S.filter (fun x => x % (100 * h) = r), filter_subset _ _, hr, ?_, ?_⟩
  · exact fun x => mem_Ico.mp (hs (mem_filter.mp x.property).1)
  · intro x y hne
    exact residue_sep (Subtype.val_injective.ne hne)
      ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm)

theorem select_blocks (hh : 0 < h) (he : 0 < ε)
    (hf : ∀ x ∈ Ico X (2 * X), UnitTest (f x))
    (hc : ε * X * h ≤ ∑ x ∈ Ico X (2 * X), ‖score P U j h x (f x)‖)
    (hm : (∑ x ∈ Ico X (2 * X), |blockMass P U j h x - h|) ≤ ε * X * h / 8) :
    ∃ V ⊆ Ico X (2 * X), (ε / 4) * height X h ≤ V.card ∧
      Blocks X h (fun x : V => x.val) ∧ ∀ x ∈ V, Good P U j h f ε x := by
  classical
  obtain ⟨V, hV, hb, hz⟩ := separate hh (filter_subset _ _) (good_many hh he hf hc hm)
  exact ⟨V, hV.trans (filter_subset _ _), hb, hz, fun _ hx => (mem_filter.mp (hV hx)).2⟩

end Chowla.MarkedGraph
