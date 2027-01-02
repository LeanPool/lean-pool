/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Final.Conic
public import Mathlib.Data.Set.Card

/-!
# Counting points with prescribed squared coordinates
-/

@[expose] public section

noncomputable section
namespace Conic
/-- Vectors whose coordinate squares are `x`, `y` and `z`, respectively. -/
def fibre (x y z : ℝ) : Set (Fin 3 → ℝ) :=
  {v | v 0 ^ 2 = x ∧ v 1 ^ 2 = y ∧ v 2 ^ 2 = z}

/-- Real square roots of `x`, with both signs allowed. -/
def signs (x : ℝ) : Set ℝ := {t | t ^ 2 = x}

theorem signs_zero : (signs 0).ncard = 1 := by
  have : signs 0 = {0} := by ext t; simp [signs]
  rw [this, Set.ncard_singleton]

theorem signs_pos {x : ℝ} (h : 0 < x) : (signs x).ncard = 2 := by
  have : signs x = {√x, -√x} := by
    ext t
    change t ^ 2 = x ↔ t = √x ∨ t = -√x
    simpa only [Real.sq_sqrt h.le] using (sq_eq_sq_iff_eq_or_eq_neg (a := t) (b := √x))
  rw [this, Set.ncard_pair (by linarith [Real.sqrt_pos.mpr h])]

theorem fibre_card (x y z : ℝ) : (fibre x y z).ncard =
    (signs x).ncard * ((signs y).ncard * (signs z).ncard) := by
  rw [← Set.ncard_prod, ← Set.ncard_prod]
  refine Set.ncard_congr (fun v _ => (v 0, v 1, v 2)) (fun v hv => hv) ?_ ?_
  · intro u v _ _ he
    simp only [Prod.mk.injEq] at he
    funext i
    fin_cases i
    · exact he.1
    · exact he.2.1
    · exact he.2.2
  · rintro ⟨i, j, k⟩ h
    exact ⟨![i, j, k], h, rfl⟩

theorem fourteen_fibres {r s x y z : ℝ} (hr : 0 < r) (hs : 0 < s) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) :
    (fibre 0 0 1 ∪ (fibre 0 r s ∪ fibre x y z)).ncard = 14 := by
  have h₁ : (fibre 0 0 1).ncard = 2 := by
    rw [fibre_card, signs_zero, signs_pos zero_lt_one]
  have h₂ : (fibre 0 r s).ncard = 4 := by
    rw [fibre_card, signs_zero, signs_pos hr, signs_pos hs]
  have h₃ : (fibre x y z).ncard = 8 := by
    rw [fibre_card, signs_pos hx, signs_pos hy, signs_pos hz]
  have d₂ : Disjoint (fibre 0 r s) (fibre x y z) :=
    Set.disjoint_left.mpr fun _ hv hw => hx.ne (hv.1.symm.trans hw.1)
  have d₁ : Disjoint (fibre 0 0 1) (fibre 0 r s ∪ fibre x y z) := by
    refine Set.disjoint_left.mpr ?_
    rintro v hv (hw|hw)
    · exact hr.ne (hv.2.1.symm.trans hw.2.1)
    · exact hx.ne (hv.1.symm.trans hw.1)
  have f₁ := Set.finite_of_ncard_ne_zero (show (fibre 0 0 1).ncard ≠ 0 by omega)
  have f₂ := Set.finite_of_ncard_ne_zero (show (fibre 0 r s).ncard ≠ 0 by omega)
  have f₃ := Set.finite_of_ncard_ne_zero (show (fibre x y z).ncard ≠ 0 by omega)
  rw [Set.ncard_union_eq d₁ f₁ (f₂.union f₃), Set.ncard_union_eq d₂ f₂ f₃, h₁, h₂, h₃]
end Conic
end
