/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Rectangles.Prob

/-! # Recursive rules and histories of rectangles -/

@[expose] public section

namespace Halving
namespace Rectangles

open Finset

/--
The recursion rule data used by `Rectangles`, carrying `cell`, `parent`, `cell_parent`,
`newRec`.
-/
structure RecRule (X Y C R : Type*) where
  /-- The cell component of `RecRule`, of type `ℕ → Y → C`. -/
  cell : ℕ → Y → C
  /-- The parent component of `RecRule`, of type `ℕ → C → C`. -/
  parent : ℕ → C → C
  cell_parent : ∀ l s, cell l s = parent l (cell (l + 1) s)
  /-- The new recursion component of `RecRule`, of type `ℕ → C × List R → X → C → R`. -/
  newRec : ℕ → C × List R → X → C → R

namespace RecRule

variable {X Y C R : Type*} (ρ : RecRule X Y C R)

/-- The recs data in the recursion rule construction. -/
def recs : ℕ → X → Y → List R
  | 0, _, _ => []
  | l + 1, p, s => recs l p s ++ [ρ.newRec l (ρ.cell l s, recs l p s) p (ρ.cell (l + 1) s)]

/-- The hist given by `(ρ.cell l s, ρ.recs l p s)`. -/
def hist (l : ℕ) (p : X) (s : Y) : C × List R := (ρ.cell l s, ρ.recs l p s)

/-- The recursion data in the recursion rule construction. -/
def Rec : ℕ → X → C → List R
  | 0, _, _ => []
  | l + 1, p, c => Rec l p (ρ.parent l c) ++
      [ρ.newRec l (ρ.parent l c, Rec l p (ρ.parent l c)) p c]
theorem recs_eq (l : ℕ) (p : X) (s : Y) : ρ.recs l p s = ρ.Rec l p (ρ.cell l s) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [recs, Rec, ih, ← ρ.cell_parent l s]

/-- The label set given by `{p' | ρ.Rec l p' c = ρ.Rec l p c}`. -/
def labelSet (l : ℕ) (p : X) (c : C) : Set X := {p' | ρ.Rec l p' c = ρ.Rec l p c}

theorem hist_eq_iff (l : ℕ) (p p' : X) (s s' : Y) :
    ρ.hist l p' s' = ρ.hist l p s ↔
      (s' ∈ {t | ρ.cell l t = ρ.cell l s} ∧ p' ∈ ρ.labelSet l p (ρ.cell l s)) := by
  unfold hist labelSet
  simp only [Prod.mk.injEq, ρ.recs_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rwa [h1] at h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h1]; exact h2⟩
end RecRule

section Scales

variable (δK : ℝ) (R : ℕ)

variable {δK R}

theorem Dh_pos (hδK : 0 < δK) (h : ℕ) : 0 < Dh δK h := div_pos hδK (by positivity)

theorem Zsc_eq (hδK : 0 < δK) : Zsc δK R = (2 ^ R - 1) / δK := by
  unfold Zsc Dh
  have : ∀ h ∈ range R, 1 / (δK / 2 ^ h) = (2 : ℝ) ^ h / δK := by
    intro h _; field_simp
  rw [sum_congr rfl this, ← sum_div]
  congr 1
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

theorem Zsc_pos (hδK : 0 < δK) (hR : 1 ≤ R) : 0 < Zsc δK R := by
  rw [Zsc_eq hδK]
  apply div_pos _ hδK
  have : (2 : ℝ) ≤ 2 ^ R := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) hR
  linarith

theorem sum_prD (hδK : 0 < δK) (hR : 1 ≤ R) : ∑ h ∈ range R, prD δK R h = 1 := by
  unfold prD
  have hZ := Zsc_pos hδK hR
  have : ∀ h ∈ range R, 1 / (Zsc δK R * Dh δK h) = (1 / Dh δK h) / Zsc δK R := by
    intro h _
    have := Dh_pos hδK h
    field_simp
  rw [sum_congr rfl this, ← sum_div]
  exact div_self hZ.ne'

theorem prD_pos (hδK : 0 < δK) (hR : 1 ≤ R) (h : ℕ) : 0 < prD δK R h :=
  div_pos one_pos (mul_pos (Zsc_pos hδK hR) (Dh_pos hδK h))

theorem expect_D (hδK : 0 < δK) (hR : 1 ≤ R) :
    ∑ h ∈ range R, prD δK R h * Dh δK h = Dbar δK R := by
  unfold prD Dbar
  have hZ := Zsc_pos hδK hR
  have : ∀ h ∈ range R, 1 / (Zsc δK R * Dh δK h) * Dh δK h = 1 / Zsc δK R := by
    intro h _
    have := Dh_pos hδK h
    field_simp
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  ring

theorem Dh_le (hδK : 0 < δK) (h : ℕ) : Dh δK h ≤ δK := by
  unfold Dh
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  nlinarith

end Scales

end Rectangles
end Halving
