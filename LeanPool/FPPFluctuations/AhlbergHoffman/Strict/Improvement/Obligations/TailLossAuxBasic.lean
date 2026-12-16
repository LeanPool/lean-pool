/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Pairwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Helpers for `tailLoss`: the translates of `S ℤ²` and lists of cells

The `S²` translates `c + S ℤ²`, `c ∈ [0, S)²`, partition `ℤ²`. A sum over a list of cells splits as
the sum over
the translates of the sums over the sublists in each translate, and a list of cells of one translate
is the image of a
list of indices `k ∈ ℤ²` under `k ↦ c + S k`.
-/

@[expose] public section

open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.TailLossAux

/-- The residues `[0, S) × [0, S)`, which index the translates of `S ℤ²`. -/
def cls (S : ℕ) : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) S ×ˢ Finset.Ico (0 : ℤ) S

theorem card_cls (S : ℕ) : (cls S).card = S * S := by
  simp [cls, Finset.card_product]

/-- The residue of a cell modulo `S`. -/
def res (S : ℕ) (z : ℤ × ℤ) : ℤ × ℤ := (z.1 % (S : ℤ), z.2 % (S : ℤ))

theorem res_mem_cls {S : ℕ} (hS : 0 < S) (z : ℤ × ℤ) : res S z ∈ cls S := by
  have hS' : (0 : ℤ) < S := by exact_mod_cast hS
  simp only [res, cls, Finset.mem_product, Finset.mem_Ico]
  exact ⟨⟨Int.emod_nonneg _ hS'.ne', Int.emod_lt_of_pos _ hS'⟩,
    ⟨Int.emod_nonneg _ hS'.ne', Int.emod_lt_of_pos _ hS'⟩⟩

/-- The sublist of the cells in the translate with residue `c`. -/
def sub (S : ℕ) (c : ℤ × ℤ) (l : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  l.filter fun z => decide (res S z = c)

theorem sub_sublist (S : ℕ) (c : ℤ × ℤ) (l : List (ℤ × ℤ)) : (sub S c l).Sublist l :=
  List.filter_sublist

theorem mem_sub {S : ℕ} {c z : ℤ × ℤ} {l : List (ℤ × ℤ)} (h : z ∈ sub S c l) :
    z ∈ l ∧ res S z = c := by
  simpa [sub] using h

/-- A sum over a list of cells is the sum over the translates of the sums over the sublists. -/
theorem sum_map_split {S : ℕ} (hS : 0 < S) (f : ℤ × ℤ → ℝ≥0∞) (l : List (ℤ × ℤ)) :
    (l.map f).sum = ∑ c ∈ cls S, ((sub S c l).map f).sum := by
  classical
  induction l with
  | nil => simp [sub]
  | cons a l ih =>
    have hcons : ∀ c, ((sub S c (a :: l)).map f).sum =
        (if res S a = c then f a else 0) + ((sub S c l).map f).sum := by
      intro c
      by_cases h : res S a = c
      · simp [sub, h]
      · simp [sub, h]
    simp only [hcons, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [Finset.sum_ite_eq (cls S) (res S a)]
    simp [res_mem_cls hS a, ← ih]

/-- The cell with index `k` in the translate `c + S ℤ²`. -/
def cell (S : ℕ) (c k : ℤ × ℤ) : ℤ × ℤ := (c.1 + (S : ℤ) * k.1, c.2 + (S : ℤ) * k.2)

theorem cell_injective {S : ℕ} (hS : 0 < S) (c : ℤ × ℤ) : Function.Injective (cell S c) := by
  intro k k' h
  have hS' : (S : ℤ) ≠ 0 := by exact_mod_cast hS.ne'
  simp only [cell, Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (mul_left_cancel₀ hS' h.1) (mul_left_cancel₀ hS' h.2)

theorem cell_dvd (S : ℕ) (c k : ℤ × ℤ) :
    (S : ℤ) ∣ (cell S c k).1 - c.1 ∧ (S : ℤ) ∣ (cell S c k).2 - c.2 := by
  simp only [cell, add_sub_cancel_left]
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩

theorem exists_cell_of_res {S : ℕ} {c z : ℤ × ℤ} (h : res S z = c) : ∃ k, cell S c k = z := by
  have e1 : z.1 % (S : ℤ) = c.1 := by simpa [res] using congrArg Prod.fst h
  have e2 : z.2 % (S : ℤ) = c.2 := by simpa [res] using congrArg Prod.snd h
  have h1 : (S : ℤ) ∣ z.1 - c.1 := ⟨z.1 / S, by linarith [Int.mul_ediv_add_emod z.1 (S : ℤ)]⟩
  have h2 : (S : ℤ) ∣ z.2 - c.2 := ⟨z.2 / S, by linarith [Int.mul_ediv_add_emod z.2 (S : ℤ)]⟩
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  exact ⟨(k₁, k₂), Prod.ext (by simp [cell]; omega) (by simp [cell]; omega)⟩

/-- A list of cells of the translate with residue `c` is the image of a list of indices. -/
theorem exists_lift {S : ℕ} {c : ℤ × ℤ} {l : List (ℤ × ℤ)} (h : ∀ z ∈ l, res S z = c) :
    ∃ l' : List (ℤ × ℤ), l'.map (cell S c) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨l', hl'⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨k, hk⟩ := exists_cell_of_res (h a List.mem_cons_self)
    exact ⟨k :: l', by simp [hl', hk]⟩

theorem exists_lift_sub {S : ℕ} (c : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    ∃ l' : List (ℤ × ℤ), l'.map (cell S c) = sub S c l :=
  exists_lift fun _ hz => (mem_sub hz).2

end AhlbergHoffman.Strict.Improvement.TailLossAux
