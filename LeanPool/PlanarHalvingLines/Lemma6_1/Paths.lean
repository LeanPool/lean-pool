/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.LowerBound.Lemma6_1
public import LeanPool.PlanarHalvingLines.Rectangles.Grid

/-! # Binary addresses and sibling relations of paths -/

@[expose] public section

noncomputable section

namespace Halving
namespace Lemma61

open Finset

section Bits

variable {X : Type*}

/--
The bits given by `(decide ((cell (j + 1) x).1 % 2 = 1), decide ((cell (j + 1) x).2 % 2 =
1))`.
-/
def bits (cell : ℕ → X → ℤ × ℤ) (x : X) (j : ℕ) : Bool × Bool :=
  (decide ((cell (j + 1) x).1 % 2 = 1), decide ((cell (j + 1) x).2 % 2 = 1))

/--
The uniform condition `∀ j x, (cell (j + 1) x).1 / 2 = (cell j x).1 ∧ (cell (j + 1) x).2 / 2
= (cell j x).2`.
-/
def Halves (cell : ℕ → X → ℤ × ℤ) : Prop :=
  ∀ j x, (cell (j + 1) x).1 / 2 = (cell j x).1 ∧ (cell (j + 1) x).2 / 2 = (cell j x).2

theorem int_eq_of_parity {a b : ℤ} (h1 : decide (a % 2 = 1) = decide (b % 2 = 1))
    (h2 : a / 2 = b / 2) : a = b := by
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb] at h1 <;> omega
theorem pre_bits_eq_iff (cell : ℕ → X → ℤ × ℤ) (h0 : ∀ x y, cell 0 x = cell 0 y)
    (hh : Halves cell) :
    ∀ (k : ℕ) (x y : X), LowerBound.pre (bits cell) y k = LowerBound.pre (bits cell) x k ↔
      cell k y = cell k x := by
  intro k
  induction k with
  | zero =>
    intro x y
    simp only [LowerBound.pre, true_iff]
    exact h0 y x
  | succ k ih =>
    intro x y
    rw [LowerBound.pre_succ, LowerBound.pre_succ]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
      have hk := (ih x y).1 h1
      have hb : bits cell y k = bits cell x k := List.singleton_inj.1 h2
      simp only [bits, Prod.mk.injEq] at hb
      obtain ⟨a1, a2⟩ := hh k y
      obtain ⟨b1, b2⟩ := hh k x
      rw [hk] at a1 a2
      exact Prod.ext (int_eq_of_parity hb.1 (a1.trans b1.symm))
        (int_eq_of_parity hb.2 (a2.trans b2.symm))
    · intro h
      have hk : cell k y = cell k x := by
        obtain ⟨a1, a2⟩ := hh k y
        obtain ⟨b1, b2⟩ := hh k x
        exact Prod.ext (by rw [← a1, ← b1, h]) (by rw [← a2, ← b2, h])
      rw [(ih x y).2 hk]
      simp only [bits, h]

theorem sibling (cell : ℕ → X → ℤ × ℤ) (h0 : ∀ x y, cell 0 x = cell 0 y) (hh : Halves cell)
    {x y : X} {j : ℕ}
    (h : LowerBound.pre (bits cell) y (j + 1) =
      LowerBound.pre (bits cell) x j ++ [((bits cell x j).1, !(bits cell x j).2)]) :
    cell j y = cell j x ∧ (cell (j + 1) y).1 = (cell (j + 1) x).1 ∧
      (cell (j + 1) y).2 ≠ (cell (j + 1) x).2 ∧ (cell (j + 1) y).2 / 2 = (cell j x).2 ∧
      (cell (j + 1) x).2 / 2 = (cell j x).2 := by
  rw [LowerBound.pre_succ] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  have hj := (pre_bits_eq_iff cell h0 hh j x y).1 h1
  have hb : bits cell y j = ((bits cell x j).1, !(bits cell x j).2) := List.singleton_inj.1 h2
  simp only [bits, Prod.mk.injEq] at hb
  obtain ⟨a1, a2⟩ := hh j y
  obtain ⟨b1, b2⟩ := hh j x
  rw [hj] at a1 a2
  refine ⟨hj, int_eq_of_parity hb.1 (a1.trans b1.symm), ?_, a2, b2⟩
  intro he
  rw [he] at hb
  have := hb.2
  cases hd : decide ((cell (j + 1) x).2 % 2 = 1) <;> rw [hd] at this <;> simp at this

variable [Fintype X] [DecidableEq X]

theorem cyl_eq (T : Rectangles.Tree X (ℤ × ℤ)) (hh : Halves T.cell) (k : ℕ) (x : X) :
    LowerBound.cyl (bits T.cell) T.σ (LowerBound.pre (bits T.cell) x k) = T.mass k x := by
  unfold LowerBound.cyl Rectangles.Tree.mass Rectangles.Tree.node
  rw [LowerBound.pre_length]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext y
  simp only [mem_filter, mem_univ, true_and]
  exact pre_bits_eq_iff T.cell T.root hh k x y

theorem cylH_eq (T : Rectangles.Tree X (ℤ × ℤ)) (hh : Halves T.cell) (j : ℕ) (x : X) :
    LowerBound.cylH (bits T.cell) T.σ (LowerBound.pre (bits T.cell) x j) (bits T.cell x j).1 =
      ∑ y ∈ univ.filter (fun y => T.cell j y = T.cell j x ∧
        (T.cell (j + 1) y).1 = (T.cell (j + 1) x).1), T.σ y := by
  unfold LowerBound.cylH
  rw [LowerBound.pre_length]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext y
  simp only [mem_filter, mem_univ, true_and]
  rw [pre_bits_eq_iff T.cell T.root hh j x y]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, int_eq_of_parity h2 ?_⟩
    rw [(hh j y).1, (hh j x).1, h1]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp only [bits, h2]

theorem uH_eq (T : Rectangles.Tree X (ℤ × ℤ)) (hh : Halves T.cell) (j : ℕ) (x : X) :
    LowerBound.uH (bits T.cell) T.σ x j =
      -Real.logb 2 ((∑ y ∈ univ.filter (fun y => T.cell j y = T.cell j x ∧
        (T.cell (j + 1) y).1 = (T.cell (j + 1) x).1), T.σ y) / T.mass j x) := by
  unfold LowerBound.uH
  rw [cylH_eq T hh, cyl_eq T hh]

theorem infoQ_eq (T : Rectangles.Tree X (ℤ × ℤ)) (hh : Halves T.cell) (j : ℕ) (x : X) :
    LowerBound.infoQ (bits T.cell) T.σ x j = -Real.logb 2 (T.mass (j + 1) x / T.mass j x) := by
  unfold LowerBound.infoQ
  rw [cyl_eq T hh, cyl_eq T hh]
theorem Mleaf_eq (T : Rectangles.Tree X (ℤ × ℤ)) (hh : Halves T.cell) (τ : X → ℕ) (x : X) :
    LowerBound.Mleaf (bits T.cell) T.σ τ x = -Real.logb 2 (T.mass (τ x) x) := by
  unfold LowerBound.Mleaf
  rw [cyl_eq T hh]

theorem leafLevel_stop (T : Rectangles.Tree X (ℤ × ℤ)) (hh : Halves T.cell) (D : ℝ) (x y : X)
    (h : LowerBound.pre (bits T.cell) y (T.leafLevel D x) =
        LowerBound.pre (bits T.cell) x (T.leafLevel D x)) :
    T.leafLevel D y = T.leafLevel D x :=
  Rectangles.Tree.leafLevel_eq_of_mem (Rectangles.Tree.mem_node.2
    ((pre_bits_eq_iff T.cell T.root hh _ x y).1 h))

end Bits

theorem dyadicCell_half (s ox oy wx wy : ℝ) (j : ℕ) (p : ℝ × ℝ) :
    (Rectangles.dyadicCell s ox oy wx wy (j + 1) p).1 / 2 =
        (Rectangles.dyadicCell s ox oy wx wy j p).1 ∧
      (Rectangles.dyadicCell s ox oy wx wy (j + 1) p).2 / 2 =
          (Rectangles.dyadicCell s ox oy wx wy j p).2 := by
  have e : ∀ (u w : ℝ), ⌊(2 : ℝ) ^ j * u / w⌋ = ⌊(2 : ℝ) ^ (j + 1) * u / w⌋ / 2 := by
    intro u w
    rw [mul_div_assoc, mul_div_assoc]
    exact Rectangles.floor_half _ j
  unfold Rectangles.dyadicCell
  exact ⟨(e _ _).symm, (e _ _).symm⟩

theorem dyadicCell_le (s ox oy wx wy : ℝ) {j k : ℕ} (hjk : j ≤ k) (p q : ℝ × ℝ)
    (h : Rectangles.dyadicCell s ox oy wx wy k p = Rectangles.dyadicCell s ox oy wx wy k q) :
    Rectangles.dyadicCell s ox oy wx wy j p = Rectangles.dyadicCell s ox oy wx wy j q := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih (Rectangles.dyadicCell_nest s ox oy wx wy k p q h)

end Lemma61
end Halving
