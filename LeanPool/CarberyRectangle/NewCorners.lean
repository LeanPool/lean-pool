/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.Tower
public import Mathlib.Tactic.Ring

/-!
# The revised four - corners argument

The input describes the selected digit words. Equal differences across the
two rows identify the two bottom labels by their padded reserved words.
Cancellation in the corresponding field puts the two sums in a common
cylinder. Its disjointness identifies that field with the largest one.
-/

@[expose] public section

namespace Carbery

/-- Properties of the digit selection used in the area estimate. The prefix
cylinders are disjoint, and at every level the top block is `(1, 0,…, 0)`. -/
structure GridSelection (n s : ℕ) (L : Type*) where
  /-- The field height assigned to each selected label. -/
  level : L → ℕ
  /-- The allowed digit words in the field indexed by the label. -/
  X : L → (Fin (2 ^ n) → ZMod 3) → Prop
  level_inj : Function.Injective level
  s_le : ∀ l, s ≤ 2 ^ level l
  level_le : ∀ l, level l ≤ n
  high : ∀ {l x}, X l x → ∀ i, 2 ^ level l - s + 1 ≤ i.val → x i = 0
  one : ∀ {l x}, X l x → ∀ i, i.val = 2 ^ level l - s → x i = 1
  parallel_tags : ∀ {k i j x y z u}, level i ≤ level k → level j ≤ level k →
    X k x → X k y → X i z → X j u → x - y = z - u → i = j
  cylinder_disjoint : ∀ {i j x y}, level j ≤ level i → X i x → X j y →
    (∀ a, a.val < 2 ^ level j → x a = y a) → i = j

namespace GridSelection

variable {n s : ℕ} {L : Type*} (D : GridSelection n s L) {T : DigitTower n}

/-- The incidence equation and the selection of the field of its residual. -/
def MarkedAt (T : DigitTower n) (k : L) (p q : T.F × T.F) : Prop :=
  D.X k (T.digits (p.1 + q.1)) ∧ p.2 + q.2 - p.1 * q.1 ∈ T.V (D.level k)

/-- Marked cells in the matrix of the manuscript. -/
def Marked (T : DigitTower n) (p q : T.F × T.F) : Prop := ∃ k, D.MarkedAt T k p q

private theorem X_mem (hs : 0 < s) {k : L} {x : T.F} (hx : D.X k (T.digits x)) :
    x ∈ T.K (D.level k) := by
  apply (T.mem_K _ _).2
  intro j hj
  exact D.high hx j (by have := D.s_le k; omega)

private theorem markedAt_swap {k : L} {p q : T.F × T.F} (h : D.MarkedAt T k p q) :
    D.MarkedAt T k q p := by
  simpa [MarkedAt, add_comm, mul_comm] using h

/-- The first coordinates of the rows agree above the beginning of the top
block. Both columns agree in their first coordinate and on a prefix of their
second coordinate. -/
def OrientedBlock (T : DigitTower n) (k : L) (p p' q q' : T.F × T.F) : Prop :=
  (∀ j, 2 ^ D.level k - s + 1 ≤ j.val → T.digits p.1 j = T.digits p'.1 j) ∧
    q.1 = q'.1 ∧ q'.2 - q.2 ∈ T.V (D.level k)

private theorem oriented_reverse_rows {k : L} {p p' q q' : T.F × T.F}
    (h : D.OrientedBlock T k p p' q q') : D.OrientedBlock T k p' p q q' :=
  ⟨fun j hj ↦ (h.1 j hj).symm, h.2⟩

private theorem oriented_reverse_columns {k : L} {p p' q q' : T.F × T.F}
    (h : D.OrientedBlock T k p p' q q') : D.OrientedBlock T k p p' q' q :=
  ⟨h.1, h.2.1.symm, by simpa only [neg_sub] using (T.V _).neg_mem h.2.2⟩

/-- Either of the two possible orientations of the block bounds. -/
def Blocks (T : DigitTower n) (p p' q q' : T.F × T.F) : Prop :=
  ∃ k, D.OrientedBlock T k p p' q q' ∨ D.OrientedBlock T k q q' p p'

private theorem blocks_reverse_rows {p p' q q' : T.F × T.F} (h : D.Blocks T p p' q q') :
    D.Blocks T p' p q q' := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨k, Or.inl (D.oriented_reverse_rows h)⟩
  · exact ⟨k, Or.inr (D.oriented_reverse_columns h)⟩

private theorem blocks_reverse_columns {p p' q q' : T.F × T.F} (h : D.Blocks T p p' q q') :
    D.Blocks T p p' q' q := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨k, Or.inl (D.oriented_reverse_columns h)⟩
  · exact ⟨k, Or.inr (D.oriented_reverse_rows h)⟩

/-- After arranging two entries from the largest field in the first row, the
first coordinates of two row labels or of two column labels coincide. -/
private theorem equal_coordinate_of_row (hs : 0 < s) {k i j : L} {p p' q q' : T.F × T.F}
    (hi : D.level i ≤ D.level k) (hj : D.level j ≤ D.level k)
    (h00 : D.MarkedAt T k p q) (h01 : D.MarkedAt T k p q')
    (h10 : D.MarkedAt T i p' q) (h11 : D.MarkedAt T j p' q') :
    p.1 = p'.1 ∨ q.1 = q'.1 := by
  by_cases hc : q.1 = q'.1
  · exact Or.inr hc
  left
  let h : T.F := q'.1 - q.1
  have hn : h ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  have hji := D.parallel_tags hj hi h01.1 h00.1 h11.1 h10.1 (by
    rw [← map_sub, ← map_sub, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub])
  subst j
  have hhK : h ∈ T.K (D.level i) := by
    simpa only [add_sub_add_left_eq_sub] using
      (T.K (D.level i)).sub_mem (D.X_mem (T := T) hs h11.1) (D.X_mem (T := T) hs h10.1)
  have eprod :
      (p'.1 - p.1) * h =
        ((p'.2 + q.2 - p'.1 * q.1) - (p'.2 + q'.2 - p'.1 * q'.1)) -
        ((p.2 + q.2 - p.1 * q.1) - (p.2 + q'.2 - p.1 * q'.1)) := by
    dsimp [h]
    ring
  have hprod : (p'.1 - p.1) * h ∈ T.V (D.level i) := by
    rw [eprod]
    exact (T.V (D.level i)).sub_mem ((T.V (D.level i)).sub_mem h10.2 h11.2)
      (T.V_anti hi ((T.V (D.level k)).sub_mem h00.2 h01.2))
  have hv := T.mul_mem_V ((T.K (D.level i)).inv_mem hhK) hprod
  rw [mul_comm h⁻¹] at hv
  rw [mul_assoc, mul_inv_cancel₀ hn, mul_one] at hv
  have hik := D.cylinder_disjoint hi h00.1 h10.1 (by
    intro a ha
    have e := (T.mem_V _ _).1 hv a ha
    simp only [map_sub, Pi.sub_apply, sub_eq_zero] at e
    simp only [map_add, Pi.add_apply, e])
  subst i
  have hd : p'.1 - p.1 ∈ T.K (D.level k) := by
    simpa only [add_sub_add_right_eq_sub] using
      (T.K (D.level k)).sub_mem (D.X_mem (T := T) hs h10.1) (D.X_mem (T := T) hs h00.1)
  exact (sub_eq_zero.mp (T.eq_zero_of_mem hd hv)).symm


private theorem max_neighbor (hs : 0 < s) {k i j l : L} {p p' q q' : T.F × T.F}
    (hi : D.level i ≤ D.level k) (hj : D.level j ≤ D.level k) (hl : D.level l ≤ D.level k)
    (h00 : D.MarkedAt T k p q) (h01 : D.MarkedAt T i p q')
    (h10 : D.MarkedAt T j p' q) (h11 : D.MarkedAt T l p' q') :
    i = k ∨ j = k := by
  let a : Fin (2 ^ n) := ⟨2 ^ D.level k - s, by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (D.level_le k)
    have := D.s_le k
    omega⟩
  have hlt {b : L} {x} (hb : D.level b ≤ D.level k) (hne : b ≠ k) (hx : D.X b x) : x a = 0 := by
    apply D.high hx
    have hsK := D.s_le k
    have e := (pow_right_strictMono₀ (by norm_num : (1 : ℕ) < 2))
      (lt_of_le_of_ne hb (fun e ↦ hne (D.level_inj e)))
    change 2 ^ D.level b < 2 ^ D.level k at e
    have := D.s_le b
    dsimp [a]
    omega
  by_contra! h
  have e := congrArg (fun x ↦ T.digits x a) (show
    (p.1 + q.1) + (p'.1 + q'.1) = (p.1 + q'.1) + (p'.1 + q.1) by ring)
  change T.digits ((p.1 + q.1) + (p'.1 + q'.1)) a = T.digits ((p.1 + q'.1) + (p'.1 + q.1)) a at e
  rw [map_add T.digits (p.1 + q.1), map_add T.digits (p.1 + q'.1)] at e
  simp only [Pi.add_apply, D.one h00.1 a rfl, hlt hi h.1 h01.1, hlt hj h.2 h10.1, zero_add] at e
  by_cases he : l = k
  · subst l
    rw [D.one h11.1 a rfl] at e
    exact (by decide : (1 : ZMod 3) + 1 ≠ 0) e
  · rw [hlt hl he h11.1, add_zero] at e
    exact one_ne_zero e

private theorem blocks_of_equal_column {k i j : L} {p p' q q' : T.F × T.F}
    (hi : D.level i ≤ D.level k) (hj : D.level j ≤ D.level k) (hc : q.1 = q'.1)
    (h00 : D.MarkedAt T k p q) (h01 : D.MarkedAt T i p q')
    (h10 : D.MarkedAt T j p' q) :
    D.OrientedBlock T k p p' q q' := by
  have h01' := h01.1
  rw [← hc] at h01'
  have hik := D.cylinder_disjoint hi h00.1 h01' (fun _ _ ↦ rfl)
  subst i
  refine ⟨?_, hc, ?_⟩
  · intro a ha
    have mono := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have e := (D.high h00.1 a ha).trans ((D.high h10.1 a (by omega)).symm)
    simpa only [map_add, Pi.add_apply, add_left_inj] using e
  · have hd := (T.V (D.level k)).sub_mem h01.2 h00.2
    rw [← hc] at hd
    simpa only [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using hd

private theorem blocks_of_max (hs : 0 < s) {k i j l : L} {p p' q q' : T.F × T.F}
    (hi : D.level i ≤ D.level k) (hj : D.level j ≤ D.level k) (hl : D.level l ≤ D.level k)
    (h00 : D.MarkedAt T k p q) (h01 : D.MarkedAt T i p q')
    (h10 : D.MarkedAt T j p' q) (h11 : D.MarkedAt T l p' q') :
    D.Blocks T p p' q q' := by
  have alt : p.1 = p'.1 ∨ q.1 = q'.1 := by
    rcases D.max_neighbor hs hi hj hl h00 h01 h10 h11 with h | h
    · subst i
      exact D.equal_coordinate_of_row hs hj hl h00 h01 h10 h11
    · subst j
      exact (D.equal_coordinate_of_row hs hi hl (D.markedAt_swap h00) (D.markedAt_swap h10)
        (D.markedAt_swap h01) (D.markedAt_swap h11)).symm
  refine ⟨k, ?_⟩
  rcases alt with ha | hc
  · exact Or.inr (D.blocks_of_equal_column hj hi ha (D.markedAt_swap h00)
      (D.markedAt_swap h10) (D.markedAt_swap h01))
  · exact Or.inl (D.blocks_of_equal_column hi hj hc h00 h01 h10)

/-- Four marked cells satisfy the two complementary block restrictions in one
orientation. Repetitions of row or column labels are permitted. -/
theorem rectangle_blocks (hs : 0 < s) {p p' q q' : T.F × T.F}
    (h00 : D.Marked T p q) (h01 : D.Marked T p q')
    (h10 : D.Marked T p' q) (h11 : D.Marked T p' q') : D.Blocks T p p' q q' := by
  obtain ⟨k, h00⟩ := h00
  obtain ⟨i, h01⟩ := h01
  obtain ⟨j, h10⟩ := h10
  obtain ⟨l, h11⟩ := h11
  by_cases hk : D.level i ≤ D.level k ∧ D.level j ≤ D.level k ∧ D.level l ≤ D.level k
  · exact D.blocks_of_max hs hk.1 hk.2.1 hk.2.2 h00 h01 h10 h11
  by_cases hi : D.level k ≤ D.level i ∧ D.level j ≤ D.level i ∧ D.level l ≤ D.level i
  · exact D.blocks_reverse_columns
      (D.blocks_of_max hs hi.1 hi.2.2 hi.2.1 h01 h00 h11 h10)
  by_cases hj : D.level k ≤ D.level j ∧ D.level i ≤ D.level j ∧ D.level l ≤ D.level j
  · exact D.blocks_reverse_rows
      (D.blocks_of_max hs hj.2.2 hj.1 hj.2.1 h10 h11 h00 h01)
  exact D.blocks_reverse_rows (D.blocks_reverse_columns
    (D.blocks_of_max hs (by omega) (by omega) (by omega) h11 h10 h01 h00))

end GridSelection
end Carbery
