/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Antisym.Crossing
public import Mathlib.Logic.Equiv.Basic

/-!
# Transposing adjacent diagonal tails

Below a crossing at column `j`, the affected columns in successive rows are
`j, j + 1`, then `j + 1, j + 2`, and so forth. Reindexing each such row is
an involution and preserves any common window for the array coordinates.
-/

@[expose] public section

namespace KPZDirectedLandscape.TASEP

/-- The two columns of the diagonal tails in row `n` start here. -/
def ArrayCrossingSite.tailLeft {N : ℕ} (s : ArrayCrossingSite N) (n : Fin N)
    (hn : s.row.val < n.val) : Fin (n.val + 1) :=
  ⟨s.col.val + (n.val - (s.row.val + 1)), by
    have := s.col.isLt
    omega⟩

/-- The second column of the diagonal tails in row `n`. -/
def ArrayCrossingSite.tailRight {N : ℕ} (s : ArrayCrossingSite N) (n : Fin N)
    (hn : s.row.val < n.val) : Fin (n.val + 1) :=
  ⟨(s.tailLeft n hn).val + 1, by
    have := s.col.isLt
    change s.col.val + (n.val - (s.row.val + 1)) + 1 < n.val + 1
    omega⟩

/-- Row permutation that exchanges the two tails strictly below the crossing. -/
def ArrayCrossingSite.tailPerm {N : ℕ} (s : ArrayCrossingSite N) (n : Fin N) :
    Equiv.Perm (Fin (n.val + 1)) :=
  if hn : s.row.val < n.val then Equiv.swap (s.tailLeft n hn) (s.tailRight n hn)
  else Equiv.refl _

/-- Exchange the two tails while keeping all rows through the crossing parent fixed. -/
def arraySwapTails {N : ℕ} (s : ArrayCrossingSite N) (A : ParticleArray N) :
    ParticleArray N :=
  fun n i => A n (s.tailPerm n i)

theorem array_tailPerm_apply_of_le {N : ℕ} (s : ArrayCrossingSite N) (n : Fin N)
    (hn : n.val ≤ s.row.val) (i : Fin (n.val + 1)) : s.tailPerm n i = i := by
  simp [ArrayCrossingSite.tailPerm, Nat.not_lt_of_ge hn]

theorem array_tailPerm_nextRow {N : ℕ} (s : ArrayCrossingSite N) :
    s.tailPerm s.nextRow = Equiv.swap s.col.castSucc s.col.succ := by
  have hn : s.row.val < s.nextRow.val := Nat.lt_succ_self _
  rw [ArrayCrossingSite.tailPerm, dite_eq_left hn]
  have hl : s.tailLeft s.nextRow hn = s.col.castSucc := Fin.ext (by
    simp [ArrayCrossingSite.tailLeft, ArrayCrossingSite.nextRow])
  have hr : s.tailRight s.nextRow hn = s.col.succ := Fin.ext (by
    change (s.tailLeft s.nextRow hn).val + 1 = s.col.val + 1
    rw [hl]
    rfl)
  rw [hl, hr]
  rfl

theorem array_tailPerm_succ {N : ℕ} (s : ArrayCrossingSite N) (n : Fin N)
    (hn : n.val + 1 < N) (hs : s.row.val < n.val) (i : Fin (n.val + 1)) :
    s.tailPerm ⟨n.val + 1, hn⟩ i.succ = (s.tailPerm n i).succ := by
  let m : Fin N := ⟨n.val + 1, hn⟩
  have hm : s.row.val < m.val := by
    change s.row.val < n.val + 1
    omega
  have hl : s.tailLeft m hm = (s.tailLeft n hs).succ := Fin.ext (by
    change s.col.val + (n.val + 1 - (s.row.val + 1)) =
      s.col.val + (n.val - (s.row.val + 1)) + 1
    omega)
  have hr : s.tailRight m hm = (s.tailRight n hs).succ := Fin.ext (by
    change (s.tailLeft m hm).val + 1 = (s.tailLeft n hs).val + 1 + 1
    rw [hl]
    rfl)
  change s.tailPerm m i.succ = _
  rw [ArrayCrossingSite.tailPerm, dite_eq_left hm, ArrayCrossingSite.tailPerm, dite_eq_left hs, hl,
    hr]
  simp only [Equiv.swap_apply_def, Fin.succ_inj]
  split_ifs <;> rfl

theorem arraySwapTails_involutive {N : ℕ} (s : ArrayCrossingSite N) :
    Function.Involutive (arraySwapTails s) := by
  intro A
  funext n i
  simp only [arraySwapTails, ArrayCrossingSite.tailPerm]
  split_ifs
  · rw [Equiv.swap_apply_self]
  · rfl

theorem arrayEdge_arraySwapTails {N : ℕ} (s : ArrayCrossingSite N)
    (A : ParticleArray N) (hpos : 0 < s.col.val) :
    arrayEdge (arraySwapTails s A) = arrayEdge A := by
  funext n
  change A n (s.tailPerm n 0) = A n 0
  rw [ArrayCrossingSite.tailPerm]
  split_ifs with hn
  · have hl : (0 : Fin (n.val + 1)) ≠ s.tailLeft n hn := by
      intro h
      have hv := congrArg Fin.val h
      change 0 = s.col.val + (n.val - (s.row.val + 1)) at hv
      omega
    have hr : (0 : Fin (n.val + 1)) ≠ s.tailRight n hn := by
      intro h
      have hv := congrArg Fin.val h
      change 0 = (s.tailLeft n hn).val + 1 at hv
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hl hr]
  · rfl

end KPZDirectedLandscape.TASEP
