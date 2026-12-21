/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Antisym.Crossing

/-!
# The boundary at the first crossing

The fixed left edge excludes column zero. The preceding row's comparisons
order the crossing parent and its immediate left neighbor in the parent row.
-/

@[expose] public section

namespace KPZDirectedLandscape.TASEP

theorem array_crossing_col_pos {N : ℕ} {A : ParticleArray N}
    (hedge : StrictAnti (arrayEdge A)) {s : ArrayCrossingSite N}
    (hs : array_fails_at A s) : 0 < s.col.val := by
  by_contra hn
  have hz : s.col = 0 := Fin.ext (by
    change s.col.val = 0
    omega)
  have he := hedge (show s.row < s.nextRow from Nat.lt_succ_self _)
  apply (not_lt_of_ge hs)
  rw [hz]
  exact he

private theorem array_cell_eq_of_val_eq {N : ℕ} (A : ParticleArray N)
    {n m : Fin N} {i : Fin (n.val + 1)} {j : Fin (m.val + 1)}
    (hn : n.val = m.val) (hi : i.val = j.val) : A n i = A m j := by
  cases Fin.ext hn
  exact congrArg (A n) (Fin.ext hi)

theorem array_crossing_parent_left_le {N : ℕ} {A : ParticleArray N}
    (hrel : arrayRelaxed A) {s : ArrayCrossingSite N}
    (hs : array_first_crossing_at A s) (hpos : 0 < s.col.val) :
    A s.row ⟨s.col.val - 1, by omega⟩ ≤ A s.row s.col := by
  have hcol := s.col.isLt
  have hrow := s.row.isLt
  let p : ArrayCrossingSite N :=
    { row := ⟨s.row.val - 1, by omega⟩
      next_lt := by
        change s.row.val - 1 + 1 < N
        omega
      col := ⟨s.col.val - 1, by
        change s.col.val - 1 < s.row.val - 1 + 1
        omega⟩ }
  have hp : ¬ array_fails_at A p := hs.2 p (Or.inl (show p.row.val < s.row.val by
    change s.row.val - 1 < s.row.val
    omega))
  have hl : A p.nextRow p.col.castSucc < A p.row p.col := lt_of_not_ge hp
  have hr : A p.row p.col ≤ A p.nextRow p.col.succ := hrel p.row p.next_lt p.col
  have hnext : p.nextRow.val = s.row.val := by
    change s.row.val - 1 + 1 = s.row.val
    omega
  have hleft : A p.nextRow p.col.castSucc = A s.row ⟨s.col.val - 1, by omega⟩ :=
    array_cell_eq_of_val_eq A hnext rfl
  have hright : A p.nextRow p.col.succ = A s.row s.col :=
    array_cell_eq_of_val_eq A hnext (by
      change s.col.val - 1 + 1 = s.col.val
      omega)
  rw [← hleft, ← hright]
  exact hl.le.trans hr

end KPZDirectedLandscape.TASEP
