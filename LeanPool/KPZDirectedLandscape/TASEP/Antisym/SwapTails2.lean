/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Antisym.SwapTails
public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints2
import LeanPool.KPZDirectedLandscape.TASEP.Antisym.Crossing3

/-!
# Preservation at the start of the transposed tails

The failed strict comparison and the weak comparison to the right child
exchange the two lower bounds at the first changed row. The neighboring
parent to the left is bounded by the crossing parent using the preceding row.
-/

public section

namespace KPZDirectedLandscape.TASEP

private theorem arraySwapTails_seam {N : ℕ} {s : ArrayCrossingSite N}
    {A : ParticleArray N} (hrel : arrayRelaxed A)
    (hs : array_first_crossing_at A s) (hpos : 0 < s.col.val)
    (i : Fin (s.row.val + 1)) :
    A s.row i ≤ A s.nextRow (s.tailPerm s.nextRow i.succ) := by
  rw [array_tailPerm_nextRow]
  unfold ArrayCrossingSite.nextRow
  by_cases hi : i.succ = s.col.castSucc
  · rw [hi, Equiv.swap_apply_left]
    have hval : i.val + 1 = s.col.val := congrArg Fin.val hi
    have heq : i = ⟨s.col.val - 1, by have := s.col.isLt; omega⟩ :=
      Fin.ext (by change i.val = s.col.val - 1; omega)
    rw [heq]
    exact (array_crossing_parent_left_le hrel hs hpos).trans (hrel s.row s.next_lt s.col)
  · by_cases hj : i = s.col
    · subst i
      rw [Equiv.swap_apply_right]
      exact hs.1
    · rw [Equiv.swap_apply_of_ne_of_ne hi (fun h => hj (Fin.succ_inj.mp h))]
      exact hrel s.row s.next_lt i

theorem arrayRelaxed_arraySwapTails {N : ℕ} {s : ArrayCrossingSite N}
    {A : ParticleArray N} (hrel : arrayRelaxed A) (hs : array_first_crossing_at A s)
    (hpos : 0 < s.col.val) : arrayRelaxed (arraySwapTails s A) := by
  intro n hn i
  change A n (s.tailPerm n i) ≤ A ⟨n.val + 1, hn⟩ (s.tailPerm ⟨n.val + 1, hn⟩ i.succ)
  rcases lt_trichotomy n.val s.row.val with h | h | h
  · rw [array_tailPerm_apply_of_le s n h.le,
      array_tailPerm_apply_of_le s ⟨n.val + 1, hn⟩ (show n.val + 1 ≤ s.row.val by omega)]
    exact hrel n hn i
  · cases Fin.ext h
    rw [array_tailPerm_apply_of_le s s.row le_rfl]
    exact arraySwapTails_seam hrel hs hpos i
  · rw [array_tailPerm_succ s n hn h]
    exact hrel n hn (s.tailPerm n i)

private theorem array_fails_at_arraySwapTails_of_before {N : ℕ}
    (A : ParticleArray N) {s t : ArrayCrossingSite N} (h : array_site_before t s) :
    array_fails_at (arraySwapTails s A) t ↔ array_fails_at A t := by
  unfold array_fails_at arraySwapTails
  rcases h with h | ⟨hr, hc⟩
  · unfold ArrayCrossingSite.nextRow
    rw [array_tailPerm_apply_of_le s t.row h.le,
      array_tailPerm_apply_of_le s ⟨t.row.val + 1, t.next_lt⟩ (show t.row.val + 1 ≤ s.row.val by
        omega)]
  · have hnext : t.nextRow = s.nextRow := Fin.ext (by
      change t.row.val + 1 = s.row.val + 1
      rw [hr])
    rw [array_tailPerm_apply_of_le s t.row (le_of_eq (congrArg Fin.val hr))]
    have hperm : s.tailPerm t.nextRow t.col.castSucc = t.col.castSucc := by
      have hn : s.row.val < t.nextRow.val := by rw [hnext]; exact Nat.lt_succ_self _
      rw [ArrayCrossingSite.tailPerm, dite_eq_left hn]
      have hleft : (s.tailLeft t.nextRow hn).val = s.col.val := by
        change s.col.val + (t.row.val + 1 - (s.row.val + 1)) = s.col.val
        rw [hr, Nat.sub_self, Nat.add_zero]
      have hright : (s.tailRight t.nextRow hn).val = s.col.val + 1 := by
        change (s.tailLeft t.nextRow hn).val + 1 = s.col.val + 1
        rw [hleft]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro he
        have hv : t.col.val = (s.tailLeft t.nextRow hn).val := congrArg Fin.val he
        omega
      · intro he
        have hv : t.col.val = (s.tailRight t.nextRow hn).val := congrArg Fin.val he
        omega
    rw [hperm]

theorem array_first_crossing_at_arraySwapTails {N : ℕ}
    {A : ParticleArray N} {s : ArrayCrossingSite N}
    (hrel : arrayRelaxed A) (hs : array_first_crossing_at A s) :
    array_first_crossing_at (arraySwapTails s A) s := by
  refine ⟨?_, fun t ht hf => hs.2 t ht ((array_fails_at_arraySwapTails_of_before A ht).mp hf)⟩
  unfold array_fails_at arraySwapTails
  rw [array_tailPerm_apply_of_le s s.row le_rfl, array_tailPerm_nextRow]
  unfold ArrayCrossingSite.nextRow
  rw [Equiv.swap_apply_left]
  exact hrel s.row s.next_lt s.col

theorem mem_rectangleArrays_arraySwapTails {N : ℕ} {L U : ℤ}
    {A : ParticleArray N} (s : ArrayCrossingSite N) (hA : A ∈ rectangleArrays N L U) :
    arraySwapTails s A ∈ rectangleArrays N L U := by
  exact mem_rectangleArrays.mpr fun n i => mem_rectangleArrays.mp hA n (s.tailPerm n i)

end KPZDirectedLandscape.TASEP
