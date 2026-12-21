/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Antisym.SwapTails

/-!
# Terminal coordinates of the exchanged tails

The two tails reach distinct columns of the terminal row. An array fixed
by the exchange has equal entries in those columns.
-/

public section

namespace KPZDirectedLandscape.TASEP

theorem arrayTop_arraySwapTails {N : ℕ} (s : ArrayCrossingSite N)
    (A : ParticleArray N) :
    ∃ i j : Fin N, i ≠ j ∧ arrayTop (arraySwapTails s A) = arrayTop A ∘ Equiv.swap i j := by
  cases N with
  | zero => exact Fin.elim0 s.row
  | succ N =>
    have hn : s.row.val < (Fin.last N).val := by
      have := s.next_lt
      change s.row.val < N
      omega
    let i := s.tailLeft (Fin.last N) hn
    let j := s.tailRight (Fin.last N) hn
    have hij : i ≠ j := by
      intro h
      have hv : i.val = i.val + 1 := congrArg Fin.val h
      omega
    refine ⟨i, j, hij, ?_⟩
    funext k
    simp only [arrayTop_eq_lastRow, Function.comp_apply, arraySwapTails,
      ArrayCrossingSite.tailPerm, dite_eq_left hn]
    rfl

theorem exists_arrayTop_collision_of_arraySwapTails_eq {N : ℕ}
    (s : ArrayCrossingSite N) (A : ParticleArray N) (h : arraySwapTails s A = A) :
    ∃ i j : Fin N, i ≠ j ∧ arrayTop A i = arrayTop A j := by
  obtain ⟨i, j, hij, htop⟩ := arrayTop_arraySwapTails s A
  rw [h] at htop
  refine ⟨i, j, hij, ?_⟩
  simpa only [Function.comp_apply, Equiv.swap_apply_left] using congrFun htop i

end KPZDirectedLandscape.TASEP
