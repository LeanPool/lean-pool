/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetFortySixCompactTransfer19Q1Data

/-! # Det forty six compact transfer 19 q1 -/


@[expose] public section
namespace Freely290

private def detFortySixCompactTransfer19Q1Test (a b c : Fin 1) : Bool :=
  let v := ![a, b, c]
  let x := residueVector v
  (detFortySixCompactTransfer19Q1Classes
          ((matrixValue oneOneSixCrossTwentyThreeMatrix x % (1 : ℤ)).toNat)).contains
      (detFortySixCompactTransfer19Q1M.mask (detFortySixCompactTransfer19Q1Id v)) &&
    detFortySixCompactTransfer19Q1M.check (detFortySixCompactTransfer19Q1Id v) x

private theorem detFortySixCompactTransfer19Q1Row0 :
    ∀ b c, detFortySixCompactTransfer19Q1Test 0 b c = true := by decide +kernel
theorem detFortySixCompactTransfer19Q1Supports :
    GroupedCosetSupports oneOneSixCrossTwentyThreeMatrix
      detFortySixCompactTransfer19Frames 1 detFortySixCompactTransfer19Q1Classes :=
  by
  apply
    groupedCosetSupports_of_check (by decide) _ _ _
      (fun r ↦ detFortySixCompactTransfer19Q1M.mask (detFortySixCompactTransfer19Q1Id r))
  intro a b c
  have hc : detFortySixCompactTransfer19Q1Test a b c = true :=
    by
    fin_cases a
    · exact detFortySixCompactTransfer19Q1Row0 b c
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hc
  exact
    Bool.and_eq_true_iff.mpr
      ⟨h₁, decide_eq_true (detFortySixCompactTransfer19Q1M.check_sound _ _ h₂)⟩

end Freely290
