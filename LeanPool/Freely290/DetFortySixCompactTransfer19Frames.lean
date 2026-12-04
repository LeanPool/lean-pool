/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DeterminantFortySixEvenValues
public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Det forty six compact transfer 19 frames -/


@[expose] public section
namespace Freely290

/-- The indexed forms or coordinate frames used in det forty six compact transfer 19 frames. -/
def detFortySixCompactTransfer19Frames (i : Fin 22) : Matrix (Fin 3) (Fin 3) ℤ :=
  (#[![![38, 0, 0], ![0, -19, -57], ![0, 19, -19]],
          ![![38, 0, 0], ![0, -19, 38], ![0, 19, 38]],
          ![![14, -34, -40], ![-12, 2, -58], ![-16, -10, 24]],
          ![![14, -34, 6], ![-12, 2, 60], ![-16, -10, -34]],
          ![![14, 34, -6], ![-12, -2, -60], ![-16, 10, 34]],
          ![![14, 34, 40], ![-12, -2, 58], ![-16, 10, -24]],
          ![![20, -26, -59], ![-12, 8, -52], ![-14, -16, 9]],
          ![![20, -26, 33], ![-12, 8, 60], ![-14, -16, -25]],
          ![![20, 26, -33], ![-12, -8, -60], ![-14, 16, 25]],
          ![![20, 26, 59], ![-12, -8, 52], ![-14, 16, -9]],
          ![![26, -26, -36], ![-20, -18, -22], ![4, -4, 50]],
          ![![26, -26, 10], ![-20, -18, 4], ![4, -4, -54]],
          ![![26, -20, -56], ![-8, 12, -50], ![16, 14, 24]],
          ![![26, -20, 36], ![-8, 12, 62], ![16, 14, -10]],
          ![![26, 20, -36], ![-8, -12, -62], ![16, -14, 10]],
          ![![26, 20, 56], ![-8, -12, 50], ![16, -14, -24]],
          ![![26, 26, -10], ![-20, 18, -4], ![4, 4, 54]],
          ![![26, 26, 36], ![-20, 18, 22], ![4, 4, -50]],
          ![![34, -14, -30], ![-2, 12, -53], ![10, 16, 37]],
          ![![34, -14, 16], ![-2, 12, 65], ![10, 16, -21]],
          ![![34, 14, -16], ![-2, -12, -65], ![10, -16, 21]],
          ![![34, 14, 30], ![-2, -12, 53], ![10, -16, -37]]] :
        Array (Matrix (Fin 3) (Fin 3) ℤ)).getD
    i.val 0

theorem detFortySixCompactTransfer19Gram :
    ∀ i,
      scaledMatrixTransferCheck oneTwoThreeCrossTwentyThreeMatrix
          oneOneSixCrossTwentyThreeMatrix (detFortySixCompactTransfer19Frames i) 38 =
        true :=
  by decide +kernel

end Freely290
