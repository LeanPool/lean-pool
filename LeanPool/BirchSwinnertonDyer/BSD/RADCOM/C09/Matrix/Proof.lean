/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Matrix.MatrixLaw
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Matrix.Iteration
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Center.Finish

/-! # Proofs of the matrix estimates -/

namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

public instance matrixServiceProof : MatrixService where
  proveMatrix S _ :=
    have := CenterService.proveCenter S
    { center_repeat := S.center_repeat_eq
      center_expand := S.locally_expand
      continuous_spreadVol := S.spreadVol_continuous
      spreadVol_mono := S.spreadVol_monotone
      spreadVol_reindex := S.spreadVol_equiv
      spreadVol_elim _ _ _ _ := by
        rw [S.spreadVol_assoc, HMat.reduce, HMat.ul_block, HMat.ur_block, HMat.lr_block]
      spreadVol_no_spread := S.spreadVol_empty
      spreadVol_all_spread := S.spreadVol_full }

end OAI.NumberTheory.BSD.RADCOM.C09.Sky
