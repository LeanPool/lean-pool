/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Diagonal.Services
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.DiagPart
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.DetBasic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Domain

/-! # Thin diagonal matrices and their normalization -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

variable (l : Finset ℕ) (i : ℕ)

theorem thin_valid : (WallDom.rat l).Valid (thin l i) :=
  (WallDom.valid_diagId l false).smul (eps_rat i)

theorem thin_posDef : (thin l i).PosDefOn l :=
  (HMat.posDefOn_diagId l).smul (eps_pos i)

theorem thin_diagonal : (thin l i).Diagonal :=
  (HMat.Diagonal.diagId l).smul _

theorem scale_mul_detP_thin : scale l i * ((thin l i).restr l).detP = 1 := by
  rw [thin, HMat.smul_restr, HMat.restr_diagId, HMat.detP_smul (eps_pos i).le, scale]
  simpa using inv_mul_cancel₀ (pow_ne_zero l.card (eps_pos i).ne')

end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
