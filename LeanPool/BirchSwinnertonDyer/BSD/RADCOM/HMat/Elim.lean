/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Det

/-! # Eliminating finitely many axes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι : Type}

/-- Eliminate coordinates in s by Schur complement. On matrices with
positive definite s-block, the form of the result is obtained by minimizing
over the eliminated coordinates. -/
def elimOn (A : HMat ι) (s : Finset ι) : HMat ι :=
  (A.restr s).schur (QMat.select (Subtype.val : s → ι) * A.mat) A

end OAI.NumberTheory.BSD.RADCOM.HMat
