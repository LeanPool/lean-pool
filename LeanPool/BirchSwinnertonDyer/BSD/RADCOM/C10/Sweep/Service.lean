/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Sweep.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Matrix.MatrixLaw

/-! # Sweep service class -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open C09

namespace Sweep

/-- Sweep estimates for symmetric center volumes (zero background). -/
class Service : Prop where
  of_sky {G : QGroup} {a : ℕ} (S : Sky G a) [S.MatrixLaw] :
    Law (fun D => S.center 0 D) a

end Sweep
end OAI.NumberTheory.BSD.RADCOM.C10
