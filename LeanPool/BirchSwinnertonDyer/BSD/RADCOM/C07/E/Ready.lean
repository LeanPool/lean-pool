/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.KernelDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Phase
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# Packages of phase RF properties

* `Seeded`: the base geometric/arithmetic axioms including phase separators.
* `Prefull`: also Haar laws and interpolation.
* `Ready`: also fullness of underlying RF.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
  (F : PhaseRF W P G) (R : Rotation (W.evalBase P) G)

/-- A valid phase family with transport by `R` and phase separators. -/
structure Seeded : Prop extends F.Valid where
  transport : F.Transport R
  separates : F.Separates

/-- A seeded phase family with Haar rotation and intensity and with interpolation. -/
structure Prefull : Prop extends F.Seeded R where
  rotation_haar : R.Haar
  haar : F.Haar
  interpolates : F.Interpolates

/-- A prefull phase family whose underlying restriction family is full. -/
structure Ready : Prop extends F.Prefull R where
  isRF : F.fam.IsRF P

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
