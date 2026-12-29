/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Affine
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.KD
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Ops.Tensor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Ops.Plus
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Ops.Strong
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Proof.Regular
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Provider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Split
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.KDProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Theory.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Affine.Consequences

/-!
# Exactness services
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Coh Sheet.Table

public instance rfTransport : RFTransport where
  map F := IsRF.map F
  reflect F := IsRF.of_map F

public instance rTheory : RTheory where
  regular _ _ P _ := regular_of_ops (IsRF.zero P) (fun {_ _} => IsRF.plus) (fun {_ _} => IsRF.right)

public instance restrictionTheory :
    RestrictionTheory where
  regular_here W _ _ _ P :=
    have := KDTheory.kd W P
    RTheory.regular W P

end OAI.NumberTheory.BSD.RADCOM
