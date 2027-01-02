/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.FrameAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Mold
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Positive.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.BlockLA
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Kit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.KitProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.FrameProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.FrameAPI.Consequences

/-! # Consequences of `Kit` -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HFrame

open Budget Filter AG Space CategoryTheory

variable (E : Curve) {s t : Finset ℕ} {A B : HMat ℕ}

lemma good (ha : A.PD s) : (sh E A).Good ⊤ :=
  good_of_cost E ha (Kit.proj E ha)

end OAI.NumberTheory.BSD.RADCOM.HFrame
