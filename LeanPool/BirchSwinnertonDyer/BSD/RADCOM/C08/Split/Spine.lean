/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.LinearDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Here
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.KB
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Tensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Splitting in rank ultralimits of the monster neutral category
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

/-- Theorem interface: representations split in ultrapowers of the monster neutral sheet. -/
class Spine : Prop where
  splitting (W : Coh) [W.Here] [W.Linear KB] [W.Dense] [W.Trimmed] [W.Scaled] [W.Monster]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U] :
    RepSplitting (UP U (fun _ => W.N))

end OAI.NumberTheory.BSD.RADCOM.Split
