/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Spine
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.NTheory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NarrowLinear
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.NeutralScale
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Close
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.NProof

/-!
# Applying our splitting theory
-/

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet
universe u

public instance spine [Theory.{u}] :
    Spine.{u} where
  splitting := by
    intro W _ _ _ _ _ _ _ _ U _
    have := SplittingTheory.splitting W
    have := Coh.NSatTheory.sat W
    exact Theory.splitting W.N ((algebraMap KB _).comp (algebraMap ℚ KB)) U

end OAI.NumberTheory.BSD.RADCOM.Split
