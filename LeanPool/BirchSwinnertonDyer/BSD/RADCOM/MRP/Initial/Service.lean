/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Initial.Warm
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Catalytic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Generation.Empty
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.WorldGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs

/-! # Service interface for the initial plot -/

namespace OAI.NumberTheory.BSD.RADCOM.C05

/-- Initial terms from separation. -/
public class InitialSeed : Prop where
  warm {T : Tower} [T.Laws] {C : Sheet} [C.Ab] [C.Length] [C.Complete]
      [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength] [C.Catalytic]
      [C.Linear KB] [C.Compatible KB]
      {W : World T C} [W.Good]
      (hperm : HasPerm C) (hbase : W.base.IsTwo W.k W.pool true)
      (htri : TensorTriangles W.empty W.k W.pool)
      {work : Set ℕ} (hwork : work ⊆ W.pool)
      (hinf : ∀ b : Bool, {i ∈ work | W.k i = b}.Infinite) :
    W.Warm work

end OAI.NumberTheory.BSD.RADCOM.C05
