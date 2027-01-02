/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.Grove
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.WorldGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Good

/-! # Cultivation in posts -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

/-- Construction of shift and comparisons. -/
class Cultivation : Prop where
  good {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {v} {G : Grove C v} (h : G.OK W) :
    (G.orchard W).Good

namespace Grove.OK
export Cultivation (good)
end Grove.OK

end OAI.NumberTheory.BSD.RADCOM.C05.Post
