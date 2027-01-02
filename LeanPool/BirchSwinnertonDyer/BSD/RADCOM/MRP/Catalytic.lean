/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Catalysis by tensor amplification

We isolate a property used in record projection: one can match two equal-rank arrows
after tensoring by some common auxiliary factor (catalyst). This will hold in free
rank ultraproducts under a rank density hypothesis.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

/-- Sheets where arrows of equal length can be matched after tensoring with a positive-rank object.
-/
class Catalytic (C : Sheet) [C.Tensor] [C.Length] : Prop where
  match_equal (a b : C.Arr) (h : len a = len b) :
    ∃ W : C.Ob, 0 < W.rk ∧
      ∃ f, (f :ₒ a.tgt * W ⟶ b.src * W) ∧
        len (b * W.id ⊚ f ⊚ a * W.id) = len a * W.rk

end OAI.NumberTheory.BSD.RADCOM.Sheet
