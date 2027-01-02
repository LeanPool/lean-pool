/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Trans
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Abel.Defs

/-!
Abel extension theorem up to isomorphism (avoids
object injectivity).
-/
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- Hypothesis class: a map out of `C` into an abelian sheet extends along an embedding of `C` into
an abelian sheet, up to isomorphism. -/
public class AbelUpToTheory : Prop where
  extend {C D E : Sheet} [C.Tensor] [C.Rectangle] [C.PureRects]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.Biexact]
      [E.Ab] [E.Tensor] [E.Rectangle] [E.Biexact]
      (j : C.Map D) [j.Total] [j.PP] [j.Embeds] [j.Spans] [j.Sym] [j.Rect]
      (k : C.Map E) [k.Total] [k.PP] [k.Sym] [k.Rect] :
    ∃ (F : D.Map E) (_ : F.Total) (_ : F.PP) (_ : F.Sym) (η : (F.comp j).Trans k),
      η.IsIso ∧ η.Monoidal ∧ η.Respects

end OAI.NumberTheory.BSD.RADCOM.Sheet
