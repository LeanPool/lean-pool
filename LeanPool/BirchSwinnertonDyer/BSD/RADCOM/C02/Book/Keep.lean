/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Book.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Trim.Defs

/-!
# Transport of books
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.BookData

/-- Bookability is preserved through strong extension and trimming. -/
class Keep : Prop where
  strong {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
    (h : W.Bookable) : V.Bookable
  trim {W V : Coh} [W.Core] [W.Dense] [W.Trimmed] [V.Core] (F : W.Strong V)
    [F.Trim] (h : V.Bookable) : W.Bookable

end OAI.NumberTheory.BSD.RADCOM.BookData
