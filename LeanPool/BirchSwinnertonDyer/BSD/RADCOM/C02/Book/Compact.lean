/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Book.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Limits of books
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.BookData

open Filter Sheet

universe u

/-- Bookability survives limit. -/
class Compact : Prop where
  limit {ι : Type u} [Small.{1} ι]
    {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core]
    {V : Coh} [V.Core]
    (L : Coh.Limit U W V) (h : ∀ᶠ i in U, (W i).Bookable) :
    V.Bookable

end OAI.NumberTheory.BSD.RADCOM.BookData
