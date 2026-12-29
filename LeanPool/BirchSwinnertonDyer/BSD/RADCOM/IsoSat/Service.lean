/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.IsoSat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.IsoSat.Diagonal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Service: saturating comparison isomorphisms
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
universe u

/-- Iso saturation in unrestricted limits over good ultrafilters. -/
public class IsoSatService : Prop where
  sat {ι : Type u} [Small.{1} ι]
    {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Limit U W V) :
    IsGoodUl U → ∀ {α : Type} (vs : α → V.Place),
    (∀ k, ∃ v, L.Specializes v (vs k)) → V.IsoSat vs

end OAI.NumberTheory.BSD.RADCOM.Coh
