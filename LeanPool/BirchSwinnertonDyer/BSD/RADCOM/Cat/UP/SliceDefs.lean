/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Slice.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.LinkDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! Communication of slices across ultraproduct links. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
open Filter
variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
variable {F : (UP U C).Map D}

/-- Slices pass across links of host and object (via some middle link). -/
structure Slices (l m : F.UPLink) (s : ∀ i, (C i).Slice) (t : D.Slice) : Prop where
  src : ∀ᶠ i in (U : Filter ι), (s i).Valid
  tgt : t.Valid
  mid : ∃ n : F.UPLink, n.Arr l (fun i => (s i).i) t.i ∧ n.Arr m (fun i => (s i).p) t.p

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
