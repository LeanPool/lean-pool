/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Spec
public import Mathlib.Logic.Small.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Consequences of `UPTheory` -/

noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Filter

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

namespace UP

public theorem exists_model {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : Nonempty (Model U C) := by
  let e := equivShrink.{1} ι
  have h : ((U.map e).map e.symm) = U := by
    apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map, Ultrafilter.coe_map, map_map]
    simp
  rw [← h]
  exact exists_of_equiv e.symm (UPTheory.exists_model _ _).some

end UP

public section

variable {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι)
variable (C : ι → Sheet) [∀ i, (C i).Length]

/-- A chosen model of the ultraproduct of the sheets `C` along `U`. -/
def UP.model : UP.Model U C := (UP.exists_model U C).some

/-- Rank ultraproduct of sheets. -/
@[expose] def UP : Sheet := (UP.model U C).D

instance : (UP U C).Length := (UP.model U C).length

instance : (UP U C).Ranked := (UP.model U C).ranked

instance : (UP U C).HonestMeets := (UP.model U C).honestMeets

namespace UP

/-- The data of the chosen ultraproduct model. -/
def data : Data U C (UP U C) := (model U C).data

variable {C}

/-- Map from families of objects (for use when `Fits U X`). -/
@[expose] def ob (X : ∀ i, (C i).Ob) : (UP U C).Ob := (data U C).ob X

/-- Map from families of cuts (for use when `FitsCut U A`). -/
@[expose] def cut (A : ∀ i, (C i).Cut) : (UP U C).Cut := (data U C).cut A

/-- Map from families of arrows (for use when `FitsArr U f`). -/
@[expose] def arr (f : ∀ i, (C i).Arr) : (UP U C).Arr := (data U C).arr f

end UP
end
end OAI.NumberTheory.BSD.RADCOM.Sheet
