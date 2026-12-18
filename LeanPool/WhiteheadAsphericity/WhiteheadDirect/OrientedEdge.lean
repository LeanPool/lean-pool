/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.UnusedCell

/-!
# The two orientations of a source edge
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology CyclicTowers.CWStage WhiteheadDirect.Rose
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.EdgeMap

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- Reorient the unit-interval parameter according to the orientation of the edge. -/
def parameter (b : Bool) : I ≃ₜ I :=
  if b then Homeomorph.refl I else unitInterval.symmHomeomorph

/-- Increasing chart parameter for the positive orientation, decreasing for the other. -/
def oriented (e : edge X) (b : Bool) : C(I,X) :=
  ((incl (graph X)).comp (path e)).comp ⟨parameter b,(parameter b).continuous⟩

@[simp] theorem oriented_true (e : edge X) (t : I) :
    oriented e true t = (path e t).val := rfl

@[simp] theorem oriented_false (e : edge X) (t : I) :
    oriented e false t = (path e (unitInterval.symm t)).val := rfl

open RelCWComplex

theorem oriented_symm (e : edge X) (b : Bool) (t : I) :
    oriented e (!b) t = oriented e b (unitInterval.symm t) := by
  cases b <;> simp

theorem oriented_reverse (e : edge X) (b : Bool) :
    oriented e (!b) 0 = oriented e b 1 := by
  rw [oriented_symm,unitInterval.symm_zero]

theorem oriented_range (e : edge X) (b : Bool) :
    Set.range (oriented e b) = closedCell 1 e := by
  have hr : Set.range (oriented e true) = closedCell 1 e := path_range e
  cases b with
  | true => exact hr
  | false =>
    rw [← hr]
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨unitInterval.symm t,(oriented_symm e true t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨unitInterval.symm t,(oriented_symm e false t).symm⟩

theorem oriented_notMem_openCell_iff (e : edge X) (b : Bool) (t : I) :
    oriented e b t ∉ openCell 1 e ↔ t = 0 ∨ t = 1 := by
  cases b with
  | true => exact path_notMem_openCell_iff e t
  | false =>
    rw [oriented_false,path_notMem_openCell_iff]
    constructor
    · rintro (h|h)
      · exact .inr (unitInterval.symmHomeomorph.injective (h.trans unitInterval.symm_one.symm))
      · exact .inl (unitInterval.symmHomeomorph.injective (h.trans unitInterval.symm_zero.symm))
    · rintro (rfl|rfl) <;> simp

end WhiteheadDirect.EdgeMap
