/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Mesh
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveFactor

/-!
# Finite subfamilies of covers of multiplicity at most three

An injective refinement preserves the support bound on the nerve.
An order on the original labels also orders the finite labels.
-/

@[expose] public section

open Set
namespace WhiteheadDirect.Mesh

variable {X Y : Type*} {K : Type} {J : Type*}

theorem two [Fintype K] (U : K → Set X) (V : J → Set Y)
    (h : OrderThree V) (f : K → J) (inj : Function.Injective f)
    (refines : ∀ x, ∃ y, ∀ i, x ∈ U i → y ∈ V (f i)) : Nerve.Two U := by
  intro z
  obtain ⟨x,hx⟩ := z.property.2.2
  obtain ⟨y,hy⟩ := refines x
  have hit (i : K) (hi : 0 < z.val i) := hy i (hx i hi.ne')
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,ac,ad,bc,bd,cd⟩ := (Set.three_lt_ncard (Set.toFinite _)).mp big
  rcases h _ _ _ _ y (hit a ha) (hit b hb) (hit c hc) (hit d hd) with e|e|e|e|e|e
  · exact ab (inj e)
  · exact ac (inj e)
  · exact ad (inj e)
  · exact bc (inj e)
  · exact bd (inj e)
  · exact cd (inj e)

/-- Pull back the ambient order along an injective map of indices. -/
abbrev order [LinearOrder J] (f : K → J) (inj : Function.Injective f) : LinearOrder K :=
  LinearOrder.lift' f inj

theorem strict [LinearOrder J] (f : K → J) (inj : Function.Injective f) :
    letI := order f inj
    StrictMono f := by
  let := order f inj
  exact fun _ _ h => h

end WhiteheadDirect.Mesh
