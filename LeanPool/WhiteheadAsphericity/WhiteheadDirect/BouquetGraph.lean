/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpace

/-!
# Orienting the edges of a bouquet as a graph

A false sign reverses the unit-interval parameter. The common vertex
is fixed, and each point of the original closed edge remains covered.
-/

@[expose] public section

open Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Rose.Bouquet
universe u

variable {X : Type u} [TopologicalSpace X] {L : Type} {x : X}

/-- Parametrize the interval in the orientation selected by the flag. -/
def param (s : Bool) : C(I,I) :=
  if s then ContinuousMap.id I else ⟨unitInterval.symm,unitInterval.continuous_symm⟩

private theorem param_apply (s : Bool) (t : I) :
    param s t = if s then t else σ t := by cases s <;> rfl

private theorem param_inv (s : Bool) (t : I) : param s (param s t) = t := by
  cases s <;> simp [param_apply]

theorem param_end (s : Bool) (t : I) (h : param s t = 0 ∨ param s t = 1) :
    t = 0 ∨ t = 1 := by
  rw [← param_inv s t]
  cases s <;> rcases h with h | h <;> simp [h,param_apply]

variable (b : Bouquet L x) (sign : L → Bool) [CompactSpace X] [T2Space X]

/-- View a bouquet as a graph with one vertex and the given loops as edges. -/
def asGraph : GraphSpace.{u} Unit L (fun _ => ()) where
  space := X
  point _ := x
  path l := (b.edge l).toContinuousMap.comp (param (sign l))
  zero l := by
    change b.edge l (param (sign l) 0) = x
    cases sign l <;> simp [param_apply]
  one l := by
    change b.edge l (param (sign l) 1) = x
    cases sign l <;> simp [param_apply]
  pinj := fun _ _ _ => Subsingleton.elim _ _
  away l t _ h := param_end (sign l) t (b.away l _ h)
  disj := by
    intro l k s t hs0 hs1 he
    have away : b.edge l (param (sign l) s) ≠ x :=
      fun h => (param_end (sign l) s (b.away l _ h)).elim hs0 hs1
    obtain ⟨rfl,ht⟩ := b.disjoint l k (param (sign l) s) (param (sign k) t) away he
    exact ⟨rfl,(param_inv (sign l) s).symm.trans
      ((congrArg (param (sign l)) ht).trans (param_inv (sign l) t))⟩
  cover := by
    intro y
    obtain ⟨_|⟨l,t⟩,rfl⟩ := b.quotient.surjective y
    · exact .inl ⟨(),rfl⟩
    · exact .inr ⟨l,param (sign l) t,congrArg (b.edge l) (param_inv (sign l) t)⟩

@[simp] theorem asGraph_point (i : Unit) : (b.asGraph sign).point i = x := rfl

@[simp] theorem asGraph_path (l : L) (t : I) :
    (b.asGraph sign).path l t = b.edge l (if sign l then t else σ t) :=
  congrArg (b.edge l) (param_apply (sign l) t)

end WhiteheadDirect.Rose.Bouquet
