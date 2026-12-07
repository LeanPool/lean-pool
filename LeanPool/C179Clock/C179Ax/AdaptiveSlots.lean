/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.AmbientCapacity
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Adaptive Slots

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.AdaptiveSlots
open Set IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
variable {C F : Type} [Field C] [Field F] [CharZero C] [CharZero F] [Algebra C F]

/-- Select actual host indices after allowing adaptive recorder coefficients.
Maximality is used only inside the finite given set of hosts; the loss b follows
from a concrete differential generator-capacity estimate, not a genericness
assumption on the guest or any previous clock rank score. -/
theorem select_slots {N b : ℕ} (x : Fin N → F) (ind : AlgebraicIndependent C x) (c : Fin b → F) :
    let K := adjoin C (range c)
    ∃ (s:ℕ) (site:Fin s→Fin N),Function.Injective site ∧ N≤b+s ∧
      AlgebraicIndependent K (x ∘ site) := by
  classical
  let K := adjoin C (range c)
  have zero : AlgebraicIndepOn K id (∅:Set F) :=
    (algebraicIndependent_empty_iff K F).mpr (algebraMap K F).injective
  obtain ⟨B,_,maxB⟩ := exists_maximal_algebraicIndependent ∅ (range x) (empty_subset _) zero
  obtain ⟨indB,sub⟩ := maxB.prop
  let : Fintype B := ((finite_range x).subset sub).fintype
  let s := Fintype.card B
  let e : Fin s ≃ B := (Fintype.equivFin B).symm
  choose site hs using (fun i:Fin s => sub (e i).prop)
  have inj : Function.Injective site := fun i j same => e.injective (Subtype.ext
    ((hs i).symm.trans ((congrArg x same).trans (hs j))))
  have bx : x ∘ site=fun i=>(e i:F) := funext hs
  have rb : range (x ∘ site)=B := by
    rw [bx];ext w;constructor
    · rintro ⟨i,rfl⟩;exact (e i).prop
    · intro mem;exact ⟨e.symm ⟨w,mem⟩,by simp⟩
  let A := Algebra.adjoin K B
  have all (i:Fin N) : IsAlgebraic A (x i) := by
    by_contra tr
    have isInd : AlgebraicIndepOn K id (insert (x i) B) := indB.insert (by
      rw [Set.image_id];exact tr)
    have incl : insert (x i) B ⊆ B := maxB.le_of_ge ⟨isInd,insert_subset (mem_range_self i) sub⟩
      (subset_insert _ _)
    have mem := incl (mem_insert (x i) B)
    exact tr (show IsAlgebraic A (x i) from isAlgebraic_algebraMap (⟨x i,Algebra.subset_adjoin mem⟩
      : A))
  let T := adjoin K B
  have toT (i:Fin N) : IsAlgebraic T (x i) :=
    (Algebra.IsAlgebraic.isAlgebraic_iff A T).mp (all i)
  let g : Fin b ⊕ Fin s → F := Sum.elim c (x ∘ site)
  have ranges : range g=range c∪B := by
    rw [←rb]
    ext w; constructor
    · rintro ⟨i,rfl⟩;rcases i with i|i
      · exact .inl ⟨i,rfl⟩
      · exact .inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
  have eqK : T.restrictScalars C=adjoin C (range g) := by
    rw [ranges];exact adjoin_adjoin_left _ _ _
  have alg (i:Fin N) : IsAlgebraic (adjoin C (range g)) (x i) := by
    rw [←eqK]
    exact toT i
  refine ⟨s,site,inj,?_,?_⟩
  · simpa using AmbientCapacity.bound x ind g alg
  · rw [bx];exact indB.comp e e.injective

end C179Ax.AdaptiveSlots
