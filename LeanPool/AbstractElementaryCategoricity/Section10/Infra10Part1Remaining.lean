/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part1MovedRealization

/-!
# Lemma 10.1

A realization of the free lift in `B` moves into `A` (`infra_10_1_moved_realization`) and then
contradicts nonalgebraicity of `p`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_1_assemble`: the free lift of a nonalgebraic
singleton is nonalgebraic. -/
theorem infra_10_1_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    (p : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (e : p.idx ≃ qB.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (hp : ∀ i (x : ((W.asSystem hν A).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2)
    (seq : ApproximationSequence p) (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hτ : 1 ≤ seq.τ)
    (hfree : General.IsTiedFreeMixed f p qB e) :
    ∀ j (y : ((W.asSystem hμ B).obj (qB.val j).1).carrier),
      qB.incl.onVertex (qB.val j).1 y ≠ (qB.val j).2 := by
  intro j y hy
  obtain ⟨i, x, hx⟩ :=
    infra_10_1_moved_realization W hW f hf hνμ p qB e hsingle seq hlong hτ hfree j y hy
  exact (hp i x hx).elim

end
end AEC
