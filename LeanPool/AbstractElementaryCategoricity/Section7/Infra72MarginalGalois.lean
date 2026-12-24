/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72FragmentDiagramScheme

/-!
On the testing tail, an arrow that agrees with `f` on a long approximation sequence of the
marginal preserves the marginal Galois type. A separating parameter list would be no longer
than that sequence, and tied freeness answers every such list by the same diagram.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

theorem infra_72_marginal_galois {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ tail.T)
    {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (ψ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hψ : W.permitted (X := A) (Y := B) ψ)
    (q : TupleOver K S W hμ A) (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (hTied : General.IsTiedFreeMixed f (q.marginal e)
      (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx))
    (hq : q.ν = μ) (hB : qB.ν = μ) (hidx : #q.idx < μ)
    (seq : ApproximationSequence (q.marginal e))
    (hfamily : ∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j))
    (hτ : tail.g (max (#uIdx) ℵ₀) ≤ seq.τ)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) :
    SameGaloisType (q.marginal e)
      ((qB.restrict ψ hψ).marginal (eB.symm.trans e))
      (Equiv.refl uIdx) (Equiv.refl uIdx) := by
  by_contra hneq
  have hu : #uIdx ≤ #q.idx :=
    Cardinal.mk_le_of_injective (f := fun k : uIdx => e.symm (Sum.inl k))
      (fun a b h => Sum.inl.inj (e.symm.injective h))
  have huμ : #uIdx < μ := hu.trans_lt hidx
  let ρ : Cardinal.{u} := max (#uIdx) ℵ₀
  have hρ : ℵ₀ ≤ ρ := le_max_right _ _
  have hρμ : ρ < μ := max_lt huμ (tail.mem hT).2.1
  have hσμ : tail.g ρ < μ := (tail.mem hT).2.2 ρ hρ hρμ
  obtain ⟨β, Y, hβ, hnot⟩ :=
    infra_72_differing_test hW tail hT (q.marginal e)
      ((qB.restrict ψ hψ).marginal (eB.symm.trans e))
      (Equiv.refl uIdx) (Equiv.refl uIdx) hq hB huμ hneq
  apply hnot
  have hβτ : #β ≤ seq.τ := hβ.trans hτ
  have hβμ : #β < μ := hβ.trans_lt hσμ
  have hsum : #(uIdx ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) huμ hβμ
  exact infra_72_marginal_test_agrees f ψ hψ q qB eB e hTied seq hfamily Y
    hlong hβτ hβμ hsum hsum

end
end AEC
