/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72MarginalGalois
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72MoveIsoScheme

/-!
At one level the move isomorphism is built only after a testing-length approximation sequence
of the marginal has been included. Tied freeness on that sequence is the marginal Galois type,
and one sequence-move is then the anchored joint.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_72_tied_step_at_level {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ tail.T) {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hμ A) (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    {wι : Type u} (Wfrag : wι → Occurrence K S (W.asSystem hμ A))
    (hfrag : IsIsolatingFragment q e Wfrag)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx))
    (hq : q.ν = μ) (hB : qB.ν = μ) (hidx : #q.idx < μ)
    (seq : ApproximationSequence q)
    {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 : ι → Occurrence K S (W.asSystem hμ A))
    (hmove : General.infra78IsMoveMixed f seq Z Z0)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hιτ : #ι ≤ seq.τ) (hι : #ι < μ)
    (hTied : General.IsTiedFreeMixed f (q.marginal e)
      (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx)) :
    W.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z0)
      (General.infra612Anchored eB qB.incl qB.val Z) := by
  obtain ⟨seqU, hτU, hlongU⟩ :=
    infra_72_marginal_sequence_long tail hT q e hq hidx
  let xs : wι ⊕ ((seq.κIndex × q.idx) ⊕ (seqU.κIndex × uIdx)) →
      Occurrence K S (W.asSystem hμ A) :=
    Sum.elim Wfrag
      (Sum.elim (fun p => seq.family p.1 p.2) (fun p => seqU.family p.1 p.2))
  have hxs : #(wι ⊕ ((seq.κIndex × q.idx) ⊕ (seqU.κIndex × uIdx))) < μ := by
    rw [Cardinal.mk_sum, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hfrag.1
      (Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) seq.concat_bounded seqU.concat_bounded)
  obtain ⟨Z', ψ, hiso, hagree, hZ⟩ := infra_72_move_iso_scheme W hW f hf xs Z hxs hι
  have hψW : ∀ w, ψ.mapOcc (Wfrag w) = f.mapOcc (Wfrag w) :=
    fun w => hagree (Sum.inl w)
  have hψF : ∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j) :=
    fun i j => hagree (Sum.inr (Sum.inl (i, j)))
  have hψU : ∀ i j, ψ.mapOcc (seqU.family i j) = f.mapOcc (seqU.family i j) :=
    fun i j => hagree (Sum.inr (Sum.inr (i, j)))
  have hψ : W.permitted (X := A) (Y := B) ψ := W.structural_iso A B ψ hiso
  have hMarg :=
    infra_72_marginal_galois hW tail hT f ψ hψ q qB eB e hTied hq hB hidx seqU hψU hτU hlongU
  exact infra_72_tied_step_of_marginal W hW f hf ψ hψ q qB eB e Wfrag hfrag hExt
    hq hB hidx le_rfl hψW seq hψF Z Z' hZ Z0 hmove hlong hιτ hι hMarg

end
end AEC
