/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part1DiagEqTransfer
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part1MoveQuery

/-!
- result: Lemma 10.1 (Preservation of nonalgebraicity)
- source: source/openai-tex/build/sections/10-geometry.tex:20-24
- step: "Suppose that the free lift were realized by c ∈ B. Include equality with c among its
  tests. To evaluate that test, the free-extension construction moves c into A, over enough of the
  chosen approximations for p. Its value is then the value of equality with an element of A."
- The free lift is the tied free lift of Theorem 6.10 (2710 "it is computed by transporting
  sufficiently long approximations in A"; `General.IsTiedFreeMixed`), evaluated on the one-point
  query `c` (`infra_10_1_move_query`); equality with `c` is read off the diagram
  (`infra_10_1_diag_eq_transfer`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- If the free lift `qB` is realized in `B`, Theorem 6.10's evaluation moves that realization
into `A` along the approximation sequence for `p`: `p` is then realized in `A`. -/
theorem infra_10_1_moved_realization {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    (p : TupleOver K S W hν A) (qB : TupleOver K S W hμ B) (e : p.idx ≃ qB.idx)
    (hsingle : Nonempty (p.idx ≃ PUnit.{u + 1}))
    (seq : ApproximationSequence p) (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hτ : 1 ≤ seq.τ)
    (hfree : General.IsTiedFreeMixed f p qB e)
    (j : qB.idx) (y : ((W.asSystem hμ B).obj (qB.val j).1).carrier)
    (hy : qB.incl.onVertex (qB.val j).1 y = (qB.val j).2) :
    ∃ i, ∃ x : ((W.asSystem hν A).obj (p.val i).1).carrier,
      p.incl.onVertex (p.val i).1 x = (p.val i).2 := by
  classical
  have hνinf : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  -- the one test: equality with `c = qB.incl y`
  let Z : PUnit.{u + 1} → Occurrence K S (W.asSystem hμ B) := fun _ => ⟨(qB.val j).1, y⟩
  have h1 : #PUnit.{u + 1} = 1 := Cardinal.mk_punit
  have hιν : #PUnit.{u + 1} < ν := by rw [h1]; exact one_lt_aleph0.trans_le hνinf
  obtain ⟨Z0, hmove⟩ := infra_10_1_move_query W hW.2.2.1 f hf hνμ seq Z hιν
  have hD := hfree seq Z Z0 hlong (by rw [h1]; exact hτ) hιν hmove
  set i := e.symm j with hi
  -- in the free lift, the lifted coordinate equals the query point
  have hR : General.infra612Anchored e qB.incl qB.val Z (Sum.inl i) =
      General.infra612Anchored e qB.incl qB.val Z (Sum.inr PUnit.unit) := by
    simp only [General.infra612Anchored, Z, hi, Equiv.apply_symm_apply]
    exact (congrArg (Sigma.mk (qB.val j).1) hy).symm
  have h2 : ∀ ρ (hρ : ρ ∈ W.eligible), #(p.idx ⊕ PUnit.{u + 1}) < ρ := by
    intro ρ hρ
    obtain ⟨eP⟩ := hsingle
    rw [mk_sum, lift_id, lift_id, h1, Cardinal.mk_congr eP, h1]
    exact lt_of_lt_of_le (by norm_num) (W.eligible_infinite ρ hρ)
  have hL := (infra_10_1_diag_eq_transfer W hW.2.1 p.host qB.host _ _ hD (h2 _ p.hν) (h2 _ qB.hν)
    (Sum.inl i) (Sum.inr PUnit.unit)).mpr hR
  simp only [typeJoint] at hL
  refine ⟨i, ?_⟩
  rw [hL]
  exact ⟨(Z0 PUnit.unit).2, rfl⟩

end
end AEC
