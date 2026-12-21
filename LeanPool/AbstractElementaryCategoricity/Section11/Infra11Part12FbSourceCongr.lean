/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/06-calculus.tex:574-576
- step: tied freeness of a lift depends only on the Galois type of the tuple it lifts: a lift of q'
  tied free over A is a tied free lift of every q with the same Galois type over A.
- excerpt: aec.tex 2688 "realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $
  over $ A $, denoted $ p \otimes q $, is independent of all choices."
- note: proved (Dec 15) from infra_79s_tiedFreeMixed_left_congr and
  infra_79s_diagramEq_of_sameGalois. REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_congr`
  (step (b) of its plan). The product p ⊗ q reads only the type q, so a tied free lift of a tuple
  q' with tp(q') = tp(q) serves for q.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Tied freeness of a lift is invariant under Galois-type equality of the lifted tuple
(aec.tex 2688). -/
theorem infra_11_12_fb_source_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (q q' : TupleOver K S W hν A) (y : TupleOver K S W hμ B)
    (eq : q.idx ≃ q'.idx) (e' : q'.idx ≃ y.idx)
    (hlen : #q.idx < ν) (hgal : SameGaloisType q q' eq (Equiv.refl _))
    (htied : General.IsTiedFreeMixed f q' y e') :
    General.IsTiedFreeMixed f q y (eq.trans e') := by
  have hlen' : #q'.idx < ν := (Cardinal.mk_congr eq).symm.trans_lt hlen
  exact infra_79s_tiedFreeMixed_left_congr f (q := q') (q' := q) (qB := y) e' eq htied
    (fun {β} Z hβ => by
      have hs : #(q'.idx ⊕ β) < ν := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hlen' hβ
      have D := infra_79s_diagramEq_of_sameGalois hgal Z
        (infra_79s_lt_host q (alignJoint eq (typeJoint (p := q) Z)) hs)
        (infra_79s_lt_host q' (alignJoint (Equiv.refl _) (typeJoint (p := q') Z)) hs)
      refine infra_79s_dEq_transport D (Equiv.sumCongr eq (Equiv.refl β)) ?_ ?_
      · rintro (k | x)
        · change typeJoint (p := q) Z (Sum.inl k) = typeJoint (p := q) Z (Sum.inl (eq.symm (eq k)))
          rw [Equiv.symm_apply_apply]
        · rfl
      · rintro (k | x) <;> rfl)

end
end AEC
