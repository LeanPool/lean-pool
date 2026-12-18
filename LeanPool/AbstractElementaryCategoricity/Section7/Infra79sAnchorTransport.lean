/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sAnchorAnswers
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sAnchorIso

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: the isomorphism A' ≃ X carries the anchors, and the large mark keeps its small-test answers
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal
  with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; general form of infra_78_anchor_transport.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Anchor transport: with every point of `X` hit by `toA : A' → B` over `ι`, bounded diagram
homogeneity gives `φ : X ≃ A'` carrying the anchors of an approximation sequence of `q ↾ ι`, and
`q ↾ (φ ≫ toA)` answers every small test as `q ↾ ι`. -/
theorem infra_79s_anchor_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {X A : W.Object ν hν} {B : W.Object μ hμ}
    (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hμ B))
    (toA : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hι : W.permitted (X := X) (Y := B) ι) (htoA : W.permitted (X := A) (Y := B) toA)
    (q : TupleOver K S W hμ B)
    (hT : General.IsTiedFreeMixed ι (q.restrict ι hι) q (Equiv.refl _))
    (seq : ApproximationSequence (q.restrict ι hι))
    (hanch : ∀ v x, ∃ y, toA.onVertex v y = ι.onVertex v x)
    (hidx : #q.idx < ν) (hνμ : ν ≤ μ) (hlen : seq.τ + ℵ₀ < #seq.κIndex) :
    ∃ (φ : SystemArrow K S (W.asSystem hν X) (W.asSystem hν A))
      (hφ : W.IsStructIso (X := X) (Y := A) φ),
      ∀ {β : Type u} (Z0 : β → Occurrence K S (W.asSystem hν X)),
        #β ≤ seq.τ → #β < ν →
        W.DiagramEq (X := q.host) (Y := q.host)
          (typeJoint (p := q.restrict ι hι) Z0)
          (typeJoint (p := q.restrict (SystemArrow.comp φ toA)
            (W.comp φ toA (W.structural_iso X A φ hφ) htoA)) Z0) := by
  classical
  choose y hy using hanch
  let xs : seq.κIndex × q.idx → Occurrence K S (W.asSystem hν X) :=
    fun ik => seq.family ik.1 ik.2
  let ys : seq.κIndex × q.idx → Occurrence K S (W.asSystem hν A) :=
    fun ik => ⟨(xs ik).1, y (xs ik).1 (xs ik).2⟩
  have hα : #(seq.κIndex × q.idx) < ν := seq.concat_bounded
  obtain ⟨φ, hφ, hys⟩ := infra_79s_anchor_iso X A B ι toA hι htoA xs ys hα (hα.trans_le hνμ)
    (fun ik => by
      change (⟨(xs ik).1, ι.onVertex (xs ik).1 (xs ik).2⟩ : Occurrence K S (W.asSystem hμ B)) =
        ⟨(xs ik).1, toA.onVertex (xs ik).1 (y (xs ik).1 (xs ik).2)⟩
      rw [hy])
  refine ⟨φ, hφ, fun Z0 hβτ hβν => ?_⟩
  refine infra_79s_anchor_answers ι (SystemArrow.comp φ toA) hι _ q hT seq ?_ hidx hνμ hlen
    Z0 hβτ hβν
  intro i k
  have h1 := hys (i, k)
  have h2 : y (xs (i, k)).1 (xs (i, k)).2 = φ.onVertex (xs (i, k)).1 (xs (i, k)).2 :=
    eq_of_heq (Sigma.mk.inj h1).2
  change (⟨(xs (i, k)).1, ι.onVertex (xs (i, k)).1 (xs (i, k)).2⟩ :
      Occurrence K S (W.asSystem hμ B)) =
    ⟨(xs (i, k)).1, toA.onVertex (xs (i, k)).1 (φ.onVertex (xs (i, k)).1 (xs (i, k)).2)⟩
  rw [← h2, hy]

end
end AEC
