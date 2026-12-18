/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelImageTest

/-!
A nonempty bounded list in a scheme with at least one vertex is carried to the same orbit by a
same-level marked arrow when its joint with the mark is the tied free extension and an isolating
fragment has been matched on the bases. The type-joints of the two image lists agree; the pair
orbit is `infra_82_orbit_same_level_image_test`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Same-level orbit preservation, positive-length case (Lemma 8.2, aec.tex 3327).
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): returns an eligible subclass of `R` instead
of a threshold, takes `[CategoricalUnbounded K]` and the Section 8 standing assumptions `hcompIso`,
`hElig` (aec.tex 3301 "Throughout this Section, C is a working scheme whose arrows are precisely the
componentwise strong embeddings preserving its specified maps and distinguished data. In particular,
there is no additional condition on intersections or on bases"; "An unbounded output class is
asserted
under the eligible-subclass hypothesis of Convention 5.3"), and the mark marginal `hFree` that the
caller `infra_82_orbit_same_level_above` already derives (3327 "The prescribed type of the mark in
the
second base is the free extension of its type in the first base"), all needed by the final pair
isomorphism test `infra_82_orbit_same_level_image_test`. -/
theorem infra_82_orbit_same_level_image_vertex {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (_hv : Nonempty S.Vertex) (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          Nonempty ι →
          PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
          AEC.General.IsTiedFreeMixed f.onX (asTuple M.incl M.incl_arrow M.b)
            (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k))) (Equiv.refl M.bIdx) →
          AEC.General.IsTiedFreeMixed f.onX
            (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
            (asTuple N.incl N.incl_arrow
              (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
            (Equiv.refl (M.bIdx ⊕ ι)) →
          ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M.hμ M.X))
            (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
            IsIsolatingFragment
              (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
              (Equiv.refl (M.bIdx ⊕ ι)) Z →
            W.permitted (X := M.X) (Y := N.X) e →
            (∀ v, Function.Bijective (e.onVertex v)) →
            (∀ j, e.mapOcc (Z j) = f.onX.mapOcc (Z j)) →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
              (fun i => f.onY.mapOcc (t₂ i)) := by
  obtain ⟨T, hT, hTest⟩ :=
    infra_82_orbit_same_level_image_test W P hpack harr hiso hcompIso hElig R hR
  refine ⟨T, hT, ?_⟩
  intro hv M N f hMT hlev ι t₁ t₂ hι hne horb hFree htied γ Z e hfrag he hbij hmatch
  obtain ⟨α, hαb, hαX, hαY, hαt⟩ := horb
  have hfin : Finite M.bIdx :=
    Finite.of_equiv _ (M.realEq.trans (P.arity M.hμ M.X)).symm
  have hbIdx : #M.bIdx < M.μ :=
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite M.μ M.hμ)
  have hγ : #γ < M.μ := hfrag.1
  have hbι : #(M.bIdx ⊕ ι) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite M.μ M.hμ) hbIdx hι
  have hb : #((M.bIdx ⊕ ι) ⊕ γ) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite M.μ M.hμ) hbι hγ
  obtain ⟨eα, heα, hmap, hD⟩ :=
    infra_82_image_type_diagram hlev f α hαb t₁ t₂ hαt Z hb
  exact hTest hv M N f hMT hlev t₁ t₂ hι hne α hαb hαX hαY hαt hFree htied Z e hfrag he hbij
    hmatch eα heα hmap hD

end
end AEC
