/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelImageEmpty
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelImagePos

/-!
The approximation calculation and the testing bound show that it transports the whole joint type.
The first part of the Lemma gives an isomorphism of the pairs taking the old tuple to its image.
An empty list is fixed by the identity of the target pair. A nonempty list is a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Same-level orbit preservation, image step (Lemma 8.2, aec.tex 3327).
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
theorem infra_82_orbit_same_level_image {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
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
  obtain ⟨T, hT, hpos⟩ :=
    infra_82_orbit_same_level_image_pos W P hpack harr hiso hcompIso hElig R hR
  refine ⟨T, hT, ?_⟩
  intro M N f hMT hlev ι t₁ t₂ hι horb hFree htied γ Z e hfrag he hbij hmatch
  by_cases hE : IsEmpty ι
  · exact infra_82_orbit_same_level_image_empty W P hpack harr hiso R hR
      M N f (hT.1 hMT) hlev t₁ t₂ hE
  · exact hpos M N f hMT hlev t₁ t₂ hι (not_isEmpty_iff.mp hE) horb hFree htied Z e
      hfrag he hbij hmatch

end
end AEC
