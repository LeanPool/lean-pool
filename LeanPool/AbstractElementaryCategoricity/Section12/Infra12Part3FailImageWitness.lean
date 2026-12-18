/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.SplitLastAxis
public import LeanPool.AbstractElementaryCategoricity.Section11.GLObjectCode

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:145-147
- step: (b2) the image of a witnessing partition under a pointed system isomorphism (vertexwise
  strong K-isomorphisms commuting with the inclusions and the copies) is a witnessing partition;
  used for the e-images of the pieces of X⁻ in the lower layer of Y.
- excerpt: aec.tex 4710 "Transport the minus and plus extensions along this return isomorphism,
  using e on the plus base."; 4684 "The boundary prescription gives a full system isomorphism e: X⁻
  ≃ X⁺"; 4360 (Lemma 11.4) "Replacing H_s by any basis of the same flat over its lower span".
- note: proved (Dec 15) from `GLObjectCode.imageWitnessEmb` (the image-witness lemma of Section 11,
  now stated for pointed system embeddings; `imageWitness` is its corollary). Split (Dec 15),
  REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_failing` (split into minus child, image
  witness, plus child, reindexing, failing lists and assembly); no hypothesis beyond
  `infra_12_3_up_failing`'s own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_fail_image_witness (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (e : ∀ t, (X.vertex t).carrier ≃[K.τ] (Y.vertex t).carrier)
    (he_strong : ∀ t, K.Strong (e t).toEmbedding)
    (he_comm : ∀ (s t : Finset (Fin n)) (hst : s ⊆ t) (x : (X.vertex s).carrier),
      e t (X.le hst x) = Y.le hst (e s x))
    (he_pt : ∀ t (a : D.M0.carrier), e t (PX.copy t a) = PY.copy t a)
    {R : ∀ s, s ∈ L → Set (X.vertex s).carrier} (hR : X.IsWitnessingPartition R) :
    Y.IsWitnessingPartition (fun s hs => e s '' R s hs) := by
  have hcX : X.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy t).injective
  let f : PointedSystemEmb PX PY :=
    { onVertex := fun t => (e t).toEmbedding
      onVertex_strong := he_strong
      comm := fun {s t} hst => by ext x; exact he_comm s t hst x
      pointed := fun t => by ext a; exact he_pt t a }
  exact GLObjectCode.imageWitnessEmb hD hls0 hcX f (fun t => (e t).bijective) hR

end
end AEC
