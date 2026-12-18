/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.SplitLastAxis
public import LeanPool.AbstractElementaryCategoricity.Section12.StepOfShape
public import LeanPool.AbstractElementaryCategoricity.Section11.Repiece
public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Results
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Split
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbExchange
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3FailImageWitness

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:83-84
- step: (b3) the plus child: Y's upper layer, re-pieced by the images of the pieces of X⁻ under e
  followed by Y's layer map, together with Y's upper pieces, is pointed and uniform, and X⁻ →e X⁺ →
  Y⁺ is a pointed step of shape Q into it.
- excerpt: aec.tex 4684 "The boundary prescription gives a full system isomorphism e: X⁻ ≃ X⁺";
  4710 "using e on the plus base"; 4494 "Extend chosen basis pieces at every step"; 4360 "Replacing
  H_s by any basis of the same flat over its lower span".
- note: proved (Dec 15) from `infra_11_5_split` (Lemma 11.5 split of Y),
  `infra_12_3_fail_image_witness` (e-images of X⁻'s pieces) and `infra_11_10_tb_exchange` (Lemma
  11.4 exchange). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_failing`
  (split into minus child, image witness, plus child, reindexing, failing lists and assembly); no
  hypothesis beyond `infra_12_3_up_failing`'s own. INTERPRETATION: e need not carry the named
  pieces of X⁻ to those of Y's lower layer, so the plus child is Y⁺ with the exchanged pieces
  (Lemma 11.4, 4360); its vertices and inclusions are Y⁺'s.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_fail_plus (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {m : ℕ}
    {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L) (hup : UpwardClosed L Q) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
      ∀ (X Y : GeometricSystem K (m + 1) (extendFamily m L Q))
        (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ (PXm : (X.lowerLayer hL).IsPointed D), (∀ t, PXm.copy t = PX.copy (castUp m t)) →
          (X.lowerLayer hL).UniformAt μ →
          ∃ (P : ∀ s, s ∈ L → Set ((Y.upperLayer hL hQ).vertex s).carrier)
            (PYp : ((Y.upperLayer hL hQ).repiece P).IsPointed D),
            (∀ t, PYp.copy t = PY.copy (withLast m t)) ∧
            ((Y.upperLayer hL hQ).repiece P).UniformAt μ ∧
            ∃ g : GeometricArrow K (X.lowerLayer hL) ((Y.upperLayer hL hQ).repiece P),
              (∀ s x, g.onVertex s x = Y.layerMap hL hQ s (h.splitLower hL s x)) ∧
              g.IsPointed PXm PYp ∧ g.IsStepOfShape Q μ := by
  classical
  obtain ⟨θ, hθ⟩ := infra_11_5_split K D hD hls0 hL
  refine ⟨max θ ℵ₀, fun μ hμ X Y PX PY hX hY h hh PXm hcm hXm => ?_⟩
  have hμθ : θ ≤ μ := (le_max_left _ _).trans hμ
  have hμinf : ℵ₀ ≤ μ := (le_max_right _ _).trans hμ
  obtain ⟨PYm, PYp, hcYm, hcYp, hYm, hYp, gY, hgY, hgYp, hpe, hQc, hnQ⟩ :=
    hθ μ hμθ Q hQ hup Y PY hY
  let e := h.splitLower hL
  have he_comm : ∀ (s t : Finset (Fin m)) (hst : s ⊆ t) (x : ((X.lowerLayer hL).vertex s).carrier),
      e t ((X.lowerLayer hL).le hst x) = (Y.lowerLayer hL).le hst (e s x) := fun s t hst x =>
    DFunLike.congr_fun (h.comm _ _ (castUp_ne_univ s) (castUp_ne_univ t) (castUp_mono hst)) x
  have he_pt : ∀ t (a : D.M0.carrier), e t (PXm.copy t a) = PYm.copy t a := fun t a => by
    rw [hcm, hcYm]; exact hh _ _ a
  let R := fun s (hs : s ∈ L) => e s '' (X.lowerLayer hL).piece s hs
  have hR : (Y.lowerLayer hL).IsWitnessingPartition R :=
    infra_12_3_fail_image_witness K hD hls0 PXm PYm e (fun s => h.onFace_strong _ _) he_comm
      he_pt PXm.piece_witnessing
  obtain ⟨hw, hdisj⟩ := infra_11_10_tb_exchange K hD hls0 PYm PYp gY hgYp
    (fun s hs => Y.upperComplement s hs) hpe R hR
  let P := fun s (hs : s ∈ L) => gY.onVertex s '' R s hs ∪ Y.upperComplement s hs
  let PYp' : ((Y.upperLayer hL hQ).repiece P).IsPointed D := PYp.repiece P hw
  have hcXm : (X.lowerLayer hL).LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PXm.copy t).injective
  let f : PointedSystemEmb PXm PYp' :=
    { onVertex := fun t => (gY.onVertex t).comp (e t).toEmbedding
      onVertex_strong := fun t => K.strong_trans _ _ (h.onFace_strong _ _) (gY.onVertex_strong t)
      comm := fun {s t} hst => by
        ext x
        change gY.onVertex t (e t ((X.lowerLayer hL).le hst x)) =
          (Y.upperLayer hL hQ).le hst (gY.onVertex s (e s x))
        rw [he_comm]
        exact DFunLike.congr_fun (gY.comm hst) (e s x)
      pointed := fun t => by
        ext a
        change gY.onVertex t (e t (PXm.copy t a)) = PYp.copy t a
        rw [he_pt]
        exact DFunLike.congr_fun (hgYp t) a }
  have himg : ∀ s (hs : s ∈ L), f.onVertex s '' (X.lowerLayer hL).piece s hs =
      gY.onVertex s '' R s hs := fun s hs => by
    rw [← Set.image_comp]; rfl
  let g := f.toGeometricArrow hD hls0 hcXm (fun s hs => by
    rw [himg]; exact Set.subset_union_left)
  have hcp : ∀ s (hs : s ∈ L), g.complementaryPiece s hs = Y.upperComplement s hs := by
    intro s hs
    change P s hs \ f.onVertex s '' (X.lowerLayer hL).piece s hs = _
    erw [himg s hs]
    exact Set.union_sdiff_cancel_left (Set.disjoint_iff.mp (hdisj s hs))
  refine ⟨P, PYp', fun t => hcYp t, ⟨hYp.1, fun s hs => ?_⟩, g, fun s x => ?_, fun t => f.pointed t,
    ⟨hQ, hup, fun s hs hq => ?_, fun s hs hq => ?_⟩⟩
  · change #(P s hs) = μ
    have hA : #(gY.onVertex s '' R s hs) = μ := by
      rw [Cardinal.mk_image_eq (gY.onVertex s).injective, Cardinal.mk_image_eq (e s).injective,
        (X.lowerLayer hL).piece_card, hXm.2 s hs]
    have hB : #(Y.upperComplement s hs) ≤ μ := by
      by_cases hq : s ∈ Q
      · exact (hQc s hs hq).le
      · rw [hnQ s hs hq]; simp
    apply le_antisymm
    · calc #(P s hs) ≤ #(gY.onVertex s '' R s hs) + #(Y.upperComplement s hs) :=
            Cardinal.mk_union_le _ _
        _ ≤ μ + μ := add_le_add hA.le hB
        _ = μ := Cardinal.add_eq_self hμinf
    · rw [← hA]; exact Cardinal.mk_le_mk_of_subset Set.subset_union_left
  · change gY.onVertex s (e s x) = _
    rw [hgY]
  · rw [GeometricArrow.complementaryRank, hcp s hs]
    exact hQc s hs hq
  · rw [GeometricArrow.complementaryRank, hcp s hs, hnQ s hs hq]
    simp

end
end AEC
