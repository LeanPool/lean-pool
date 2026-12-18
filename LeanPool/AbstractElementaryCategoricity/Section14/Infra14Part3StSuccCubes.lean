/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part2Subcubes

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:222-224
- step: Apply the extension part of Lemma 14.2.
- excerpt: Apply the extension part of Lemma 14.2. It produces $ U_{i+1^{±}} $ containing the old
  systems and the requested segments, with exactly χ new independent coordinates at every label in
  Q = {s ∈ L: $ κ_{s} = $ κ}, and none at the other labels.

The extension part of Lemma 14.2 at the fixed partitions, over the old subcubes (vertices of size
at most χ), with exactly χ added coordinates at every growing label on both sides (aec.tex 5264,
5326 "The additional piece therefore has cardinality exactly χ").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_succ_cubes (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (_hκ : γ < κ)
    {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (χ : Cardinal.{u}) (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) ≤ χ)
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ)
    (S : LiftCube D PX PY h HX HY A κ)
    (holdX : ∀ t, Model.card (S.UX.vertex t) ≤ χ) (holdY : ∀ t, Model.card (S.UY.vertex t) ≤ χ) :
    ∃ C : LiftCube D PX PY h HX HY A κ, C.rho = χ ∧
      (∀ t, Model.card (C.UX.vertex t) ≤ χ ∧ Model.card (C.UY.vertex t) ≤ χ) ∧
      (∀ t x, x ∈ reqX t → x ∈ Set.range (C.intoX.onVertex t)) ∧
      (∀ t y, y ∈ reqY t → y ∈ Set.range (C.intoY.onVertex t)) ∧
      (∃ (keepX : GeometricArrow K S.UX C.UX) (keepY : GeometricArrow K S.UY C.UY),
        keepX.IsPointed S.PUX C.PUX ∧ keepY.IsPointed S.PUY C.PUY ∧
        (∀ t, (C.intoX.onVertex t).comp (keepX.onVertex t) = S.intoX.onVertex t) ∧
        (∀ t, (C.intoY.onVertex t).comp (keepY.onVertex t) = S.intoY.onVertex t)) ∧
      ∀ s (hs : s ∈ L), A.kappa s = κ →
        #↥(C.imgX s hs \ S.imgX s hs) = χ ∧ #↥(C.imgY s hs \ S.imgY s hs) = χ := by
  classical
  have hχ0 : aleph0 ≤ χ := hγ.trans hχ
  let rX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier :=
    fun t => reqX t ∪ Set.range (S.intoX.onVertex t)
  let rY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier :=
    fun t => reqY t ∪ Set.range (S.intoY.onVertex t)
  have hreqXt : ∀ t, #(reqX t) ≤ χ := fun t =>
    (mk_le_of_injective (f := fun x : reqX t => (⟨t, x⟩ : Σ t, {x // x ∈ reqX t}))
      (fun a b hab => by simpa using hab)).trans hreqX
  have hreqYt : ∀ t, #(reqY t) ≤ χ := fun t =>
    (mk_le_of_injective (f := fun x : reqY t => (⟨t, x⟩ : Σ t, {x // x ∈ reqY t}))
      (fun a b hab => by simpa using hab)).trans hreqY
  have hrX : #(Σ t, {x // x ∈ rX t}) ≤ χ :=
    su_card_sigma (fun t => rX t) hχ0 (fun t => su_card_union hχ0 (hreqXt t)
      (mk_range_le.trans (by simpa [Model.card] using holdX t)))
  have hrY : #(Σ t, {y // y ∈ rY t}) ≤ χ :=
    su_card_sigma (fun t => rY t) hχ0 (fun t => su_card_union hχ0 (hreqYt t)
      (mk_range_le.trans (by simpa [Model.card] using holdY t)))
  obtain ⟨UX, UY, PUX, PUY, intoX, intoY, hexact, hcards, hptX, hptY, -, -, hreqXc, hreqYc,
      hretX, hretY, hpieces, hfaceR, hold⟩ :=
    infra_14_2_subcubes K D hD γ χ κ A X Y PX PY h hpt hassign htop hγ hls0 hγ0 hγΔ hγbasis hχ hχκ
      hmax hreach hsmall HX HY hcard hspanX hspanY hbasX hbasY hface rX rY hrX hrY
  obtain ⟨keepX, keepY, hkX, hkY, hcX, hcY, hfresh⟩ :=
    hold S.UX S.UY S.PUX S.PUY S.intoX S.intoY S.ptX S.ptY holdX holdY
      (fun s hs => (S.pieceX s hs).trans_subset Set.inter_subset_left)
      (fun s hs => (S.pieceY s hs).trans_subset Set.inter_subset_left)
      (fun t x hx => Or.inr hx) (fun t y hy => Or.inr hy)
  let C : LiftCube D PX PY h HX HY A κ :=
    { UX := UX, UY := UY, PUX := PUX, PUY := PUY, intoX := intoX, intoY := intoY,
      ptX := hptX, ptY := hptY,
      pieceX := fun s hs => (hexact s hs).1, pieceY := fun s hs => (hexact s hs).2,
      retainX := hretX, retainY := hretY,
      retainPieceX := fun s hs hk => ((hpieces s hs).2.2.1 hk).1,
      retainPieceY := fun s hs hk => ((hpieces s hs).2.2.1 hk).2,
      face := hfaceR, rho := χ, rho_ge := hχ, rho_lt := hχκ,
      growX := fun s hs hk => ((hpieces s hs).2.2.2 hk).1,
      growY := fun s hs hk => ((hpieces s hs).2.2.2 hk).2,
      smallX := fun t => (hcards t).1.trans_lt hχκ,
      smallY := fun t => (hcards t).2.trans_lt hχκ }
  refine ⟨C, rfl, hcards, fun t x hx => hreqXc t x (Or.inl hx), fun t y hy =>
    hreqYc t y (Or.inl hy),
    ⟨keepX, keepY, hkX, hkY, hcX, hcY⟩, ?_⟩
  intro s hs hk
  obtain ⟨FX, FY, hFX, hFY, hFXs, hFYs, hFXd, hFYd⟩ := hfresh s hs hk
  have imgXc : #(C.imgX s hs) = χ := by
    change #(intoX.onVertex s '' UX.piece s hs) = χ
    rw [mk_image_eq (intoX.onVertex s).injective]; exact ((hpieces s hs).2.2.2 hk).1
  have imgYc : #(C.imgY s hs) = χ := by
    change #(intoY.onVertex s '' UY.piece s hs) = χ
    rw [mk_image_eq (intoY.onVertex s).injective]; exact ((hpieces s hs).2.2.2 hk).2
  constructor
  · refine le_antisymm ((mk_le_mk_of_subset Set.sdiff_subset).trans imgXc.le) ?_
    rw [← hFX]
    refine mk_le_mk_of_subset fun a ha => ⟨hFXs ha, ?_⟩
    rintro ⟨b, -, hb⟩
    exact hFXd a ha b hb
  · refine le_antisymm ((mk_le_mk_of_subset Set.sdiff_subset).trans imgYc.le) ?_
    rw [← hFY]
    refine mk_le_mk_of_subset fun a ha => ⟨hFYs ha, ?_⟩
    rintro ⟨b, -, hb⟩
    exact hFYd a ha b hb

end
end AEC
