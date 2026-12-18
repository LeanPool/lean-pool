/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StCubes
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StRestrict
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StInitAssign

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:218-222
- step: The induction hypothesis at that maximum supplies f_0.
- excerpt: For the initial stage, choose χ < κ bounding γ, the retained pieces, and the sizes of
  the requested initial enumeration segments. Apply Lemma 14.2 on both sides. This gives systems
  with the same piece sizes and maximum below κ, whose proper-face maps are the restrictions of the
  given prescription. The induction hypothesis at that maximum supplies $ f_{0}. $

Initial stage (aec.tex 5262). Assembly (to be written) from `infra_14_3_st_cubes`,
`infra_14_3_st_restrict`, `infra_14_3_st_init_assign` and the induction hypothesis.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_initial (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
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
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ) :
    ∃ S : LiftStage D PX PY h HX HY A κ, S.rho = χ ∧
      (∀ t, Model.card (S.UX.vertex t) ≤ χ ∧ Model.card (S.UY.vertex t) ≤ χ) ∧
      (∀ t x, x ∈ reqX t → x ∈ Set.range (S.intoX.onVertex t)) ∧
      (∀ t y, y ∈ reqY t → y ∈ Set.range (S.intoY.onVertex t)) := by
  obtain ⟨A0, hA0s, hA0g, hA0κ⟩ := infra_14_3_st_init_assign A hmax hχ hχκ hsmall
  obtain ⟨C, hCρ, hCcard, hCreqX, hCreqY⟩ :=
    infra_14_3_st_cubes K D hD hγ hls0 hγ0 hγΔ hγbasis hκ hL A X Y PX PY hassign hmax hreach h hpt
      htop HX HY hcard hspanX hspanY hbasX hbasY hface χ hχ hχκ hsmall reqX reqY hreqX hreqY
  obtain ⟨h', hpt', happ⟩ := infra_14_3_st_restrict hpt C
  have hassign0 : ∀ s (hs : s ∈ L),
      C.UX.pieceRank s hs = A0.kappa s ∧ C.UY.pieceRank s hs = A0.kappa s := by
    intro s hs
    rw [← C.UX.piece_card s hs, ← C.UY.piece_card s hs]
    by_cases hk : A.kappa s < κ
    · rw [hA0s s hs hk]
      have eX : #(C.UX.piece s hs) = #(HX s hs) := by
        rw [← C.retainPieceX s hs hk]; exact (mk_image_eq (C.intoX.onVertex s).injective).symm
      have eY : #(C.UY.piece s hs) = #(HY s hs) := by
        rw [← C.retainPieceY s hs hk]; exact (mk_image_eq (C.intoY.onVertex s).injective).symm
      exact ⟨eX.trans (hcard s hs).1, eY.trans (hcard s hs).2⟩
    · have hk' : A.kappa s = κ := le_antisymm (hmax s hs) (not_lt.mp hk)
      rw [hA0g s hs hk', C.growX s hs hk', C.growY s hs hk', hCρ]
      exact ⟨rfl, rfl⟩
  obtain ⟨e, -, hept, heface⟩ :=
    ih hL A0 C.UX C.UY C.PUX C.PUY hassign0 hA0κ h' hpt'
  refine ⟨{ toLiftCube := C, top := e, top_pt := hept, top_face := ?_ }, hCρ, hCcard, hCreqX,
    hCreqY⟩
  intro s hs x
  rw [heface s hs x]
  have := DFunLike.congr_fun (C.intoY.comm (Finset.subset_univ s)) (h'.onFace s hs x)
  simp only [Language.Embedding.comp_apply] at this
  rw [this, happ s hs x]
  rfl

end
end AEC
