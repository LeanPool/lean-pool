/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StSuccCubes
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StRestrict
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StFull
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StUpclosed
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StGlue
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StExtAssign
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StLayerBdry

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:222-224
- step: Suppose U_i± and f_i are given.
- excerpt: Suppose $ U_{i^{±}} $ and $ f_{i} $ are given. Choose a cardinal χ < κ which bounds γ,
  all retained piece sizes, all old vertex sizes, and the next requested enumeration segments. ...
  Apply the extension part of Lemma 14.2. ... Add a new last axis k. ... The cardinal induction
  hypothesis applies to this shape as well, since it is simultaneous in the number of axes and its
  maximum decreased. It yields an isomorphism of the new tops extending $ f_{i} $ and all the
  enlarged proper-face maps. This is the required $ f_{i+1}. $

Successor stage (aec.tex 5264–5270). Assembly (to be written) from `infra_14_3_st_succ_cubes`,
`infra_14_3_st_restrict`, `infra_14_3_st_full`, `infra_14_3_st_upclosed`, `infra_14_3_st_glue`,
`infra_14_3_st_ext_assign`, `infra_14_3_st_layer_bdry` and the induction hypothesis on L'.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem growthComplement_image {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {U V X : GeometricSystem K n L}
    (keep : GeometricArrow K U V) (i : GeometricArrow K U X) (j : GeometricArrow K V X)
    (comm : ∀ s, (j.onVertex s).comp (keep.onVertex s) = i.onVertex s)
    (s : Finset (Fin n)) (hs : s ∈ L) :
    j.onVertex s '' (V.piece s hs \ keep.onVertex s '' U.piece s hs) =
      j.onVertex s '' V.piece s hs \ i.onVertex s '' U.piece s hs := by
  rw [Set.image_sdiff (j.onVertex s).injective, Set.image_image]
  have e : (fun w => j.onVertex s (keep.onVertex s w)) = i.onVertex s :=
    funext (fun w => DFunLike.congr_fun (comm s) w)
  rw [e]

open Classical in
private theorem stagePiece_card {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {γ κ ρ : Cardinal.{u}}
    (A : CardinalAssignment n L γ) (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ)
    {U X : GeometricSystem K n L} (into : GeometricArrow K U X)
    (H : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(H s hs) = A.kappa s)
    (retain : ∀ s (hs : s ∈ L), A.kappa s < κ → into.onVertex s '' U.piece s hs = H s hs)
    (grow : ∀ s (hs : s ∈ L), A.kappa s = κ → #(U.piece s hs) = ρ)
    (s : Finset (Fin n)) (hs : s ∈ L) :
    #(U.piece s hs) = if A.kappa s < κ then A.kappa s else ρ := by
  split_ifs with hk
  · calc
      #(U.piece s hs) = #(into.onVertex s '' U.piece s hs) :=
        (mk_image_eq (into.onVertex s).injective).symm
      _ = A.kappa s := by rw [retain s hs hk, hcard]
  · exact grow s hs (le_antisymm (hmax s hs) (not_lt.mp hk))

private theorem infra_14_3_st_succ_assignment
    {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {γ κ : Cardinal.{u}} {D : MinimalData K}
    {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}
    {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    (A : CardinalAssignment n L γ)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ)
    (S : LiftStage D PX PY h HX HY A κ)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (χ : Cardinal.{u}) (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (holdX : ∀ t, Model.card (S.UX.vertex t) ≤ χ)
    (hρS : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ S.rho) :
    ∃ (Q : Set (Finset (Fin n))) (σ : Finset (Fin n) → Cardinal.{u})
      (A' : CardinalAssignment (n + 1) (extendFamily n L Q) γ),
      Q ⊆ L ∧ UpwardClosed L Q ∧
      (∀ s, s ∈ Q → s ∈ L ∧ A.kappa s = κ) ∧
      (∀ s, s ∈ L → s ∉ Q → A.kappa s < κ) ∧
      (∀ s (hs : s ∈ L), #(S.UX.piece s hs) = if A.kappa s < κ then A.kappa s else S.rho) ∧
      (∀ s (hs : s ∈ L), #(S.UY.piece s hs) = if A.kappa s < κ then A.kappa s else S.rho) ∧
      (∀ s, s ∈ L → σ s = if A.kappa s < κ then A.kappa s else S.rho) ∧
      (∀ s, s ∈ L → γ ≤ σ s) ∧
      (∀ s t, s ∈ L → t ∈ L → s ⊆ t → σ s ≤ σ t) ∧
      (∀ s, s ∈ L → σ s ≤ χ) ∧
      (∀ s, s ∈ L → A'.kappa (castUp n s) = σ s) ∧
      (∀ s, s ∈ Q → A'.kappa (withLast n s) = χ) ∧
      ∀ t, t ∈ extendFamily n L Q → A'.kappa t < κ := by
  classical
  -- the growing labels Q = {s ∈ L : κ_s = κ}
  let Q : Set (Finset (Fin n)) := {s | s ∈ L ∧ A.kappa s = κ}
  have hQ : Q ⊆ L := fun s hs => hs.1
  have hQu : UpwardClosed L Q := infra_14_3_st_upclosed A hmax
  have hlt : ∀ s (hs : s ∈ L), s ∉ Q → A.kappa s < κ := fun s hs hnq =>
    lt_of_le_of_ne (hmax s hs) (fun e => hnq ⟨hs, e⟩)
  -- old piece sizes
  have hσX := stagePiece_card A hmax S.intoX HX (fun s hs => (hcard s hs).1)
    S.retainPieceX S.growX
  have hσY := stagePiece_card A hmax S.intoY HY (fun s hs => (hcard s hs).2)
    S.retainPieceY S.growY
  let σ : Finset (Fin n) → Cardinal.{u} := fun s =>
    haveI := Classical.propDecidable (s ∈ L)
    if s ∈ L then (if A.kappa s < κ then A.kappa s else S.rho) else γ
  have hσ : ∀ s, s ∈ L → σ s = if A.kappa s < κ then A.kappa s else S.rho := fun s hs => by
    simp [σ, hs]
  have hσγ : ∀ s, s ∈ L → γ ≤ σ s := by
    intro s hs
    rw [hσ s hs]
    split_ifs
    · exact A.lower s hs
    · exact S.rho_ge
  have hσmono : ∀ s t, s ∈ L → t ∈ L → s ⊆ t → σ s ≤ σ t := by
    intro s t hs ht hst
    rw [hσ s hs, hσ t ht]
    split_ifs with h1 h2 h2
    · exact A.mono s t hs ht hst
    · exact hρS s hs h1
    · exact absurd (lt_of_le_of_lt (le_antisymm (hmax s hs)
      (not_lt.mp h1) ▸ A.mono s t hs ht hst) h2)
        (lt_irrefl _)
    · exact le_rfl
  have hσχ : ∀ s, s ∈ L → σ s ≤ χ := by
    intro s hs
    rw [hσ s hs]
    split_ifs with hk
    · exact hsmall s hs hk
    · rw [← S.growX s hs (le_antisymm (hmax s hs) (not_lt.mp hk))]
      exact (mk_set_le _).trans (holdX s)
  obtain ⟨A', hA'old, hA'new, hA'lt⟩ := infra_14_3_st_ext_assign hQ σ hσγ hσmono hσχ hχ hχκ
  exact ⟨Q, σ, A', hQ, hQu, (fun s hs => hs), hlt, hσX, hσY, hσ, hσγ, hσmono, hσχ,
    hA'old, hA'new, hA'lt⟩

private theorem infra_14_3_st_succ_complements
    {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {γ κ : Cardinal.{u}} {D : MinimalData K}
    {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}
    {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    (A : CardinalAssignment n L γ) (χ : Cardinal.{u})
    (S : LiftStage D PX PY h HX HY A κ) (C : LiftCube D PX PY h HX HY A κ)
    (keepX : GeometricArrow K S.UX C.UX) (keepY : GeometricArrow K S.UY C.UY)
    (compX : ∀ s, (C.intoX.onVertex s).comp (keepX.onVertex s) = S.intoX.onVertex s)
    (compY : ∀ s, (C.intoY.onVertex s).comp (keepY.onVertex s) = S.intoY.onVertex s)
    (hgrow : ∀ s (hs : s ∈ L), A.kappa s = κ →
      #↥(C.imgX s hs \ S.imgX s hs) = χ ∧ #↥(C.imgY s hs \ S.imgY s hs) = χ)
    (Q : Set (Finset (Fin n)))
    (hlt : ∀ s (_hs : s ∈ L), s ∉ Q → A.kappa s < κ) :
    ∃ (CX' : ∀ s, s ∈ L → Set (C.UX.vertex s).carrier)
      (CY' : ∀ s, s ∈ L → Set (C.UY.vertex s).carrier),
      IsPieceExtension keepX CX' ∧ IsPieceExtension keepY CY' ∧
      (∀ s (hs : s ∈ L), s ∉ Q → CX' s hs = ∅) ∧
      (∀ s (hs : s ∈ L), s ∉ Q → CY' s hs = ∅) ∧
      (∀ s (hs : s ∈ L), A.kappa s = κ → #(CX' s hs) = χ) ∧
      (∀ s (hs : s ∈ L), A.kappa s = κ → #(CY' s hs) = χ) := by
  classical
  -- the complementary pieces of the growth arrows
  let CX' : ∀ s, s ∈ L → Set (C.UX.vertex s).carrier := fun s hs =>
    C.UX.piece s hs \ keepX.onVertex s '' S.UX.piece s hs
  let CY' : ∀ s, s ∈ L → Set (C.UY.vertex s).carrier := fun s hs =>
    C.UY.piece s hs \ keepY.onVertex s '' S.UY.piece s hs
  have hCX : IsPieceExtension keepX CX' := fun s hs =>
    ⟨Set.disjoint_sdiff_right, Set.union_sdiff_cancel (keepX.extends_piece s hs)⟩
  have hCY : IsPieceExtension keepY CY' := fun s hs =>
    ⟨Set.disjoint_sdiff_right, Set.union_sdiff_cancel (keepY.extends_piece s hs)⟩
  have hCXn : ∀ s (hs : s ∈ L), s ∉ Q → CX' s hs = ∅ := by
    intro s hs hnq
    apply Set.image_eq_empty.mp
    rw [growthComplement_image keepX S.intoX C.intoX compX s hs,
      C.retainPieceX s hs (hlt s hs hnq), S.retainPieceX s hs (hlt s hs hnq)]
    exact Set.sdiff_eq_empty.mpr le_rfl
  have hCYn : ∀ s (hs : s ∈ L), s ∉ Q → CY' s hs = ∅ := by
    intro s hs hnq
    apply Set.image_eq_empty.mp
    rw [growthComplement_image keepY S.intoY C.intoY compY s hs,
      C.retainPieceY s hs (hlt s hs hnq), S.retainPieceY s hs (hlt s hs hnq)]
    exact Set.sdiff_eq_empty.mpr le_rfl
  have hCXc : ∀ s (hs : s ∈ L), A.kappa s = κ → #(CX' s hs) = χ := by
    intro s hs hk
    rw [← mk_image_eq (C.intoX.onVertex s).injective,
      growthComplement_image keepX S.intoX C.intoX compX s hs]
    exact (hgrow s hs hk).1
  have hCYc : ∀ s (hs : s ∈ L), A.kappa s = κ → #(CY' s hs) = χ := by
    intro s hs hk
    rw [← mk_image_eq (C.intoY.onVertex s).injective,
      growthComplement_image keepY S.intoY C.intoY compY s hs]
    exact (hgrow s hs hk).2
  exact ⟨CX', CY', hCX, hCY, hCXn, hCYn, hCXc, hCYc⟩

theorem infra_14_3_st_succ (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ)
    (S : LiftStage D PX PY h HX HY A κ)
    (holdX : ∀ t, Model.card (S.UX.vertex t) ≤ χ) (holdY : ∀ t, Model.card (S.UY.vertex t) ≤ χ)
    (hρS : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ S.rho) :
    ∃ T : LiftStage D PX PY h HX HY A κ, S.Le T ∧ T.rho = χ ∧
      (∀ t, Model.card (T.UX.vertex t) ≤ χ ∧ Model.card (T.UY.vertex t) ≤ χ) ∧
      (∀ t x, x ∈ reqX t → x ∈ Set.range (T.intoX.onVertex t)) ∧
      (∀ t y, y ∈ reqY t → y ∈ Set.range (T.intoY.onVertex t)) ∧
      ∀ s (hs : s ∈ L), A.kappa s = κ →
        #↥(T.imgX s hs \ S.imgX s hs) = χ ∧ #↥(T.imgY s hs \ S.imgY s hs) = χ := by
  obtain ⟨C, hCρ, hCcard, hCreqX, hCreqY, ⟨keepX, keepY, hkXp, hkYp, compX, compY⟩, hgrow⟩ :=
    infra_14_3_st_succ_cubes K D hD hγ hls0 hγ0 hγΔ hγbasis hκ hL A X Y PX PY hassign hmax hreach h
      hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface χ hχ hχκ hsmall reqX reqY hreqX hreqY
      S.toLiftCube holdX holdY
  obtain ⟨φS, hφS_face, hφS_top, hφS_comm, hφS_pt⟩ := infra_14_3_st_full hpt S
  obtain ⟨h'C, hpt'C, happC⟩ := infra_14_3_st_restrict hpt C
  obtain ⟨Q, σ, A', hQ, hQu, hQspec, hlt, hσX, hσY, hσ, hσγ, hσmono, hσχ,
      hA'old, hA'new, hA'lt⟩ :=
    infra_14_3_st_succ_assignment A hmax S hcard χ hχ hχκ hsmall holdX hρS
  obtain ⟨CX', CY', hCX, hCY, hCXn, hCYn, hCXc, hCYc⟩ :=
    infra_14_3_st_succ_complements A χ S C keepX keepY compX compY hgrow Q hlt
  -- the two layers as systems of the enlarged shape L'
  obtain ⟨Z, PZ, a, b, ha, hb, hab, hpa, hpb, hrA, hrB⟩ :=
    infra_14_3_st_glue K D hD hls0 hL Q hQ hQu S.UX C.UX S.PUX C.PUX keepX hkXp CX' hCX hCXn
  obtain ⟨Z', PZ', a', b', ha', hb', hab', hpa', hpb', hrA', hrB'⟩ :=
    infra_14_3_st_glue K D hD hls0 hL Q hQ hQu S.UY C.UY S.PUY C.PUY keepY hkYp CY' hCY hCYn
  have hassign' : ∀ t (ht : t ∈ extendFamily n L Q),
      Z.pieceRank t ht = A'.kappa t ∧ Z'.pieceRank t ht = A'.kappa t := by
    intro t ht
    rcases mem_extendFamily.mp ht with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
    · rw [hrA s hs, hrA' s hs, hA'old s hs, hσX s hs, hσY s hs, hσ s hs]
      exact ⟨rfl, rfl⟩
    · rw [hrB s (hQspec s hq).1 hq, hrB' s (hQspec s hq).1 hq,
        hA'new s hq, hCXc s (hQspec s hq).1 (hQspec s hq).2,
        hCYc s (hQspec s hq).1 (hQspec s hq).2]
      exact ⟨rfl, rfl⟩
  -- the boundary prescription: f_i on the old cube, h_t on the enlarged proper faces
  let φ : ∀ s : Finset (Fin n), (Z.vertex (castUp n s)).carrier ≃[K.τ]
    (Z'.vertex (castUp n s)).carrier :=
    fun s => (a' s).comp ((φS s).comp (a s).symm)
  let ψ : ∀ s : Finset (Fin n), s ≠ Finset.univ →
      (Z.vertex (withLast n s)).carrier ≃[K.τ] (Z'.vertex (withLast n s)).carrier :=
    fun s hs => (b' s).comp ((h'C.onFace s hs).comp (b s).symm)
  have hkey : ∀ s (hs : s ≠ Finset.univ) w,
      h'C.onFace s hs (keepX.onVertex s w) = keepY.onVertex s (φS s w) := by
    intro s hs w
    apply (C.intoY.onVertex s).injective
    rw [happC s hs, show C.intoX.onVertex s (keepX.onVertex s w) = S.intoX.onVertex s w from
        DFunLike.congr_fun (compX s) w,
      show C.intoY.onVertex s (keepY.onVertex s (φS s w)) = S.intoY.onVertex s (φS s w) from
        DFunLike.congr_fun (compY s) _, hφS_face s hs w]
  have hφ : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) x,
      φ t (Z.le (castUp_mono hst) x) = Z'.le (castUp_mono hst) (φ s x) := by
    intro s t hst x
    rw [← (a s).apply_symm_apply x]
    generalize (a s).symm x = w
    rw [← ha hst w]
    simp only [φ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
    rw [hφS_comm s t hst w, ha' hst]
  have hψ : ∀ {s t : Finset (Fin n)} (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ) (hst : s ⊆ t) x,
      ψ t ht (Z.le (withLast_mono hst) x) = Z'.le (withLast_mono hst) (ψ s hs x) := by
    intro s t hs ht hst x
    rw [← (b s).apply_symm_apply x]
    generalize (b s).symm x = w
    rw [← hb hst w]
    simp only [ψ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
    rw [show h'C.onFace t ht (C.UX.le hst w) = C.UY.le hst (h'C.onFace s hs w) from
      DFunLike.congr_fun (h'C.comm s t hs ht hst) w, hb' hst]
  have hφψ : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) x,
      ψ s hs (Z.le (castUp_subset_withLast s) x) = Z'.le (castUp_subset_withLast s) (φ s x) := by
    intro s hs x
    rw [← (a s).apply_symm_apply x]
    generalize (a s).symm x = w
    rw [← hab s w]
    simp only [φ, ψ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
    rw [← hab' s, hkey s hs w]
  have hφp : ∀ s c, φ s (PZ.copy (castUp n s) c) = PZ'.copy (castUp n s) c := by
    intro s c
    rw [← hpa s c]
    simp only [φ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
    rw [hφS_pt, hpa']
  have hψp : ∀ s (hs : s ≠ Finset.univ) c,
      ψ s hs (PZ.copy (withLast n s) c) = PZ'.copy (withLast n s) c := by
    intro s hs c
    rw [← hpb s c]
    simp only [ψ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
    rw [hpt'C s hs c, hpb']
  obtain ⟨H, HPt, Hφ, Hψ⟩ := infra_14_3_st_layer_bdry PZ PZ' φ ψ hφ hψ hφψ hφp hψp
  -- the induction hypothesis on L' gives f_{i+1}
  obtain ⟨e, -, ept, eface⟩ :=
    ih (Admissible.step hL hQ hQu) A' Z Z' PZ PZ' hassign' hA'lt H HPt
  have weu : withLast n (Finset.univ : Finset (Fin n)) = Finset.univ := withLast_univ_eq n
  let top : (C.UX.vertex Finset.univ).carrier ≃[K.τ] (C.UY.vertex Finset.univ).carrier :=
    (b' Finset.univ).symm.comp ((Z'.leEquiv weu).symm.comp (e.comp ((Z.leEquiv weu).comp
      (b Finset.univ))))
  have htop_eq : ∀ z k, e (Z.le weu.le (b Finset.univ z)) = Z'.le weu.le (b' Finset.univ k) →
      top z = k := by
    intro z k hk
    simp only [top, Language.Equiv.comp_apply]
    rw [Z.leEquiv_apply, hk, ← Z'.leEquiv_apply weu, Language.Equiv.symm_apply_apply,
      Language.Equiv.symm_apply_apply]
  have ccZ : ∀ {s t : Finset (Fin (n + 1))} (hst : s ⊆ t) c, Z.le hst (PZ.copy s c) = PZ.copy t c :=
    fun hst c => DFunLike.congr_fun (PZ.copy_comm hst) c
  have ccZ' : ∀ {s t : Finset (Fin (n + 1))} (hst : s ⊆ t) c,
      Z'.le hst (PZ'.copy s c) = PZ'.copy t c :=
    fun hst c => DFunLike.congr_fun (PZ'.copy_comm hst) c
  have top_pt : ∀ c, top (C.PUX.copy Finset.univ c) = C.PUY.copy Finset.univ c := fun c =>
    htop_eq _ _ (by rw [hpb, hpb', ccZ, ccZ', ept])
  have top_face : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (C.UX.vertex s).carrier),
      top (C.UX.le (Finset.subset_univ s) x) = C.UY.le (Finset.subset_univ s)
        (h'C.onFace s hs x) := by
    intro s hs x
    refine htop_eq _ _ ?_
    rw [hb, infra_11_5_le_le Z _ _ (Finset.subset_univ _),
      eface (withLast n s) (withLast_ne_univ hs), Hψ s hs, hb',
      infra_11_5_le_le Z' _ _ (Finset.subset_univ _)]
    simp only [ψ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
  let T : LiftStage D PX PY h HX HY A κ :=
    { toLiftCube := C, top := top, top_pt := top_pt,
      top_face := fun s hs x => by
        rw [top_face s hs x]
        have := DFunLike.congr_fun (C.intoY.comm (Finset.subset_univ s)) (h'C.onFace s hs x)
        simp only [Language.Embedding.comp_apply] at this
        rw [this, happC s hs x]
        rfl }
  have hkeeptop : ∀ x, top (keepX.onVertex Finset.univ x) =
    keepY.onVertex Finset.univ (S.top x) := by
    intro x
    refine htop_eq _ _ ?_
    rw [hab, infra_11_5_le_le Z _ _ (Finset.subset_univ _),
      eface (castUp n Finset.univ) (castUp_ne_univ _), Hφ, hab',
      infra_11_5_le_le Z' _ _ (Finset.subset_univ _)]
    simp only [φ, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply]
    rw [hφS_top]
  refine ⟨T, ⟨?_, ?_, ?_⟩, hCρ, hCcard, hCreqX, hCreqY, hgrow⟩
  · rintro t _ ⟨w, rfl⟩
    exact ⟨keepX.onVertex t w, DFunLike.congr_fun (compX t) w⟩
  · rintro t _ ⟨w, rfl⟩
    exact ⟨keepY.onVertex t w, DFunLike.congr_fun (compY t) w⟩
  · intro x
    refine ⟨keepX.onVertex Finset.univ x, DFunLike.congr_fun (compX _) x, ?_⟩
    change C.intoY.onVertex Finset.univ (top (keepX.onVertex Finset.univ x)) = _
    rw [hkeeptop]
    exact DFunLike.congr_fun (compY _) _

end
end AEC
