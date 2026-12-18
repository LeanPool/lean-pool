/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftChain
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StInitial
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StSucc
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StLimit
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StCardCof
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StCardIncr
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StChBound

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:222-224
- step: For the initial stage, choose χ < κ bounding γ, the retained pieces, and the sizes of the
  requested initial enumeration segments.
- excerpt: For the initial stage, choose χ < κ bounding γ, the retained pieces, and the sizes of
  the requested initial enumeration segments. Apply Lemma 14.2 on both sides. ... The induction
  hypothesis at that maximum supplies $ f_{0}. $

The initial stage of the chain (aec.tex 5262): χ from `infra_14_3_st_ch_bound`, the stage from
`infra_14_3_st_initial`; it covers the requests, and its growth over the (empty) earlier chain is χ
at every growing label on both sides. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_ch_init (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) < κ) (hreqY : #(Σ t, {x // x ∈ reqY t}) < κ)
    (ι : Type u) [IsEmpty ι] (c : ι → LiftStage D PX PY h HX HY A κ) :
    ∃ b : LiftStage D PX PY h HX HY A κ, b.ChainStep c reqX reqY := by
  classical
  have hκ0 : ℵ₀ ≤ κ := hγ.trans hκ.le
  let a : ULift.{u} (Bool ⊕ Finset (Fin n)) → Cardinal.{u} := fun p =>
    match p.down with
    | Sum.inl true => #(Σ t, {x // x ∈ reqX t})
    | Sum.inl false => #(Σ t, {x // x ∈ reqY t})
    | Sum.inr s => if s ∈ L ∧ A.kappa s < κ then A.kappa s else 0
  have ha : ∀ p, a p < κ := by
    rintro ⟨(_ | _) | s⟩
    · exact hreqY
    · exact hreqX
    · change (if s ∈ L ∧ A.kappa s < κ then A.kappa s else 0) < κ
      split_ifs with hs
      · exact hs.2
      · exact lt_of_lt_of_le aleph0_pos hκ0
  obtain ⟨χ, hχ, hχκ, hχa⟩ := infra_14_3_st_ch_bound hκ0 hκ a ha
  have hsm : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ := by
    intro s hs hk
    have := hχa ⟨Sum.inr s⟩
    simp only [a, hs, hk, and_self, ↓reduceIte] at this
    exact this
  obtain ⟨S, hρ, -, hrX, hrY⟩ := infra_14_3_st_initial K D hD hγ hls0 hγ0 hγΔ hγbasis hκ ih hL A
    X Y PX PY hassign hmax hreach h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface χ hχ hχκ
    hsm reqX reqY (hχa ⟨Sum.inl true⟩) (hχa ⟨Sum.inl false⟩)
  refine ⟨S, fun x => isEmptyElim x, hrX, hrY, fun s hs hk => hρ ▸ hsm s hs hk, ?_⟩
  have hX : ∀ s (hs : s ∈ L), A.kappa s = κ → #↥(S.imgX s hs) = S.rho := fun s hs hk =>
    (Cardinal.mk_image_eq (S.intoX.onVertex s).injective).trans (S.growX s hs hk)
  have hY : ∀ s (hs : s ∈ L), A.kappa s = κ → #↥(S.imgY s hs) = S.rho := fun s hs hk =>
    (Cardinal.mk_image_eq (S.intoY.onVertex s).injective).trans (S.growY s hs hk)
  intro s hs s' hs' hk hk'
  simp only [Set.iUnion_of_empty, Set.sdiff_empty]
  exact ⟨(hX s hs hk).trans (hX s' hs' hk').symm, (hY s hs hk).trans (hX s hs hk).symm⟩

end
end AEC
