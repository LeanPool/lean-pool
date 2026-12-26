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
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:279-289
- step: At a nonzero limit i < δ, take componentwise unions and put f_i = ⋃_{j<i} f_j.
- excerpt: At a nonzero limit $ i < \delta $, take componentwise unions and put $ f_{i} =
  \bigcup_{j<i} f_{j} $. ... At a limit their sizes are the same cardinal sum of the initial piece
  and the previously added disjoint pieces.

A limit stage of the chain (aec.tex 5272–5282): fewer than cf(κ) earlier stages, so the union
vertices are below κ (`infra_14_3_st_card_cof`); the earlier growth is uniform, so the union
growing pieces have one size ρ on both sides (`infra_14_3_st_card_incr`); the stage is the union
(`infra_14_3_st_limit`), with no growth over the earlier stages and no requests. REPAIR OF STUB
DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_ch_limit (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (_ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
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
    (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (hι : #ι < κ.ord.cof)
    (c : ι → LiftStage D PX PY h HX HY A κ) (hmono : ∀ x y, x ≤ y → (c x).Le (c y))
    (hρ : ∀ x s, s ∈ L → A.kappa s < κ → A.kappa s ≤ (c x).rho)
    (hunif : ∀ x, LiftStage.UniformOver (fun y : {y // y < x} => c y.val) (c x)) :
    ∃ b : LiftStage D PX PY h HX HY A κ, b.ChainStep c (fun _ => ∅) (fun _ => ∅) := by
  classical
  have hκ0 : ℵ₀ ≤ κ := hγ.trans hκ.le
  obtain ⟨s0, hs0, hk0⟩ := hreach
  obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
  have hU : ∀ {α : Type u} (f : ι → Set α) (i : ι),
      ⋃ y : {y // y < i}, f y.val = ⋃ (j) (_ : j < i), f j := by
    intro α f i
    ext z
    simp only [Set.mem_iUnion, Subtype.exists, exists_prop]
  have hincX : ∀ s (hs : s ∈ L), A.kappa s = κ → ∀ i,
      #↥((c i).imgX s hs \ ⋃ (j) (_ : j < i), (c j).imgX s hs) =
        #↥((c i).imgX s0 hs0 \ ⋃ (j) (_ : j < i), (c j).imgX s0 hs0) := by
    intro s hs hk i
    have := (hunif i s hs s0 hs0 hk hk0).1
    rw [hU (fun j => (c j).imgX s hs) i, hU (fun j => (c j).imgX s0 hs0) i] at this
    exact this
  have hincY : ∀ s (hs : s ∈ L), A.kappa s = κ → ∀ i,
      #↥((c i).imgY s hs \ ⋃ (j) (_ : j < i), (c j).imgY s hs) =
        #↥((c i).imgX s0 hs0 \ ⋃ (j) (_ : j < i), (c j).imgX s0 hs0) := by
    intro s hs hk i
    have := (hunif i s hs s0 hs0 hk hk0).2
    rw [hU (fun j => (c j).imgY s hs) i, hU (fun j => (c j).imgX s hs) i] at this
    exact this.trans (hincX s hs hk i)
  let ρ := #↥(⋃ i, (c i).imgX s0 hs0)
  have himg : ∀ i, #↥((c i).imgX s0 hs0) = (c i).rho := fun i =>
    (Cardinal.mk_image_eq ((c i).intoX.onVertex s0).injective).trans ((c i).growX s0 hs0 hk0)
  have hρi : ∀ i, (c i).rho ≤ ρ := fun i =>
    (himg i).symm.le.trans (mk_le_mk_of_subset (Set.subset_iUnion (fun j => (c j).imgX s0 hs0) i))
  have hργ : γ ≤ ρ := (c i0).rho_ge.trans (hρi i0)
  have hρκ : ρ < κ := (mk_iUnion_le_sum_mk.trans_lt
    (infra_14_3_st_card_cof hκ0 hι _ fun i => (himg i).trans_lt (c i).rho_lt))
  have hgrow : ∀ s (hs : s ∈ L), A.kappa s = κ →
      #↥(⋃ i, (c i).imgX s hs) = ρ ∧ #↥(⋃ i, (c i).imgY s hs) = ρ := fun s hs hk =>
    ⟨infra_14_3_st_card_incr _ _ (hincX s hs hk), infra_14_3_st_card_incr _ _ (hincY s hs hk)⟩
  have hvert : ∀ t, #↥(⋃ i, Set.range ((c i).intoX.onVertex t)) < κ ∧
      #↥(⋃ i, Set.range ((c i).intoY.onVertex t)) < κ := fun t =>
    ⟨mk_iUnion_le_sum_mk.trans_lt (infra_14_3_st_card_cof hκ0 hι _ fun i =>
        (Cardinal.mk_range_eq _ ((c i).intoX.onVertex t).injective).trans_lt ((c i).smallX t)),
      mk_iUnion_le_sum_mk.trans_lt (infra_14_3_st_card_cof hκ0 hι _ fun i =>
        (Cardinal.mk_range_eq _ ((c i).intoY.onVertex t).injective).trans_lt ((c i).smallY t))⟩
  obtain ⟨T, hle, -, -, hTρ, hTimg⟩ := infra_14_3_st_limit K D hD hγ hls0 hγ0 hγΔ hγbasis hκ
    hL A X Y PX PY hassign hmax ⟨s0, hs0, hk0⟩ h hpt htop HX HY hcard hspanX hspanY hbasX hbasY
    hface ι c hmono ρ hργ hρκ hgrow hvert
  refine ⟨T, hle, fun _ _ hx => absurd hx (Set.notMem_empty _),
    fun _ _ hy => absurd hy (Set.notMem_empty _),
    fun s hs hk => (hρ i0 s hs hk).trans ((hρi i0).trans hTρ.symm.le), ?_⟩
  intro s hs s' hs' hk hk'
  rw [(hTimg s hs).1, (hTimg s' hs').1, (hTimg s hs).2]
  simp only [sdiff_self, Set.bot_eq_empty]
  exact ⟨by simp, by simp⟩

end
end AEC
