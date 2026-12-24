/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StLimCube
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StLimTop

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:279-289
- step: At a nonzero limit i < δ, take componentwise unions and put f_i = ⋃_{j<i} f_j.
- excerpt: At a nonzero limit $ i < \delta $, take componentwise unions and put $ f_{i} =
  \bigcup_{j<i} f_{j} $. The maps are coherent, so $ f_{i} $ is an onto isomorphism between these
  unions, with its required face restrictions. The component unions are strong submodels of the
  actual ambient vertices by the AEC common-upper-bound axiom. Union pieces are still independent
  by finite character. Every point in a union vertex occurs at some stage and has a finite support
  in that stage's selected pieces, so the union pieces span.

The limit-stage sentence of aec.tex 5276 was a text-extraction defect; it is corrected against
source/eventual.pdf (see the excerpt above; formerly recorded as an INTERPRETATION). The union
stage of a chain of stages (aec.tex 5272–5274), given the size checks of the proper stage (common
size ρ of the union growing pieces, union vertices below κ, aec.tex 5276–5282) as hypotheses.
Assembly from `infra_14_3_st_lim_cube` (componentwise unions) and `infra_14_3_st_lim_top` (the
union of the stage maps).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_limit (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (_hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (_hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (_hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (_hκ : γ < κ)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (_hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (_hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (_hpt : h.IsPointed PX PY) (_htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (_hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (_hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (_hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (I : Type u) [LinearOrder I] [Nonempty I] (S : I → LiftStage D PX PY h HX HY A κ)
    (hmono : ∀ i j, i ≤ j → (S i).Le (S j))
    (ρ : Cardinal.{u}) (hργ : γ ≤ ρ) (hρκ : ρ < κ)
    (hgrow : ∀ s (hs : s ∈ L), A.kappa s = κ →
      #↥(⋃ i, (S i).imgX s hs) = ρ ∧ #↥(⋃ i, (S i).imgY s hs) = ρ)
    (hvert : ∀ t, #↥(⋃ i, Set.range ((S i).intoX.onVertex t)) < κ ∧
      #↥(⋃ i, Set.range ((S i).intoY.onVertex t)) < κ) :
    ∃ T : LiftStage D PX PY h HX HY A κ, (∀ i, (S i).Le T) ∧
      (∀ t, Set.range (T.intoX.onVertex t) = ⋃ i, Set.range ((S i).intoX.onVertex t)) ∧
      (∀ t, Set.range (T.intoY.onVertex t) = ⋃ i, Set.range ((S i).intoY.onVertex t)) ∧
      T.rho = ρ ∧
      ∀ s (hs : s ∈ L), T.imgX s hs = (⋃ i, (S i).imgX s hs) ∧
        T.imgY s hs = ⋃ i, (S i).imgY s hs := by
  obtain ⟨C, hrX, hrY, hρ, himg⟩ := infra_14_3_st_lim_cube K D hD hls0 hγΔ hL A X Y PX PY hmax h
    HX HY
    hcard hbasX hbasY I S hmono ρ hργ hρκ hgrow hvert
  obtain ⟨T, rfl, hle⟩ := infra_14_3_st_lim_top I S hmono C hrX hrY
  exact ⟨T, hle, hrX, hrY, hρ, himg⟩

end
end AEC
