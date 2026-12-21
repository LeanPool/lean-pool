/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part2Partitions
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StInactive
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StFinal
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StChain

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:194-201
- step: Suppose κ > γ and the assertion is known at every smaller maximum.
- excerpt: Proof. We induct on the cardinal $ κ = max_{s∈L} κ_{s}, $ proving the assertion
  simultaneously for all finite shapes and all assignments with that maximum. For κ = γ all pieces
  have size γ, so Theorem 12.2 applies at the chosen common level. Suppose κ > γ and the assertion
  is known at every smaller maximum.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): `hγΔ : D.diagramBound ≤ γ` is the section's standing
  choice of γ (aec.tex 5188 "above all fixed point and single-model thresholds"), made in
  `infra_14_3_remaining`; the step applies Lemma 14.2, which needs it.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): split into the inactive case
  (`infra_14_3_st_inactive`, 5254), the fixed partitions of Lemma 14.2 (`infra_14_2_partitions`),
  the transfinite chain of stages (`infra_14_3_st_chain`, 5256–5282, with its own stubs) and the
  final union (`infra_14_3_st_final`, 5284); assembly proved.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): `hγinact` (inactive vertices are their largest
  active lower vertex at sizes ≥ γ) is the section's standing choice of γ above Corollary 10.10's
  no-growth threshold (aec.tex 5188 "Choose it strictly above the no-growth threshold λ of
  Corollary 10.10"; 5196 "It also shows that an inactive vertex equals X_{a_L(t)}");
  `infra_14_3_remaining` chooses γ above the threshold of `infra_12_2_inactive_bij`. No new paper
  hypothesis.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_step (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    (hγinact : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
      (_PX : X.IsPointed D) {t a : Finset (Fin n)} (ha : IsLargestActive L t a),
      γ ≤ Model.card (X.vertex a) → Function.Bijective (X.le ha.2.1))
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h) :
    ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hmax : ∀ s, s ∈ L → A.kappa s ≤ κ)
      (_hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h := by
  intro n L hL A X Y PX PY hassign hmax hreach h hpt
  by_cases htop : Finset.univ ∈ L
  · obtain ⟨HX, HY, hcard, hspanX, hspanY, hbasX, hbasY, hface⟩ :=
      infra_14_2_partitions K D hD γ κ A X Y PX PY h hpt hassign htop hγ hls0 hmax hreach
    obtain ⟨I, hI, S, hdir, hcovX, hcovY⟩ :=
      infra_14_3_st_chain K D hD hγ hls0 hγ0 hγΔ hγbasis hκ ih hL A X Y PX PY hassign hmax hreach
        h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface
    exact infra_14_3_st_final I S hdir hcovX hcovY
  · exact infra_14_3_st_inactive K D hD hγ hls0 hγ0 hγΔ hγbasis hγinact hL A X Y PX PY hassign
      htop h hpt

end
end AEC
