/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedReflectTransport
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedReflectRealize
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedReflectHomo
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedReflectTypes

/-!
For reflection, let a large pair isomorphism match the two images. It transports the first small
approximation list into the second large base. Inside the second small base, realize a copy of this
list over the second small approximation list and the required base entries. This is a bounded
realization problem: the diagram of the second list is unchanged under its mixed embedding, and
mixed saturation in the underlying scheme realizes the joint diagram. Small-level homogeneity
extends this match to an isomorphism of the small bases.

To check that the small isomorphism transports the types, test a parameter tuple of the size
required by the uniform testing bound. Match that test upstairs over both approximation lists. Each
list computes the free extension of its small type there, and the large pair isomorphism identifies
the answers. Transport back to the small bases. The answers agree on all tests up to the bound, and
Theorem 6.6 identifies the whole types. Apply the small pair isomorphism test. All lists used have
bounds in the input arities; closure puts them below the small level.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Assembly of the reflection paragraph of Lemma 8.2 (aec.tex 3331, 3333).
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): returns an eligible subclass of `R` (the
types step `infra_82_mixed_reflect_types` now does), with `[CategoricalUnbounded K]` and `hTA`; the
types step receives the matched lists and the small isomorphism built here.
REPAIR OF STUB DECOMPOSITION (Dec 8, second; not of the paper): the copy is realized over the second
small approximation list `Z₂` (3331 "realize a copy of this list over the second small approximation
list"), taken from all-domination of the second pair, and `hcompIso`, `hElig` (standing assumptions
of
Section 8, aec.tex 3301; see `infra_82_mixed_reflect_types`) are threaded to the small pair
isomorphism test. -/
theorem infra_82_mixed_reflect_above {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)) →
            PairOrbitEq M₁ M₂ σ t₁ t₂) := by
  obtain ⟨θTr, hTr⟩ := infra_82_mixed_reflect_transport W P _hpack _harr _hiso R hR
  obtain ⟨θRe, hRe⟩ := infra_82_mixed_reflect_realize W P _hpack _harr _hiso R hR
  obtain ⟨θHo, hHo⟩ := infra_82_mixed_reflect_homo W P _hpack _harr _hiso R hR
  obtain ⟨Tty, hTty, hTy⟩ := infra_82_mixed_reflect_types W P _hpack _harr _hiso hTA hcompIso
    hElig R hR
  refine ⟨eligibleTail Tty (max θTr (max θRe θHo)), EligibleSubclass.tail hTty _, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hM hMeq hN hNeq hlt ι t₁ t₂ hι σ horb
  have hMR : M₁.μ ∈ R := hTty.1 hM.1
  have hNR : N₁.μ ∈ R := hTty.1 hN.1
  have hθ := hM.2
  have hθN := hN.2
  have hθTr : θTr ≤ M₁.μ := le_trans (le_max_left _ _) hθ
  have hθRe : θRe ≤ M₁.μ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hθ
  have hθHo : θHo ≤ M₁.μ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hθ
  have hθTrN : θTr ≤ N₁.μ := le_trans (le_max_left _ _) hθN
  have hθReN : θRe ≤ N₁.μ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hθN
  obtain ⟨β, hβσ, hX, hY, hβt⟩ := horb
  obtain ⟨γ, Z, hZ⟩ :=
    IsIsolatingFragment.of_relativelyIsolated (M₁.dominated ι t₁ hι)
  have hMove := hTr M₁ M₂ N₁ N₂ f₁ f₂ hMR hθTr hMeq hNR hθTrN hNeq hlt t₁ hι β Z hZ
  have hγ : #γ < M₁.μ := hZ.1
  -- the second small approximation list (all-domination of the second pair, Definition 8.1)
  obtain ⟨γ₂, Z₂, hZ₂⟩ :=
    IsIsolatingFragment.of_relativelyIsolated (M₂.dominated ι t₂ (hMeq ▸ hι))
  have hγ₂ : #γ₂ < M₁.μ := by rw [hMeq]; exact hZ₂.1
  obtain ⟨Wcopy, hJoint⟩ :=
    hRe M₁ M₂ N₁ N₂ f₁ f₂ hMR hθRe hMeq hNR hθReN hNeq hlt t₁ t₂ hι β Z hγ hMove Z₂ hγ₂
  have hCopy := (W.diagram_restrict _ _ _ _ _ _ hJoint).2
  have hγN : #γ < N₁.μ := hγ.trans hlt
  have hPres := W.diagram_preserved M₁.X N₁.X f₁.onX f₁.onX_arrow Z hγ hγN
  have hBack := W.diagram_symm M₂.X N₂.X Wcopy
    (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) hCopy
  have hMid := W.diagram_trans M₁.X N₁.X N₂.X Z
    (fun j => f₁.onX.mapOcc (Z j))
    (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) hPres hMove
  have hDiag := W.diagram_trans M₁.X N₂.X M₂.X Z
    (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) Wcopy hMid hBack
  obtain ⟨e, he, hbij, hmatch⟩ := hHo M₁ M₂ hMR hθHo hMeq Z Wcopy hγ hDiag
  exact hTy M₁ M₂ N₁ N₂ f₁ f₂ hM.1 hMeq hN.1 hNeq hlt t₁ t₂ hι σ β hβσ hX hY hβt Z hZ
    Z₂ hZ₂ Wcopy hJoint e he hbij hmatch

end
end AEC
