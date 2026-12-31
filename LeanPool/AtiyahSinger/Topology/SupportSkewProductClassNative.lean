/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.ReciprocalTensorTransport
public import LeanPool.AtiyahSinger.Topology.SupportSkewProductClass

/-!
# The skew product in the original bundle universes

Public module ID: M2189.

Conjugate the actual symbols by the existing small-bundle comparisons, apply
the supported product theorem, and return through the same tensor and sum
isomorphisms. The control sets and four original bundle fibers are retained.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped TensorProduct

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  isFiniteRank_pullback

private theorem transportSkewPair {X : Type*} [TopologicalSpace X]
    {E F : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (a : CompactSupportTriple E F) (c : Hom E F) (c' : Hom F E) (r : X → ℝ)
    (hc : ∀ x : (a.controlᶜ : Set X),
      (a.boundary.linearEquiv x).toLinearMap = c.linearMap x.val)
    (hq : ∀ x, (c'.linearMap x).comp (c.linearMap x) = -(r x : ℂ) • LinearMap.id ∧
      (c.linearMap x).comp (c'.linearMap x) = -(r x : ℂ) • LinearMap.id) :
    let E' := smallBundle E
    let F' := smallBundle F
    let i := smallBundleIso E
    let j := smallBundleIso F
    let d : Hom E'.Fiber F'.Fiber := j.toHom.comp (c.comp i.symm.toHom)
    let d' : Hom F'.Fiber E'.Fiber := i.toHom.comp (c'.comp j.symm.toHom)
    let small : CompactSupportTriple E'.Fiber F'.Fiber := a.congr i j
    (∀ x : (small.controlᶜ : Set X),
      (show E'.Fiber x.val →ₗ[ℂ] F'.Fiber x.val from
        (small.boundary.linearEquiv x).toLinearMap) = d.linearMap x.val) ∧
    (∀ x, (d'.linearMap x).comp (d.linearMap x) = -(r x : ℂ) • LinearMap.id ∧
      (d.linearMap x).comp (d'.linearMap x) = -(r x : ℂ) • LinearMap.id) := by
  dsimp only
  constructor
  · intro x
    apply LinearMap.ext
    intro v
    change (smallBundleIso F).linearEquiv x
      (a.boundary.linearEquiv x (((smallBundleIso E).linearEquiv x).symm v)) = _
    let w : E x.val := ((smallBundleIso E).linearEquiv x.val).symm v
    have h := congrArg (fun m : E x.val →ₗ[ℂ] F x.val ↦ m w) (hc x)
    exact congrArg (fun u ↦ (smallBundleIso F).linearEquiv x.val u) h
  · intro x
    constructor
    · apply LinearMap.ext
      intro v
      change (smallBundleIso E).linearEquiv x
        (c'.linearMap x (((smallBundleIso F).linearEquiv x).symm
          ((smallBundleIso F).linearEquiv x
            (c.linearMap x (((smallBundleIso E).linearEquiv x).symm v))))) = _
      rw [LinearEquiv.symm_apply_apply]
      have h := LinearMap.congr_fun (hq x).1 (((smallBundleIso E).linearEquiv x).symm v)
      change c'.linearMap x (c.linearMap x _) = -(r x : ℂ) • _ at h
      rw [h, LinearMap.id_apply, map_smul, LinearEquiv.apply_symm_apply]
      rfl
    · apply LinearMap.ext
      intro v
      change (smallBundleIso F).linearEquiv x
        (c.linearMap x (((smallBundleIso E).linearEquiv x).symm
          ((smallBundleIso E).linearEquiv x
            (c'.linearMap x (((smallBundleIso F).linearEquiv x).symm v))))) = _
      rw [LinearEquiv.symm_apply_apply]
      have h := LinearMap.congr_fun (hq x).2 (((smallBundleIso F).linearEquiv x).symm v)
      change c.linearMap x (c'.linearMap x _) = -(r x : ℂ) • _ at h
      rw [h, LinearMap.id_apply, map_smul, LinearEquiv.apply_symm_apply]
      rfl


private theorem reciprocalTensorSymbol_conjugate_apply
    {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ : Type*}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    [AddCommGroup C₀] [Module ℂ C₀] [AddCommGroup C₁] [Module ℂ C₁]
    [AddCommGroup D₀] [Module ℂ D₀] [AddCommGroup D₁] [Module ℂ D₁]
    (i₀ : A₀ ≃ₗ[ℂ] C₀) (i₁ : A₁ ≃ₗ[ℂ] C₁)
    (j₀ : B₀ ≃ₗ[ℂ] D₀) (j₁ : B₁ ≃ₗ[ℂ] D₁)
    (p : A₀ →ₗ[ℂ] A₁) (p' : A₁ →ₗ[ℂ] A₀)
    (q : B₀ →ₗ[ℂ] B₁) (q' : B₁ →ₗ[ℂ] B₀) (v : (C₀ ⊗[ℂ] D₀) × (C₁ ⊗[ℂ] D₁)) :
    let u := (TensorProduct.congr i₀ j₀).prodCongr (TensorProduct.congr i₁ j₁)
    let w := (TensorProduct.congr i₁ j₀).prodCongr (TensorProduct.congr i₀ j₁)
    w (reciprocalTensorSymbol p (-p') q (-q') (u.symm v)) =
      reciprocalTensorSymbol (i₁.toLinearMap.comp (p.comp i₀.symm.toLinearMap))
        (-(i₀.toLinearMap.comp (p'.comp i₁.symm.toLinearMap)))
        (j₁.toLinearMap.comp (q.comp j₀.symm.toLinearMap))
        (-(j₀.toLinearMap.comp (q'.comp j₁.symm.toLinearMap))) v := by
  intro u w
  have h := LinearMap.congr_fun (reciprocalTensorSymbol_congr i₀ i₁ j₀ j₁ p (-p') q (-q'))
    (u.symm v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.comp_neg,
    LinearMap.neg_comp] at h
  refine h.trans ?_
  exact congrArg _ (u.apply_symm_apply v)

private theorem congrBoundary_eq_of_pointwise
    {Z : Type*} [TopologicalSpace Z] {E F A B : Z → Type*}
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [TopologicalSpace (TotalSpace Unit E)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)] [TopologicalSpace (TotalSpace Unit F)]
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)] [TopologicalSpace (TotalSpace Unit A)]
    [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)] [TopologicalSpace (TotalSpace Unit B)]
    (k : CompactSupportTriple E F) (source : Iso E A) (target : Iso F B)
    (p : ∀ z, E z →ₗ[ℂ] F z) (q : ∀ z, A z →ₗ[ℂ] B z)
    (hk : ∀ z : (k.controlᶜ : Set Z), (k.boundary.linearEquiv z).toLinearMap = p z.val)
    (h : ∀ z (v : A z), target.linearEquiv z (p z ((source.linearEquiv z).symm v)) = q z v)
    (z : ((k.congr source target).controlᶜ : Set Z)) :
    ((k.congr source target).boundary.linearEquiv z).toLinearMap = q z.val := by
  apply LinearMap.ext
  intro v
  let z₀ : (k.controlᶜ : Set Z) := ⟨z.val, z.property⟩
  let boundary : E z.val ≃ₗ[ℂ] F z.val := k.boundary.linearEquiv z₀
  have hraw : boundary.toLinearMap = p z.val := hk z₀
  have hv := congrArg (fun m : E z.val →ₗ[ℂ] F z.val ↦ m ((source.linearEquiv z.val).symm v)) hraw
  exact (k.congr_apply source target z₀ v).trans
    ((congrArg (target.linearEquiv z.val) hv).trans (h z.val v))

/-- A skew tensor boundary represents the external product of its factor classes. -/
abbrev CompactSupportTriple.SkewProductClassMatches
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {E₀ E₁ : X → Type*} {F₀ F₁ : Y → Type*}
    [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℂ (E₀ x)]
    [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
    [∀ y, AddCommGroup (F₀ y)] [∀ y, Module ℂ (F₀ y)]
    [∀ y, AddCommGroup (F₁ y)] [∀ y, Module ℂ (F₁ y)]
    [TopologicalSpace (TotalSpace Unit E₀)] [IsFiniteRank E₀]
    [TopologicalSpace (TotalSpace Unit E₁)] [IsFiniteRank E₁]
    [TopologicalSpace (TotalSpace Unit F₀)] [IsFiniteRank F₀]
    [TopologicalSpace (TotalSpace Unit F₁)] [IsFiniteRank F₁]
    (a : CompactSupportTriple E₀ E₁) (b : CompactSupportTriple F₀ F₁)
    (c : Hom E₀ E₁) (c' : Hom E₁ E₀) (e : Hom F₀ F₁) (e' : Hom F₁ F₀) : Prop :=
  let p₁ : C(X × Y, X) := ContinuousMap.fst
  let p₂ : C(X × Y, Y) := ContinuousMap.snd
  ∀ (k : CompactSupportTriple
      (fun z ↦ (((p₁ *ᵖ E₀) z ⊗[ℂ] (p₂ *ᵖ F₀) z) ×
        ((p₁ *ᵖ E₁) z ⊗[ℂ] (p₂ *ᵖ F₁) z)))
      (fun z ↦ (((p₁ *ᵖ E₁) z ⊗[ℂ] (p₂ *ᵖ F₀) z) ×
        ((p₁ *ᵖ E₀) z ⊗[ℂ] (p₂ *ᵖ F₁) z))))
    (_hkcontrol : k.control ⊆ a.control ×ˢ b.control)
    (_hk : ∀ z : (k.controlᶜ : Set (X × Y)),
      (k.boundary.linearEquiv z).toLinearMap =
        reciprocalTensorSymbol (c.linearMap z.val.1) (-c'.linearMap z.val.1)
          (e.linearMap z.val.2) (-e'.linearMap z.val.2)),
  k.compactSupportClass =
    compactSupportKZeroExternalProduct a.compactSupportClass b.compactSupportClass

/-- The original-universe skew tensor symbol gives the product of the original support classes. -/
theorem CompactSupportTriple.compactSupportClass_externalProduct_of_skew
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {E₀ E₁ : X → Type*} {F₀ F₁ : Y → Type*}
    [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℂ (E₀ x)]
    [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
    [∀ y, AddCommGroup (F₀ y)] [∀ y, Module ℂ (F₀ y)]
    [∀ y, AddCommGroup (F₁ y)] [∀ y, Module ℂ (F₁ y)]
    [TopologicalSpace (TotalSpace Unit E₀)] [IsFiniteRank E₀]
    [TopologicalSpace (TotalSpace Unit E₁)] [IsFiniteRank E₁]
    [TopologicalSpace (TotalSpace Unit F₀)] [IsFiniteRank F₀]
    [TopologicalSpace (TotalSpace Unit F₁)] [IsFiniteRank F₁]
    (a : CompactSupportTriple E₀ E₁) (b : CompactSupportTriple F₀ F₁)
    (c : Hom E₀ E₁) (c' : Hom E₁ E₀) (e : Hom F₀ F₁) (e' : Hom F₁ F₀)
    (r : X → ℝ) (s : Y → ℝ)
    (hc : ∀ x : (a.controlᶜ : Set X),
      (a.boundary.linearEquiv x).toLinearMap = c.linearMap x.val)
    (he : ∀ y : (b.controlᶜ : Set Y),
      (b.boundary.linearEquiv y).toLinearMap = e.linearMap y.val)
    (hcq : ∀ x, (c'.linearMap x).comp (c.linearMap x) = -(r x : ℂ) • LinearMap.id ∧
      (c.linearMap x).comp (c'.linearMap x) = -(r x : ℂ) • LinearMap.id)
    (heq : ∀ y, (e'.linearMap y).comp (e.linearMap y) = -(s y : ℂ) • LinearMap.id ∧
      (e.linearMap y).comp (e'.linearMap y) = -(s y : ℂ) • LinearMap.id)
    (hr : ∀ x, 0 ≤ r x) (hs : ∀ y, 0 ≤ s y)
    (hrpos : ∀ x ∉ a.control, 0 < r x) (hspos : ∀ y ∉ b.control, 0 < s y) :
    CompactSupportTriple.SkewProductClassMatches a b c c' e e' := by
  classical
  unfold CompactSupportTriple.SkewProductClassMatches
  intro p₁ p₂ k hkcontrol hk
  let smallA := a.toSupportBundleTriple
  let smallB := b.toSupportBundleTriple
  let i₀ := smallBundleIso E₀
  let i₁ := smallBundleIso E₁
  let j₀ := smallBundleIso F₀
  let j₁ := smallBundleIso F₁
  let d : Hom smallA.source.Fiber smallA.target.Fiber := i₁.toHom.comp (c.comp i₀.symm.toHom)
  let d' : Hom smallA.target.Fiber smallA.source.Fiber := i₀.toHom.comp (c'.comp i₁.symm.toHom)
  let f : Hom smallB.source.Fiber smallB.target.Fiber := j₁.toHom.comp (e.comp j₀.symm.toHom)
  let f' : Hom smallB.target.Fiber smallB.source.Fiber := j₀.toHom.comp (e'.comp j₁.symm.toHom)
  let iS := (((i₀.pullback p₁).tensor (j₀.pullback p₂)).sum
    ((i₁.pullback p₁).tensor (j₁.pullback p₂)))
  let iT := (((i₁.pullback p₁).tensor (j₀.pullback p₂)).sum
    ((i₀.pullback p₁).tensor (j₁.pullback p₂)))
  let small : CompactSupportTriple (smallA.externalProductSource smallB).Fiber
      (smallA.externalProductTarget smallB).Fiber := k.congr iS iT
  have hcongr : small.compactSupportClass = k.compactSupportClass :=
    k.compactSupportClass_congr iS iT
  have ha := transportSkewPair a c c' r hc hcq
  have hb := transportSkewPair b e e' s he heq
  let originalSymbol (z : X × Y) := reciprocalTensorSymbol (c.linearMap z.1)
    (-c'.linearMap z.1) (e.linearMap z.2) (-e'.linearMap z.2)
  let resizedSymbol (z : X × Y) := reciprocalTensorSymbol (d.linearMap z.1)
    (-d'.linearMap z.1) (f.linearMap z.2) (-f'.linearMap z.2)
  have hsmall := congrBoundary_eq_of_pointwise k iS iT originalSymbol resizedSymbol hk
    (fun z ↦ reciprocalTensorSymbol_conjugate_apply
      (i₀.linearEquiv z.1) (i₁.linearEquiv z.1) (j₀.linearEquiv z.2) (j₁.linearEquiv z.2)
      (c.linearMap z.1) (c'.linearMap z.1) (e.linearMap z.2) (e'.linearMap z.2))
  have hProduct : small.compactSupportClass =
      compactSupportKZeroExternalProduct a.compactSupportClass b.compactSupportClass :=
    SupportBundleTriple.compactSupportClass_externalProduct_of_skew
      smallA smallB d d' f f' r s
      ha.1 hb.1 ha.2 hb.2 hr hs hrpos hspos small hkcontrol hsmall
  exact hcongr.symm.trans hProduct

end AtiyahSinger.ComplexBundle
