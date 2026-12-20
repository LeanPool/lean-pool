/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.ThomCutoffNormalization

/-!
# Compact support classes and affine boundary homotopies

A common compact control and invertible affine homotopy identify the two support classes.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle.ContinuousHermitianMetric

open Bundle
open scoped TensorProduct unitInterval

private theorem bijective_affine_of_eq {A : Type _} {B : Type _}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (r s : ℂ) (f g f' g' : A →ₗ[ℂ] B) (hf : f = f') (hg : g = g')
    (h : Function.Bijective (r • f' + s • g').toFun) :
    Function.Bijective (r • f + s • g).toFun := by
  rw [hf, hg]
  exact h

/-- An invertible affine boundary homotopy identifies the compact support classes. -/
theorem compactSupportClass_eq_of_bijective_affine_symbols
    {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]
    {A B : Z → Type*} [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    (t c : CompactSupportTriple A B) (hct : c.control ⊆ t.control)
    (d₀ d₁ : ∀ z, A z →ₗ[ℂ] B z)
    (ht : ∀ (z : (t.controlᶜ : Set Z)) w, t.boundary.linearEquiv z w = d₀ z.val w)
    (hc : ∀ (z : (c.controlᶜ : Set Z)) w, c.boundary.linearEquiv z w = d₁ z.val w)
    (hbij : ∀ (τ : unitInterval) (z : (t.controlᶜ : Set Z)),
      Function.Bijective
        ((((1 - (τ : ℝ) : ℝ) : ℂ) • d₀ z.val + ((τ : ℝ) : ℂ) • d₁ z.val).toFun)) :
    t.compactSupportClass = c.compactSupportClass := by
  apply CompactSupportTriple.compactSupportClass_eq_of_homotopic
  apply CompactSupportTriple.homotopic_of_bijective_affine t c
    t.control t.isCompact_control (Set.Subset.refl _) hct
  intro τ z
  let x : (c.controlᶜ : Set Z) := ⟨z.val, fun h ↦ z.property (hct h)⟩
  let f : A z.val →ₗ[ℂ] B z.val :=
    ((t.enlarge t.control t.isCompact_control (Set.Subset.refl _)).boundary.linearEquiv
      z).toLinearMap
  let g : A z.val →ₗ[ℂ] B z.val :=
    ((c.enlarge t.control t.isCompact_control hct).boundary.linearEquiv z).toLinearMap
  have hleft : f = d₀ z.val :=
    LinearMap.ext (fun w ↦
      (t.enlarge_apply t.control t.isCompact_control (Set.Subset.refl _) z w).trans (ht z w))
  have hright : g = d₁ z.val :=
    LinearMap.ext (fun w ↦ (c.enlarge_apply t.control t.isCompact_control hct z w).trans (hc x w))
  exact bijective_affine_of_eq _ _ _ _ _ _ hleft hright (hbij τ z)

end AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
