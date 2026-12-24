/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.ComplexificationProductMap
public import LeanPool.AtiyahSinger.Topology.ScalarSupportHomotopy
public import LeanPool.AtiyahSinger.Topology.ThomTensorReassociation

/-!
# The native tensor comparison along real/imaginary coordinates

Public module ID: M1737.

This implementation adapter flattens the four original coefficient pullbacks
along the actual real/imaginary product map. Every fiber vector is retained.
The coefficient bundles are kept abstract to avoid re-elaborating associated
bundle constructions inside every tensor and sum comparison.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped TensorProduct

attribute [local instance] tensorTopology isFiniteRank_tensor sumTopology isFiniteRank_sum
  isFiniteRank_pullback

variable {X : Type*} [TopologicalSpace X] (V : Type*) [TopologicalSpace V]
  (E : X → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace V E)] [FiberBundle V E]
  (H : ZMod 2 → X → Type*) [∀ i x, AddCommGroup (H i x)] [∀ i x, Module ℂ (H i x)]
  [∀ i, TopologicalSpace (TotalSpace Unit (H i))] [∀ i, IsFiniteRank (H i)]

-- The four native factors are compared through three successive pullback topologies.
/-- The real/imaginary restriction retains all four coefficient tensors as the same vectors. -/
theorem exists_complexificationTensorPullback_iso :
    let C := fun x ↦ ℂ ⊗[ℝ] E x
    letI := complexificationTopology V E
    let TE := TotalSpace V E
    let TC := TotalSpace Unit C
    let πE : C(TE, X) := ⟨π V E, FiberBundle.continuous_proj V E⟩
    let πC : C(TC, X) := ⟨π Unit C,
      (FiberBundle.continuous_proj V E).comp
        ((FiberBundle.Prod.isInducing_diag V E V E).continuous.fst.comp
          (complexificationDoubleTotalHomeomorph V E).continuous)⟩
    let A := πE *ᵖ (H 0)
    let F := πE *ᵖ (H 1)
    let p₁ : C(TE × TE, TE) := ContinuousMap.fst
    let p₂ : C(TE × TE, TE) := ContinuousMap.snd
    let Q : C(TC, TE × TE) := complexificationProductMap V E
    Nonempty { maps :
      (Iso
        (Q *ᵖ fun z ↦ ((p₁ *ᵖ A) z ⊗[ℂ] (p₂ *ᵖ A) z) ×
          ((p₁ *ᵖ F) z ⊗[ℂ] (p₂ *ᵖ F) z))
        (πC *ᵖ fun x ↦ (H 0 x ⊗[ℂ] H 0 x) × (H 1 x ⊗[ℂ] H 1 x))) ×
      (Iso
        (Q *ᵖ fun z ↦ ((p₁ *ᵖ F) z ⊗[ℂ] (p₂ *ᵖ A) z) ×
          ((p₁ *ᵖ A) z ⊗[ℂ] (p₂ *ᵖ F) z))
        (πC *ᵖ fun x ↦ (H 1 x ⊗[ℂ] H 0 x) × (H 0 x ⊗[ℂ] H 1 x))) //
      (∀ z v, maps.1.linearEquiv z v = v) ∧ ∀ z v, maps.2.linearEquiv z v = v } := by
  let C := fun x ↦ ℂ ⊗[ℝ] E x
  let := complexificationTopology V E
  let TE := TotalSpace V E
  let TC := TotalSpace Unit C
  let πE : C(TE, X) := ⟨π V E, FiberBundle.continuous_proj V E⟩
  let πC : C(TC, X) := ⟨π Unit C,
    (FiberBundle.continuous_proj V E).comp
      ((FiberBundle.Prod.isInducing_diag V E V E).continuous.fst.comp
        (complexificationDoubleTotalHomeomorph V E).continuous)⟩
  let A := πE *ᵖ (H 0)
  let F := πE *ᵖ (H 1)
  dsimp only
  let p₁ : C(TE × TE, TE) := ContinuousMap.fst
  let p₂ : C(TE × TE, TE) := ContinuousMap.snd
  let Q : C(TC, TE × TE) := complexificationProductMap V E
  let (j : ZMod 2) : IsFiniteRank (πC *ᵖ (H j)) := isFiniteRank_pullback πC
  let (i j : ZMod 2) := isFiniteRank_tensor (E := H i) (F := H j)
  let i₁ (j : ZMod 2) : Iso (Q *ᵖ (p₁ *ᵖ (πE *ᵖ (H j)))) (πC *ᵖ (H j)) :=
    (pullbackCompIso (E := πE *ᵖ (H j)) p₁ Q).trans
      (pullbackCompIso (E := H j) πE (p₁.comp Q))
  let i₂ (j : ZMod 2) : Iso (Q *ᵖ (p₂ *ᵖ (πE *ᵖ (H j)))) (πC *ᵖ (H j)) :=
    (pullbackCompIso (E := πE *ᵖ (H j)) p₂ Q).trans
      (pullbackCompIso (E := H j) πE (p₂.comp Q))
  have hi₁ (j : ZMod 2) (z : TC) (v : H j z.proj) : (i₁ j).linearEquiv z v = v := by
    change (pullbackCompIso (E := H j) πE (p₁.comp Q)).linearEquiv z
      ((pullbackCompIso (E := πE *ᵖ (H j)) p₁ Q).linearEquiv z v) = v
    exact (pullbackCompIso_apply (E := H j) πE (p₁.comp Q) z _).trans
      (pullbackCompIso_apply (E := πE *ᵖ (H j)) p₁ Q z v)
  have hi₂ (j : ZMod 2) (z : TC) (v : H j z.proj) : (i₂ j).linearEquiv z v = v := by
    change (pullbackCompIso (E := H j) πE (p₂.comp Q)).linearEquiv z
      ((pullbackCompIso (E := πE *ᵖ (H j)) p₂ Q).linearEquiv z v) = v
    exact (pullbackCompIso_apply (E := H j) πE (p₂.comp Q) z _).trans
      (pullbackCompIso_apply (E := πE *ᵖ (H j)) p₂ Q z v)
  have htensor (i j : ZMod 2) (z : TC) (v : H i z.proj ⊗[ℂ] H j z.proj) :
      TensorProduct.congr ((i₁ i).linearEquiv z) ((i₂ j).linearEquiv z) v = v := by
    let a : H i z.proj ≃ₗ[ℂ] H i z.proj := (i₁ i).linearEquiv z
    let b : H j z.proj ≃ₗ[ℂ] H j z.proj := (i₂ j).linearEquiv z
    have ha : a = LinearEquiv.refl ℂ (H i z.proj) := LinearEquiv.ext (hi₁ i z)
    have hb : b = LinearEquiv.refl ℂ (H j z.proj) := LinearEquiv.ext (hi₂ j z)
    change TensorProduct.congr a b v = v
    rw [ha, hb, TensorProduct.congr_refl_refl]
    rfl
  -- Flatten exactly the original iterated pullbacks on each of the four tensor factors.
  obtain ⟨s₀, hs₀⟩ := tensorSum_pullback_comparison
    (E := p₁ *ᵖ A) (F := p₂ *ᵖ A) (G := p₁ *ᵖ F) (H := p₂ *ᵖ F) Q
  obtain ⟨s₁, hs₁⟩ := tensorSum_pullback_comparison
    (E := p₁ *ᵖ F) (F := p₂ *ᵖ A) (G := p₁ *ᵖ A) (H := p₂ *ᵖ F) Q
  obtain ⟨t₀, ht₀⟩ := tensorSum_pullback_comparison
    (E := H 0) (F := H 0) (G := H 1) (H := H 1) πC
  obtain ⟨t₁, ht₁⟩ := tensorSum_pullback_comparison
    (E := H 1) (F := H 0) (G := H 0) (H := H 1) πC
  let r₀ := (s₀.symm.trans (((i₁ 0).tensor (i₂ 0)).sum ((i₁ 1).tensor (i₂ 1)))).trans t₀
  let r₁ := (s₁.symm.trans (((i₁ 1).tensor (i₂ 0)).sum ((i₁ 0).tensor (i₂ 1)))).trans t₁
  have hr₀ (z : TC) (v) : r₀.linearEquiv z v = v := by
    have hinv : (s₀.linearEquiv z).symm v = v := by
      apply (s₀.linearEquiv z).injective
      exact ((s₀.linearEquiv z).apply_symm_apply v).trans (hs₀ z v).symm
    change t₀.linearEquiv z
      (((i₁ 0).tensor (i₂ 0)).linearEquiv z ((s₀.linearEquiv z).symm v).1,
        ((i₁ 1).tensor (i₂ 1)).linearEquiv z ((s₀.linearEquiv z).symm v).2) = v
    refine (ht₀ z _).trans ?_
    have hv (a b : ZMod 2) (u : H a z.proj ⊗[ℂ] H b z.proj) :
        (((i₁ a).tensor (i₂ b)).linearEquiv z) u = u :=
      htensor a b z u
    exact Prod.ext ((hv 0 0 _).trans (congrArg Prod.fst hinv))
      ((hv 1 1 _).trans (congrArg Prod.snd hinv))
  have hr₁ (z : TC) (v) : r₁.linearEquiv z v = v := by
    have hinv : (s₁.linearEquiv z).symm v = v := by
      apply (s₁.linearEquiv z).injective
      exact ((s₁.linearEquiv z).apply_symm_apply v).trans (hs₁ z v).symm
    change t₁.linearEquiv z
      (((i₁ 1).tensor (i₂ 0)).linearEquiv z ((s₁.linearEquiv z).symm v).1,
        ((i₁ 0).tensor (i₂ 1)).linearEquiv z ((s₁.linearEquiv z).symm v).2) = v
    refine (ht₁ z _).trans ?_
    have hv (a b : ZMod 2) (u : H a z.proj ⊗[ℂ] H b z.proj) :
        (((i₁ a).tensor (i₂ b)).linearEquiv z) u = u :=
      htensor a b z u
    exact Prod.ext ((hv 1 0 _).trans (congrArg Prod.fst hinv))
      ((hv 0 1 _).trans (congrArg Prod.snd hinv))
  exact ⟨⟨(r₀, r₁), hr₀, hr₁⟩⟩

/-- Restrict both parities to the complexification and reverse the second even tensor factor. -/
theorem exists_signedComplexificationTensorComparison
    {Even Odd : X → Type*} [∀ x, AddCommGroup (Even x)] [∀ x, Module ℂ (Even x)]
    [∀ x, AddCommGroup (Odd x)] [∀ x, Module ℂ (Odd x)]
    [TopologicalSpace (TotalSpace Unit Even)] [TopologicalSpace (TotalSpace Unit Odd)]
    (e : Iso (fun x ↦ (H 0 x ⊗[ℂ] H 0 x) × (H 1 x ⊗[ℂ] H 1 x)) Even)
    (o : Iso (fun x ↦ (H 1 x ⊗[ℂ] H 0 x) × (H 0 x ⊗[ℂ] H 1 x)) Odd) :
    let C := fun x ↦ ℂ ⊗[ℝ] E x
    letI := complexificationTopology V E
    let TE := TotalSpace V E
    let TC := TotalSpace Unit C
    let πE : C(TE, X) := ⟨π V E, FiberBundle.continuous_proj V E⟩
    let πC : C(TC, X) := ⟨π Unit C,
      (FiberBundle.continuous_proj V E).comp
        ((FiberBundle.Prod.isInducing_diag V E V E).continuous.fst.comp
          (complexificationDoubleTotalHomeomorph V E).continuous)⟩
    let A := πE *ᵖ (H 0)
    let F := πE *ᵖ (H 1)
    let p₁ : C(TE × TE, TE) := ContinuousMap.fst
    let p₂ : C(TE × TE, TE) := ContinuousMap.snd
    let Q : C(TC, TE × TE) := complexificationProductMap V E
    Nonempty { maps :
      (Iso (Q *ᵖ fun z ↦ ((p₁ *ᵖ A) z ⊗[ℂ] (p₂ *ᵖ A) z) ×
        ((p₁ *ᵖ F) z ⊗[ℂ] (p₂ *ᵖ F) z)) (πC *ᵖ Even)) ×
      (Iso (Q *ᵖ fun z ↦ ((p₁ *ᵖ F) z ⊗[ℂ] (p₂ *ᵖ A) z) ×
        ((p₁ *ᵖ A) z ⊗[ℂ] (p₂ *ᵖ F) z)) (πC *ᵖ Odd)) //
      (∀ z v, maps.1.linearEquiv z v = e.linearEquiv z.proj (v.1, -v.2)) ∧
      ∀ z v, maps.2.linearEquiv z v = o.linearEquiv z.proj v } := by
  let := complexificationTopology V E
  intro C TE TC πE πC A F p₁ p₂ Q
  let First (x : X) := H 0 x ⊗[ℂ] H 0 x
  let Second (x : X) := H 1 x ⊗[ℂ] H 1 x
  let : IsFiniteRank Second := isFiniteRank_tensor (E := H 1) (F := H 1)
  let reverse : Iso Second Second :=
    Iso.scalar Second (ContinuousMap.const _ (-1)) (fun _ ↦ neg_ne_zero.mpr one_ne_zero)
  let signed := ((Iso.refl First).sum reverse).trans e
  have hsigned (x : X) (v : First x × Second x) :
      signed.linearEquiv x v = e.linearEquiv x (v.1, -v.2) := by
    change e.linearEquiv x (v.1, (-1 : ℂ) • v.2) = _
    exact congrArg (fun w ↦ e.linearEquiv x (v.1, w)) (neg_one_smul ℂ v.2)
  let original := Classical.choice (exists_complexificationTensorPullback_iso V E H)
  let even := original.val.1.trans (signed.pullback πC)
  let odd := original.val.2.trans (o.pullback πC)
  refine ⟨⟨(even, odd), ?_, ?_⟩⟩
  · intro z v
    have h := original.property.1 z v
    exact (congrArg (signed.linearEquiv z.proj) h).trans (hsigned z.proj v)
  · intro z v
    exact congrArg (o.linearEquiv z.proj) (original.property.2 z v)

end AtiyahSinger.ComplexBundle
