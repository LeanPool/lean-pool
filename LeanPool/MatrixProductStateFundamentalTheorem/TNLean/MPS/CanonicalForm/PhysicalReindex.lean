/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.Definitions
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Transfer.Irreducible.PhysicalReindexTransport

/-!
# Literal CPSV canonical form under physical relabeling

A bijective relabeling of the physical alphabet leaves the transfer map unchanged.  It therefore
preserves normal tensors and the retained-block reconstruction of literal CPSV canonical form.

## Main definitions

* `MPTensor.CanonicalFormData.reindexPhysical`: relabel literal canonical-form data.
* `MPSTensor.CanonicalFormIIData.reindexPhysical`: relabel canonical-form-II data.

## Main results

* `MPTensor.IsNormalTensor.reindexPhysical`: physical relabeling preserves normal tensors.
* `MPTensor.IsCanonicalForm.reindexPhysical`: physical relabeling preserves literal
  canonical form.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Section 2.3.
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

variable {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂] {d₁ d₂ D : ℕ}

section IsNormalTensor

open MPTensor.IsNormalTensor

/-- A bijective relabeling of the physical alphabet preserves a normal tensor.

The transfer map is unchanged, so its spectral radius and peripheral spectrum are unchanged.  The
invariant-projection condition is likewise invariant under the relabeling.

Source: arXiv:1606.00608, normal-tensor definition at lines 233--235. -/
theorem _root_.MPTensor.IsNormalTensor.reindexPhysical {β : Type*} [Fintype β] [DecidableEq β]
    {A : MPTensor α₂ β} (hA : IsNormalTensor A) (e : α₁ ≃ α₂) :
    IsNormalTensor (Kraus.reindexPhysical e A) := by
  refine ⟨(Kraus.isIrreducibleFamily_reindexPhysical_equiv e A).2 hA.no_invariant_proj, ?_, ?_⟩
  · rw [Kraus.transferMap_reindexPhysical_equiv e A]
    exact hA.spectral_radius_one
  · exact (isPrimitive_transferMap_reindexPhysical_equiv e A).2 hA.primitive_transfer

end IsNormalTensor

section CanonicalFormData

open MPTensor.CanonicalFormData

/-- Relabel the physical alphabet in literal CPSV canonical-form data.

The retained dimensions, weights, and ambient coisometry are unchanged; only each retained normal
block is relabeled.

Source: arXiv:1606.00608, eq. `II_CF1`, lines 237--245. -/
noncomputable def _root_.MPTensor.CanonicalFormData.reindexPhysical {A : MPTensor α₂ (Fin D)}
    (data : CanonicalFormData A) (e : α₁ ≃ α₂) :
    CanonicalFormData (Kraus.reindexPhysical e A) where
  r := data.r
  dim := data.dim
  dim_pos := data.dim_pos
  weights := data.weights
  weights_ne_zero := data.weights_ne_zero
  blocks := fun k ↦ Kraus.reindexPhysical e (data.blocks k)
  blocks_normal := fun k ↦ (data.blocks_normal k).reindexPhysical e
  total_dim_le := data.total_dim_le
  ambientCoisometry := data.ambientCoisometry
  coisometric := data.coisometric
  reconstruct := by
    intro i
    simpa [Kraus.reindexPhysical, toTensorFromBlocks] using data.reconstruct (e i)

end CanonicalFormData

namespace CanonicalFormIIData

/-- Relabel the physical alphabet in blockwise CPSV canonical-form-II data.

The fixed-point matrices are unchanged because a bijective physical relabeling leaves each block's
transfer map unchanged. In particular, any separately supplied trace normalization is unchanged.

Source: arXiv:1606.00608, Appendix A, equations `TP` and `Lambda`,
lines 1054--1077. -/
noncomputable def reindexPhysical {A : MPTensor α₂ (Fin D)}
    (data : CanonicalFormIIData A) (e : α₁ ≃ α₂) :
    CanonicalFormIIData (Kraus.reindexPhysical e A) where
  toCanonicalFormData := data.toCanonicalFormData.reindexPhysical e
  blocks_left_canonical := fun k ↦
    (Kraus.isTP_reindexPhysical_iff e (data.blocks k)).2 (data.blocks_left_canonical k)
  blocks_fixed_point := by
    intro k
    obtain ⟨Λ, hΛpos, hΛdiag, hΛfix⟩ := data.blocks_fixed_point k
    exact ⟨Λ, hΛpos, hΛdiag, by
      change Kraus.transferMap (Kraus.reindexPhysical e (data.blocks k)) Λ = Λ
      rw [Kraus.transferMap_reindexPhysical_equiv]
      exact hΛfix⟩

end CanonicalFormIIData

section IsCanonicalForm

open MPTensor.IsCanonicalForm

/-- A bijective relabeling of the physical alphabet preserves literal CPSV canonical form.

Source: arXiv:1606.00608, eq. `II_CF1`, lines 237--245. -/
theorem _root_.MPTensor.IsCanonicalForm.reindexPhysical {A : MPTensor α₂ (Fin D)}
    (hA : IsCanonicalForm A) (e : α₁ ≃ α₂) :
    IsCanonicalForm (Kraus.reindexPhysical e A) := by
  obtain ⟨data⟩ := hA
  exact ⟨data.reindexPhysical e⟩

end IsCanonicalForm

end MPSTensor
