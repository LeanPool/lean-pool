/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors, Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.LocalRing.Module

/-!
# Split exactness over a local ring from the special fibre

Let `(R, 𝔪, k)` be a local ring and `P₁ →f P₂ →g P₃` a complex of `R`-modules (`g ∘ f = 0`)
with `P₂` and `P₃` finite and `P₃` free. If the reduced sequence `k ⊗ P₁ → k ⊗ P₂ → k ⊗ P₃` is
exact at `k ⊗ P₂`, then the complex stays exact at `M ⊗ P₂` after tensoring with any `R`-module
`M` (`IsLocalRing.exact_lTensor_of_exact_lTensor_residueField`). If `P₂` is also free, the complex
splits at `P₂`: `P₂ = I ⊕ J` with `I = f(P₁)` free, `f : P₁ → I` a split surjection and
`g|_J : J → P₃` a split injection (`IsLocalRing.exists_isCompl_of_exact_lTensor_residueField`).
No Noetherian hypothesis is needed and `P₁` need not be finite.

The proof does not lift bases. It passes to `Q = P₂ / f(P₁)`, which is finitely presented: the
map `Q → P₃` induced by `g` (`LinearMap.quotientRangeLift`) becomes injective after `k ⊗ -` by
right exactness of the tensor product, so it is a split injection by Mathlib's
`IsLocalRing.split_injective_iff_lTensor_residueField_injective`, and `Q` is projective, hence
free (`Module.free_of_flat_of_isLocalRing`, Stacks Tag 00NZ). Tensor products are taken on the
left (`M ⊗ P`), as in Mathlib.

Applied degree by degree, the statement transports the exactness of a complex of finite free
modules over a local ring from its special fibre to its tensor product with any module, with no
induction on the length of the complex.

This file adapts the [GrothendieckArchivesProofs formalization][source], dropping its
archive-specific commentary and the restatement for cochain complexes.

[source]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/0aaefab206e8362a95496e815842476e24ba5d04/Grothendieck/RingTheory/LocalSplitExact.lean

## Main statements

* `LinearMap.injective_lTensor_quotientRangeLift`: if `N ⊗ P₁ → N ⊗ P₂ → N ⊗ P₃` is exact, then
  `N ⊗ (P₂ / f(P₁)) → N ⊗ P₃` is injective.
* `IsLocalRing.exists_retraction_quotientRangeLift`, `IsLocalRing.free_quotient_range`:
  `P₂ / f(P₁) → P₃` is a split injection and `P₂ / f(P₁)` is free.
* `IsLocalRing.exact_lTensor_of_exact_lTensor_residueField`: exactness at `M ⊗ P₂` for every `M`.
* `IsLocalRing.exists_isCompl_of_exact_lTensor_residueField`: the decomposition `P₂ = I ⊕ J`.
* `IsLocalRing.split_injective_of_injective_lTensor_residueField`: the two-term case.
-/

@[expose] public section

open TensorProduct

variable {R : Type*} [CommRing R]
  {P₁ P₂ P₃ : Type*} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
  [AddCommGroup P₃] [Module R P₃]
  (f : P₁ →ₗ[R] P₂) (g : P₂ →ₗ[R] P₃)

namespace LinearMap

/-- The map `P₂ / f(P₁) → P₃` induced by `g` when `g ∘ f = 0`. -/
noncomputable abbrev quotientRangeLift (hgf : g ∘ₗ f = 0) : (P₂ ⧸ range f) →ₗ[R] P₃ :=
  (range f).liftQ g (range_le_ker_iff.mpr hgf)

theorem quotientRangeLift_comp_mkQ (hgf : g ∘ₗ f = 0) :
    quotientRangeLift f g hgf ∘ₗ (range f).mkQ = g :=
  Submodule.liftQ_mkQ _ _ _

/-- If `N ⊗ P₁ → N ⊗ P₂ → N ⊗ P₃` is exact, then `N ⊗ (P₂ / f(P₁)) → N ⊗ P₃` is injective
(right exactness of `N ⊗ -`). -/
theorem injective_lTensor_quotientRangeLift (hgf : g ∘ₗ f = 0) (N : Type*) [AddCommGroup N]
    [Module R N] (hex : Function.Exact (f.lTensor N) (g.lTensor N)) :
    Function.Injective ((quotientRangeLift f g hgf).lTensor N) := by
  have hq := lTensor_exact N f.exact_map_mkQ_range (Submodule.mkQ_surjective _)
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective N (Submodule.mkQ_surjective _) y
  have hx : g.lTensor N x = 0 := by
    rw [← quotientRangeLift_comp_mkQ f g hgf, LinearMap.lTensor_comp, LinearMap.comp_apply]
    exact hy
  obtain ⟨z, rfl⟩ := (hex x).mp hx
  exact (hq _).mpr ⟨z, rfl⟩

end LinearMap

namespace IsLocalRing

open LinearMap

variable [IsLocalRing R] [Module.Finite R P₂] [Module.Finite R P₃] [Module.Free R P₃]

/-- Over a local ring, with `P₂` finite and `P₃` finite free, exactness of the special fibre at
`k ⊗ P₂` makes `P₂ / f(P₁) → P₃` a split injection. -/
theorem exists_retraction_quotientRangeLift (hgf : g ∘ₗ f = 0)
    (hex : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    ∃ r : P₃ →ₗ[R] P₂ ⧸ range f, r ∘ₗ quotientRangeLift f g hgf = LinearMap.id :=
  (split_injective_iff_lTensor_residueField_injective _).mpr
    (injective_lTensor_quotientRangeLift f g hgf _ hex)

/-- Under the same hypotheses the cokernel `P₂ / f(P₁)` is free. -/
theorem free_quotient_range (hgf : g ∘ₗ f = 0)
    (hex : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    Module.Free R (P₂ ⧸ range f) := by
  obtain ⟨r, hr⟩ := exists_retraction_quotientRangeLift f g hgf hex
  have : Module.Projective R (P₂ ⧸ range f) := Module.Projective.of_split _ r hr
  exact Module.free_of_flat_of_isLocalRing

/-- Over a local ring `(R, 𝔪, k)`, for a complex `P₁ → P₂ → P₃` with `P₂` finite and `P₃` finite
free, exactness at `k ⊗ P₂` implies exactness at `M ⊗ P₂` for every `R`-module `M`. -/
theorem exact_lTensor_of_exact_lTensor_residueField (hgf : g ∘ₗ f = 0)
    (hex : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R)))
    (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Exact (f.lTensor M) (g.lTensor M) := by
  obtain ⟨r, hr⟩ := exists_retraction_quotientRangeLift f g hgf hex
  have hinj : Function.Injective ((quotientRangeLift f g hgf).lTensor M) := by
    refine Function.HasLeftInverse.injective ⟨r.lTensor M, fun y ↦ ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id,
      LinearMap.id_apply]
  have hq := lTensor_exact M f.exact_map_mkQ_range (Submodule.mkQ_surjective _)
  intro x
  rw [← hq x, ← quotientRangeLift_comp_mkQ f g hgf, LinearMap.lTensor_comp, LinearMap.comp_apply,
    ← map_zero ((quotientRangeLift f g hgf).lTensor M)]
  exact hinj.eq_iff

/-- Over a local ring, for a complex `P₁ → P₂ → P₃` with `P₂`, `P₃` finite free whose special
fibre is exact at `k ⊗ P₂`, there is a decomposition `P₂ = I ⊕ J` with `I = f(P₁)`, `I` and `J`
free, `f : P₁ → I` a split surjection and `g|_J : J → P₃` a split injection (`g` vanishes on `I`
since `g ∘ f = 0`). -/
theorem exists_isCompl_of_exact_lTensor_residueField [Module.Free R P₂] (hgf : g ∘ₗ f = 0)
    (hex : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    ∃ J : Submodule R P₂, IsCompl (range f) J ∧
      Module.Free R (range f) ∧ Module.Free R J ∧
      (∃ s : range f →ₗ[R] P₁, f.rangeRestrict ∘ₗ s = LinearMap.id) ∧
      ∃ r : P₃ →ₗ[R] J, r ∘ₗ g.domRestrict J = LinearMap.id := by
  have := free_quotient_range f g hgf hex
  obtain ⟨rQ, hrQ⟩ := exists_retraction_quotientRangeLift f g hgf hex
  set q := (range f).mkQ
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q LinearMap.id
    (Submodule.mkQ_surjective _)
  have hqσ (y : P₂ ⧸ range f) : q (σ y) = y := LinearMap.congr_fun hσ y
  have hσinj : Function.Injective σ :=
    Function.HasLeftInverse.injective ⟨q, hqσ⟩
  have hcompl : IsCompl (range f) (range σ) := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x hx ⟨y, rfl⟩
      have hy : y = 0 := by
        rw [← hqσ y]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hx
      rw [hy, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = (x - σ (q x)) + σ (q x) := (sub_add_cancel _ _).symm
      rw [hx]
      refine Submodule.add_mem_sup ?_ ⟨q x, rfl⟩
      refine (Submodule.Quotient.mk_eq_zero _).mp ?_
      change q (x - σ (q x)) = 0
      rw [map_sub, hqσ, sub_self]
  let e := LinearEquiv.ofInjective σ hσinj
  have hproj : Module.Projective R (range f) :=
    Module.Projective.of_split (range f).subtype
      (Submodule.projectionOnto _ _ hcompl)
      (LinearMap.ext fun x ↦ Submodule.projectionOnto_apply_left hcompl x)
  have : Module.Finite R (range f) :=
    Module.Finite.of_surjective (Submodule.projectionOnto _ _ hcompl)
      (Submodule.projectionOnto_surjective hcompl)
  refine ⟨range σ, hcompl, Module.free_of_flat_of_isLocalRing,
    Module.Free.of_equiv e, ?_, ⟨e.toLinearMap ∘ₗ rQ, ?_⟩⟩
  · exact Module.projective_lifting_property f.rangeRestrict LinearMap.id
      (LinearMap.surjective_rangeRestrict f)
  · ext ⟨x, y, rfl⟩
    have hg : g (σ y) = quotientRangeLift f g hgf y :=
      (congrArg (quotientRangeLift f g hgf) (hqσ y) :
        quotientRangeLift f g hgf (q (σ y)) = _)
    simp only [LinearMap.comp_apply, LinearMap.domRestrict_apply, hg, LinearMap.id_apply]
    rw [← LinearMap.comp_apply rQ, hrQ, LinearMap.id_apply]
    rfl

omit [Module.Finite R P₂] in
/-- The two-term case: over a local ring, a linear map `f : P₁ → P₂` from a finite module to a
finite free one that is injective on the special fibre is a split injection with free cokernel,
and stays injective after `M ⊗ -` for every `M`. -/
theorem split_injective_of_injective_lTensor_residueField [Module.Finite R P₁]
    [Module.Finite R P₂] [Module.Free R P₂]
    (hf : Function.Injective (f.lTensor (ResidueField R))) :
    (∃ r : P₂ →ₗ[R] P₁, r ∘ₗ f = LinearMap.id) ∧ Module.Free R (P₂ ⧸ range f) ∧
      ∀ (M : Type*) [AddCommGroup M] [Module R M], Function.Injective (f.lTensor M) := by
  obtain ⟨r, hr⟩ := (split_injective_iff_lTensor_residueField_injective f).mpr hf
  refine ⟨⟨r, hr⟩, Module.free_of_lTensor_residueField_injective f _
    (Submodule.mkQ_surjective _) f.exact_map_mkQ_range hf, fun M _ _ ↦ ?_⟩
  refine Function.HasLeftInverse.injective ⟨r.lTensor M, fun y ↦ ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id,
    LinearMap.id_apply]

end IsLocalRing
