/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ComoduleReconstruction.Bicharacter
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.ComoduleReconstruction TauCeti TauCeti.Comodule WithConv
open CategoryTheory MonoidalCategory
open scoped TensorProduct

public theorem problem_existsUnique_coactAlong.{u, v, x} :
    ∀ {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
      {V : Type x} [AddCommGroup V] [Module k V]
      (η : ∀ M : FGComoduleCat.{u, v, v} k C, M →ₗ[k] M ⊗[k] V),
      (∀ ⦃M N : FGComoduleCat.{u, v, v} k C⦄ (f : M ⟶ N) (m : M),
        η N (f.hom.toLinearMap m) = f.hom.toLinearMap.rTensor V (η M m)) →
      ∃! s : C →ₗ[k] V, ∀ M, η M = coactAlong M s :=
  _root_.LeanPool.ComoduleReconstruction.existsUnique_coactAlong

public theorem problem_existsUnique_corestrict_iso.{u, v, w} :
    ∀ {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
      {D : Type w} [AddCommGroup D] [Module k D] [Coalgebra k D]
      (F : FGComoduleCat.{u, v, v} k C ⥤ FGComoduleCat.{u, w, v} k D)
      (e : F ⋙ forget₂ (FGComoduleCat.{u, w, v} k D) (SemimoduleCat.{v} k) ≅
        forget₂ (FGComoduleCat.{u, v, v} k C) (SemimoduleCat.{v} k)),
      ∃! f : C →ₗc[k] D, ∃ α : F ≅ FGComoduleCat.corestrict f,
        ∀ M, (forget₂ (FGComoduleCat.{u, w, v} k D) (SemimoduleCat.{v} k)).map (α.hom.app M) =
          e.hom.app M :=
  _root_.LeanPool.ComoduleReconstruction.existsUnique_corestrict_iso

public theorem problem_existsUnique_tensorLaw.{u, v} :
    ∀ {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
      (ρ : ∀ M N : FGComoduleCat.{u, v, v} k C, Comodule k C (M ⊗[k] N)),
      (∀ ⦃M M' N N' : FGComoduleCat.{u, v, v} k C⦄ (f : M ⟶ M') (g : N ⟶ N') (t : M ⊗[k] N),
        (ρ M' N').coact (TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap t) =
          (TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap).rTensor C ((ρ M N).coact t)) →
      ∃! μ : C ⊗[k] C →ₗc[k] C, ∀ M N, (ρ M N).coact = externalCoactAlong M N μ.toLinearMap :=
  _root_.LeanPool.ComoduleReconstruction.existsUnique_tensorLaw

public theorem problem_assoc_colinear_iff.{u, v} :
    ∀ {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
      (μ : C ⊗[k] C →ₗc[k] C),
      (∀ (M N P : FGComoduleCat.{u, v, v} k C) (t : (M ⊗[k] N) ⊗[k] P),
        letI := lawTensor μ M N
        letI := lawTensor μ N P
        externalCoactAlong M (N ⊗[k] P) μ.toLinearMap (TensorProduct.assoc k M N P t) =
          (TensorProduct.assoc k M N P).toLinearMap.rTensor C
            (externalCoactAlong (M ⊗[k] N) P μ.toLinearMap t)) ↔
        ∀ a b c : C, μ (μ (a ⊗ₜ b) ⊗ₜ c) = μ (a ⊗ₜ μ (b ⊗ₜ c)) :=
  _root_.LeanPool.ComoduleReconstruction.assoc_colinear_iff

public theorem problem_comm_colinear_iff.{u, v} :
    ∀ {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
      (μ : C ⊗[k] C →ₗc[k] C),
      (∀ (M N : FGComoduleCat.{u, v, v} k C) (t : M ⊗[k] N),
        externalCoactAlong N M μ.toLinearMap (TensorProduct.comm k M N t) =
          (TensorProduct.comm k M N).toLinearMap.rTensor C
            (externalCoactAlong M N μ.toLinearMap t)) ↔
        ∀ a b : C, μ (a ⊗ₜ b) = μ (b ⊗ₜ a) :=
  _root_.LeanPool.ComoduleReconstruction.comm_colinear_iff

public theorem problem_isTensorFamily_iff.{u, v, x} :
    ∀ {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
      {A : Type x} [Ring A] [Algebra k A] (s : H →ₗ[k] A),
      IsTensorFamily (naturalFamilyEquiv s) ↔ (∀ a b : H, s (a * b) = s a * s b) ∧ s 1 = 1 :=
  _root_.LeanPool.ComoduleReconstruction.isTensorFamily_iff

public theorem problem_existsUnique_twistedFlip.{u, v} :
    ∀ {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
      (ψ : ∀ M N : FGComoduleCat.{u, v, v} k C, M ⊗[k] N →ₗ[k] N ⊗[k] M),
      (∀ ⦃M M' N N' : FGComoduleCat.{u, v, v} k C⦄ (f : M ⟶ M') (g : N ⟶ N') (t : M ⊗[k] N),
        ψ M' N' (TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap t) =
          TensorProduct.map g.hom.toLinearMap f.hom.toLinearMap (ψ M N t)) →
      ∃! r : WithConv (C ⊗[k] C →ₗ[k] k), ∀ M N, ψ M N = twistedFlip M N r :=
  _root_.LeanPool.ComoduleReconstruction.existsUnique_twistedFlip

public theorem problem_existsUnique_form_of_braidedCategory.{u} :
    ∀ {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
      (B : BraidedCategory (FGComoduleCat.{u, u, u} k H)),
      ∃! r : WithConv (H ⊗[k] H →ₗ[k] k), IsCoquasitriangular r ∧
        ∀ M N : FGComoduleCat.{u, u, u} k H,
          (B.braiding M N).hom.hom.toLinearMap = twistedFlip M N r :=
  _root_.LeanPool.ComoduleReconstruction.existsUnique_form_of_braidedCategory

public theorem problem_existsUnique_braidedCategory_of_form.{u} :
    ∀ {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
      {r : WithConv (H ⊗[k] H →ₗ[k] k)}, IsCoquasitriangular r →
      ∃! B : BraidedCategory (FGComoduleCat.{u, u, u} k H),
        ∀ M N : FGComoduleCat.{u, u, u} k H,
          (B.braiding M N).hom.hom.toLinearMap = twistedFlip M N r :=
  _root_.LeanPool.ComoduleReconstruction.existsUnique_braidedCategory_of_form

public theorem problem_braiding_symmetric_iff.{u} :
    ∀ {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
      (r : {r : WithConv (H ⊗[k] H →ₗ[k] k) // IsCoquasitriangular r}),
      (∀ M N : FGComoduleCat.{u, u, u} k H,
        ((braidedCategoryEquiv r).braiding M N).hom ≫ ((braidedCategoryEquiv r).braiding N M).hom =
          𝟙 (M ⊗ N)) ↔ swapForm r.val * r.val = 1 :=
  _root_.LeanPool.ComoduleReconstruction.braiding_symmetric_iff

public theorem problem_isCoquasitriangular_one_iff.{u, v} :
    ∀ {k : Type u} {H : Type v} [CommSemiring k] [Semiring H] [Bialgebra k H],
      IsCoquasitriangular (1 : WithConv (H ⊗[k] H →ₗ[k] k)) ↔ ∀ a b : H, a * b = b * a :=
  _root_.LeanPool.ComoduleReconstruction.isCoquasitriangular_one_iff

public theorem problem_isCoquasitriangular_bicharacterForm.{u, v} :
    ∀ {k : Type u} {G : Type v} [CommSemiring k] [CommMonoid G] (χ : G →* G →* kˣ),
      IsCoquasitriangular (bicharacterForm χ) :=
  _root_.LeanPool.ComoduleReconstruction.isCoquasitriangular_bicharacterForm
