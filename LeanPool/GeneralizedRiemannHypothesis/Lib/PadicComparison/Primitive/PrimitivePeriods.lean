/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Etale.EllAdicCohomology
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.Primitive.TiltedTheory

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Primitive comparison theorem and period isomorphism (known result; see
Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).

This file: Primitive comparison modulo p lifts to period-ring coefficients. -/

@[expose] public section

namespace GRH

open CategoryTheory TensorProduct Functor PadicTest AlgebraTensorModule WittVector PadicInt ZMod
  Comparison
variable {p} [ThePrime p] {S} [CommRing S] [Algebra Ainf S] [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p]
  Ainf S] (b) [CommRing b] [Algebra (ZMod p) b] (K) [CommRing K] [Algebra S K] [Module.Flat S K]
  [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] S K] {Ψ} (θ :
  asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ)

/-- The coefficient algebra over the p-adic integers via reduction modulo p. -/
noncomputable local instance primitiveCoeffAlgebraPadicInt : Algebra ℤ_[p] b :=
  .compHom _ (constantCoeff.comp (fromPadicInt p))

local instance : IsScalarTower ℤ_[p] (ZMod p) b := .of_compHom ..

/-- Primitive comparison: let (S, K) satisfy `IsPeriodRingPair`, K flat over S, Ψ ≅ K ⊗ (S ⊗
W(c^♭))^ on p-adic tests c. The natural map K ⊗ W(LC(Spec c[1/p], 𝔽_p)) → Ψ is bijective on
cohomology along α: N' → N if N, N' have flat base change, all Hⁿ(N, ℤ_p) are finitely
generated, and `primitiveMap` ⊗ (S/p) ⊗ 𝔪 is. -/
lemma exists_primitive_period_comparison (hS : IsPeriodRingPair p S K) : ∃ γ :
  genericTest ⋙ asModules ((testIncl ⋙ locConstAlg) ⋙ wittFunctor ℤ_[p]) ⋙ tensorWith K K ⟶
  Ψ, (∀ A a x, γ A (a ⊗ₜ x) =
      θ.hom A (a ⊗ₜ .of _ _ (1 ⊗ₜ .map (locConstToTilt A).hom'.toRingHom x))) ∧
  ∀ {N N'} {α : N' ⟶ _ ⋙ N}, FP N → FP N' → (∀ n, Module.Finite ℤ_[p] (H N ellAdicCoeff n)) →
  CoeffCompBij primitiveMap α (almostCoeff (OFlat ⊗[Ainf] S)) →
  (ofModuleHom _ γ).IsBijective α := by
  let Θ := (testIncl ⋙ locConstAlg) ⋙ wittFunctor ℤ_[p]
  let c : asModules Θ ⋙ tensorWith K K ≅
      (asModules Θ ⋙ tensorWith S S) ⋙ tensorWith K K :=
    NatIso.ofComponents (fun A ↦ (cancelBaseChange ℤ_[p] S K K (Θ.obj A)).symm.toModuleIso)
      fun _ ↦ ModuleCat.hom_ext (tmul_ext fun _ _ ↦ rfl)
  let j : Θ ⋙ _ ⟶ (oFlatLocConst ⋙ wittFunctor ⋙ algBaseChange S) ⋙ 𝟭
    _ := open Algebra.TensorProduct in (baseChangeTranspose ..).invFun
    (.mk fun _ ↦ ConcreteCategory.ofHom
      { toRingHom := includeRight.toRingHom.comp (map includeRight.toRingHom)
        commutes' := fun z ↦ .trans
          (congrArg (tmul _ 1)
            (ext fun _ ↦ (includeRight.commutes' _).trans (congrArg _ (cast_id ..))))
          ((includeRight.commutes' _).trans
            congr($(IsScalarTower.algebraMap_eq ..) z ⊗ₜ 1).symm) })
  let o : 𝟭 TestRing ⋙ asModules Θ ⋙ tensorWith S S ⟶ asModules (oFlatLocConst ⋙ periodAlg S) :=
    whiskerRight (j ≫ whiskerLeft (oFlatLocConst ⋙ wittFunctor ⋙ algBaseChange S)
      (algCompletion.of S p)) (asModules (𝟭 (CommAlg S)))
  let γ : genericTest ⋙ asModules Θ ⋙ tensorWith K K ⟶ Ψ :=
    whiskerLeft genericTest (c.hom ≫ whiskerRight o _) ≫
      whiskerRight primitiveMap (asModules (periodAlg S) ⋙ tensorWith K K) ≫ θ.hom
  refine ⟨γ, fun _ _ _ ↦ congrArg (θ.hom _ <| _ ⊗ₜ ·) ((adicMap_algebraMap ..).trans
    (congrArg _ (congrArg₂ (tmul _) (mul_one 1) (ext fun _ ↦ one_smul OFlat _)))), ?_⟩
  intro N N' α hN hN' hf P
  have h₀ A : IsPerfectTorsionFree (oFlatLocConst A) := ⟨perfectRing_tensor (by simp) ⟨.of _ OFlat,
    inferInstance⟩ ⟨_, perfectRing_locConstAlg _⟩, .of_ne_zero (M := _ ⊗ _) pFlat_ne_zero⟩
  obtain ⟨v, w⟩ := witt_reduction_spec (ZMod p), witt_reduction_spec OFlat, (h₀ · |>.1),
    isTorsionFree_of_dvd_pow (S := ℤ_[p]) hS.isSMulRegular_natCast (unitCoeff_spec · ▸ by aesop)
  have primitiveComparison :
      CoeffCompBij primitiveMap α (asModules (periodAlg S) ⋙ tensorWith K K) :=
    CoeffCompBij.periodAlg_of_almostCoeff hN hS (fun G ↦ hN' S K K (tilt ⋙ G))
      h₀ isPerfectTorsionFree_tilt P
  have completeComparison : (ofModuleHom _ o).IsBijective (𝟙 N) := by
    refine hN.isBijective_of_isReductionMod ⟨.of_ne_zero NeZero.out,
      maximalIdeal_eq_span_p.rec {}⟩ hS.isCompleteTorsionFree (locConstAlg.obj ·.obj |> v |>.2.1)
      irreducible_p (Θ := Θ) o ?_ (isCompleteTorsionFree_completion <|
      isSMulRegular_tensor_witt hS.regular <| h₀ ·) ?_
    · intro n _
      exact Module.rank_lt_aleph0 _ _
    intro A _ _ q h
    let B := locConstAlg.obj A.obj
    let g := ({ toRingHom := constantCoeff
                commutes' := fun _ ↦ congr(algebraMap _ _ $(cast_id p _)) } :
      Θ A →ₐ[ℤ_[p]] B).toLinearMap
    obtain ⟨_ : IsScalarTower ℤ_[p] Ainf OFlat, ⟨t, u⟩, ⟨s, k⟩, ⟨-, e⟩⟩ := .of_compHom ..,
      h.comp_algebraMap, (v _).1.lTensor g (L := S), (w _).1.lTensor (wittConstCoeff (oFlatLocConst
      A)) (L := S),
      CompatibleSMul.of_algebraMap_surjective OFlat B (@ringHom_surjective p ℤ_[p] _ _)
    let E := (cancelBaseChange ..).symm ≪≫ₗ congr (.refl S S) (.ofBijective (rTensor _ B _)
      ((w _).1.bijective_rTensor ((Algebra.linearMap Ainf OFlat).restrictScalars ℤ_[p])
      (ZModModule.char_nsmul_eq_zero p)) ≪≫ₗ equivOfCompatibleSMul (ZMod p) ..)
    have i : (wittConstCoeff ..).baseChange S ∘ₗ (j A).hom'.toLinearMap =
        E.toLinearMap ∘ₗ g.baseChange S :=
      ext fun a x ↦ congr($(by simp) ⊗ₜ ($(by simp) ⊗ₜ _))
    use t.forall.2 fun _ ↦ (E.surjective.comp s _).imp ((q.comp _).sub_mem_ker_iff.1 ∘
      (u _).2 ∘ (e _).1 ∘ LinearMap.sub_mem_ker_iff.2 ∘ congr($i ·).trans), fun x ↦ by
      erw [u, ← e, congr($i x), E.map_eq_zero_iff, k]; rfl
  exact (isBijective_iff_of_coeff_iso (whiskerRight c.hom (moduleCoeff (𝟭 _))) _
    ((isoWhiskerRight θ (moduleCoeff (𝟭 _))).eq_comp_inv.2 rfl)).2
    (((completeComparison.baseChangeMap_bijective_iff hN).1
      (hN S K K (asModules (oFlatLocConst ⋙ periodAlg S)))).trans primitiveComparison rfl)

end GRH
