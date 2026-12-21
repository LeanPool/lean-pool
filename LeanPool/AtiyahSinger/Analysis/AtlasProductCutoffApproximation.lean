/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasSmoothChartSobolevLocalization
public import LeanPool.AtiyahSinger.Analysis.ProductCompactSchwartz
public import LeanPool.AtiyahSinger.Analysis.ProductSchwartzCutoffRealization

/-!
# Product-frequency approximation in the original atlas Sobolev spaces

Public module ID: M0278.

The exact compatible-chart input and output maps transport the full Fourier
cutoff estimate to any two specified original finite-atlas Sobolev norms.
The unregularized limit has its actual Fourier action on every original smooth
section. Every positive regularization is compared using these same maps.

This is the analytic assembly step of SG III.13.5--13.6. Its application to
the geometric horizontal operator still requires the original output identity;
PDO membership and the prescribed principal symbol are separate conclusions.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory
open scoped Manifold ContDiff SchwartzMap

/-- A Fourier limit and uniform estimates of its original positive cutoffs. -/
structure ProductCutoffRealization {Bounded Cutoff : Type*} [NormedAddCommGroup Bounded]
    (realizesLimit : Bounded → Prop) (represents : ℝ → Cutoff → Prop)
    (realizes : Bounded → Cutoff → Prop) where
  /-- Bounded realization of the full Fourier output. -/
  limit : Bounded
  /-- The full realization gives the prescribed output on smooth sections. -/
  realizes_limit : realizesLimit limit
  /-- Uniform bound on the operator-norm approximation. -/
  multiplier : ℝ
  /-- The approximation bound is nonnegative. -/
  nonnegative : 0 ≤ multiplier
  /-- Every prescribed cutoff has its bounded realization and the same estimate. -/
  approximates : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : Cutoff,
    represents ε T → ∃ Rε : Bounded, realizes Rε T ∧ ‖Rε - limit‖ ≤ multiplier * ε

variable {n m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + m))) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) ∞ M]
  [T2Space M] [SecondCountableTopology M]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)]
  {F : M → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)]
  (A : SmoothComplexBundleAtlas (n := n + m) E)
  (B : SmoothComplexBundleAtlas (n := n + m) F)


omit [SecondCountableTopology M] in
/-- One full Fourier limit and all its actual positive cutoffs use the same original norms. -/
theorem exists_atlas_productCutoff_sobolev_approximation
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + m))))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) ∞ M)
    (Din : AtlasChartCutoff A c) (Dout : AtlasChartCutoff B c)
    (I : A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin (A.rank Din.frameIndex))))
    (O : 𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin (B.rank Dout.frameIndex)))
      →ₗ[ℂ] B.smoothSections)
    (hI : ∀ u z, I u z = Din.localizedFunction u z)
    (hO : ∀ v x, (O v).val x = Dout.extendedFunction v x)
    (α : SymbolFunction n (A.rank Din.frameIndex) (B.rank Dout.frameIndex))
    (hα : IsSymbol Set.univ 1 α) (hαK : HasCompactSupport α)
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hρK : HasCompactSupport ρ)
    (L : AtlasBundlePresentation A) (K : AtlasBundlePresentation B) :
    Nonempty (ProductCutoffRealization
      (Bounded := L.SobolevSpace 1 →L[ℂ] K.SobolevSpace 0)
      (Cutoff := 𝓢(EuclideanSpace ℝ (Fin (n + m)),
          EuclideanSpace ℂ (Fin (A.rank Din.frameIndex))) →L[ℂ]
        𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin (B.rank Dout.frameIndex))))
      (fun R ↦ ∀ u : A.smoothSections,
        ∃ v : 𝓢(EuclideanSpace ℝ (Fin (n + m)),
            EuclideanSpace ℂ (Fin (B.rank Dout.frameIndex))),
          (∀ z, quantize (liftedProductSymbol α ρ) (I u) z = v z) ∧
            R (L.smoothToSobolev 1 u) = K.smoothToSobolev 0 (O v))
      (fun ε T ↦ ∀ u z, quantize (productCutoffSymbol α ρ ε) u z = T u z)
      (fun Rε T ↦ ∀ u, Rε (L.smoothToSobolev 1 u) = K.smoothToSobolev 0 (O (T (I u))))) := by
  classical
  let localization := Din.exists_continuousSobolevLocalization hc L 1 I hI
  let J := localization.choose
  have hJ := localization.choose_spec
  let extension := Dout.exists_continuousSobolevExtension hc K 0 O hO
  let H := extension.choose
  have hH := extension.choose_spec
  let approximation := exists_liftedProductSobolev_approximation_schwartz α hα hαK ρ hρ hρK
  let S := approximation.choose
  have hS := approximation.choose_spec.1
  let bound := approximation.choose_spec.2
  let C := bound.choose
  have hC := bound.choose_spec.1
  have hbound := bound.choose_spec.2
  let R := H.comp (S.comp J)
  refine ⟨⟨R, ?_, ‖H‖ * C * ‖J‖,
    mul_nonneg (mul_nonneg (norm_nonneg _) hC) (norm_nonneg _), ?_⟩⟩
  · intro u
    -- The actual compact chart input has a full Schwartz Fourier output.
    have hcompact : HasCompactSupport (I u) := by
      apply Din.compact_support.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_tsupport Din.cutoff)
      intro z hz
      by_contra hout
      apply hz
      rw [hI]
      simp [AtlasChartCutoff.localizedFunction, image_eq_zero_of_notMem_tsupport hout]
    let quantization := exists_schwartz_quantize_liftedProductSymbol_of_hasCompactSupport
      α hα hαK ρ hρ hρK (I u) hcompact
    let v := quantization.choose
    have hv := quantization.choose_spec.1
    refine ⟨v, hv, ?_⟩
    change H (S (J (L.smoothToSobolev 1 u))) = _
    rw [hJ, hS (I u) v hv, hH]
  · intro ε hε hε1 T hT
    -- The same bounded coordinate maps transport the common epsilon error.
    let Sε := productCutoffSobolevOperator α hα hαK ρ hρ hρK ε hε
    let Rε := H.comp (Sε.comp J)
    refine ⟨Rε, ?_, ?_⟩
    · intro u
      change H (Sε (J (L.smoothToSobolev 1 u))) = _
      rw [hJ, productCutoffSobolevOperator_apply α hα hαK ρ hρ hρK ε hε
        (I u) (T (I u)) (hT (I u)), hH]
    · exact norm_comp_sub_comp_le_mul H J Sε S (hbound ε hε hε1)

end AtiyahSinger
