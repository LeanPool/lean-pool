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
public import LeanPool.AtiyahSinger.Analysis.IsometricSymbolTransport

/-!
# Orthogonal product cutoffs in the original atlas Sobolev spaces

Public module ID: M0254.

Fixed base and fiber isometries transport the complete product-frequency
approximation, including every original Schwartz input and the actual limit.
The original chart localization, inverse-frame extension and both supplied
Sobolev presentations stay fixed. This permits the sphere and base coordinate
blocks to be exchanged for vertical regularization without changing the
associated manifold atlas or replacing its tensor frames.

Source: SG III.13.5--13.6 and orthogonal invariance of Bessel coordinates.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory
open scoped Manifold ContDiff SchwartzMap

variable {n m k r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ M]
  [T2Space M] [SecondCountableTopology M]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)]
  {F : M → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)]
  (A : SmoothComplexBundleAtlas (n := k) E)
  (B : SmoothComplexBundleAtlas (n := k) F)


omit [SecondCountableTopology M] in
/-- Fixed isometries transport product cutoff approximations in the specified Sobolev norms. -/
theorem exists_atlas_isometricProductCutoff_sobolev_approximation
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k)))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ M)
    (Din : AtlasChartCutoff A c) (Dout : AtlasChartCutoff B c)
    (I : A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin k), EuclideanSpace ℂ (Fin (A.rank Din.frameIndex))))
    (O : 𝓢(EuclideanSpace ℝ (Fin k), EuclideanSpace ℂ (Fin (B.rank Dout.frameIndex)))
      →ₗ[ℂ] B.smoothSections)
    (hI : ∀ u z, I u z = Din.localizedFunction u z)
    (hO : ∀ v x, (O v).val x = Dout.extendedFunction v x)
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + m)))
    (i : EuclideanSpace ℂ (Fin (A.rank Din.frameIndex)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin r))
    (o : EuclideanSpace ℂ (Fin q) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (B.rank Dout.frameIndex)))
    (α : SymbolFunction n r q) (hα : IsSymbol Set.univ 1 α) (hαK : HasCompactSupport α)
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hρK : HasCompactSupport ρ)
    (L : AtlasBundlePresentation A) (K : AtlasBundlePresentation B) :
    ∃ R : L.SobolevSpace 1 →L[ℂ] K.SobolevSpace 0,
      (∀ u : A.smoothSections,
        ∃ v : 𝓢(EuclideanSpace ℝ (Fin k),
            EuclideanSpace ℂ (Fin (B.rank Dout.frameIndex))),
          (∀ z, quantize (isometricSymbolTransport e i o (liftedProductSymbol α ρ)) (I u) z = v z) ∧
            R (L.smoothToSobolev 1 u) = K.smoothToSobolev 0 (O v)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, ∀ _hε : 0 < ε, ε ≤ 1 →
        ∀ T : 𝓢(EuclideanSpace ℝ (Fin k),
            EuclideanSpace ℂ (Fin (A.rank Din.frameIndex))) →L[ℂ]
          𝓢(EuclideanSpace ℝ (Fin k),
            EuclideanSpace ℂ (Fin (B.rank Dout.frameIndex))),
          (∀ u z,
            quantize (isometricSymbolTransport e i o (productCutoffSymbol α ρ ε)) u z = T u z) →
          ∃ Rε : L.SobolevSpace 1 →L[ℂ] K.SobolevSpace 0,
            (∀ u, Rε (L.smoothToSobolev 1 u) = K.smoothToSobolev 0 (O (T (I u)))) ∧
              ‖Rε - R‖ ≤ C * ε := by
  classical
  let localization := Din.exists_continuousSobolevLocalization hc L 1 I hI
  let J := localization.choose
  have hJ := localization.choose_spec
  let extension := Dout.exists_continuousSobolevExtension hc K 0 O hO
  let H := extension.choose
  have hH := extension.choose_spec
  let X := EuclideanSpace ℝ (Fin k)
  let Ii := sobolevCoordinateIsometry e.symm i 1
  let Oo := sobolevCoordinateIsometry e o 0
  let J' := Ii.toContinuousLinearEquiv.toContinuousLinearMap.comp J
  let H' := H.comp Oo.toContinuousLinearEquiv.toContinuousLinearMap
  have hJ' (u : A.smoothSections) :
      J' (L.smoothToSobolev 1 u) =
        schwartzSobolevCoordinate 1 (schwartzCoordinateEquiv e.symm i (I u)) := by
    change Ii (J (L.smoothToSobolev 1 u)) = _
    rw [hJ, sobolevCoordinateIsometry_apply]
  have hH' (v : 𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin q))) :
      H' (schwartzSobolevCoordinate 0 v) =
        K.smoothToSobolev 0 (O (schwartzCoordinateEquiv e o v)) := by
    change H (Oo (schwartzSobolevCoordinate 0 v)) = _
    rw [sobolevCoordinateIsometry_apply, hH]
  -- The actual orthogonal maps transport the full Fourier expression, without a symbol assumption.
  have htransport (p : SymbolFunction (n + m) r q)
      (w : 𝓢(X, EuclideanSpace ℂ (Fin (A.rank Din.frameIndex)))) (x : X) :
      quantize (isometricSymbolTransport e i o p) w x =
        o (quantize p (schwartzCoordinateEquiv e.symm i w) (e x)) := by
    have hw : schwartzCoordinateEquiv e i.symm (schwartzCoordinateEquiv e.symm i w) = w := by
      exact schwartzCoordinateEquiv_symm_apply_apply e.symm i w
    simpa only [hw] using
      quantize_isometricSymbolTransport e i o p (schwartzCoordinateEquiv e.symm i w) x
  have hreturn (v : 𝓢(X, EuclideanSpace ℂ (Fin (B.rank Dout.frameIndex)))) :
      schwartzCoordinateEquiv e o (schwartzCoordinateEquiv e.symm o.symm v) = v := by
    exact schwartzCoordinateEquiv_symm_apply_apply e.symm o.symm v
  let approximation := exists_liftedProductSobolev_approximation_schwartz α hα hαK ρ hρ hρK
  let S := approximation.choose
  have hS := approximation.choose_spec.1
  let bound := approximation.choose_spec.2
  let C := bound.choose
  have hC := bound.choose_spec.1
  have hbound := bound.choose_spec.2
  let R := H'.comp (S.comp J')
  refine ⟨R, ?_, ‖H'‖ * C * ‖J'‖,
    mul_nonneg (mul_nonneg (norm_nonneg _) hC) (norm_nonneg _), ?_⟩
  · intro u
    -- Orthogonal transport preserves the compact support of the actual original input.
    have hcompact : HasCompactSupport (I u) := by
      apply Din.compact_support.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_tsupport Din.cutoff)
      intro z hz
      by_contra hout
      apply hz
      rw [hI]
      simp [AtlasChartCutoff.localizedFunction, image_eq_zero_of_notMem_tsupport hout]
    let w := schwartzCoordinateEquiv e.symm i (I u)
    have hwcompact : HasCompactSupport w :=
      hasCompactSupport_schwartzCoordinateEquiv e.symm i (I u) hcompact
    obtain ⟨v, hv, _⟩ := exists_schwartz_quantize_liftedProductSymbol_of_hasCompactSupport
      α hα hαK ρ hρ hρK w hwcompact
    refine ⟨schwartzCoordinateEquiv e o v, ?_, ?_⟩
    · intro x
      rw [htransport, hv]
      rfl
    · change H' (S (J' (L.smoothToSobolev 1 u))) = _
      rw [hJ', hS w v hv, hH']
  · intro ε hε hε1 T hT
    -- The same isometries and fixed chart maps transport the common epsilon bound.
    let Sε := productCutoffSobolevOperator α hα hαK ρ hρ hρK ε hε
    let Rε := H'.comp (Sε.comp J')
    refine ⟨Rε, ?_, ?_⟩
    · intro u
      let w := schwartzCoordinateEquiv e.symm i (I u)
      let v := schwartzCoordinateEquiv e.symm o.symm (T (I u))
      have hv (x : EuclideanSpace ℝ (Fin (n + m))) :
          quantize (productCutoffSymbol α ρ ε) w x = v x := by
        apply o.injective
        have h := (htransport (productCutoffSymbol α ρ ε) (I u) (e.symm x)).symm
        rw [e.apply_symm_apply, hT] at h
        change _ = o (o.symm (T (I u) (e.symm x)))
        rw [o.apply_symm_apply]
        exact h
      have hεapply := productCutoffSobolevOperator_apply α hα hαK ρ hρ hρK ε hε w v hv
      exact (congrArg (fun z ↦ H' (Sε z)) (hJ' u)).trans
        ((congrArg H' hεapply).trans ((hH' v).trans
          (congrArg (fun v ↦ K.smoothToSobolev 0 (O v)) (hreturn (T (I u))))))
    · exact norm_comp_sub_comp_le_mul H' J' Sε S (hbound ε hε hε1)

end AtiyahSinger
