/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.CompactSymbolPiece
public import LeanPool.AtiyahSinger.Analysis.ExternalTensorSmoothingApproximation
public import LeanPool.AtiyahSinger.Analysis.GeometricTensorFiniteApproximation

/-!
# Geometric tensor approximation with the original smooth remainder

Public module ID: M0616.

The positive-frequency cutoffs act on the original external tensor bundles.
Their bounded realizations converge in the fixed geometric Sobolev norms, and
the limiting operator is specified on actual pure smooth tensor sections.
The fixed input and output charts and frames are used in every comparison.

Source: the finite-atlas assembly in SG III.13.5, pp.249--250.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory
open scoped ContDiff Manifold SchwartzMap TensorProduct


variable {n m r₀ r₁ s : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
  [T2Space M] [T2Space N]
  {E₀ E₁ : M → Type*} {F : N → Type*}
  [∀ x, NormedAddCommGroup (E₀ x)] [∀ x, NormedSpace ℂ (E₀ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r₀)) E₀)]
  [FiberBundle (EuclideanSpace ℂ (Fin r₀)) E₀]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r₀)) E₀]
  [IsSmoothComplexBundle (n := n) (r := r₀) E₀]
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r₁)) E₁)]
  [FiberBundle (EuclideanSpace ℂ (Fin r₁)) E₁]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r₁)) E₁]
  [IsSmoothComplexBundle (n := n) (r := r₁) E₁]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin s)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin s)) F]
  [IsSmoothComplexBundle (n := m) (r := s) F]

variable [SecondCountableTopology M] [SecondCountableTopology N]
  [CompactSpace M] [CompactSpace N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure M) (ν : Measure N)
  [IsSmoothPositiveMeasure (n := n) μ] [IsSmoothPositiveMeasure (n := m) ν]

-- Finite sums, metric Sobolev equivalences and native tensor unitaries share fixed instances.
/-- The stated approximation by finite first-factor cutoffs and a smoothing remainder. -/
def HasExternalTensorFiniteSumApproximation
    (_h₀ : SmoothHermitianMetric (n := n) (r := r₀) E₀)
    (h₁ : SmoothHermitianMetric (n := n) (r := r₁) E₁)
    (k : SmoothHermitianMetric (n := m) (r := s) F)
    {ℓ : ℕ} (L : Fin ℓ → PseudodifferentialPiece (n := n) (r := r₀) (q := r₁) E₀ E₁ 1)
    (hL : ∀ i, HasCompactSupport (L i).symbol)
    (J : smoothSections (n := n) (r := r₀) E₀ →ₗ[ℂ] smoothSections (n := n) (r := r₁) E₁)
    (Q : QuantizationPresentation (n := m) (r := s) (q := s) F F) : Prop :=
    let := euclideanProductChartedSpace (n := n) (m := m) M N
    let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s) E₀ F
    let := externalTensorFiberNormedSpace (r := r₀) (s := s) E₀ F
    let := externalTensorTopology (r := r₀) (s := s) E₀ F
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s) E₀ F
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s) E₀ F
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s) E₀ F
    let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s) E₁ F
    let := externalTensorFiberNormedSpace (r := r₁) (s := s) E₁ F
    let := externalTensorTopology (r := r₁) (s := s) E₁ F
    let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s) E₁ F
    let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s) E₁ F
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s) E₁ F
    let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    let g₁ := externalTensorMetric h₁ k
    ∀ (A : SmoothBundlePresentation (n := n + m) (r := r₀ * s) (externalTensorFiber E₀ F))
      (D : SmoothBundlePresentation (n := n + m) (r := r₁ * s) (externalTensorFiber E₁ F)),
      ∃ T : A.SobolevSpace 1 →L[ℂ] g₁.L2SectionSpace (μ.prod ν),
        (∀ (u : smoothSections (n := n) (r := r₀) E₀)
          (v : smoothSections (n := m) (r := s) F),
          T (A.smoothToSobolev 1 (externalTensorSection E₀ F u v)) =
            g₁.smoothToL2 (μ.prod ν)
              (externalTensorSection E₁ F (((∑ i, (L i).toLinearMap) + J) u) v)) ∧
        ∃ c : ℝ, 0 ≤ c ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ 1 →
          ∃ P : PseudodifferentialOperator (n := n + m) (r := r₀ * s) (q := r₁ * s)
              (externalTensorFiber E₀ F) (externalTensorFiber E₁ F) (μ.prod ν) 1,
            IsSmoothingOperator (μ.prod ν) (P.toLinearMap - ∑ i, ∑ j,
              ((L i).productCutoff (hL i) (Q.patch j).chart (Q.patch j).chart_mem_atlas
                (Q.patch j).input (Q.patch j).sameFrameOutput rfl ε hε).toLinearMap) ∧
            ‖(g₁.sobolevZeroEquivL2 (μ := μ.prod ν) D).toContinuousLinearMap.comp
              (P.sobolevRealization A D 1 0 (by norm_num)) - T‖ ≤ c * ε

/-- A finite first-factor representation plus its order-zero remainder admits genuine
product PDO approximants. Their difference from the specified cutoff sum is smoothing. -/
theorem exists_externalTensor_finite_sum_approximation
    (h₀ : SmoothHermitianMetric (n := n) (r := r₀) E₀)
    (h₁ : SmoothHermitianMetric (n := n) (r := r₁) E₁)
    (k : SmoothHermitianMetric (n := m) (r := s) F)
    {ℓ : ℕ} (L : Fin ℓ → PseudodifferentialPiece (n := n) (r := r₀) (q := r₁) E₀ E₁ 1)
    (hL : ∀ i, HasCompactSupport (L i).symbol)
    (J : smoothSections (n := n) (r := r₀) E₀ →ₗ[ℂ] smoothSections (n := n) (r := r₁) E₁)
    (hJ : IsPseudodifferentialOperator E₀ E₁ μ 0 J)
    (Q : QuantizationPresentation (n := m) (r := s) (q := s) F F) :
    HasExternalTensorFiniteSumApproximation μ ν h₀ h₁ k L hL J Q := by
  unfold HasExternalTensorFiniteSumApproximation
  classical
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g₁ A D
  let g₀ := externalTensorMetric h₀ k
  let J₀ : PseudodifferentialOperator (n := n) (r := r₀) (q := r₁) E₀ E₁ μ 0 := ⟨J, hJ⟩
  let S₀ := J₀.metricL2Extension h₀ h₁
  have hS₀ (u : smoothSections (n := n) (r := r₀) E₀) :
      S₀ (h₀.smoothToL2 μ u) = h₁.smoothToL2 μ (J u) :=
    J₀.metricL2Extension_smooth h₀ h₁ u
  let U₀ := externalTensorL2Equiv μ ν h₀ k
  let U₁ := externalTensorL2Equiv μ ν h₁ k
  let Sprod := U₁.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((TensorProduct.mapL S₀ (ContinuousLinearMap.id ℂ (k.L2SectionSpace ν))).completion.comp
      U₀.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let I := (g₀.sobolevZeroEquivL2 (μ := μ.prod ν) A).toContinuousLinearMap.comp
    (A.sobolevInclusion 1 0 (by norm_num))
  have hI (u : smoothSections (n := n + m) (r := r₀ * s) (externalTensorFiber E₀ F)) :
      I (A.smoothToSobolev 1 u) = g₀.smoothToL2 (μ.prod ν) u := by
    change (g₀.sobolevZeroEquivL2 (μ := μ.prod ν) A)
      (A.sobolevInclusion 1 0 (by norm_num) (A.smoothToSobolev 1 u)) = _
    rw [A.sobolevInclusion_smoothToSobolev, g₀.sobolevZeroEquivL2_smooth]
  have hpure (u : smoothSections (n := n) (r := r₀) E₀)
      (v : smoothSections (n := m) (r := s) F) :
      Sprod (g₀.smoothToL2 (μ.prod ν) (externalTensorSection E₀ F u v)) =
        g₁.smoothToL2 (μ.prod ν) (externalTensorSection E₁ F (J u) v) := by
    rw [← externalTensorL2Equiv_smooth μ ν h₀ k u v]
    change U₁ ((TensorProduct.mapL S₀ (ContinuousLinearMap.id ℂ (k.L2SectionSpace ν))).completion
      (U₀.symm (U₀ _))) = _
    rw [U₀.symm_apply_apply]
    change U₁ ((TensorProduct.mapL S₀ (ContinuousLinearMap.id ℂ (k.L2SectionSpace ν))).completion
      (↑(h₀.smoothToL2 μ u ⊗ₜ[ℂ] k.smoothToL2 ν v))) = _
    simp only [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul,
      ContinuousLinearMap.id_apply, hS₀]
    exact externalTensorL2Equiv_smooth μ ν h₁ k (J u) v
  -- Sum the original compact-symbol pieces in the same presentations.
  let approximations (i : Fin ℓ) := (L i).exists_externalTensor_approximation μ ν (hL i) Q A D
  let T (i : Fin ℓ) := (approximations i).choose
  have hT (i : Fin ℓ) := (approximations i).choose_spec.1
  let c (i : Fin ℓ) := (approximations i).choose_spec.2.choose
  have hc (i : Fin ℓ) := (approximations i).choose_spec.2.choose_spec.1
  have happ (i : Fin ℓ) := (approximations i).choose_spec.2.choose_spec.2
  let E := (g₁.sobolevZeroEquivL2 (μ := μ.prod ν) D).toContinuousLinearMap
  have hE (u : smoothSections (n := n + m) (r := r₁ * s) (externalTensorFiber E₁ F)) :
      E (D.smoothToSobolev 0 u) = g₁.smoothToL2 (μ.prod ν) u :=
    g₁.sobolevZeroEquivL2_smooth (μ := μ.prod ν) D u
  let R := E.comp (∑ i, T i) + Sprod.comp I
  refine ⟨R, ?_, ‖E‖ * (∑ i, c i) + 1,
    add_nonneg (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun i _ ↦ hc i))) zero_le_one, ?_⟩
  · intro u v
    let input x y := A.smoothToSobolev 1 (externalTensorSection E₀ F x y)
    let output := LinearMap.compr₂ (externalTensorSectionBilinear (n := n) (m := m) (r := r₁)
      (s := s) (E := E₁) (F := F))
      (g₁.smoothToL2 (μ.prod ν))
    let remainder := Sprod.comp I
    have hsum := finiteExtensionSum_apply_pure input output
      (fun i ↦ (L i).toLinearMap) J E T remainder
      (fun i x y ↦ (congrArg E (hT i x y)).trans (hE _))
      (fun x y ↦ (congrArg Sprod (hI (externalTensorSection E₀ F x y))).trans (hpure x y))
      u v
    exact hsum
  · intro ε hε hε1
    let cutoff (i : Fin ℓ) := happ i ε hε hε1
    let P (i : Fin ℓ) := (cutoff i).choose
    have hPmap (i : Fin ℓ) := (cutoff i).choose_spec.1
    have hPbound (i : Fin ℓ) := (cutoff i).choose_spec.2
    obtain ⟨Jε, hJε, Sε, hSε, herror⟩ :=
      exists_externalTensorL2_smoothing_approximation (μ := μ) (ν := ν)
        h₀ h₁ k J S₀ hS₀ ε hε A
    let PJ : PseudodifferentialOperator (n := n + m) (r := r₀ * s) (q := r₁ * s)
        (externalTensorFiber E₀ F) (externalTensorFiber E₁ F) (μ.prod ν) 1 :=
      ⟨Jε, hJε.isPseudodifferentialOperator 1 Jε⟩
    let Pε := pseudodifferentialOperatorOfSpace ((∑ i, (P i).toSpace) + PJ.toSpace)
    have hPε : Pε.toLinearMap = (∑ i, (P i).toLinearMap) + Jε := by
      simp only [Pε, pseudodifferentialOperatorOfSpace, Submodule.coe_add, Submodule.coe_sum,
        PseudodifferentialOperator.toSpace, PJ]
    refine ⟨Pε, ?_, ?_⟩
    · let cutoffSum (i : Fin ℓ) := ∑ j,
        ((L i).productCutoff (hL i) (Q.patch j).chart (Q.patch j).chart_mem_atlas
          (Q.patch j).input (Q.patch j).sameFrameOutput rfl ε hε).toLinearMap
      have hmap : (∑ i, (P i).toLinearMap) = ∑ i, cutoffSum i :=
        Finset.sum_congr rfl (fun i _ ↦ hPmap i)
      change IsSmoothingOperator (μ.prod ν) (Pε.toLinearMap - ∑ i, cutoffSum i)
      rw [hPε, hmap, add_sub_cancel_left]
      exact hJε
    · have hmetric (u) : Sε (I (A.smoothToSobolev 1 u)) =
          g₁.smoothToL2 (μ.prod ν) (Jε u) :=
        (congrArg Sε (hI u)).trans (hSε u)
      let realized (i : Fin ℓ) := (P i).sobolevRealization A D 1 0 (by norm_num)
      let combined := E.comp (Pε.sobolevRealization A D 1 0 (by norm_num))
      have hreal := PseudodifferentialOperator.comp_sobolevRealization_eq_sum_add
        (n := n + m) (r := r₀ * s) (q := r₁ * s) (M := M × N)
        (E := externalTensorFiber E₀ F) (F := externalTensorFiber E₁ F) (μ := μ.prod ν)
        (ι := Fin ℓ) (X := g₀.L2SectionSpace (μ.prod ν)) (Y := g₁.L2SectionSpace (μ.prod ν))
        A D P Pε Jε hPε E (g₁.smoothToL2 (μ.prod ν)) hE Sε I hmetric
      have herrors (i : Fin ℓ) : ‖realized i - T i‖ ≤ c i * ε := hPbound i
      have hrem : ‖Sprod.comp I - Sε.comp I‖ < ε := herror
      have bound : ‖combined - R‖ ≤ (‖E‖ * (∑ i, c i) + 1) * ε :=
        @norm_comp_sum_add_sub_le (Fin ℓ) (A.SobolevSpace 1) (D.SobolevSpace 0)
          (g₁.L2SectionSpace (μ.prod ν)) _ _ _ _ _ _ _ E realized T (Sε.comp I) (Sprod.comp I)
          combined hreal c ε herrors hrem
      exact bound

-- Compactification retains each original piece and the same full remainder.
/-- Every original first-order PDO has genuine tensor approximants in the fixed geometric
Sobolev norms, with an explicit cutoff representation modulo an actual smooth kernel. -/
theorem PseudodifferentialOperator.exists_externalTensor_approximation
    (h₀ : SmoothHermitianMetric (n := n) (r := r₀) E₀)
    (h₁ : SmoothHermitianMetric (n := n) (r := r₁) E₁)
    (k : SmoothHermitianMetric (n := m) (r := s) F)
    (P₀ : PseudodifferentialOperator (n := n) (r := r₀) (q := r₁) E₀ E₁ μ 1)
    (Q : QuantizationPresentation (n := m) (r := s) (q := s) F F) :
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s) E₀ F
    letI := externalTensorFiberNormedSpace (r := r₀) (s := s) E₀ F
    letI := externalTensorTopology (r := r₀) (s := s) E₀ F
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s) E₀ F
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s) E₀ F
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s) E₀ F
    letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s) E₁ F
    letI := externalTensorFiberNormedSpace (r := r₁) (s := s) E₁ F
    letI := externalTensorTopology (r := r₁) (s := s) E₁ F
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s) E₁ F
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s) E₁ F
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s) E₁ F
    letI := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    let g₁ := externalTensorMetric h₁ k
    ∃ (ℓ : ℕ) (L : Fin ℓ → PseudodifferentialPiece (n := n) (r := r₀) (q := r₁) E₀ E₁ 1),
      ∃ hL : ∀ i, HasCompactSupport (L i).symbol,
        IsSmoothingOperator μ (P₀.toLinearMap - ∑ i, (L i).toLinearMap) ∧
    ∀ (A : SmoothBundlePresentation (n := n + m) (r := r₀ * s) (externalTensorFiber E₀ F))
      (D : SmoothBundlePresentation (n := n + m) (r := r₁ * s) (externalTensorFiber E₁ F)),
      ∃ T : A.SobolevSpace 1 →L[ℂ] g₁.L2SectionSpace (μ.prod ν),
        (∀ (u : smoothSections (n := n) (r := r₀) E₀)
          (v : smoothSections (n := m) (r := s) F),
          T (A.smoothToSobolev 1 (externalTensorSection E₀ F u v)) =
            g₁.smoothToL2 (μ.prod ν)
              (externalTensorSection E₁ F (P₀.toLinearMap u) v)) ∧
        ∃ c : ℝ, 0 ≤ c ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ 1 →
          ∃ P : PseudodifferentialOperator (n := n + m) (r := r₀ * s) (q := r₁ * s)
              (externalTensorFiber E₀ F) (externalTensorFiber E₁ F) (μ.prod ν) 1,
            IsSmoothingOperator (μ.prod ν) (P.toLinearMap - ∑ i, ∑ j,
              ((L i).productCutoff (hL i) (Q.patch j).chart (Q.patch j).chart_mem_atlas
                (Q.patch j).input (Q.patch j).sameFrameOutput rfl ε hε).toLinearMap) ∧
            ‖(g₁.sobolevZeroEquivL2 (μ := μ.prod ν) D).toContinuousLinearMap.comp
              (P.sobolevRealization A D 1 0 (by norm_num)) - T‖ ≤ c * ε := by
  classical
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s) E₀ F
  let := externalTensorFiberNormedSpace (r := r₀) (s := s) E₀ F
  let := externalTensorTopology (r := r₀) (s := s) E₀ F
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s) E₀ F
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s) E₀ F
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s) E₀ F
  let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s) E₁ F
  let := externalTensorFiberNormedSpace (r := r₁) (s := s) E₁ F
  let := externalTensorTopology (r := r₁) (s := s) E₁ F
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s) E₁ F
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s) E₁ F
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s) E₁ F
  let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
  dsimp only
  obtain ⟨ℓ, L, hP⟩ := P₀.isPseudodifferentialOperator
  choose K hK hKmap _hKsymbol using fun i ↦ (L i).exists_compactSymbol
  have hsum : (∑ i, (K i).toLinearMap) = ∑ i, (L i).toLinearMap :=
    Finset.sum_congr rfl (fun i _ ↦ hKmap i)
  have hrep : IsSmoothingOperator μ (P₀.toLinearMap - ∑ i, (K i).toLinearMap) := by
    rw [hsum]
    exact hP
  refine ⟨ℓ, K, hK, hrep, ?_⟩
  intro A D
  obtain ⟨T, hT, happ⟩ := exists_externalTensor_finite_sum_approximation μ ν h₀ h₁ k K hK
    (P₀.toLinearMap - ∑ i, (K i).toLinearMap)
    (hrep.isPseudodifferentialOperator 0 _) Q A D
  refine ⟨T, ?_, happ⟩
  have heq : (∑ i, (K i).toLinearMap) + (P₀.toLinearMap - ∑ i, (K i).toLinearMap) =
      P₀.toLinearMap := by abel
  simpa only [heq] using hT

end AtiyahSinger
