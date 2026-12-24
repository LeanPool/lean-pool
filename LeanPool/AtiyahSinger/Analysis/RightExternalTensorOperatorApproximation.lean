/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.CompactSymbolPiece
public import LeanPool.AtiyahSinger.Analysis.GeometricRightTensorFiniteApproximation
public import LeanPool.AtiyahSinger.Analysis.RightExternalTensorSmoothingApproximation

/-!
# Geometric tensor approximation with the original order-zero remainder

Public module ID: M0927.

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


variable {m n s₀ s₁ r : ℕ} {N M : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space N] [T2Space M]
  {F₀ F₁ : N → Type*} {E : M → Type*}
  [∀ x, NormedAddCommGroup (F₀ x)] [∀ x, NormedSpace ℂ (F₀ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s₀)) F₀)]
  [FiberBundle (EuclideanSpace ℂ (Fin s₀)) F₀]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin s₀)) F₀]
  [IsSmoothComplexBundle (n := m) (r := s₀) F₀]
  [∀ x, NormedAddCommGroup (F₁ x)] [∀ x, NormedSpace ℂ (F₁ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s₁)) F₁)]
  [FiberBundle (EuclideanSpace ℂ (Fin s₁)) F₁]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin s₁)) F₁]
  [IsSmoothComplexBundle (n := m) (r := s₁) F₁]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [IsSmoothComplexBundle (n := n) (r := r) E]

variable [SecondCountableTopology N] [SecondCountableTopology M]
  [CompactSpace N] [CompactSpace M]
  [MeasurableSpace N] [BorelSpace N] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) (ν : Measure N)
  [IsSmoothPositiveMeasure (n := m) ν] [IsSmoothPositiveMeasure (n := n) μ]

-- The extended limit accommodates the second-factor representation and order-zero tensor remainder.
/-- The stated approximation by finite second-factor cutoffs and a smoothing remainder. -/
def HasRightExternalTensorFiniteSumApproximation
    (_h₀ : SmoothHermitianMetric (n := m) (r := s₀) F₀)
    (h₁ : SmoothHermitianMetric (n := m) (r := s₁) F₁)
    (k : SmoothHermitianMetric (n := n) (r := r) E)
    {ℓ : ℕ} (L : Fin ℓ → PseudodifferentialPiece (n := m) (r := s₀) (q := s₁) F₀ F₁ 1)
    (hL : ∀ i, HasCompactSupport (L i).symbol)
    (J : smoothSections (n := m) (r := s₀) F₀ →ₗ[ℂ] smoothSections (n := m) (r := s₁) F₁)
    (Q : QuantizationPresentation (n := n) (r := r) (q := r) E E) : Prop :=
    let := euclideanProductChartedSpace (n := n) (m := m) M N
    let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    let := externalTensorFiberNormedAddCommGroup (r := r) (s := s₀) E F₀
    let := externalTensorFiberNormedSpace (r := r) (s := s₀) E F₀
    let := externalTensorTopology (r := r) (s := s₀) E F₀
    let := externalTensorFiberBundle (n := n) (m := m) (r := r) (s := s₀) E F₀
    let := externalTensorVectorBundle (n := n) (m := m) (r := r) (s := s₀) E F₀
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r) (s := s₀) E F₀
    let := externalTensorFiberNormedAddCommGroup (r := r) (s := s₁) E F₁
    let := externalTensorFiberNormedSpace (r := r) (s := s₁) E F₁
    let := externalTensorTopology (r := r) (s := s₁) E F₁
    let := externalTensorFiberBundle (n := n) (m := m) (r := r) (s := s₁) E F₁
    let := externalTensorVectorBundle (n := n) (m := m) (r := r) (s := s₁) E F₁
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r) (s := s₁) E F₁
    let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    let g₁ := externalTensorMetric k h₁
    ∀ (A : SmoothBundlePresentation (n := n + m) (r := r * s₀) (externalTensorFiber E F₀))
      (D : SmoothBundlePresentation (n := n + m) (r := r * s₁) (externalTensorFiber E F₁)),
      ∃ T : A.SobolevSpace 1 →L[ℂ] g₁.L2SectionSpace (μ.prod ν),
        (∀ (u : smoothSections (n := n) (r := r) E)
          (v : smoothSections (n := m) (r := s₀) F₀),
          T (A.smoothToSobolev 1 (externalTensorSection E F₀ u v)) =
            g₁.smoothToL2 (μ.prod ν)
              (externalTensorSection E F₁ u (((∑ i, (L i).toLinearMap) + J) v))) ∧
        ∃ c : ℝ, 0 ≤ c ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ 1 →
          ∃ P : PseudodifferentialOperator (n := n + m) (r := r * s₀) (q := r * s₁)
              (externalTensorFiber E F₀) (externalTensorFiber E F₁) (μ.prod ν) 1,
            IsSmoothingOperator (μ.prod ν) (P.toLinearMap - ∑ i, ∑ j,
              ((L i).rightProductCutoff (hL i) (Q.patch j).chart (Q.patch j).chart_mem_atlas
                (Q.patch j).input (Q.patch j).sameFrameOutput rfl ε hε).toLinearMap) ∧
            ‖(g₁.sobolevZeroEquivL2 (μ := μ.prod ν) D).toContinuousLinearMap.comp
              (P.sobolevRealization A D 1 0 (by norm_num)) - T‖ ≤ c * ε

/-- A finite second-factor representation plus its order-zero remainder admits genuine
product PDO approximants. Their difference from the specified cutoff sum is smoothing. -/
theorem exists_rightExternalTensor_finite_sum_approximation
    (h₀ : SmoothHermitianMetric (n := m) (r := s₀) F₀)
    (h₁ : SmoothHermitianMetric (n := m) (r := s₁) F₁)
    (k : SmoothHermitianMetric (n := n) (r := r) E)
    {ℓ : ℕ} (L : Fin ℓ → PseudodifferentialPiece (n := m) (r := s₀) (q := s₁) F₀ F₁ 1)
    (hL : ∀ i, HasCompactSupport (L i).symbol)
    (J : smoothSections (n := m) (r := s₀) F₀ →ₗ[ℂ] smoothSections (n := m) (r := s₁) F₁)
    (hJ : IsPseudodifferentialOperator F₀ F₁ ν 0 J)
    (Q : QuantizationPresentation (n := n) (r := r) (q := r) E E) :
    HasRightExternalTensorFiniteSumApproximation μ ν h₀ h₁ k L hL J Q := by
  unfold HasRightExternalTensorFiniteSumApproximation
  classical
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g₁ A D
  let g₀ := externalTensorMetric k h₀
  let J₀ : PseudodifferentialOperator (n := m) (r := s₀) (q := s₁) F₀ F₁ ν 0 := ⟨J, hJ⟩
  let S₀ := J₀.metricL2Extension h₀ h₁
  have hS₀ (u : smoothSections (n := m) (r := s₀) F₀) :
      S₀ (h₀.smoothToL2 ν u) = h₁.smoothToL2 ν (J u) :=
    J₀.metricL2Extension_smooth h₀ h₁ u
  let U₀ := externalTensorL2Equiv μ ν k h₀
  let U₁ := externalTensorL2Equiv μ ν k h₁
  let Sprod := U₁.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((TensorProduct.mapL (ContinuousLinearMap.id ℂ (k.L2SectionSpace μ)) S₀).completion.comp
      U₀.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let I := (g₀.sobolevZeroEquivL2 (μ := μ.prod ν) A).toContinuousLinearMap.comp
    (A.sobolevInclusion 1 0 (by norm_num))
  have hI (v : smoothSections (n := n + m) (r := r * s₀) (externalTensorFiber E F₀)) :
      I (A.smoothToSobolev 1 v) = g₀.smoothToL2 (μ.prod ν) v := by
    change (g₀.sobolevZeroEquivL2 (μ := μ.prod ν) A)
      (A.sobolevInclusion 1 0 (by norm_num) (A.smoothToSobolev 1 v)) = _
    rw [A.sobolevInclusion_smoothToSobolev, g₀.sobolevZeroEquivL2_smooth]
  have hpure (u : smoothSections (n := n) (r := r) E)
      (v : smoothSections (n := m) (r := s₀) F₀) :
      Sprod (g₀.smoothToL2 (μ.prod ν) (externalTensorSection E F₀ u v)) =
        g₁.smoothToL2 (μ.prod ν) (externalTensorSection E F₁ u (J v)) := by
    rw [← externalTensorL2Equiv_smooth μ ν k h₀ u v]
    change U₁ ((TensorProduct.mapL (ContinuousLinearMap.id ℂ (k.L2SectionSpace μ)) S₀).completion
      (U₀.symm (U₀ _))) = _
    rw [U₀.symm_apply_apply]
    change U₁ ((TensorProduct.mapL (ContinuousLinearMap.id ℂ (k.L2SectionSpace μ)) S₀).completion
      (↑(k.smoothToL2 μ u ⊗ₜ[ℂ] h₀.smoothToL2 ν v))) = _
    simp only [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul,
      ContinuousLinearMap.id_apply, hS₀]
    exact externalTensorL2Equiv_smooth μ ν k h₁ u (J v)
  -- Sum the original compact-symbol pieces in the same presentations.
  let approximations (i : Fin ℓ) := (L i).exists_rightExternalTensor_approximation μ ν (hL i) Q A D
  let T (i : Fin ℓ) := (approximations i).choose
  have hT (i : Fin ℓ) := (approximations i).choose_spec.1
  let c (i : Fin ℓ) := (approximations i).choose_spec.2.choose
  have hc (i : Fin ℓ) := (approximations i).choose_spec.2.choose_spec.1
  have happ (i : Fin ℓ) := (approximations i).choose_spec.2.choose_spec.2
  let W := (g₁.sobolevZeroEquivL2 (μ := μ.prod ν) D).toContinuousLinearMap
  have hE (v : smoothSections (n := n + m) (r := r * s₁) (externalTensorFiber E F₁)) :
      W (D.smoothToSobolev 0 v) = g₁.smoothToL2 (μ.prod ν) v :=
    g₁.sobolevZeroEquivL2_smooth (μ := μ.prod ν) D v
  let R := W.comp (∑ i, T i) + Sprod.comp I
  refine ⟨R, ?_, ‖W‖ * (∑ i, c i) + 1,
    add_nonneg (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun i _ ↦ hc i))) zero_le_one, ?_⟩
  · intro u v
    let input x y := A.smoothToSobolev 1 (externalTensorSection E F₀ y x)
    let output := LinearMap.compr₂ (externalTensorSectionBilinear (n := n) (m := m) (r := r)
      (s := s₁) (E := E) (F := F₁)).flip
      (g₁.smoothToL2 (μ.prod ν))
    let remainder := Sprod.comp I
    have hsum := finiteExtensionSum_apply_pure input output
      (fun i ↦ (L i).toLinearMap) J W T remainder
      (fun i x y ↦ (congrArg W (hT i y x)).trans (hE _))
      (fun x y ↦ (congrArg Sprod (hI (externalTensorSection E F₀ y x))).trans (hpure y x))
      v u
    exact hsum
  · intro ε hε hε1
    let cutoff (i : Fin ℓ) := happ i ε hε hε1
    let P (i : Fin ℓ) := (cutoff i).choose
    have hPmap (i : Fin ℓ) := (cutoff i).choose_spec.1
    have hPbound (i : Fin ℓ) := (cutoff i).choose_spec.2
    obtain ⟨Jε, hJε, Sε, hSε, herror⟩ :=
      exists_rightExternalTensorL2_smoothing_approximation (μ := μ) (ν := ν)
        h₀ h₁ k J S₀ hS₀ ε hε A
    let PJ : PseudodifferentialOperator (n := n + m) (r := r * s₀) (q := r * s₁)
        (externalTensorFiber E F₀) (externalTensorFiber E F₁) (μ.prod ν) 1 :=
      ⟨Jε, hJε.isPseudodifferentialOperator 1 Jε⟩
    let Pε := pseudodifferentialOperatorOfSpace ((∑ i, (P i).toSpace) + PJ.toSpace)
    have hPε : Pε.toLinearMap = (∑ i, (P i).toLinearMap) + Jε := by
      simp only [Pε, pseudodifferentialOperatorOfSpace, Submodule.coe_add, Submodule.coe_sum,
        PseudodifferentialOperator.toSpace, PJ]
    refine ⟨Pε, ?_, ?_⟩
    · let cutoffSum (i : Fin ℓ) := ∑ j,
        ((L i).rightProductCutoff (hL i) (Q.patch j).chart (Q.patch j).chart_mem_atlas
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
      let combined := W.comp (Pε.sobolevRealization A D 1 0 (by norm_num))
      have hreal := PseudodifferentialOperator.comp_sobolevRealization_eq_sum_add
        (n := n + m) (r := r * s₀) (q := r * s₁) (M := M × N)
        (E := externalTensorFiber E F₀) (F := externalTensorFiber E F₁) (μ := μ.prod ν)
        (ι := Fin ℓ) (X := g₀.L2SectionSpace (μ.prod ν)) (Y := g₁.L2SectionSpace (μ.prod ν))
        A D P Pε Jε hPε W (g₁.smoothToL2 (μ.prod ν)) hE Sε I hmetric
      have herrors (i : Fin ℓ) : ‖realized i - T i‖ ≤ c i * ε := hPbound i
      have hrem : ‖Sprod.comp I - Sε.comp I‖ < ε := herror
      have bound : ‖combined - R‖ ≤ (‖W‖ * (∑ i, c i) + 1) * ε :=
        @norm_comp_sum_add_sub_le (Fin ℓ) (A.SobolevSpace 1) (D.SobolevSpace 0)
          (g₁.L2SectionSpace (μ.prod ν)) _ _ _ _ _ _ _ W realized T (Sε.comp I) (Sprod.comp I)
          combined hreal c ε herrors hrem
      exact bound

end AtiyahSinger
