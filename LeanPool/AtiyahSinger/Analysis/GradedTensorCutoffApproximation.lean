/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.GeometricTensorDomain
public import LeanPool.AtiyahSinger.Analysis.GradedBlockOperator
public import LeanPool.AtiyahSinger.Analysis.QuantizationFrameTransport
public import LeanPool.AtiyahSinger.Analysis.RightTensorSymbolQuantizationApproximation
public import LeanPool.AtiyahSinger.Analysis.TensorSymbolQuantizationApproximation

/-!
# Simultaneous canonical cutoffs of the original graded product

Public module ID: M0711.

The four actual product PDO blocks use canonical pieces of the same two
symbols and their metric adjoints, with paired frames and a common epsilon.
Their ℓ² direct-sum matrix converges to the specified geometric H1
extension, with its original signs and Sobolev/metric witnesses. Each block
retains its exact cutoff sum modulo a genuine smoothing operator.

Source: the finite-atlas product construction in SG III.13.5, pp.249--250.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory
open scoped Manifold ContDiff TensorProduct


/-- The first-order Sobolev realization in the target's specified metric L² coordinates. -/
def PseudodifferentialOperator.sobolevToMetricL2
    {dimension rankSource rankTarget : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin dimension)) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*}
    [∀ x, NormedAddCommGroup (Source x)] [∀ x, NormedSpace ℂ (Source x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin rankSource)) Source)]
    [FiberBundle (EuclideanSpace ℂ (Fin rankSource)) Source]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin rankSource)) Source]
    [IsSmoothComplexBundle (n := dimension) (r := rankSource) Source]
    [∀ x, NormedAddCommGroup (Target x)] [∀ x, NormedSpace ℂ (Target x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin rankTarget)) Target)]
    [FiberBundle (EuclideanSpace ℂ (Fin rankTarget)) Target]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin rankTarget)) Target]
    [IsSmoothComplexBundle (n := dimension) (r := rankTarget) Target]
    {μ : Measure M} [IsSmoothPositiveMeasure (n := dimension) μ]
    (P : PseudodifferentialOperator (n := dimension) (r := rankSource) (q := rankTarget)
      Source Target μ 1)
    (C : SmoothBundlePresentation (n := dimension) (r := rankSource) Source)
    (D : SmoothBundlePresentation (n := dimension) (r := rankTarget) Target)
    (g : SmoothHermitianMetric (n := dimension) (r := rankTarget) Target) :
    C.SobolevSpace 1 →L[ℂ] g.L2SectionSpace μ :=
  (g.sobolevZeroEquivL2 D).toContinuousLinearMap.comp (P.sobolevRealization C D 1 0 (by norm_num))

private theorem gradedBlockOperator_apply_even
    {E₀ E₁ F₀ F₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    (U : E₀ →L[ℂ] F₀) (V : E₀ →L[ℂ] F₁) (W : E₁ →L[ℂ] F₀) (Z : E₁ →L[ℂ] F₁) (u : E₀) :
    gradedBlockOperator U V W Z (WithLp.toLp 2 (u, 0)) = WithLp.toLp 2 (U u, V u) := by
  change WithLp.toLp 2 (U u + -(W 0), V u + Z 0) = _
  simp only [map_zero, neg_zero, add_zero]

private theorem gradedBlockOperator_apply_odd
    {E₀ E₁ F₀ F₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    (U : E₀ →L[ℂ] F₀) (V : E₀ →L[ℂ] F₁) (W : E₁ →L[ℂ] F₀) (Z : E₁ →L[ℂ] F₁) (u : E₁) :
    gradedBlockOperator U V W Z (WithLp.toLp 2 (0, u)) = WithLp.toLp 2 (-W u, Z u) := by
  change WithLp.toLp 2 (U 0 + -(W u), V 0 + Z u) = _
  simp only [map_zero, zero_add]

private theorem gradedBlockOperator_error_bound
    {E₀ E₁ F₀ F₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    (U U' : E₀ →L[ℂ] F₀) (V V' : E₀ →L[ℂ] F₁)
    (W W' : E₁ →L[ℂ] F₀) (Z Z' : E₁ →L[ℂ] F₁)
    {cU cV cW cZ ε : ℝ} (hU : ‖U' - U‖ ≤ cU * ε) (hV : ‖V' - V‖ ≤ cV * ε)
    (hW : ‖W' - W‖ ≤ cW * ε) (hZ : ‖Z' - Z‖ ≤ cZ * ε) :
    let I := (WithLp.prodContinuousLinearEquiv 2 ℂ E₀ E₁).toContinuousLinearMap
    let O := (WithLp.prodContinuousLinearEquiv 2 ℂ F₀ F₁).symm.toContinuousLinearMap
    ‖gradedBlockOperator U' V' W' Z' - gradedBlockOperator U V W Z‖ ≤
      (‖O‖ * (cU + cV + cW + cZ) * ‖I‖) * ε := by
  intro I O
  rw [gradedBlockOperator_sub]
  calc
    _ ≤ ‖O‖ * (‖U' - U‖ + ‖V' - V‖ + ‖W' - W‖ + ‖Z' - Z‖) * ‖I‖ :=
      norm_gradedBlockOperator_le _ _ _ _
    _ ≤ ‖O‖ * (cU * ε + cV * ε + cW * ε + cZ * ε) * ‖I‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hU hV) hW) hZ)
          (norm_nonneg O)) (norm_nonneg I)
    _ = _ := by ring

/-- The approximation estimates of four prescribed cutoff families in a graded sum. -/
def HasGradedCutoffBlockApproximation {E₀ E₁ F₀ F₁ Op₀ Op₁ Op₂ Op₃ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    (q₀ : (ε : ℝ) → 0 < ε → Op₀ → Prop) (q₁ : (ε : ℝ) → 0 < ε → Op₁ → Prop)
    (q₂ : (ε : ℝ) → 0 < ε → Op₂ → Prop) (q₃ : (ε : ℝ) → 0 < ε → Op₃ → Prop)
    (b₀ : Op₀ → E₀ →L[ℂ] F₀) (b₁ : Op₁ → E₀ →L[ℂ] F₁)
    (b₂ : Op₂ → E₁ →L[ℂ] F₀) (b₃ : Op₃ → E₁ →L[ℂ] F₁)
    (limit : WithLp 2 (E₀ × E₁) →L[ℂ] WithLp 2 (F₀ × F₁)) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ 1 →
    ∃ (U : Op₀) (V : Op₁) (W : Op₂) (Z : Op₃),
      q₀ ε hε U ∧ q₁ ε hε V ∧ q₂ ε hε W ∧ q₃ ε hε Z ∧
      ‖gradedBlockOperator (b₀ U) (b₁ V) (b₂ W) (b₃ Z) - limit‖ ≤ c * ε

private theorem SobolevCutoffApproximation.gradedBlocks
    {E₀ E₁ F₀ F₁ Op₀ Op₁ Op₂ Op₃ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    {r₀ : (E₀ →L[ℂ] F₀) → Prop} {r₁ : (E₀ →L[ℂ] F₁) → Prop}
    {r₂ : (E₁ →L[ℂ] F₀) → Prop} {r₃ : (E₁ →L[ℂ] F₁) → Prop}
    {q₀ : (ε : ℝ) → 0 < ε → Op₀ → Prop} {q₁ : (ε : ℝ) → 0 < ε → Op₁ → Prop}
    {q₂ : (ε : ℝ) → 0 < ε → Op₂ → Prop} {q₃ : (ε : ℝ) → 0 < ε → Op₃ → Prop}
    {b₀ : Op₀ → E₀ →L[ℂ] F₀} {b₁ : Op₁ → E₀ →L[ℂ] F₁}
    {b₂ : Op₂ → E₁ →L[ℂ] F₀} {b₃ : Op₃ → E₁ →L[ℂ] F₁}
    (u : SobolevCutoffApproximation r₀ q₀ b₀) (v : SobolevCutoffApproximation r₁ q₁ b₁)
    (w : SobolevCutoffApproximation r₂ q₂ b₂) (z : SobolevCutoffApproximation r₃ q₃ b₃) :
    HasGradedCutoffBlockApproximation q₀ q₁ q₂ q₃ b₀ b₁ b₂ b₃
      (gradedBlockOperator u.limit v.limit w.limit z.limit) := by
  let I := (WithLp.prodContinuousLinearEquiv 2 ℂ E₀ E₁).toContinuousLinearMap
  let O := (WithLp.prodContinuousLinearEquiv 2 ℂ F₀ F₁).symm.toContinuousLinearMap
  let s := u.multiplier + v.multiplier + w.multiplier + z.multiplier
  have hs : 0 ≤ s :=
    add_nonneg (add_nonneg (add_nonneg u.nonnegative v.nonnegative) w.nonnegative) z.nonnegative
  refine ⟨‖O‖ * s * ‖I‖, mul_nonneg (mul_nonneg (norm_nonneg _) hs) (norm_nonneg _), ?_⟩
  intro ε hε hε₁
  obtain ⟨U, hU, hU'⟩ := u.approximates ε hε hε₁
  obtain ⟨V, hV, hV'⟩ := v.approximates ε hε hε₁
  obtain ⟨W, hW, hW'⟩ := w.approximates ε hε hε₁
  obtain ⟨Z, hZ, hZ'⟩ := z.approximates ε hε hε₁
  exact ⟨U, V, W, Z, hU, hV, hW, hZ,
    gradedBlockOperator_error_bound _ _ _ _ _ _ _ _ hU' hV' hW' hZ'⟩

variable {n m r₀ r₁ s₀ s₁ : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hN : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
  [hTM : T2Space M] [hTN : T2Space N]
  [hSCM : SecondCountableTopology M] [hSCN : SecondCountableTopology N]
  [hCM : CompactSpace M] [hCN : CompactSpace N]
  [MeasurableSpace M] [hBM : BorelSpace M]
  [MeasurableSpace N] [hBN : BorelSpace N]
  {μ : Measure M} {ν : Measure N}
  [hμ : IsSmoothPositiveMeasure (n := n) μ]
  [hν : IsSmoothPositiveMeasure (n := m) ν]
  {E₀ : M → Type*}
  [∀ x, NormedAddCommGroup (E₀ x)] [∀ x, NormedSpace ℂ (E₀ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r₀)) E₀)]
  [FiberBundle (EuclideanSpace ℂ (Fin r₀)) E₀]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r₀)) E₀]
  [hE₀ : IsSmoothComplexBundle (n := n) (r := r₀) E₀]
  {E₁ : M → Type*}
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r₁)) E₁)]
  [FiberBundle (EuclideanSpace ℂ (Fin r₁)) E₁]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r₁)) E₁]
  [hE₁ : IsSmoothComplexBundle (n := n) (r := r₁) E₁]
  {F₀ : N → Type*}
  [∀ x, NormedAddCommGroup (F₀ x)] [∀ x, NormedSpace ℂ (F₀ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s₀)) F₀)]
  [FiberBundle (EuclideanSpace ℂ (Fin s₀)) F₀]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin s₀)) F₀]
  [hF₀ : IsSmoothComplexBundle (n := m) (r := s₀) F₀]
  {F₁ : N → Type*}
  [∀ x, NormedAddCommGroup (F₁ x)] [∀ x, NormedSpace ℂ (F₁ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s₁)) F₁)]
  [FiberBundle (EuclideanSpace ℂ (Fin s₁)) F₁]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin s₁)) F₁]
  [hF₁ : IsSmoothComplexBundle (n := m) (r := s₁) F₁]

include hM hN hTM hTN hSCM hSCN hCM hCN hBM hBN hμ hν hE₀ hE₁ hF₀ hF₁

variable (h₀ : SmoothHermitianMetric (n := n) (r := r₀) E₀)
  (h₁ : SmoothHermitianMetric (n := n) (r := r₁) E₁)
  (k₀ : SmoothHermitianMetric (n := m) (r := s₀) F₀)
  (k₁ : SmoothHermitianMetric (n := m) (r := s₁) F₁)
  (P : PseudodifferentialOperator (n := n) (r := r₀) (q := r₁) E₀ E₁ μ 1)
  (Q : PseudodifferentialOperator (n := m) (r := s₀) (q := s₁) F₀ F₁ ν 1)

/-- The graded H¹ approximation by the prescribed four product cutoff blocks. -/
def HasGradedProductH1CutoffApproximation
    (p : globalSymbolSpace (n := n) (r := r₀) (q := r₁) E₀ E₁ 1)
    (q : globalSymbolSpace (n := m) (r := s₀) (q := s₁) F₀ F₁ 1)
    (C : QuantizationPresentation (n := n) (r := r₀) (q := r₁) E₀ E₁)
    (D : QuantizationPresentation (n := m) (r := s₀) (q := s₁) F₀ F₁) : Prop :=
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
    letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
    letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
    letI := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
    letI := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
    let g₁₀ := externalTensorMetric h₁ k₀
    let g₀₁ := externalTensorMetric h₀ k₁
    let pa := h₀.symbolSpaceAdjoint h₁ p
    let qa := k₀.symbolSpaceAdjoint k₁ q
    ∀ (A : SmoothBundlePresentation (n := n + m) (r := r₀ * s₀)
        (externalTensorFiber E₀ F₀))
      (B : SmoothBundlePresentation (n := n + m) (r := r₁ * s₁)
        (externalTensorFiber E₁ F₁))
      (H : SmoothBundlePresentation (n := n + m) (r := r₁ * s₀)
        (externalTensorFiber E₁ F₀))
      (J : SmoothBundlePresentation (n := n + m) (r := r₀ * s₁)
        (externalTensorFiber E₀ F₁)),
      HasGradedCutoffBlockApproximation
        (fun ε hε (U : PseudodifferentialOperator (n := n + m) (r := r₀ * s₀) (q := r₁ * s₀)
          (externalTensorFiber E₀ F₀) (externalTensorFiber E₁ F₀) (μ.prod ν) 1) ↦
          IsSmoothingOperator (μ.prod ν) (U.toLinearMap - ∑ i, ∑ j,
              (((C.patch i).toPiece p).productCutoff
                ((C.patch i).hasCompactSupport_localSymbol p.val)
                (D.inputEndomorphism.patch j).chart (D.inputEndomorphism.patch j).chart_mem_atlas
                (D.inputEndomorphism.patch j).input (D.inputEndomorphism.patch j).sameFrameOutput
                rfl ε hε).toLinearMap))
        (fun ε hε (V : PseudodifferentialOperator (n := n + m) (r := r₀ * s₀) (q := r₀ * s₁)
          (externalTensorFiber E₀ F₀) (externalTensorFiber E₀ F₁) (μ.prod ν) 1) ↦
          IsSmoothingOperator (μ.prod ν) (V.toLinearMap - ∑ i, ∑ j,
              (((D.patch i).toPiece q).rightProductCutoff
                ((D.patch i).hasCompactSupport_localSymbol q.val)
                (C.inputEndomorphism.patch j).chart (C.inputEndomorphism.patch j).chart_mem_atlas
                (C.inputEndomorphism.patch j).input (C.inputEndomorphism.patch j).sameFrameOutput
                rfl ε hε).toLinearMap))
        (fun ε hε (W : PseudodifferentialOperator (n := n + m) (r := r₁ * s₁) (q := r₁ * s₀)
          (externalTensorFiber E₁ F₁) (externalTensorFiber E₁ F₀) (μ.prod ν) 1) ↦
          IsSmoothingOperator (μ.prod ν) (W.toLinearMap - ∑ i, ∑ j,
              (((D.reverseFrames.patch i).toPiece qa).rightProductCutoff
                ((D.reverseFrames.patch i).hasCompactSupport_localSymbol qa.val)
                (C.reverseFrames.inputEndomorphism.patch j).chart
                (C.reverseFrames.inputEndomorphism.patch j).chart_mem_atlas
                (C.reverseFrames.inputEndomorphism.patch j).input
                (C.reverseFrames.inputEndomorphism.patch j).sameFrameOutput rfl ε hε).toLinearMap))
        (fun ε hε (Z : PseudodifferentialOperator (n := n + m) (r := r₁ * s₁) (q := r₀ * s₁)
          (externalTensorFiber E₁ F₁) (externalTensorFiber E₀ F₁) (μ.prod ν) 1) ↦
          IsSmoothingOperator (μ.prod ν) (Z.toLinearMap - ∑ i, ∑ j,
              (((C.reverseFrames.patch i).toPiece pa).productCutoff
                ((C.reverseFrames.patch i).hasCompactSupport_localSymbol pa.val)
                (D.reverseFrames.inputEndomorphism.patch j).chart
                (D.reverseFrames.inputEndomorphism.patch j).chart_mem_atlas
                (D.reverseFrames.inputEndomorphism.patch j).input
                (D.reverseFrames.inputEndomorphism.patch j).sameFrameOutput rfl ε hε).toLinearMap))
        (fun U ↦ U.sobolevToMetricL2 A H g₁₀)
        (fun V ↦ V.sobolevToMetricL2 A J g₀₁)
        (fun W ↦ W.sobolevToMetricL2 B H g₁₀)
        (fun Z ↦ Z.sobolevToMetricL2 B J g₀₁)
        (gradedProductH1Extension h₀ h₁ k₀ k₁ P Q A B)

-- The extended limit accommodates the canonical product blocks and original graded H1 extension.
/-- Canonical product cutoff PDO blocks converge to the actual graded H1 extension. -/
theorem exists_gradedProductH1_cutoff_approximation
    (p : globalSymbolSpace (n := n) (r := r₀) (q := r₁) E₀ E₁ 1)
    (q : globalSymbolSpace (n := m) (r := s₀) (q := s₁) F₀ F₁ 1)
    (hp : P.principalSymbol = globalPrincipalSymbolClass E₀ E₁ 1 p)
    (hq : Q.principalSymbol = globalPrincipalSymbolClass F₀ F₁ 1 q)
    (C : QuantizationPresentation (n := n) (r := r₀) (q := r₁) E₀ E₁)
    (D : QuantizationPresentation (n := m) (r := s₀) (q := s₁) F₀ F₁) :
    HasGradedProductH1CutoffApproximation h₀ h₁ k₀ k₁ P Q p q C D := by
  unfold HasGradedProductH1CutoffApproximation
  classical
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := isSmoothPositiveMeasure_prod (n := n) (m := m) μ ν
  let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorFiberNormedSpace (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorTopology (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₀) E₀ F₀
  let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₁) E₁ F₁
  let := externalTensorFiberNormedSpace (r := r₁) (s := s₁) E₁ F₁
  let := externalTensorTopology (r := r₁) (s := s₁) E₁ F₁
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₁) E₁ F₁
  let := externalTensorFiberNormedAddCommGroup (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorFiberNormedSpace (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorTopology (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₁) (s := s₀) E₁ F₀
  let := externalTensorFiberNormedAddCommGroup (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorFiberNormedSpace (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorTopology (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorFiberBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorVectorBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := r₀) (s := s₁) E₀ F₁
  intro g₁₀ g₀₁ pa qa A B H J
  have hpa : (P.metricFormalAdjoint h₀ h₁).principalSymbol =
      globalPrincipalSymbolClass E₁ E₀ 1 pa := by
    rw [P.principalSymbol_metricFormalAdjoint, hp, h₀.principalSymbolAdjoint_class]
  have hqa : (Q.metricFormalAdjoint k₀ k₁).principalSymbol =
      globalPrincipalSymbolClass F₁ F₀ 1 qa := by
    rw [Q.principalSymbol_metricFormalAdjoint, hq, k₀.principalSymbolAdjoint_class]
  -- All four canonical constructions use the original paired scalar cutoffs.
  let left := Classical.choice
    (P.exists_externalTensor_symbol_approximation μ ν h₀ h₁ k₀ p hp C D.inputEndomorphism A H)
  let right := Classical.choice
    (Q.exists_rightExternalTensor_symbol_approximation μ ν k₀ k₁ h₀ q hq D C.inputEndomorphism A J)
  let rightAdjoint := Classical.choice
    ((Q.metricFormalAdjoint k₀ k₁).exists_rightExternalTensor_symbol_approximation
      μ ν k₁ k₀ h₁ qa hqa D.reverseFrames C.reverseFrames.inputEndomorphism B H)
  let leftAdjoint := Classical.choice
    ((P.metricFormalAdjoint h₀ h₁).exists_externalTensor_symbol_approximation
      μ ν h₁ h₀ k₁ pa hpa C.reverseFrames D.reverseFrames.inputEndomorphism B J)
  let U := left.limit
  let V := right.limit
  let W := rightAdjoint.limit
  let Z := leftAdjoint.limit
  let T := gradedBlockOperator U V W Z
  -- Uniqueness on the same two pure smooth tensor families identifies the original extension.
  have hT : T = gradedProductH1Extension h₀ h₁ k₀ k₁ P Q A B := by
    have hspec := (existsUnique_gradedProductH1Extension h₀ h₁ k₀ k₁ P Q A B)
    apply hspec.unique ?_ hspec.exists.choose_spec
    constructor
    · intro u v
      exact (gradedBlockOperator_apply_even U V W Z _).trans
        (congrArg (WithLp.toLp 2) (Prod.ext (left.realizes_limit u v) (right.realizes_limit u v)))
    · intro u v
      have hleft := congrArg Neg.neg (rightAdjoint.realizes_limit u v)
      have hright := leftAdjoint.realizes_limit u v
      exact (gradedBlockOperator_apply_odd U V W Z _).trans
        (congrArg (WithLp.toLp 2) (Prod.ext hleft hright))
  exact hT ▸ left.gradedBlocks right rightAdjoint leftAdjoint

end AtiyahSinger
