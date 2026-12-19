/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.GradedBlockOperator
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricL2Realization
public import LeanPool.AtiyahSinger.Geometry.SmoothFiniteComplexBundle

/-!
# The native graded operator in fixed integral output coordinates

Public module ID: M0693.

The same four smooth operator blocks determine the whole bounded Sobolev-to-L2
matrix in any specified sum coordinates with the original smooth formulas.
In particular, these coordinate equivalences can be fixed before a cutoff
parameter is chosen; no new coordinate or norm choice is made for each PDO.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory
open scoped Manifold ContDiff


private theorem gradedBlockOperator_apply_toLp
    {X₁ X₂ Y₁ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂]
    (U : X₁ →L[ℂ] Y₁) (V : X₁ →L[ℂ] Y₂) (W : X₂ →L[ℂ] Y₁) (Z : X₂ →L[ℂ] Y₂)
    (x₁ : X₁) (x₂ : X₂) :
    gradedBlockOperator U V W Z (WithLp.toLp 2 (x₁, x₂)) =
      WithLp.toLp 2 (U x₁ + -(W x₂), V x₁ + Z x₂) := rfl


variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] {μ : Measure M} [IsSmoothPositiveMeasure (n := n) μ]
  (E F : SmoothFiniteComplexBundle (n := n) M)
  (A B : Fin 2 → SmoothFiniteComplexBundle (n := n) M)

-- Normalize the four original Sobolev blocks and their common dense smooth image.
/-- The same graded smooth matrix has its literal L2 matrix in the specified fixed coordinates. -/
theorem gradedBundleL2Realization_eq
    {m : ℝ}
    (U : PseudodifferentialOperator (n := n) (r := (A 0).rank) (q := (B 0).rank)
      (A 0).Fiber (B 0).Fiber μ m)
    (V : PseudodifferentialOperator (n := n) (r := (A 0).rank) (q := (B 1).rank)
      (A 0).Fiber (B 1).Fiber μ m)
    (W : PseudodifferentialOperator (n := n) (r := (A 1).rank) (q := (B 0).rank)
      (A 1).Fiber (B 0).Fiber μ m)
    (Z : PseudodifferentialOperator (n := n) (r := (A 1).rank) (q := (B 1).rank)
      (A 1).Fiber (B 1).Fiber μ m)
    (K : PseudodifferentialOperator (n := n) (r := E.rank) (q := F.rank) E.Fiber F.Fiber μ m)
    (Φ : (smoothSections (n := n) (r := (A 0).rank) (A 0).Fiber ×
        smoothSections (n := n) (r := (A 1).rank) (A 1).Fiber) ≃ₗ[ℂ]
      smoothSections (n := n) (r := E.rank) E.Fiber)
    (Ψ : (smoothSections (n := n) (r := (B 0).rank) (B 0).Fiber ×
        smoothSections (n := n) (r := (B 1).rank) (B 1).Fiber) ≃ₗ[ℂ]
      smoothSections (n := n) (r := F.rank) F.Fiber)
    (hK : ∀ u v, K.toLinearMap (Φ (u, v)) =
      Ψ (U.toLinearMap u - W.toLinearMap v, V.toLinearMap u + Z.toLinearMap v))
    (D : (i : Fin 2) → SmoothBundlePresentation (n := n) (r := (A i).rank) (A i).Fiber)
    (H : (j : Fin 2) → SmoothBundlePresentation (n := n) (r := (B j).rank) (B j).Fiber)
    (S : SmoothBundlePresentation (n := n) (r := E.rank) E.Fiber)
    (T : SmoothBundlePresentation (n := n) (r := F.rank) F.Fiber)
    (k₀ : SmoothHermitianMetric (n := n) (r := (B 0).rank) (B 0).Fiber)
    (k₁ : SmoothHermitianMetric (n := n) (r := (B 1).rank) (B 1).Fiber)
    (k : SmoothHermitianMetric (n := n) (r := F.rank) F.Fiber)
    (s : ℝ) (hs : 0 ≤ s - m)
    (I : S.SobolevSpace s ≃L[ℂ] WithLp 2 ((D 0).SobolevSpace s × (D 1).SobolevSpace s))
    (O : k.L2SectionSpace μ ≃L[ℂ] WithLp 2 (k₀.L2SectionSpace μ × k₁.L2SectionSpace μ))
    (hI : ∀ u v, I (S.smoothToSobolev s (Φ (u, v))) =
      WithLp.toLp 2 ((D 0).smoothToSobolev s u, (D 1).smoothToSobolev s v))
    (hO : ∀ u v, O (k.smoothToL2 μ (Ψ (u, v))) =
      WithLp.toLp 2 (k₀.smoothToL2 μ u, k₁.smoothToL2 μ v)) :
    O.toContinuousLinearMap.comp ((k.sobolevZeroEquivL2 (μ := μ) T).toContinuousLinearMap.comp
      (K.sobolevRealization S T s 0 hs)) =
      (gradedBlockOperator
        ((k₀.sobolevZeroEquivL2 (μ := μ) (H 0)).toContinuousLinearMap.comp
          (U.sobolevRealization (D 0) (H 0) s 0 hs))
        ((k₁.sobolevZeroEquivL2 (μ := μ) (H 1)).toContinuousLinearMap.comp
          (V.sobolevRealization (D 0) (H 1) s 0 hs))
        ((k₀.sobolevZeroEquivL2 (μ := μ) (H 0)).toContinuousLinearMap.comp
          (W.sobolevRealization (D 1) (H 0) s 0 hs))
        ((k₁.sobolevZeroEquivL2 (μ := μ) (H 1)).toContinuousLinearMap.comp
          (Z.sobolevRealization (D 1) (H 1) s 0 hs))).comp I.toContinuousLinearMap := by
  -- Compare values on the same dense native smooth image in the chosen Sobolev domain.
  apply DFunLike.coe_injective
  apply (S.denseRange_smoothToSobolev s).equalizer
    (O.toContinuousLinearMap.comp
      ((k.sobolevZeroEquivL2 (μ := μ) T).toContinuousLinearMap.comp
        (K.sobolevRealization S T s 0 hs))).continuous
    (((gradedBlockOperator _ _ _ _).comp I.toContinuousLinearMap).continuous)
  funext u
  obtain ⟨⟨u, v⟩, rfl⟩ := Φ.surjective u
  have hSobolev := K.sobolevRealization_smoothToSobolev S T s 0 hs (Φ (u, v))
  have hL2 := k.sobolevZeroEquivL2_smooth (μ := μ) T (K.toLinearMap (Φ (u, v)))
  refine (congrArg (fun z ↦ O (k.sobolevZeroEquivL2 (μ := μ) T z)) hSobolev).trans ?_
  refine (congrArg O hL2).trans ?_
  refine (congrArg (fun z ↦ O (k.smoothToL2 μ z)) (hK u v)).trans ?_
  refine (hO _ _).trans ?_
  let blocks := gradedBlockOperator
    ((k₀.sobolevZeroEquivL2 (μ := μ) (H 0)).toContinuousLinearMap.comp
      (U.sobolevRealization (D 0) (H 0) s 0 hs))
    ((k₁.sobolevZeroEquivL2 (μ := μ) (H 1)).toContinuousLinearMap.comp
      (V.sobolevRealization (D 0) (H 1) s 0 hs))
    ((k₀.sobolevZeroEquivL2 (μ := μ) (H 0)).toContinuousLinearMap.comp
      (W.sobolevRealization (D 1) (H 0) s 0 hs))
    ((k₁.sobolevZeroEquivL2 (μ := μ) (H 1)).toContinuousLinearMap.comp
      (Z.sobolevRealization (D 1) (H 1) s 0 hs))
  refine Eq.trans ?_ (congrArg blocks (hI u v)).symm
  dsimp only [blocks]
  rw [gradedBlockOperator_apply_toLp]
  apply congrArg (WithLp.toLp 2)
  apply Prod.ext
  · simp only [ContinuousLinearMap.comp_apply,
      PseudodifferentialOperator.sobolevRealization_smoothToSobolev, sub_eq_add_neg]
    exact ((k₀.smoothToL2 μ).map_add _ _).trans
      (congrArg₂ (· + ·)
        (k₀.sobolevZeroEquivL2_smooth (μ := μ) (H 0) (U.toLinearMap u)).symm
        (((k₀.smoothToL2 μ).map_neg _).trans
          (congrArg Neg.neg (k₀.sobolevZeroEquivL2_smooth (μ := μ) (H 0)
            (W.toLinearMap v))).symm))
  · simp only [ContinuousLinearMap.comp_apply,
      PseudodifferentialOperator.sobolevRealization_smoothToSobolev, map_add]
    exact congrArg₂ (· + ·)
      (k₁.sobolevZeroEquivL2_smooth (μ := μ) (H 1) (V.toLinearMap u)).symm
      (k₁.sobolevZeroEquivL2_smooth (μ := μ) (H 1) (Z.toLinearMap v)).symm

end AtiyahSinger
