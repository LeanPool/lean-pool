/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187WeakPartials
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Logic.Equiv.Option

/-! Volume-preserving coordinate slicing for labeled configurations. -/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff

namespace C187

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single Euclidean coordinate as a real line. -/
noncomputable def oneCoordinate : EuclideanSpace ℝ PUnit.{1} ≃ₗᵢ[ℝ] ℝ where
  __ := (PiLp.equivOfUnique 2 ℝ (fun _ : PUnit.{1} => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x (default : PUnit.{1})‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]

/-- All coordinates except `i`, followed by the real coordinate `i`. -/
noncomputable def coordinateChart (i : ι) :
    EuclideanSpace ℝ ι ≃L[ℝ] (EuclideanSpace ℝ {j // j ≠ i}) × ℝ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.subtypeNeSumPUnit.{0} i).symm).toContinuousLinearEquiv.trans <|
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).trans <|
      (ContinuousLinearEquiv.refl ℝ _).prodCongr oneCoordinate.toContinuousLinearEquiv

theorem measurePreserving_coordinateChart (i : ι) :
    MeasurePreserving (coordinateChart i) := by
  have h₁ := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.subtypeNeSumPUnit.{0} i).symm).measurePreserving
  have h₂ := (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : {j // j ≠ i} ⊕ PUnit.{1}
      => ℝ)).measurePreserving
  have h₃ := WithLp.volume_preserving_ofLp (EuclideanSpace ℝ {j // j ≠ i}) (EuclideanSpace
      ℝ PUnit.{1})
  have h₄ := (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ {j // j ≠ i}))).prod
    oneCoordinate.measurePreserving
  exact h₄.comp (h₃.comp (h₂.comp h₁))

theorem coordinateChart_basis (i : ι) :
    coordinateChart i (EuclideanSpace.basisFun ι ℝ i) = (0, 1) := by
  have hi : (Equiv.subtypeNeSumPUnit.{0} i).symm i = Sum.inr PUnit.unit := by
    apply (Equiv.subtypeNeSumPUnit.{0} i).injective
    simp [Equiv.subtypeNeSumPUnit]
  rw [EuclideanSpace.basisFun_apply]
  unfold coordinateChart
  simp only [ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    EuclideanSpace.piLpCongrLeft_single]
  rw [hi]
  apply Prod.ext
  · ext j
    change EuclideanSpace.single (ι := {j // j ≠ i} ⊕ PUnit.{1}) (Sum.inr PUnit.unit) (1 : ℝ)
        (Sum.inl j) = 0
    simp
  · change EuclideanSpace.single (ι := {j // j ≠ i} ⊕ PUnit.{1}) (Sum.inr PUnit.unit) (1 : ℝ)
        (Sum.inr PUnit.unit) = 1
    simp

section Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace E] [MeasureSpace F]
  [BorelSpace E] [BorelSpace F]

/-- One distributional directional derivative tested against compact smooth functions. -/
def HasWeakDirection (f g : E → ℝ) (v : E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ z, f z * (fderiv ℝ φ z) v) = -(∫ z, g z * φ z)

omit [MeasureSpace E] [MeasureSpace F] [BorelSpace E] [BorelSpace F] in
private theorem support_comp_linearEquiv {φ : F → ℝ} (hφ : HasCompactSupport φ)
    (e : E ≃L[ℝ] F) : HasCompactSupport (φ ∘ e) := by
  apply HasCompactSupport.of_support_subset_isCompact (hφ.image e.symm.continuous)
  intro x hx
  exact ⟨e x, subset_tsupport _ hx, e.symm_apply_apply x⟩

/-- A linear volume-preserving coordinate change transports the weak derivative
and its representing function together. -/
theorem HasWeakDirection.chart {f g : E → ℝ} {v : E}
    (h : HasWeakDirection f g v) (e : E ≃L[ℝ] F) (he : MeasurePreserving e) :
    HasWeakDirection (f ∘ e.symm) (g ∘ e.symm) (e v) := by
  intro φ hφ hcs
  have hp := h (φ ∘ e) (hφ.comp e.contDiff) (support_comp_linearEquiv hcs e)
  have hchain (x : E) :
      fderiv ℝ (φ ∘ e) x v = fderiv ℝ φ (e x) (e v) := by
    have hD := (hφ.differentiable (by simp) (e x)).hasFDerivAt.comp x
      e.toContinuousLinearMap.hasFDerivAt
    exact congrArg (fun A : E →L[ℝ] ℝ => A v) hD.fderiv
  simp_rw [hchain, comp_apply] at hp
  rw [← he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z => (f ∘ e.symm) z * (fderiv ℝ φ z) (e v)),
    ← he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z => (g ∘ e.symm) z * φ z)]
  simpa only [comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hp

end Transport

end C187

end
