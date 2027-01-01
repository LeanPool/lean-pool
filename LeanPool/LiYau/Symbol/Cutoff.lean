/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Close

/-! # Cutoffs with small energy against a uniformly L²-bounded family of weights -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {D : FormData μ F} {h : D.IsDirichlet}
open FormData FormData.IsDirichlet
variable {A}

namespace IsClosure
variable (p : A.IsClosure h)
include p
variable [SigmaFinite μ]
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
open Comparison
variable {M B R : ℝ} {a b : F}

variable [CompleteSpace X]

theorem cutoff_test (m : h.Intrinsic p.dominant) (x : X) (r : 0 < R) (M B : ℝ) :
    ∃ (g : X → ℝ), CMDiff ∞ g ∧ HasCompactSupport g ∧
      (∀ w : X → ℝ, Continuous w → (∀ x, w x ^ 2 ≤ M^2) →
        Integrable (fun x => w x ^ 2) μ → (∫ x, w x ^ 2 ∂μ) ≤ B →
        (∫ x, w x ^ 2 * A.pair g g x ∂μ) ≤ (2*B + 2*M^2)*R^2) ∧
      ∀ φ : X → ℝ, Continuous φ → (∀ x, 0 ≤ φ x) → ∀ C : ℝ, (∀ x, φ x ≤ C) →
        (∫ y in ball x 1, φ y ∂μ) ≤ 2 * (∫ y, φ y * g y ^ 2 ∂μ) + (2*C) * R^2 := by
  let := h.intrinsic_proper p.dominant m
  let f := LiYau.cutoff x 1 R⁻¹
  have l : LipschitzWith (Real.toNNReal R) f := by
    simpa [f] using (cutoff_lip (o:=x) (r:=1) (inv_pos.mpr r))
  have k : HasCompactSupport f := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_cutoff one_pos (inv_pos.mpr r))
  obtain ⟨u,i⟩ := h.intrinsic_rademacher p.dominant m isOpen_univ l.lipschitzOnWith
  rw [Measure.restrict_univ,Real.coe_toNNReal _ r.le] at i
  obtain ⟨a,e⟩ := h.compact_support_lift u l.continuous k (subset_univ _)
  have y : ∀ᵐ z ∂μ, h.formGamma p.dominant a z ≤ R^2 := by
    filter_upwards [h.localGamma_global p.dominant e,i] with z hz hy
    exact hz.symm.trans_le hy
  obtain ⟨g,b,c,t,q,v,j⟩ := p.close_test a r
  refine ⟨g,c,t,fun _ w w' z z' => p.weighted_error c q y j w w' z z',?_⟩
  intro φ w aφ C bφ
  have s := weight_le w.aestronglyMeasurable aφ bφ e q
  have z : 0 ≤ C := (aφ x).trans (bφ x)
  refine le_trans ?_ (s.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) v 2) (by positivity))))
  have y' : EqOn φ (fun y => φ y * f y ^ 2) (ball x 1) :=
    fun y hy => by simp [show f y = 1 from cutoff_one hy]
  rw [setIntegral_congr_fun measurableSet_ball y']
  exact setIntegral_le_integral (weight_mem w.aestronglyMeasurable aφ bφ e)
    (Eventually.of_forall fun y => mul_nonneg (aφ y) (sq_nonneg _))

end IsClosure
end DiffusionSymbol
end
end LiYau
