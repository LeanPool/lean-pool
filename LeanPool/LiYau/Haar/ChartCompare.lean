/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.Jacobian
public import LeanPool.LiYau.Haar.ChartFubini

/-! # Local comparison by a pair of uniform bounds for translated coordinate volumes -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Pointwise
namespace LiYau
noncomputable section
namespace HaarChart
variable {E X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure X} [μ.IsHaarMeasure] [SigmaFinite μ]
  {ν : Measure E} [ν.IsAddHaarMeasure]

theorem compare {φ : E → X} {B S : Set E} {C D : Set X}
    (k : IsCompact B) (l : IsCompact S) (c : ContinuousOn φ B) (s : S ⊆ B)
    (i : MeasurableSet C) (j : MeasurableSet D)
    (p : ∀ z ∈ B, ∀ y ∈ S, φ z * (φ y)⁻¹ ∈ C)
    (u : ∀ x ∈ C, ν (B ∩ φ ⁻¹' ((x * ·) '' (φ '' S))) ≤ 2 * ν S)
    (v : ∀ x ∈ D, ENNReal.ofReal (1 / 2) * ν S ≤ ν (B ∩ φ ⁻¹' ((x * ·) '' (φ '' S)))) :
    ENNReal.ofReal (1/2) * ν S * μ D ≤ μ (φ '' S)⁻¹ * ν B ∧
      μ (φ '' S)⁻¹ * ν B ≤ 2 * ν S * μ C := by
  rw [average k (l.image_of_continuousOn (c.mono s)) c,
    ← setLIntegral_const D,← setLIntegral_const C,← lintegral_indicator j,← lintegral_indicator i]
  constructor
  · apply lintegral_mono
    intro x
    by_cases b : x ∈ D
    · rw [indicator_of_mem b]
      exact v x b
    · rw [indicator_of_notMem b]
      exact bot_le
  apply lintegral_mono
  intro x
  by_cases b : x ∈ C
  · rw [indicator_of_mem b]
    exact u x b
  rw [indicator_of_notMem b]
  have e : B ∩ φ ⁻¹' ((x * ·) '' (φ '' S)) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨hz,_,⟨y,hy,rfl⟩,hx⟩
    apply b
    have q := p z hz y hy
    rw [← hx,mul_inv_cancel_right] at q
    exact q
  dsimp only
  rw [e,measure_empty]

theorem jac_bounds {f : E → E} {S : Set E} {a b : ℝ}
    (k : IsCompact S) (l : InjOn f S) (m : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (h : ∀ z ∈ S, |(fderiv ℝ f z).det| ∈ Ioo a b) :
    ENNReal.ofReal a * ν S ≤ ν (f '' S) ∧ ν (f '' S) ≤ ENNReal.ofReal b * ν S := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image ν k.measurableSet
    (fun z hz => (m z hz).hasFDerivAt.hasFDerivWithinAt) l,
    ← setLIntegral_const,← setLIntegral_const]
  constructor
  · exact setLIntegral_mono' k.measurableSet fun z hz => ENNReal.ofReal_le_ofReal (h z hz).1.le
  exact setLIntegral_mono' k.measurableSet fun z hz => ENNReal.ofReal_le_ofReal (h z hz).2.le

end HaarChart
end
end LiYau
