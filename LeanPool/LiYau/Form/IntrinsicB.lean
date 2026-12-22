/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.TKernel
public import LeanPool.LiYau.MainForms

/-! # Theorem B on the complete intrinsic form with its canonical carré du champ -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

namespace Kernel
variable {A Λ δ : ℝ} {a : F}

include K m

theorem gradient_gaussian (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (y : X) :
    ∀ᵐ x ∂μ, Real.sqrt (h.localGamma d (fun w => p t w y) x) ≤
      CBmain A δ (thetaA A) / (Real.sqrt t * (μ (Metric.ball y (Real.sqrt t))).toReal) *
        Real.exp (CBmain A δ (thetaA A) * Λ * t - dist x y ^ 2 / (CBmain A δ (thetaA A) * t)) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicScore h d m (K.rowBound_LY h d m hδ L)
  have a : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  obtain ⟨i,j,k⟩ := thetaA_spec hA
  rw [← K.intrinsicHeat_pos_eq h d m ht]
  exact G.gradient_gaussian_main hA hδ i j k hΛ a ht y

theorem gradient_bounded (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (hf : Measurable f) (j : D.LocalDomain univ f)
    {M : ℝ} (b : ∀ x, |f x| ≤ M) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (Real.sqrt (h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x)) ≤
      ENNReal.ofReal (CBmain A δ (thetaA A) * Real.exp (CBmain A δ (thetaA A) * (Λ*t))) *
        ∫⁻ y, ENNReal.ofReal (p t x y) * ENNReal.ofReal (Real.sqrt (h.localGamma d f y)) ∂μ := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicT h d m (K.rowBound_LY h d m hδ L)
  have a : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  obtain ⟨i,r,k⟩ := thetaA_spec hA
  rw [← K.intrinsicHeat_pos_eq h d m ht]
  exact G.theoremB_main hA hΛ hδ i r k a ht hf j b

end Kernel
end
end LiYau.FormData.IsDirichlet
