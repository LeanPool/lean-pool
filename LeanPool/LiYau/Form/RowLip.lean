/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelL2
public import LeanPool.LiYau.Row.Far
public import LeanPool.LiYau.Form.WBE
public import LeanPool.LiYau.Form.GaussianKernel
public import LeanPool.LiYau.GLipschitz

/-! # Kernel Lipschitz bounds before any boundedness of the rows is known -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
open Real
open Metric
variable {M N R C : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m

omit [μ.IsOpenPosMeasure] in
theorem wbe_lipschitz (W : h.HasWBE d p R C) (hC : 0 ≤ C) (ht : 0 < t)
    (j : t ≤ R ^ 2) (i : Measurable f) (b : ∀ x, |f x| ≤ M) (k : HasCompactSupport f)
    (x y : X) :
    |(∫ z, p t x z * f z ∂μ) - ∫ z, p t y z * f z ∂μ| ≤ C/√t*M*dist x y := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  have a := mem_compact (μ := μ) i ⟨M,b⟩ k
  have e := K.lift_version a.coeFn_toLp ht
  have c := K.pair_continuous ht a.coeFn_toLp
  have hm := (abs_nonneg _).trans (b x)
  have p₀ : 0 ≤ C/√t*M := by positivity
  have z : ∀ᵐ w ∂μ.restrict univ,
      h.localGamma d (fun x => ∫ y, p t x y * f y ∂μ) w ≤ (C/√t*M)^2 := by
    rw [Measure.restrict_univ]
    filter_upwards [W t ht j f i M b k] with w hw
    have r := pow_le_pow_left₀ (sqrt_nonneg _) hw 2
    rwa [sq_sqrt (h.localGamma_nonneg d _ _)] at r
  apply lipschitz_of_local p₀ _ x y
  intro w l r
  exact h.intrinsic_slope d m (q := fun _ => (C/√t*M)^2) isOpen_univ
    c.continuousOn (LocalDomain.of_global e) continuousOn_const z (mem_univ w)
    (by rw [sqrt_sq p₀];exact r)

theorem intrinsicShort_lip (W : h.HasWBE d p R C) (hC : 0 ≤ C) :
    (K.intrinsicShort h d m).rowLip R C := by
  intro t ht j f i M b k x y
  change |(∫ z, (K.intrinsicHeat h d m).p t x z * f z ∂μ) -
    ∫ z, (K.intrinsicHeat h d m).p t y z * f z ∂μ| ≤ _
  rw [K.intrinsicHeat_pos_eq h d m ht]
  exact K.wbe_lipschitz h d m W hC ht j i b k x y

end Kernel
end
end LiYau.FormData.IsDirichlet
