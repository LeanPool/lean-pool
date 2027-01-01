/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.LY

/-! # Pointwise first-power gradient bound and homogeneous dimension -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

variable [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace Kernel
variable (K : h.Kernel p) (L : LeftKernel p)
include K L
variable {w : Lp ℝ 2 μ} {U : Set X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
include m
variable [IsIsometricSMul X X] (hc : 1 ≤ c) (Dbl : ∀ r > 0, VolumeBound μ r c)
include hc Dbl

theorem group_pointwise (ht : 0 < t) (e : ⇑(D.j a) =ᵐ[μ] f)
    {G : X → ℝ} (u : g =ᵐ[μ] fun y => √(h.localGamma d f y))
    (v : G =ᵐ[μ] fun x => √(h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x))
    (b : Continuous G) (x : X) :
    G x ≤ groupCost hc * ∫ y, p t x y * g y ∂μ := by
  have q : ∀ᵐ x ∂μ, G x ≤ groupCost hc * ∫ y, p t x y * g y ∂μ := by
    filter_upwards [v,K.group_gradient d L m hc Dbl ht e] with x hx hy
    rw [hx]
    refine hy.trans_eq (congrArg (groupCost hc * ·) ?_)
    apply integral_congr_ae
    filter_upwards [u] with y he
    rw [he]
  have j := K.pair_continuous ht ((h.formSlope_rep d e).trans u.symm)
  exact closure_minimal Subset.rfl (isClosed_le b (continuous_const.mul j))
    (Measure.dense_of_ae q x)

omit K L m hc Dbl [CompleteSpace X] [μ.IsOpenPosMeasure] [LocallyCompactSpace X]
    [μ.Regular] [SigmaFinite μ] [SecondCountableTopology X] in
theorem dilation_doubling {Q : ℕ} {T : X → X}
    (u : ∀ x, dist (T x) 1 = 2 * dist x 1)
    (v : MeasurePreserving T (((2 : ENNReal) ^ Q) • μ) μ) (r : ℝ) :
    VolumeBound μ r (2^Q) := by
  intro x s _ _
  have e : T ⁻¹' ball 1 (2*s) = ball 1 s := by
    ext y
    simp only [mem_preimage,mem_ball,u]
    constructor <;> intro h <;> linarith
  rw [group_ball μ x,group_ball μ x,← v.measure_preimage measurableSet_ball.nullMeasurableSet,
    e,smul_apply,smul_eq_mul,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- The group gradient constant for the doubling factor determined by homogeneous dimension. -/
def homogeneousCost (Q : ℕ) := groupCost (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=Q))

omit hc Dbl in
theorem homogeneous_endpoint {Q : ℕ} {T : X → X}
    (u : ∀ x, dist (T x) 1 = 2 * dist x 1)
    (v : MeasurePreserving T (((2 : ENNReal) ^ Q) • μ) μ)
    (ht : 0 < t) (e : ⇑(D.j a) =ᵐ[μ] f)
    {G : X → ℝ} (i : g =ᵐ[μ] fun y => √(h.localGamma d f y))
    (k : G =ᵐ[μ] fun x => √(h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x))
    (b : Continuous G) (x : X) :
    G x ≤ homogeneousCost Q * ∫ y, p t x y * g y ∂μ :=
  K.group_pointwise d L m (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (fun r _ => dilation_doubling u v r) ht e i k b x

end Kernel
end
end LiYau.FormData.IsDirichlet
