/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Convolution
public import LeanPool.LiYau.Lie.GammaSmooth
public import LeanPool.LiYau.Group.Endpoint

/-! # Pointwise H.-Q. Li estimates with Lie algebra derivatives -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace FormData.IsDirichlet
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {a b : F}
variable [FiniteDimensional ℝ E] [SecondCountableTopology X] [LocallyCompactSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace HorizontalForm
variable (B : HorizontalForm D V)
include B
variable [I.Boundaryless] [IsTopologicalGroup X] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] (K : h.Kernel p) {t R c : ℝ}
include K

omit [FiniteDimensional ℝ E] [SecondCountableTopology X] [SigmaFinite μ] in
theorem heat_smooth (ht : 0 < t) (u : CMDiff ∞ f) (k : HasCompactSupport f) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun z => ∫ y, p t z y * f y ∂μ) := by
  have i : Continuous (p t 1) := (K.spatial _ ht).comp (continuous_const.prodMk continuous_id)
  have e (x : X) : (∫ y, p t x y * f y ∂μ) = ∫ y, p t 1 y * f (x*y) ∂μ := by
    rw [← integral_mul_left_eq_self (μ:=μ) (fun y => p t x y * f y) x]
    apply integral_congr_ae
    filter_upwards with y
    have j := B.leftKernel K t ht x 1 y
    rw [mul_one] at j
    rw [j]
  simp_rw [e]
  exact smooth_translate u k i

variable (m : h.Intrinsic d) [CompleteSpace X] [IsIsometricSMul X X]
include m
open Kernel

theorem endpoint (hc : 1 ≤ c) (Dbl : ∀ r > 0, VolumeBound μ r c)
    (ht : 0 < t) (u : CMDiff ∞ f) (k : HasCompactSupport f) (x : X) :
    horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
      groupCost hc * ∫ y, p t x y * horizontalNorm V f y ∂μ := by
  let : ProperSpace X := h.intrinsic_proper d m
  obtain ⟨a,e⟩ := B.mem _ u k
  have i := B.heat_smooth K ht u k
  apply K.group_pointwise d (B.leftKernel K) m hc Dbl ht e _ _ (horizontalNorm_continuous V i) x
  · filter_upwards [B.gamma_core d u k] with y hy
    rw [hy]; rfl
  filter_upwards [B.gamma_smooth d i] with y hy
  rw [hy]; rfl

theorem homogeneous {Q : ℕ} {T : X → X}
    (l : ∀ x, dist (T x) 1 = 2 * dist x 1)
    (v : MeasurePreserving T (((2 : ENNReal) ^ Q) • μ) μ)
    (ht : 0 < t) (u : CMDiff ∞ f) (k : HasCompactSupport f) (x : X) :
    horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
      homogeneousCost Q * ∫ y, p t x y * horizontalNorm V f y ∂μ :=
  B.endpoint d K m (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (fun r _ => dilation_doubling l v r) ht u k x

end HorizontalForm
end FormData.IsDirichlet
end
end LiYau
