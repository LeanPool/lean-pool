/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Pointwise
public import LeanPool.LiYau.Group.Endpoint
public import LeanPool.LiYau.Group.LocalLY

/-! # Horizontal Li–Yau at the center of a closed cylinder -/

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
variable [IsTopologicalGroup X] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] (K : h.Kernel p) {t R c : ℝ}
include K
variable (m : h.Intrinsic d) [CompleteSpace X] [IsIsometricSMul X X]
include m
open Kernel
variable {u w : ℝ → X → ℝ}

theorem local_LY (hc : 1 ≤ c) (Dbl : VolumeBound μ R c) (hr : 0 < R)
    (s : D.LocalSol (cyl t x R) u w) (n : ∀ z ∈ cyl t x R, 0 < u z.1 z.2)
    (a : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (u t) y) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      localGroupDelta hc * (w t x / u t x) ≤ reverseCost hc (modularCost_pos hc).le / R^2 := by
  let : ProperSpace X := h.intrinsic_proper d m
  have i : t - R^2/16 < t := sub_lt_self _ (by positivity)
  have q := K.wbe_local_LY h d m hc Dbl (modularCost_pos hc).le
    (K.group_local_wbe d (B.leftKernel K) m hc Dbl hr) hr hr le_rfl s n i le_rfl
  have j (y : X) (hy : y ∈ ball x R) : (t,y) ∈ cyl t x R :=
    ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,ball_subset_closedBall hy⟩
  have b : 0 < u t x := n _ (j _ (mem_ball_self hr))
  obtain ⟨J,U,o,r,p',v⟩ := s
  have P := p' (j _ (mem_ball_self hr))
  have C : ContinuousAt (fun y : X => (t,y)) x := continuousAt_const.prodMk_nhds continuousAt_id
  have Y : ContinuousAt (u t) x :=
    (v.cont.1.continuousAt ((o.prod r).mem_nhds P)).comp C
  have W : ContinuousAt (w t) x :=
    (v.cont.2.1.continuousAt ((o.prod r).mem_nhds P)).comp C
  rw [sub_le_iff_le_add]
  apply B.pointwise d (ball_mem_nhds x (by positivity : 0 < R/4)) _ (continuousAt_const.add
    (continuousAt_const.mul (W.div Y b.ne')))
  · filter_upwards [q] with y hy
    exact sub_le_iff_le_add.mp hy
  filter_upwards [a,ball_mem_nhds x hr] with y hy hz
  have k : 0 < u t y := n _ (j _ hz)
  exact (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr k.ne')).comp y hy

/-- The homogeneous-dimension bound for the inverse-time term of the local Li–Yau estimate. -/
def dimensionC (Q : ℕ) := reverseCost (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=Q))
  (modularCost_pos (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=Q))).le

/-- The homogeneous-dimension bound for the time derivative coefficient of the local estimate. -/
def dimensionDelta (Q : ℕ) := localGroupDelta (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=Q))

theorem homogeneous_local_LY {Q : ℕ} {T : X → X}
    (l : ∀ x, dist (T x) 1 = 2 * dist x 1)
    (v : MeasurePreserving T (((2 : ENNReal) ^ Q) • μ) μ)
    (hr : 0 < R) (s : D.LocalSol (cyl t x R) u w) (n : ∀ z ∈ cyl t x R, 0 < u z.1 z.2)
    (a : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (u t) y) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      dimensionDelta Q * (w t x / u t x) ≤ dimensionC Q / R^2 :=
  B.local_LY d K m (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (dilation_doubling l v R) hr s n a

end HorizontalForm
end FormData.IsDirichlet
end
end LiYau
