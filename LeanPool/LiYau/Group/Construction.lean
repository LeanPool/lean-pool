/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ContinuousPositive
public import LeanPool.LiYau.Group.LocalLY
public import LeanPool.LiYau.Group.Symmetry
public import LeanPool.LiYau.Form.PositiveLY

/-! # Kernel construction and Li–Yau from the left-invariant form -/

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
variable [SigmaFinite μ] [μ.IsOpenPosMeasure] [IsIsometricSMul X X]
  {v : Lp ℝ 2 μ} (Z : LeftForm D)
variable [LocallyCompactSpace X] [μ.Regular] (d : h.EnergyDominant)
  (m : h.Intrinsic d) [CompleteSpace X]
open Kernel
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
include Z m hc Dbl

omit Z hc m Dbl [Group X] [IsTopologicalGroup X] [μ.IsMulLeftInvariant]
    [LocallyCompactSpace X] [IsIsometricSMul X X] [SigmaFinite μ] [μ.Regular]
    [CompleteSpace X] [SecondCountableTopology X] in
theorem Kernel.unique_pos {q : ℝ → X → X → ℝ}
    (K : h.Kernel p) (J : h.Kernel q) (ht : 0 < t) : p t = q t := by
  funext x
  have i : K.row t x = J.row t x := by
    apply ext_inner_left ℝ
    intro v
    exact congrFun (Measure.eq_of_ae_eq ((K.heat_version ht v).symm.trans (J.heat_version ht v))
      (continuous_const.inner (K.row_continuous ht))
      (continuous_const.inner (J.row_continuous ht))) x
  have e := K.row_ae ht x
  rw [i] at e
  exact Measure.eq_of_ae_eq (e.symm.trans (J.row_ae ht x))
    ((K.spatial _ ht).comp (continuous_const.prodMk continuous_id))
    ((J.spatial _ ht).comp (continuous_const.prodMk continuous_id))

namespace LeftForm
variable (hR : 0 < R)
include hR

theorem kernel_exists : ∃ p, h.Kernel p ∧ LeftKernel p := by
  let : ProperSpace X := h.intrinsic_proper d m
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  obtain ⟨P⟩ := continuousRows_exists Z d m hc Dbl hR
  exact ⟨P.kernel,P.isKernel,P.isKernel.left_iff.mpr Z⟩

/-- The chosen heat kernel obtained from the invariant form and volume bounds. -/
def kernel (Z : LeftForm D) (d : h.EnergyDominant) (m : h.Intrinsic d) (hc : 1 ≤ c)
    (Dbl : VolumeBound μ R c) (hR : 0 < R) := (Z.kernel_exists d m hc Dbl hR).choose

theorem isKernel : h.Kernel (Z.kernel d m hc Dbl hR) :=
  (Z.kernel_exists d m hc Dbl hR).choose_spec.1

theorem kernel_LY :
    h.HasLY d (Z.kernel d m hc Dbl hR) (localGroupA hc) (localGroupA hc/R^2) (localGroupDelta hc) :=
  (Z.isKernel d m hc Dbl hR).group_local_LY d ((Z.isKernel d m hc Dbl hR).left_iff.mpr Z)
    m hc Dbl hR

theorem weak_LY {u : ℝ → X → ℝ} {T : ℝ} (hT : 0 < T) (hu : D.PositiveWeak T u) :
    ∃ w, h.SolutionLY d T (localGroupA hc) (localGroupA hc/R^2) (localGroupDelta hc) u w :=
  (Z.isKernel d m hc Dbl hR).positive_weak_LY h d m (localGroupA_pos hc)
    (div_nonneg (localGroupA_pos hc).le (sq_nonneg _))
    (zero_lt_one.trans_le (localGroupDelta_one hc))
    (Z.kernel_LY d m hc Dbl hR) hT hu

end LeftForm
end
end LiYau.FormData.IsDirichlet
