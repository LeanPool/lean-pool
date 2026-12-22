/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicBalls
public import LeanPool.LiYau.BallGeodesic
public import LeanPool.LiYau.Form.KernelMass

/-! # The heat-kernel interface on a complete intrinsic Dirichlet space -/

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


variable (m : h.Intrinsic d) [CompleteSpace X]

include m in
theorem intrinsic_proper : ProperSpace X :=
  (show BallIntersection X from fun x y _ _ => h.intrinsic_balls d m x y).proper

include m in
theorem intrinsic_geodesic : GeodesicSpace X := by
  let : ProperSpace X := h.intrinsic_proper d m
  exact (show BallIntersection X from fun x y _ _ => h.intrinsic_balls d m x y).geodesic

include m in
theorem intrinsic_ball_finite (x : X) (r : ℝ) : μ (Metric.ball x r) < ⊤ := by
  let : ProperSpace X := h.intrinsic_proper d m
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt
    (isCompact_closedBall x r).measure_lt_top

namespace Kernel
variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} (K : h.Kernel p)

/-- Package the compatible form semigroup as an intrinsic heat kernel. -/
def intrinsicHeat (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d) :
    HeatKernelSpace X := by
  have : SigmaFinite (h.intrinsicEnergy d m).μ := (inferInstance : SigmaFinite μ)
  exact toHeatKernelSpace (h.intrinsicEnergy d m) (D' := D) K (h.intrinsic_ball_finite d m)

theorem intrinsicHeat_compatible : Compatible (K.intrinsicHeat h d m).toEnergyStructure D :=
  h.intrinsic_compatible d m

theorem intrinsicHeat_pos_eq {t : ℝ} (ht : 0 < t) :
    (K.intrinsicHeat h d m).p t = p t := by
  ext x y
  exact ite_eq_left ht

theorem intrinsicHeat_kernel : h.Kernel (K.intrinsicHeat h d m).p where
  pos t ht := by rw [K.intrinsicHeat_pos_eq h d m ht]; exact K.pos _ ht
  symm t ht := by rw [K.intrinsicHeat_pos_eq h d m ht]; exact K.symm _ ht
  spatial t ht := by rw [K.intrinsicHeat_pos_eq h d m ht]; exact K.spatial _ ht
  ck s hs t ht := by
    rw [K.intrinsicHeat_pos_eq h d m (add_pos hs ht),K.intrinsicHeat_pos_eq h d m hs,
      K.intrinsicHeat_pos_eq h d m ht]
    exact K.ck _ hs _ ht
  represents t ht := by rw [K.intrinsicHeat_pos_eq h d m ht]; exact K.represents _ ht

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
include K d in
theorem log_local {t : ℝ} (ht : 0 < t) (x : X) :
    D.LocalDomain univ (fun y => Real.log (p t x y)) := by
  have e : ⇑(D.j (K.formRow 0 t x)) =ᵐ[μ] p t x := by
    simpa only [iteratedDeriv_zero] using K.point_version 0 ht x
  have c : Continuous (p t x) :=
    (K.spatial _ ht).comp (continuous_const.prodMk continuous_id)
  exact (h.localGamma_chain d (S := Ioi (0:ℝ)) (f := p t x) (φ := Real.log)
    (φ' := fun z => z⁻¹) isOpen_Ioi (fun y => K.pos t ht x y)
    (fun z hz => Real.hasDerivAt_log (ne_of_gt hz))
    (continuousOn_id.inv₀ (fun _ hz => ne_of_gt hz)) c (.of_global e)).1

theorem intrinsicHeat_LY_iff (A Λ δ : ℝ) :
    (K.intrinsicHeat h d m).LY A Λ δ ↔ ∀ t > 0, ∀ x : X,
      ∀ᵐ y ∂μ, h.localGamma d (fun z => Real.log (p t x z)) y ≤
        δ * (deriv (fun s => p s x y) t / p t x y) + Λ + A / t := by
  have j (t : ℝ) (ht : 0 < t) (x : X) :
      (K.intrinsicHeat h d m).logp x t = fun y => Real.log (p t x y) := by
    unfold HeatKernelSpace.logp
    rw [K.intrinsicHeat_pos_eq h d m ht]
  have r (t : ℝ) (ht : 0 < t) (x y : X) :
      (K.intrinsicHeat h d m).logp' x t y = deriv (fun s => p s x y) t / p t x y := by
    unfold HeatKernelSpace.logp'
    rw [K.intrinsicHeat_pos_eq h d m ht]
    exact congrArg (· / p t x y) (congrFun (iteratedDeriv_one (f := fun s => p s x y)) t)
  constructor
  · intro l t ht x
    have q := (l t ht x).2
    simp only [j t ht,r t ht] at q
    exact q
  intro l t ht x
  simp only [j t ht,r t ht]
  exact ⟨K.log_local h d ht x,l t ht x⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
