/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Kernel
public import LeanPool.LiYau.SpeedChange

/-! # Comparing the two intrinsic heat spaces on their respective metrics -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (d : H.EnergyDominant)
open FormData.IsDirichlet

variable (i : H.Intrinsic d)
variable [CompleteSpace X] [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} (K : H.Kernel p)
  {q : ℝ → X → X → ℝ}


/-- The kernel conditions for the form and metric after the speed change. -/
def TargetKernel (q : ℝ → X → X → ℝ) : Prop :=
  let j := w.changed H d i
  let : MetricSpace X := w.metric H d i
  j.Kernel q

variable (J : w.TargetKernel H d i q)

/-- The heat-kernel space determined by the weighted target kernel. -/
def target (J : w.TargetKernel H d i q) :
    let : MetricSpace X := w.metric H d i
    HeatKernelSpace X := by
  have a := w.changed H d i
  have e := w.changed_dominant H d i
  have l := w.intrinsic H d i
  have c := w.complete H d i
  intro M
  have : CompleteSpace X := c
  exact FormData.IsDirichlet.Kernel.intrinsicHeat a J e l

/-- Clamp the speed density to the prescribed comparison interval. -/
def clipped (x : X) := max w.a (min w.b (w.h x))

omit [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [μ.Regular] [SigmaFinite μ] [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem clipped_eq : w.clipped =ᵐ[μ] w.h := by
  filter_upwards [w.bounds] with x hx
  rw [clipped,min_eq_right hx.2,max_eq_right hx.1]

/-- The speed-change identification from the original to the weighted heat space. -/
def speed (J : w.TargetKernel H d i q) :
    @SpeedChange X X _ _ (w.metric H d i) _ (K.intrinsicHeat H d i) (w.target H d i J) := by
  refine @SpeedChange.mk X X _ _ (w.metric H d i) _ _ _ (MeasurableEquiv.refl X)
    w.a w.b w.pos w.le (w.rho_lower H d i) (w.rho_upper H d i) w.clipped
    (measurable_const.max (measurable_const.min w.measurable)) (fun _ => le_max_left _ _)
    (fun _ => max_le w.le (min_le_left _ _)) ?_ ?_ (w.localDomain H) ?_
  · change w.vol = Measure.map id (μ.withDensity fun x => ENNReal.ofReal (w.clipped x ^ 2))
    rw [Measure.map_id]
    exact withDensity_congr_ae (w.clipped_eq.symm.mono fun _ e => by dsimp only; rw [e])
  · intro f
    have z := w.changed_gamma H d i f
    dsimp only at z
    filter_upwards [z,w.clipped_eq] with x a e
    rw [e]
    exact a
  · have a := w.changed H d i
    have e := w.changed_dominant H d i
    let : MetricSpace X := w.metric H d i
    exact a.localGamma_measurable e

end Weight
end
end LiYau
