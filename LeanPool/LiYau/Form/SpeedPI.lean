/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.SpeedTransfer
public import LeanPool.LiYau.Form.TheoremCD

/-! # From Poincaré on measurable representatives to the local form inequality -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
variable {S : Set ℝ}

namespace Kernel
variable (K : h.Kernel p)


/-- The volume, Poincaré, and weak gradient bounds for the intrinsic heat space. -/
def speedCondition (R C : ℝ) :=
  SpeedChange.Condition (K.intrinsicHeat h d m)
    (fun U f => D.WeakPoisson U f (fun _ => 0)) R C

theorem speed_poincare (l : speedCondition h d m K R C) : h.HasPoincare d R C := by
  intro o r hr j f hf
  have P : PoincR0 μ (h.localGamma d) D.LocalDomain R C := l.2.1
  let : ProperSpace X := h.intrinsic_proper d m
  have b : IsOpen (region D f) := isOpen_iUnion (fun i => i.property.1)
  have k := (isCompact_closedBall o r).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall
  obtain ⟨V,oV,i,s,w⟩ := exists_open_between_and_isCompact_closure k b ((h.region_iff).mp hf)
  have v : D.LocalDomain (closure V) f := h.region_iff.mpr s
  have l := (v.locallyIntegrableOn.integrableOn_isCompact w).mono_set subset_closure
  let g := l.aestronglyMeasurable.mk f
  have e : f =ᵐ[μ.restrict V] g := l.aestronglyMeasurable.ae_eq_mk
  have q := subset_closure.trans i
  have p := P o r hr j V oV i g
    ((v.mono subset_closure).congr_open oV e) l.aestronglyMeasurable.measurable_mk
    ((l.congr_fun_ae e).mono_set q)
  have z : f =ᵐ[μ.restrict (ball o r)] g := ae_restrict_of_ae_restrict_of_subset q e
  have a : h.localGamma d f =ᵐ[μ.restrict (ball o r)] h.localGamma d g := by
    apply h.localGamma_local d isOpen_ball (c := 0)
    simpa only [add_zero] using (ae_restrict_iff' measurableSet_ball).mp z
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (p.trans (le_of_eq ?_))
  · filter_upwards [z] with x hx
    simp only [hx,average_congr z]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [a] with x hx
  rw [hx]
end Kernel
end
end LiYau.FormData.IsDirichlet
