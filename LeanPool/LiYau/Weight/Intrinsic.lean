/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.RebaseGamma

/-! # Intrinsic metric of the weighted form with both metric structures identified -/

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


theorem changed :
    let E := w.form H
    let : MetricSpace X := w.metric H d i
    E.IsDirichlet :=
  w.rebase H d i (w.dirichlet H)

theorem changed_dominant :
    let j := w.changed H d i
    let : MetricSpace X := w.metric H d i
    j.EnergyDominant :=
  w.rebase_dominant H d i (w.dirichlet H) (w.dominant H d)

theorem changed_gamma (f : X → ℝ) :
    let γ := H.localGamma d
    let j := w.changed H d i
    let b := w.changed_dominant H d i
    let : MetricSpace X := w.metric H d i
    ∀ᵐ x ∂μ, j.localGamma b f x = γ f x / w.h x ^ 2 := by
  have t := w.rebase_localGamma H d i (w.dirichlet H) (w.dominant H d) f
  have l := w.localGamma_div H d f
  intro γ j b M
  filter_upwards [w.back.ae_eq t,l] with x a c
  exact a.trans c

theorem intrinsic :
    let j := w.changed H d i
    let b := w.changed_dominant H d i
    let : MetricSpace X := w.metric H d i
    j.Intrinsic b := by
  have a := w.lub H d i
  have t := w.rebase_localGamma H d i (w.dirichlet H) (w.dominant H d)
  let A := w.unitTest H d
  intro j b M x y
  have e (f : X → ℝ) : j.Admissible b f ↔ A f := by
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    have r := t f
    dsimp only at r
    exact eventually_congr (r.mono fun _ eq => by rw [eq])
  simp_rw [e]
  exact a x y

end Weight
end
end LiYau
