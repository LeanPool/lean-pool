/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Distance
public import LeanPool.LiYau.Form.IntrinsicHeat

/-! # The time-changed metric preserves topology and completeness -/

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


open Metric

/-- The metric induced by the weighted intrinsic distance. -/
abbrev metric : MetricSpace X :=
  MetricSpace.ofDistTopology (w.rho H d) (w.rho_self H d i) (w.rho_symm H d i)
    (w.rho_triangle H d i) (by
      intro U
      rw [Metric.isOpen_iff]
      constructor
      · intro p x hx
        obtain ⟨r,q,k⟩ := p x hx
        refine ⟨w.a*r,mul_pos w.pos q,fun y l => k ?_⟩
        rw [mem_ball,dist_comm]
        exact (mul_lt_mul_iff_right₀ w.pos).mp ((w.rho_lower H d i x y).trans_lt l)
      intro p x hx
      obtain ⟨r,q,k⟩ := p x hx
      refine ⟨r/w.b,div_pos q w.bpos,fun y l => k y ?_⟩
      rw [mem_ball,dist_comm] at l
      exact (w.rho_upper H d i x y).trans_lt ((lt_div_iff₀' w.bpos).mp l))
    (by
      intro x y e
      by_contra n
      exact (mul_pos w.pos (dist_pos.mpr n)).not_ge ((w.rho_lower H d i x y).trans e.le))

theorem proper [CompleteSpace X] :
    let : MetricSpace X := w.metric H d i
    ProperSpace X := by
  let : ProperSpace X := H.intrinsic_proper d i
  have k (x : X) (r : ℝ) := isCompact_closedBall x (r / w.a)
  have l (x y : X) (r : ℝ) (p : w.rho H d y x ≤ r) : y ∈ closedBall x (r / w.a) :=
    mem_closedBall.mpr ((le_div_iff₀' w.pos).mpr ((w.rho_lower H d i y x).trans p))
  intro
  exact ⟨fun x r => (k x r).of_isClosed_subset isClosed_closedBall
    fun y p => l x y r (mem_closedBall.mp p)⟩

theorem complete [CompleteSpace X] :
    let : MetricSpace X := w.metric H d i
    CompleteSpace X := by
  have p := w.proper H d i
  intro
  let : ProperSpace X := p
  infer_instance

end Weight
end
end LiYau
