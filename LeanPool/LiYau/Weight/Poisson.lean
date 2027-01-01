/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.OperatorGraph
public import LeanPool.LiYau.Form.ClassicalOn

/-! # Transformation of the local weak Poisson equation and invariance of harmonicity -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)


open ContinuousLinearMap

variable [OpensMeasurableSpace X]
theorem matches_iff (U : Set X) (p : IsOpen U) (x : w.Domain H) (f : X → ℝ) :
    (w.form H).Matches U x f ↔ D.Matches U (w.equiv H x) f := by
  simp only [FormData.Matches,EventuallyEq,ae_restrict_iff' p.measurableSet,w.ae]
  exact eventually_congr ((w.rep H x).mono fun _ e => by rw [e])

theorem poisson (U : Set X) (f g : X → ℝ) :
    (w.form H).WeakPoisson U f g ↔ D.WeakPoisson U f (fun x => w.h x^2 * g x) := by
  constructor
  · intro l V o n k s
    obtain ⟨x,b,e,h,t⟩ := l V o n k s
    refine ⟨w.equiv H x,adjoint w.forward b,(w.matches_iff H V o x f).mp e,?_,?_⟩
    · have a := (ae_restrict_iff' o.measurableSet).mp h
      rw [w.ae] at a
      filter_upwards [ae_restrict_of_ae (w.adjoint_forward b),ae_restrict_of_ae a,
        ae_restrict_mem o.measurableSet] with y he hy m
      rw [he,hy m]
    intro φ hφ
    rw [adjoint_inner_right]
    exact t ((w.equiv H).symm φ) ((w.test H V _).mpr hφ)
  intro l V o n k s
  obtain ⟨x,b,e,h,t⟩ := l V o n k s
  refine ⟨(w.equiv H).symm x,adjoint w.backward b,(w.matches_iff H V o _ f).mpr e,?_,?_⟩
  · apply (ae_restrict_iff' o.measurableSet).mpr
    rw [w.ae]
    filter_upwards [w.adjoint_backward b,w.bounds,(ae_restrict_iff' o.measurableSet).mp h]
      with y he hy m i
    rw [he,m i,mul_div_cancel_left₀ _ (pow_pos (w.pos.trans_le hy.1) _).ne']
  intro φ hφ
  have a : w.backward ((w.form H).j φ) = D.j (w.equiv H φ) :=
    w.transport.symm_apply_apply _
  rw [adjoint_inner_right,a]
  exact t _ ((w.test H V φ).mp hφ)

theorem harmonic (U : Set X) (f : X → ℝ) :
    (w.form H).WeakPoisson U f (fun _ => 0) ↔ D.WeakPoisson U f (fun _ => 0) := by
  simpa only [mul_zero] using w.poisson H U f (fun _ => 0)

end Weight
end
end LiYau
