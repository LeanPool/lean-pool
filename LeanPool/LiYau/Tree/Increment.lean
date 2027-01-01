/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Pull
public import LeanPool.LiYau.Tree.Orientation

/-! # Endpoint increments as continuous linear tests on L² -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Segment
variable (A : Segment X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
local notation "ℓ" => (μH[1] : Measure X)
variable (T : Atlas X)

/-- The derivative of the segment parameter in the orientation of the atlas. -/
def sign (t : ℝ) := T.grad A.param (A.γ t)

theorem sign_mem : MemLp (A.sign T) 2 A.line := by
  refine MemLp.of_bound ((T.measurable_grad A.param).comp
    A.lip.continuous.measurable).aestronglyMeasurable 1 ?_
  filter_upwards with t
  simpa [sign,Real.norm_eq_abs] using T.grad_bound A.param_lip (A.γ t)

theorem sign_abs [SecondCountableTopology X] : ∀ᵐ t ∂A.line, |A.sign T t| = 1 :=
  (A.ae_iff rfl (p := fun x => |T.grad A.param x| = 1)).mp
    ((T.oriented rfl A.param_lip A).mono fun _ h => h.1)

/-- The orientation function truncated to the parameter interval from zero to the given
endpoint. -/
def test (s : ℝ) : Lp ℝ 2 A.line :=
  ((A.sign_mem T).indicator (measurableSet_Ioc (a := 0) (b := s)).nullMeasurableSet).toLp _

theorem test_ae (s : ℝ) :
    ⇑(A.test T s) =ᵐ[A.line] (Ioc 0 s).indicator (A.sign T) := MemLp.coeFn_toLp _

theorem test_norm [SecondCountableTopology X] : ‖A.test T A.len‖^2 = A.len := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine Eq.trans (integral_congr_ae (g := fun _ => (1:ℝ)) ?_) ?_
  · have e : ∀ᵐ t ∂A.line, t ∈ Ioc 0 A.len := by
      rw [line,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [A.test_ae T A.len,A.sign_abs T,e] with t h j i
    rw [Real.inner_apply,h,indicator_of_mem i,← pow_two,← sq_abs,j,one_pow]
  simp [line,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal A.pos.le]

/-- The pullback of an atlas slope multiplied by the segment orientation. -/
def velocity (w : Lp ℝ 2 ℓ) (t : ℝ) := A.sign T t * w (A.γ t)

theorem velocity_integrable (w : Lp ℝ 2 ℓ) : IntervalIntegrable
  (A.velocity T w) volume 0 A.len := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le A.pos.le]
  exact ((A.sign_mem T).integrable_mul (Lp.memLp (A.pull w))).congr
    ((EventuallyEq.refl _ _).mul (A.pull_ae w))

theorem increment (w : Lp ℝ 2 ℓ) (i : s ∈ Icc 0 A.len) :
    inner ℝ (A.test T s) (A.pull w) = ∫ t in (0:ℝ)..s, A.velocity T w t := by
  rw [L2.inner_def,intervalIntegral.integral_of_le i.1]
  have e : Icc 0 A.len ∩ Ioc 0 s = Ioc 0 s :=
    inter_eq_self_of_subset_right (fun _ h => ⟨h.1.le,h.2.trans i.2⟩)
  refine Eq.trans (integral_congr_ae (g := (Ioc 0 s).indicator (A.velocity T w)) ?_) ?_
  · filter_upwards [A.test_ae T s,A.pull_ae w] with t h j
    rw [Real.inner_apply,h,j]
    by_cases b : t ∈ Ioc 0 s <;> simp [b,velocity]
  rw [line,setIntegral_indicator measurableSet_Ioc,e]

end Segment
end Tree
end
end LiYau
