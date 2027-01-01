/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.GraphRadial

/-! # The arclength form recovers the geodesic distance -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Atlas
variable {T : Atlas X} [MeasurableSpace X] [BorelSpace X]
  {f g : X → ℝ} {K L : ℝ≥0}
local notation "ℓ" => (μH[1] : Measure X)
variable [Nontrivial X] [ProperSpace X] [GeodesicSpace X]
  [IsLocallyFiniteMeasure (μH[1] : Measure X)]

theorem admissible_segment (q : T.dirichlet.Admissible T.dominant f) (A : Segment X) :
    f (A.γ 0) - f (A.γ A.len) ≤ A.len := by
  let : Measure.IsOpenPosMeasure ℓ := full_support
  let R := A.len + 1
  let U := ball (A.γ 0) R
  have i : A.carrier ⊆ U := carrier_ball A (lt_add_one _)
  have o : IsOpen U := isOpen_ball
  obtain ⟨a,j⟩ := T.radial.patch (isCompact_closedBall (A.γ 0) R)
    (FormData.LocalDomain.mono q.2.1 (subset_univ _))
  have e : ∀ᵐ x ∂ℓ, x ∈ U → T.form.j a x = f x :=
    j.mono fun _ h h' => h (ball_subset_closedBall h')
  obtain ⟨g,c,k,p⟩ := version a
  have l : EqOn g f U := by
    refine Measure.eqOn_of_ae_eq (μ := ℓ) ?_ c.continuousOn q.1.continuousOn
      (by rw [o.interior_eq];exact subset_closure)
    rw [EventuallyEq,ae_restrict_iff' o.measurableSet]
    filter_upwards [e,k] with x h b t
    exact b.symm.trans (h t)
  have b : ∀ᵐ x ∂(ℓ).restrict A.carrier, T.slopeL a x ^ 2 ≤ 1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset i
      (T.dirichlet.localGamma_rep T.dominant o e),ae_restrict_of_ae (gamma a),
      ae_restrict_of_ae q.2.2] with x u v w
    rwa [← v,← u]
  have t : ‖A.pull (T.slopeL a)‖^2 ≤ A.len := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine le_trans (integral_mono_ae (L2.integrable_inner _ _) (integrable_const (1:ℝ)) ?_)
      (le_of_eq ?_)
    · filter_upwards [A.pull_ae (T.slopeL a),(A.ae_iff rfl).mp b] with t h j
      rw [Real.inner_apply,h,← pow_two]; exact j
    simp [Segment.line,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal A.pos.le]
  have z := (p.bound A).trans (mul_le_mul_of_nonneg_left t A.pos.le)
  rw [l (i ⟨A.len,right_mem_Icc.mpr A.pos.le,rfl⟩),
    l (i ⟨0,left_mem_Icc.mpr A.pos.le,rfl⟩),sub_sq_comm,← pow_two] at z
  exact le_of_sq_le_sq z A.pos.le

theorem intrinsic (T : Atlas X) : T.dirichlet.Intrinsic T.dominant := by
  intro x y
  refine ⟨?_,fun _ h => h (T.distance_cone x y)⟩
  rintro _ ⟨f,q,rfl⟩
  by_cases e : x = y
  · simp [e]
  obtain ⟨A,b,d⟩ := Segment.join e
  rw [← b,← d,A.ends]
  exact admissible_segment q A

end Atlas
end Tree
end
end LiYau
