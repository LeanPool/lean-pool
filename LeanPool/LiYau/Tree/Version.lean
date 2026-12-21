/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Primitive

/-! # Continuous versions of every graph element from pointwise increments -/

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
variable {a : T.Space} [SecondCountableTopology X]
variable [GeodesicSpace X] [Nontrivial X]

omit [SecondCountableTopology X] in
theorem full_support : Measure.IsOpenPosMeasure ℓ := by
  refine ⟨fun U o h => ?_⟩
  obtain ⟨x,hx⟩ := h
  obtain ⟨r,p,i⟩ := Metric.isOpen_iff.mp o x hx
  obtain ⟨y,e⟩ := exists_ne x
  exact ((ENNReal.ofReal_pos.mpr (lt_min p (dist_pos.mpr (Ne.symm e)))).trans_le
    ((ball_length_le (min_le_right r (dist x y))).trans
      (measure_mono ((ball_subset_ball (min_le_left _ _)).trans i)))).ne'

omit [Nontrivial X] in
theorem Primitive.resistance (p : Primitive a f) (x y : X) :
    (f x - f y)^2 ≤ dist x y * T.form.energy a a := by
  by_cases e : y = x
  · simp [e]
  obtain ⟨A,i,j⟩ := Segment.join e
  have t := (p.bound A).trans (mul_le_mul_of_nonneg_left (A.pull_le _) A.pos.le)
  rw [j,i,← A.ends,i,j,dist_comm] at t
  rwa [energy_self]

omit [Nontrivial X] in
theorem Primitive.continuous (p : Primitive a f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε h => ?_
  have t : Tendsto (fun r : ℝ => r * T.form.energy a a) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.tendsto (0 : ℝ)).mul_const (T.form.energy a a)
  obtain ⟨δ,w,i⟩ := Metric.eventually_nhds_iff.mp (t.eventually (gt_mem_nhds (pow_pos h 2)))
  refine ⟨δ,w,fun y j => ?_⟩
  have k := (p.resistance y x).trans_lt (i (show dist (dist y x) 0 < δ by simpa using j))
  rw [Real.dist_eq]
  exact lt_of_pow_lt_pow_left₀ 2 h.le (by rwa [sq_abs])

theorem version (a : T.Space) :
    ∃ f : X → ℝ, Continuous f ∧ ⇑(T.form.j a) =ᵐ[ℓ] f ∧ Primitive a f := by
  let : Measure.IsOpenPosMeasure ℓ := full_support
  obtain ⟨u,h,t⟩ := seq a
  have b (n : ℕ) : ∃ f : X → ℝ, ⇑(T.form.j (u n)) =ᵐ[ℓ] f ∧ Primitive (u n) f := by
    obtain ⟨f,⟨K,c⟩,_,e,j⟩ := h n
    exact ⟨f,e,primitive_lip c j⟩
  choose v e p using b
  obtain ⟨k,hk,j⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((T.form.j.continuous.tendsto a).comp t)).exists_seq_tendsto_ae
  have q : ∀ᵐ x ∂ℓ, Tendsto (fun n => v (k n) x) atTop (𝓝 (T.form.j a x)) := by
    filter_upwards [j,ae_all_iff.mpr e] with x hx he
    exact hx.congr' (Eventually.of_forall fun n => he (k n))
  obtain ⟨x,hx⟩ := q.exists
  have w (y : X) : ∃ r : ℝ, Tendsto (fun n => v (k n) y) atTop (𝓝 r) := by
    by_cases i : x = y
    · exact ⟨_,i ▸ hx⟩
    obtain ⟨A,m,n⟩ := Segment.join i
    have d := (A.pull.continuous.tendsto _).comp
      ((T.slopeL.continuous.tendsto a).comp (t.comp hk.tendsto_atTop))
    refine ⟨_,((tendsto_const_nhds (x := A.test T A.len) |>.inner d).add hx).congr' ?_⟩
    filter_upwards with l
    have s := p (k l) A A.len (right_mem_Icc.mpr A.pos.le)
    rw [m,n] at s
    exact (sub_eq_iff_eq_add.mp s).symm
  choose g hg using w
  have z := Primitive.limit (fun n => p (k n)) (t.comp hk.tendsto_atTop) hg
  exact ⟨g,z.continuous,q.mono fun y hy => tendsto_nhds_unique hy (hg y),z⟩

end Atlas
end Tree
end
end LiYau
