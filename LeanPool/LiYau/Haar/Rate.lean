/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Monotonicity.Lemmas

/-! # Recovering exact scaling from uniformly comparable local volumes -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace HaarChart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {z : E} {U : Set E} {F : E → E} {V : Set E → ℝ} {a b c l r : ℝ}

theorem pow_compare (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (s : ∀ n : ℕ, a * l^n ≤ b * r^n) : l ≤ r := by
  by_contra! h
  have i := hr.trans_lt h
  obtain ⟨n,p⟩ := exists_pow_lt_of_lt_one (div_pos ha hb) ((div_lt_one i).mpr h)
  rw [div_pow,div_lt_div_iff₀ (by positivity) hb,mul_comm _ b] at p
  exact p.not_ge (s n)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem iterate (u : U ∈ 𝓝 z) (e : F z = z) (i : ContinuousOn F U)
    (q : ∀ S ⊆ U, IsCompact S → V (F '' S) = c * V S ∧
      l * ν.real S ≤ ν.real (F '' S) ∧ ν.real (F '' S) ≤ r * ν.real S)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (n : ℕ) :
    ∃ W ∈ 𝓝 z, W ⊆ U ∧ ∀ S ⊆ W, IsCompact S → ∃ Y ⊆ U, IsCompact Y ∧
      V Y = c^n * V S ∧ l^n * ν.real S ≤ ν.real Y ∧ ν.real Y ≤ r^n * ν.real S := by
  induction n with
  | zero =>
    refine ⟨U,u,Subset.rfl,fun S j k => ⟨S,j,k,?_⟩⟩
    simp
  | succ n ih =>
    obtain ⟨W,w,h,g⟩ := ih
    have y : F ⁻¹' W ∈ 𝓝 z := (i.continuousAt u).preimage_mem_nhds (by rwa [e])
    refine ⟨U ∩ F ⁻¹' W,inter_mem u y,inter_subset_left,?_⟩
    intro S j k
    have p := j.trans inter_subset_left
    obtain ⟨v,b,d⟩ := q S p k
    obtain ⟨Y,m,t,a,s,o⟩ := g (F '' S) (image_subset_iff.mpr (j.trans inter_subset_right))
      (k.image_of_continuousOn (i.mono p))
    refine ⟨Y,m,t,?_,?_,?_⟩
    · rw [a,v,pow_succ,mul_assoc]
    · rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left b (pow_nonneg hl _)).trans s
    · rw [pow_succ,mul_assoc]
      exact o.trans (mul_le_mul_of_nonneg_left d (pow_nonneg hr _))

omit [BorelSpace E] in
theorem rate (u : U ∈ 𝓝 z) (e : F z = z) (i : ContinuousOn F U)
    (p : ∀ S ⊆ U, IsCompact S → a * ν.real S ≤ V S ∧ V S ≤ b * ν.real S)
    (q : ∀ S ⊆ U, IsCompact S → V (F '' S) = c * V S ∧
      l * ν.real S ≤ ν.real (F '' S) ∧ ν.real (F '' S) ≤ r * ν.real S)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    l ≤ c ∧ c ≤ r := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have f (n : ℕ) : a * l^n ≤ b * c^n ∧ a * c^n ≤ b * r^n := by
    obtain ⟨W,w,j,g⟩ := iterate u e i q hl hr n
    obtain ⟨s,d,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp w
    let S := closedBall z s
    have m : IsCompact S := isCompact_closedBall _ _
    have o : 0 < ν.real S := ENNReal.toReal_pos
      (ν.measure_pos_of_mem_nhds (closedBall_mem_nhds z d)).ne' m.measure_lt_top.ne
    obtain ⟨Y,h,y,v,L,R⟩ := g S k m
    obtain ⟨A,B⟩ := p S (k.trans j) m
    obtain ⟨C,D⟩ := p Y h y
    rw [v] at C D
    constructor
    · apply le_of_mul_le_mul_right _ o
      rw [mul_assoc,mul_comm b,mul_assoc]
      exact ((mul_le_mul_of_nonneg_left L ha.le).trans C).trans
        (mul_le_mul_of_nonneg_left B (pow_nonneg hc _))
    · apply le_of_mul_le_mul_right _ o
      rw [mul_comm a,mul_assoc,mul_assoc]
      exact ((mul_le_mul_of_nonneg_left A (pow_nonneg hc _)).trans D).trans
        (mul_le_mul_of_nonneg_left R hb.le)
  exact ⟨pow_compare ha hb hc (fun n => (f n).1),pow_compare ha hb hr (fun n => (f n).2)⟩

end HaarChart
end
end LiYau
