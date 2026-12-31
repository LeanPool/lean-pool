/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.HitCover
public import Mathlib.Topology.Instances.RealVectorSpace

/-! # Phase defect as oscillation and its scaling -/

@[expose] public section
namespace FourierBank

open Set
namespace FourierHitCover

theorem defect_eq_osc (q : ℝ → ℝ) (hq : UniformContinuous q) (t : ℝ) :
    phaseDefect q t = sSup (range (incr q t)) - sInf (range (incr q t)) := by
  obtain ⟨B,_,incB⟩ := increment_bounded q hq t
  have above : BddAbove (range (incr q t)) := by
    refine ⟨B,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (abs_le.mp (incB x)).2
  have below : BddBelow (range (incr q t)) := by
    refine ⟨-B,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (abs_le.mp (incB x)).1
  apply le_antisymm
  · apply defect_le_of_pair
    intro x y
    apply abs_le.mpr
    have lu : incr q t x ≤ sSup (range (incr q t)) := le_csSup above ⟨x,rfl⟩
    have ll : sInf (range (incr q t)) ≤ incr q t x := csInf_le below ⟨x,rfl⟩
    have ru : incr q t y ≤ sSup (range (incr q t)) := le_csSup above ⟨y,rfl⟩
    have rl : sInf (range (incr q t)) ≤ incr q t y := csInf_le below ⟨y,rfl⟩
    constructor <;> linarith
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have h := le_csInf (range_nonempty (incr q t)) (a:=incr q t x-phaseDefect q t) (by
      rintro _ ⟨y,rfl⟩
      have hh := (abs_le.mp (defect_pair_le q hq t x y)).2
      linarith)
    linarith

theorem uniform_scaled (q : ℝ → ℝ) (hq : UniformContinuous q) (c : ℝ) :
    UniformContinuous (fun x => c*q x) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,huc⟩ := (Metric.uniformContinuous_iff.mp hq) (ε/(|c|+1)) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro x y hxy
  have hh := huc hxy
  rw [Real.dist_eq] at hh ⊢
  rw [←mul_sub,abs_mul]
  have hd : ε/(|c|+1)*(|c|+1)=ε := by field_simp
  have hab : |q x-q y| *(|c|+1)<ε := by
    calc
      _ < ε/(|c|+1)*(|c|+1) := mul_lt_mul_of_pos_right hh (by positivity)
      _ = ε := hd
  nlinarith [abs_nonneg (q x-q y)]

theorem scaled_increment (q : ℝ → ℝ) (c t x y : ℝ) :
    |incr (fun x=>c*q x) t x - incr (fun x=>c*q x) t y|
      = |c| * |incr q t x-incr q t y| := by
  simp only [incr]
  rw [show c*q (x+t)-c*q x-(c*q (y+t)-c*q y)=
    c*(q (x+t)-q x-(q (y+t)-q y)) by ring, abs_mul]

theorem defect_scale (q : ℝ → ℝ) (hq : UniformContinuous q) (c t : ℝ) :
    phaseDefect (fun x=>c*q x) t = |c| *phaseDefect q t := by
  have hu := uniform_scaled q hq c
  apply le_antisymm
  · apply defect_le_of_pair
    intro x y
    rw [scaled_increment]
    exact mul_le_mul_of_nonneg_left (defect_pair_le q hq t x y) (abs_nonneg c)
  · by_cases h : c=0
    · simpa [h] using defect_nonneg (fun x=>c*q x) hu t
    · have hc : 0 < |c| := abs_pos.mpr h
      have hh : phaseDefect q t ≤ phaseDefect (fun x=>c*q x) t / |c| := by
        apply defect_le_of_pair
        intro x y
        apply (le_div_iff₀ hc).mpr
        have hp := defect_pair_le (fun x=>c*q x) hu t x y
        rw [scaled_increment] at hp
        nlinarith
      have hj := (le_div_iff₀ hc).mp hh
      nlinarith

theorem zero_defect_affine (q : ℝ → ℝ) (hq : UniformContinuous q)
    (hz : ∀ t, phaseDefect q t = 0) : ∃ a b : ℝ, ∀ x, q x=a*x+b := by
  have hinc (t x : ℝ) : incr q t x=incr q t 0 := by
    have hh := defect_pair_le q hq t x 0
    rw [hz t] at hh
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  let f : ℝ →+ ℝ :=
    { toFun := fun x => q x-q 0
      map_zero' := sub_self _
      map_add' := by
        intro x y
        have hh := hinc y x
        simp only [incr,zero_add] at hh
        linarith }
  have hf : Continuous f := hq.continuous.sub continuous_const
  refine ⟨f 1,q 0,?_⟩
  intro x
  have hh := map_real_smul f hf x (1:ℝ)
  change f (x*1)=x*f 1 at hh
  rw [mul_one] at hh
  change q x-q 0=x*f 1 at hh
  linarith

theorem affine_zero_defect (q : ℝ → ℝ) (hq : UniformContinuous q)
    (ha : ∃ a b : ℝ, ∀ x, q x = a * x + b) : ∀ t, phaseDefect q t=0 := by
  obtain ⟨a,b,hab⟩ := ha
  intro t
  apply le_antisymm _ (defect_nonneg q hq t)
  apply defect_le_of_pair
  intro x y
  simp only [incr,hab]
  rw [show a*(x+t)+b-(a*x+b)-(a*(y+t)+b-(a*y+b))=0 by ring, abs_zero]

theorem nonaffine_positive_defect (q : ℝ → ℝ) (hq : UniformContinuous q)
    (hna : ¬∃ a b : ℝ, ∀ x, q x=a*x+b) : ∃ t, 0<phaseDefect q t := by
  by_contra! h
  apply hna
  apply zero_defect_affine q hq
  intro t
  exact le_antisymm (h t) (defect_nonneg q hq t)


end FourierHitCover

end FourierBank
