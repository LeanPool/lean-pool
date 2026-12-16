/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Probability.IdentDistrib
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Reduction of arbitrary lattice endpoints to the slope chart -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

private theorem regAssembly_norm_sq (z : Vertex 1) :
    ‖point z‖ ^ 2 = (z.1 : ℝ) ^ 2 + (z.2 0 : ℝ) ^ 2 := by
  rw [norm_point_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  rw [Real.norm_eq_abs, sq_abs]
  rfl

private theorem regAssembly_sign (a : ℤ) :
    (if 0 ≤ a then (1 : ℤ) else -1) * a = (a.natAbs : ℤ) := by
  rw [Int.natCast_natAbs]
  split <;> rename_i h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_nonpos (le_of_not_ge h)]

/-- A nonzero displacement has the law of a chart endpoint whose longitudinal coordinate
controls its Euclidean length. -/
theorem regAssembly_chart_endpoint {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) {z : Vertex 1} (hz : z ≠ 0) :
    ∃ (n : ℕ) (y : ℤ), 1 ≤ n ∧ |(y : ℝ)| ≤ n ∧
      (n : ℝ) ≤ ‖point z‖ ∧ ‖point z‖ ≤ Real.sqrt 2 * n ∧
      IdentDistrib (fun ω => (passageTime ω 0 z : ℝ))
        (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P P := by
  classical
  let a := z.1
  let b := z.2 0
  let forward := b.natAbs ≤ a.natAbs
  let x := if forward then a else b
  let y := if forward then b else a
  let n := x.natAbs
  have hxy : y.natAbs ≤ n := by
    by_cases h : forward
    · simpa only [n, x, y, ite_eq_left h] using h
    · simpa only [n, x, y, ite_eq_right h] using le_of_lt (lt_of_not_ge h)
  have hn : 1 ≤ n := by
    by_contra! h
    have hnx : x = 0 := Int.natAbs_eq_zero.mp ((by omega))
    have hny : y = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (hxy.trans (by omega)))
    have hab : a = 0 ∧ b = 0 := by
      by_cases h' : forward
      · exact ⟨by simpa only [x, ite_eq_left h'] using hnx, by simpa only [y, ite_eq_left h'] using
      hny⟩
      · exact ⟨by simpa only [y, ite_eq_right h'] using hny, by simpa only [x, ite_eq_right h']
      using hnx⟩
    apply hz
    refine Prod.ext hab.1 (funext fun j => ?_)
    rw [show j = 0 from Subsingleton.elim _ _]
    exact hab.2
  have habsq : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    by_cases h : forward
    · simp only [x, y, ite_eq_left h]
    · simp only [x, y, ite_eq_right h, add_comm]
  have hcast (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hny : |(y : ℝ)| ≤ n := by
    rw [← hcast]
    exact_mod_cast hxy
  have hsq : ‖point z‖ ^ 2 = (n : ℝ) ^ 2 + |(y : ℝ)| ^ 2 := by
    rw [regAssembly_norm_sq z, show z.1 = a from rfl, show z.2 0 = b from rfl, habsq,
      show (n : ℝ) = |(x : ℝ)| from hcast x, sq_abs, sq_abs]
  have hnle : (n : ℝ) ≤ ‖point z‖ :=
    (sq_le_sq₀ (Nat.cast_nonneg _) (norm_nonneg _)).mp (by linarith only [hsq, sq_nonneg |(y : ℝ)|])
  have hnorm : ‖point z‖ ≤ Real.sqrt 2 * n := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hsq, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hny 2]
  let σ : Equiv.Perm (Option (Fin 1)) := if forward then Equiv.refl _ else Equiv.swap none (some 0)
  let sgn : Option (Fin 1) → ℤ := fun k => k.elim (if 0 ≤ x then 1 else -1) (fun _ => 1)
  have hsign (k : Option (Fin 1)) : sgn k = 1 ∨ sgn k = -1 := by
    cases k with
    | none =>
      change (if 0 ≤ x then (1 : ℤ) else -1) = 1 ∨ (if 0 ≤ x then (1 : ℤ) else -1) = -1
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    | some j => exact Or.inl rfl
  let Φ := signedPermIso (σ := σ) hsign
  have hzero : Φ 0 = 0 := signedPerm_zero σ sgn
  have hv : Φ z = vtx n y := by
    apply vertexCoord_injective
    funext k
    change vertexCoord (signedPerm σ sgn z) k = _
    rw [vertexCoord_signedPerm]
    cases k with
    | none =>
      change (if 0 ≤ x then (1 : ℤ) else -1) * vertexCoord z (σ none) = (n : ℤ)
      have hc : vertexCoord z (σ none) = x := by
        by_cases h : forward
        · simp only [σ, x, ite_eq_left h, Equiv.refl_apply]
          rfl
        · simp only [σ, x, ite_eq_right h, Equiv.swap_apply_left]
          rfl
      rw [hc, regAssembly_sign]
    | some j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change 1 * vertexCoord z (σ (some 0)) = y
      rw [one_mul]
      by_cases h : forward
      · simp only [σ, y, ite_eq_left h, Equiv.refl_apply]
        rfl
      · simp only [σ, y, ite_eq_right h, Equiv.swap_apply_right]
        rfl
  have hmp := IsIIDWeights.measurePreserving_transport hP Φ
  have htransport : IdentDistrib (transport Φ) id P P :=
    ⟨hmp.measurable.aemeasurable, measurable_id.aemeasurable, hmp.map_eq.trans Measure.map_id.symm⟩
  have hcomp : (fun ω => (passageTime ω 0 z : ℝ)) ∘ transport Φ =
      fun ω => (passageTime ω 0 (vtx n y) : ℝ) := by
    funext ω
    rw [Function.comp_apply, passageTime_transport, hzero, hv]
  refine ⟨n, y, hn, hny, hnle, hnorm, ?_⟩
  simpa only [hcomp, Function.comp_id] using
    (htransport.comp (measurable_passageTime_real 0 z)).symm

/-- At the slope of an integer endpoint in the chart, the prescribed rounding is exact. -/
theorem regAssembly_exact_round (n : ℕ) (hn : 1 ≤ n) (y : ℤ) (hy : |(y : ℝ)| ≤ n) :
    ∃ t : ℝ, |t| ≤ 1 ∧ round ((n : ℝ) * t) = y := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨(y : ℝ) / n, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hn', div_le_one hn']
    exact hy
  · rw [mul_div_cancel₀ _ hn'.ne', round_intCast]

end FPPLattice
