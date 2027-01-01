/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

import LeanPool.Brouwer.Brouwer
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Brouwer's fixed-point theorem on a positive-radius ball

Enclose the ball in a simplex in finite-dimensional coordinates and use a radial
retraction to transport the pool's simplex fixed-point theorem to the ball.
-/

public section

namespace SmoothedOctagon

open Metric Set

theorem exists_fixedPoint_closedBall_of_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) {f : E → E}
    (hf : ContinuousOn f (closedBall 0 r)) (hm : MapsTo f (closedBall 0 r) (closedBall 0 r)) :
    ∃ x ∈ closedBall 0 r, Function.IsFixedPt f x := by
  classical
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let bound := ‖e.toContinuousLinearMap‖ * r + 1
  have bound_pos : 0 < bound := by dsimp [bound]; positivity
  let scale := (2 * bound) * ((n : ℝ) + 1)
  have scale_pos : 0 < scale := by dsimp [scale]; positivity
  let B : Set E := closedBall 0 r
  let S := Brouwer.standardSimplex ℝ (Fin (n + 1))
  let coordinates (x : E) (i : Fin n) := (e x i + bound) / scale
  have coordinates_bounds (x : B) (i : Fin n) :
      0 ≤ coordinates x i ∧ coordinates x i ≤ 2 * bound / scale := by
    have h : ‖e (x : E) i‖ ≤ bound :=
      (norm_le_pi_norm (e (x : E)) i).trans <|
        (e.toContinuousLinearMap.le_opNorm (x : E)).trans <| by
          have hnorm : ‖(x : E)‖ ≤ r := mem_closedBall_zero_iff.mp x.property
          dsimp [bound]
          exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans
            (le_add_of_nonneg_right zero_le_one)
    rw [Real.norm_eq_abs, abs_le] at h
    exact ⟨div_nonneg (by linarith) scale_pos.le,
      div_le_div_of_nonneg_right (by linarith) scale_pos.le⟩
  have sum_coordinates_le_one (x : B) : ∑ i, coordinates x i ≤ 1 := by
    calc
      ∑ i, coordinates x i ≤ ∑ _ : Fin n, 2 * bound / scale :=
        Finset.sum_le_sum fun i _ ↦ (coordinates_bounds x i).2
      _ ≤ 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_div_assoc, div_le_one₀ scale_pos]
        dsimp [scale]
        nlinarith only [bound_pos]
  let encode (x : B) : S :=
    ⟨Fin.cons (1 - ∑ i, coordinates x i) (coordinates x), by
      refine ⟨Fin.cases (sub_nonneg.mpr (sum_coordinates_le_one x))
        (fun i ↦ (coordinates_bounds x i).1), ?_⟩
      rw [Fin.sum_univ_succ]
      simp⟩
  let decode (z : S) : E := e.symm fun i ↦ scale * z.val i.succ - bound
  have decode_encode (x : B) : decode (encode x) = x := by
    change e.symm (fun i ↦ scale * ((e (x : E) i + bound) / scale) - bound) = x
    apply e.injective
    rw [e.apply_symm_apply]
    funext i
    field_simp
    ring
  let retract (x : E) : B := ⟨(r / max r ‖x‖) • x, by
    have divisor_pos : 0 < max r ‖x‖ := hr.trans_le (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr.le divisor_pos.le), div_mul_eq_mul_div, div_le_iff₀ divisor_pos]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le⟩
  have retract_eq (x : B) : retract x = x := by
    apply Subtype.ext
    change (r / max r ‖(x : E)‖) • (x : E) = x
    rw [max_eq_left (mem_closedBall_zero_iff.mp x.property), div_self hr.ne', one_smul]
  let map : B → B := hm.restrict f B B
  have map_continuous : Continuous map := hf.mapsToRestrict hm
  have encode_continuous : Continuous encode := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change Continuous fun x : B ↦ 1 - ∑ j, coordinates x j
      dsimp [coordinates]
      fun_prop
    · change Continuous fun x : B ↦ coordinates x j
      dsimp [coordinates]
      fun_prop
  have decode_continuous : Continuous decode := by
    dsimp [decode]
    apply e.symm.continuous.comp
    apply continuous_pi
    intro i
    exact (continuous_const.mul ((continuous_apply i.succ).comp continuous_subtypeVal)).sub
      continuous_const
  have retract_continuous : Continuous retract := by
    apply Continuous.subtype_mk
    refine (continuous_const.div (continuous_const.max continuous_norm) (fun x ↦ ?_)).smul
      continuous_id
    exact (hr.trans_le (le_max_left _ _)).ne'
  let g := encode ∘ map ∘ retract ∘ decode
  obtain ⟨z, hz⟩ := Brouwer (n := ⟨n + 1, n.succ_pos⟩) g
    (encode_continuous.comp (map_continuous.comp (retract_continuous.comp decode_continuous)))
  let x := retract (decode z)
  have h := congrArg (retract ∘ decode) hz
  change retract (decode (encode (map x))) = x at h
  rw [decode_encode, retract_eq] at h
  exact ⟨x, x.property, congrArg Subtype.val h⟩

end SmoothedOctagon
