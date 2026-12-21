/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! # Exact planar steering from a continuous, uniformly small error -/

@[expose] public section

open Metric

namespace C201.AppendixB

/-- The circle cannot contract, since its fundamental group has an integer winding number. -/
private theorem circle_not_contractible : ¬ContractibleSpace Circle := by
  intro hc
  let : ContractibleSpace (AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).contractibleSpace_iff.mpr hc
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := AddCircle.windingNumberIso (0 : AddCircle (1 : ℝ))
  have : Subsingleton (Multiplicative ℤ) := e.toEquiv.subsingleton_congr.mp inferInstance
  exact
    (zero_ne_one : (0 : ℤ) ≠ 1)
      (congrArg Multiplicative.toAdd
        (Subsingleton.elim (Multiplicative.ofAdd (0 : ℤ)) (Multiplicative.ofAdd 1)))

private noncomputable def phaseMap {X : Type*} [TopologicalSpace X] (f : X → ℂ)
    (hc : Continuous f) (hn : ∀ x, f x ≠ 0) : C(X, Circle)
    where
  toFun
    x :=
    ⟨NormedSpace.normalize (f x),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hn x))⟩
  continuous_toFun :=
    Continuous.subtype_mk ((hc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul hc) _

/-- A continuous complex response on a closed disk has a zero if its boundary
values differ from the outward displacement by strictly less than the radius. -/
theorem exists_zero_of_boundary_close {c : ℂ} {R : ℝ} (hR : 0 < R) (F : ℂ → ℂ)
    (hF : ContinuousOn F (closedBall c R))
    (hboundary : ∀ z ∈ sphere c R, ‖F z - (z - c)‖ < R) : ∃ z ∈ closedBall c R, F z = 0 := by
  by_contra hno
  have hn (z : closedBall c R) : F z ≠ 0 := fun hz => hno ⟨z, z.property, hz⟩
  let f :=
    phaseMap (fun z : closedBall c R => F z) (continuousOn_iff_continuous_domRestrict.mp hF)
      hn
  let v (x : Circle) : ℂ := R • (x : ℂ)
  have hv (x : Circle) : ‖v x‖ = R := by simp [v, abs_of_pos hR]
  have hs (x : Circle) : c + v x ∈ sphere c R := by
    simpa only [mem_sphere_iff_norm, add_sub_cancel_left] using hv x
  let b : C(Circle, closedBall c R) :=
    ⟨fun x => ⟨c + v x, sphere_subset_closedBall (hs x)⟩, by dsimp [v]; fun_prop⟩
  have hcV : Continuous v := by dsimp [v]; fun_prop
  have hcB : Continuous (fun x : Circle => F (b x)) :=
    (continuousOn_iff_continuous_domRestrict.mp hF).comp b.continuous
  let Z (q : unitInterval × Circle) : ℂ := v q.2 + (q.1 : ℝ) • (F (b q.2) - v q.2)
  have hcZ : Continuous Z := by
    exact
      (hcV.comp continuous_snd).add
        ((continuous_subtypeVal.comp continuous_fst).smul
          ((hcB.comp continuous_snd).sub (hcV.comp continuous_snd)))
  have hnZ (q : unitInterval × Circle) : Z q ≠ 0 := by
    have herror : ‖F (b q.2) - v q.2‖ < R := by
      change ‖F (c + v q.2) - v q.2‖ < R
      simpa only [add_sub_cancel_left] using hboundary _ (hs q.2)
    have hdist : ‖Z q - v q.2‖ < R := by
      dsimp only [Z]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg q.1.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) q.1.property.2).trans_lt herror
    intro hz
    simp only [hz, zero_sub, norm_neg, hv, lt_self_iff_false] at hdist
  let H : (ContinuousMap.id Circle).Homotopy (f.comp b) :=
    { toContinuousMap := phaseMap Z hcZ hnZ
      map_zero_left := fun x => by
        apply Circle.ext
        change NormedSpace.normalize (v x + (0 : ℝ) • _) = (x : ℂ)
        simp only [zero_smul, add_zero]
        exact
          (NormedSpace.normalize_smul_of_pos hR (x : ℂ)).trans
            (NormedSpace.normalize_eq_self_of_norm_eq_one x.norm_coe)
      map_one_left := fun x => by
        apply Circle.ext
        change
          NormedSpace.normalize (v x + (1 : ℝ) • (F (b x) - v x)) =
            NormedSpace.normalize (F (b x))
        rw [one_smul, add_comm, sub_add_cancel] }
  let : ContractibleSpace (closedBall c R) :=
    (convex_closedBall c R).contractibleSpace ⟨c, mem_closedBall_self hR.le⟩
  have hf : f.Nullhomotopic := (id_nullhomotopic (closedBall c R)).comp_right f
  obtain ⟨p, hp⟩ := hf.comp_left b
  exact
    circle_not_contractible
      ((contractible_iff_id_nullhomotopic Circle).mpr
        ⟨p, ContinuousMap.Homotopic.trans ⟨H⟩ hp⟩)

/-- Two real weights attain the target of a continuous perturbation of an affine
isomorphism. The error is bounded uniformly on the weight ball in the inverse
complex chart. The resulting weights lie within the same radius in the product norm. -/
theorem exists_affine_two_moment_eq_of_continuous_error (A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (w₀ target : ℝ × ℝ) (error : (ℝ × ℝ) → ℝ × ℝ) {R : ℝ} (hR : 0 < R) :
    let c := w₀ + A.symm target
    let B := Complex.equivRealProdCLM.trans A
    ContinuousOn error (closedBall c R) →
      (∀ w ∈ closedBall c R, ‖B.symm.toContinuousLinearMap‖ * ‖error w‖ < R) →
        ∃ w ∈ closedBall c R, A (w - w₀) + error w = target := by
  intro c B hcont hsmall
  let w (z : ℂ) := c + Complex.equivRealProdCLM z
  have hw (z : ℂ) (hz : z ∈ closedBall 0 R) : w z ∈ closedBall c R := by
    apply mem_closedBall_iff_norm.mpr
    rw [show w z - c = Complex.equivRealProdCLM z by simp [w]]
    exact (Complex.equivRealProd_apply_le z).trans (mem_closedBall_zero_iff.mp hz)
  have hc : Continuous w := continuous_const.add Complex.equivRealProdCLM.continuous
  let F (z : ℂ) := z + B.symm (error (w z))
  have hF : ContinuousOn F (closedBall 0 R) :=
    continuous_id.continuousOn.add
      (B.symm.continuous.comp_continuousOn' (hcont.comp hc.continuousOn hw))
  obtain ⟨z, hz, hzero⟩ :=
    exists_zero_of_boundary_close hR F hF
      (by
        intro z hz
        simp only [F, sub_zero, add_sub_cancel_left]
        change ‖B.symm.toContinuousLinearMap (error (w z))‖ < R
        exact
          (B.symm.toContinuousLinearMap.le_opNorm (error (w z))).trans_lt
            (hsmall _ (hw z (sphere_subset_closedBall hz))))
  refine ⟨w z, hw z hz, ?_⟩
  have heq : B z + error (w z) = 0 := by
    simpa only [F, map_add, B.apply_symm_apply, map_zero] using congrArg (fun v => B v) hzero
  have hw' : w z - w₀ = A.symm target + Complex.equivRealProdCLM z := by
    dsimp [w, c]
    abel
  rw [hw', map_add, A.apply_symm_apply]
  change target + B z + error (w z) = target
  rw [add_assoc, heq, add_zero]

end C201.AppendixB
