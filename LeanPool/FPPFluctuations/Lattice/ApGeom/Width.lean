/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApGeom.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Existence, uniqueness and monotonicity of the symmetric half-width. -/

public section

namespace FPPLattice

open Set Filter CurvatureVariance
open scoped Topology

private theorem apGeom_vertical_pos (μ : PtNorm 1) : 0 < μ.val (pt2 0 1) := by
  refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ?_)
  intro h
  have hz := congrArg (fun p : Pt 1 => p.snd (0 : Fin 1)) (μ.property _ h)
  change (1 : ℝ) = 0 at hz
  exact one_ne_zero hz

private theorem apGeom_secondDiff_continuous (μ : PtNorm 1) (t : ℝ) :
    Continuous (secondDiff μ t) := by
  have hg : Continuous (slopeCost μ) := by
    apply (LipschitzWith.of_dist_le' (K := μ.val (pt2 0 1)) _).continuous
    intro x y
    simpa only [Real.dist_eq] using abs_slopeCost_sub_le μ x y
  exact (((hg.comp (continuous_const.add continuous_id)).add
    (hg.comp (continuous_const.sub continuous_id))).div_const 2).sub continuous_const

private theorem apGeom_root_isGreatest (μ : PtNorm 1) (t : ℝ) {q u : ℝ}
    (hq : 0 < q) (hu : 0 < u) (h : secondDiff μ t u = q) :
    IsGreatest {v : ℝ | 0 ≤ v ∧ secondDiff μ t v ≤ q} u := by
  refine ⟨⟨hu.le, h.le⟩, ?_⟩
  intro v hv
  change 0 ≤ v ∧ secondDiff μ t v ≤ q at hv
  by_contra! huv
  have hvp := hu.trans huv
  have hratio : 1 < v / u := (lt_div_iff₀ hu).2 (by simpa only [one_mul] using huv)
  have hc := secondDiff_div_le μ t hv.1 hratio.le
  rw [show v / (v / u) = u by field_simp [hu.ne', hvp.ne'], h] at hc
  have hmul := (le_div_iff₀ (zero_lt_one.trans hratio)).1 hc
  have hlt : q < q * (v / u) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hratio hq
  exact hlt.not_ge (hmul.trans hv.2)

theorem symWidth_spec (μ : PtNorm 1) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    0 < symWidth μ t q ∧ secondDiff μ t (symWidth μ t q) = q := by
  let L := μ.val (pt2 0 1)
  have hL : 0 < L := apGeom_vertical_pos μ
  have hg : 0 ≤ slopeCost μ t := apply_nonneg _ _
  let B := (q + 2 * slopeCost μ t) / L
  have hb : 0 < B := div_pos (by linarith only [hq, hg]) hL
  have hB := abs_mul_sub_le_secondDiff μ t B
  change |B| * L - 2 * slopeCost μ t ≤ secondDiff μ t B at hB
  have hmul : B * L = q + 2 * slopeCost μ t := div_mul_cancel₀ _ hL.ne'
  rw [abs_of_pos hb, hmul, add_sub_cancel_right] at hB
  have hmem : q ∈ Icc (secondDiff μ t 0) (secondDiff μ t B) := by
    rw [secondDiff_zero_right]
    exact ⟨hq.le, hB⟩
  obtain ⟨u, hinterval, heq⟩ :=
    intermediate_value_Icc hb.le (apGeom_secondDiff_continuous μ t).continuousOn hmem
  have hu : 0 < u := lt_of_le_of_ne hinterval.1 (by
    intro he
    rw [← he, secondDiff_zero_right] at heq
    exact hq.ne' heq.symm)
  have hw : symWidth μ t q = u := (apGeom_root_isGreatest μ t hq hu heq).csSup_eq
  rw [hw]
  exact ⟨hu, heq⟩

theorem symWidth_unique (μ : PtNorm 1) (t : ℝ) {q u : ℝ} (hq : 0 < q) (hu : 0 < u)
    (h : secondDiff μ t u = q) : u = symWidth μ t q :=
  (apGeom_root_isGreatest μ t hq hu h).csSup_eq.symm

theorem symWidth_mono (μ : PtNorm 1) (t : ℝ) {q q' : ℝ} (hq : 0 < q) (hqq' : q ≤ q') :
    symWidth μ t q ≤ symWidth μ t q' := by
  obtain ⟨hu, heq⟩ := symWidth_spec μ t hq
  obtain ⟨hu', heq'⟩ := symWidth_spec μ t (hq.trans_le hqq')
  have hmem : symWidth μ t q ∈ {v : ℝ | 0 ≤ v ∧ secondDiff μ t v ≤ q'} :=
    ⟨hu.le, heq.le.trans hqq'⟩
  exact (apGeom_root_isGreatest μ t (hq.trans_le hqq') hu' heq').2 hmem

end FPPLattice
