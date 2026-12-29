/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorRate.Events
public import Mathlib.Topology.Instances.EReal.Lemmas
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.Subadditive

/-! Fekete's lemma on the part of a ray where the free event has positive probability. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corFreeCost_lt_top_iff (P : Measure (Config 1)) (z : Vertex 1) (t : ℝ) (n : ℕ) :
    corFreeCost P z t n < ⊤ ↔ 0 < P (corFreeEvent 0 (n • z) ((n : ℝ) * t)) := by
  rw [corFreeCost, EReal.neg_lt_comm, EReal.neg_top, ENNReal.bot_lt_log_iff]

theorem corFreeCost_lt_top_of_one {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (z : Vertex 1) (t : ℝ) (h : 0 < P (corFreeEvent 0 z t)) (n : ℕ) :
    corFreeCost P z t n < ⊤ := by
  have h₁ : corFreeCost P z t 1 < ⊤ := by
    simpa only [corFreeCost_lt_top_iff, one_nsmul, Nat.cast_one, one_mul] using h
  induction n with
  | zero =>
    simp [corFreeCost, corFreeEvent, passageTime_self]
  | succ n ih =>
    refine (corFreeCost_concat hP z n 1 t t t ?_).trans_lt (EReal.add_lt_top ih.ne h₁.ne)
    rw [Nat.cast_add, Nat.cast_one, add_mul]

theorem corFreeCost_coe_toReal (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (z : Vertex 1) (t : ℝ) (n : ℕ) (h : corFreeCost P z t n < ⊤) :
    ((corFreeCost P z t n).toReal : EReal) = corFreeCost P z t n :=
  EReal.coe_toReal h.ne ((EReal.bot_lt_coe 0).trans_le (corFreeCost_nonneg P z t n)).ne'

/-- Real-valued fast-passage cost per unit sheared length at scale `n`. -/
noncomputable def corRealRateTerm (P : Measure (Config 1)) (μ : PtNorm 1) (k : ℤ)
    (z : Vertex 1) (a : ℝ) (n : ℕ) : ℝ :=
  (corFreeCost P z (μ.val (point z) - a * corRadius k z) n).toReal /
    ((n : ℝ) * corRadius k z)

theorem corRateTerm_coe_real (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ) (n : ℕ)
    (h : corFreeCost P z.val (μ.val (point z.val) - a * corRadius k z.val) (n + 1) < ⊤) :
    (corRealRateTerm P μ k z.val a (n + 1) : EReal) = corRateTerm P μ k z a n := by
  rw [corRealRateTerm, corRateTerm_eq_freeCost, EReal.coe_div, corFreeCost_coe_toReal P _ _ _ h,
    Nat.cast_add, Nat.cast_one]

theorem corRate_nonneg (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ) :
    0 ≤ corRate P μ k z a := by
  apply le_iInf
  intro n
  rw [corRateTerm_eq_freeCost]
  exact EReal.div_nonneg (corFreeCost_nonneg P _ _ _) (EReal.coe_nonneg.mpr (by positivity))

theorem corRate_mono (P : Measure (Config 1)) (μ : PtNorm 1) (k : ℤ)
    (z : {z : Vertex 1 // z ≠ 0}) : Monotone (corRate P μ k z) := by
  intro a b hab
  apply iInf_mono
  intro n
  rw [corRateTerm_eq_freeCost, corRateTerm_eq_freeCost]
  refine EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (by positivity)) ?_
  apply EReal.neg_le_neg_iff.mpr
  apply ENNReal.log_monotone
  apply measure_mono
  apply corFreeEvent_mono
  gcongr

theorem corRate_finite_limit {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ)
    (hpos : 0 < P (corFreeEvent 0 z.val (μ.val (point z.val) - a * corRadius k z.val))) :
    corRate P μ k z a < ⊤ ∧
      Tendsto (corRateTerm P μ k z a) atTop (𝓝 (corRate P μ k z a)) ∧
      Tendsto (corRealRateTerm P μ k z.val a) atTop (𝓝 (corRate P μ k z a).toReal) := by
  let t := μ.val (point z.val) - a * corRadius k z.val
  let r : ℝ := corRadius k z.val
  let u (n : ℕ) := (corFreeCost P z.val t n).toReal
  have hfinite := corFreeCost_lt_top_of_one P hP z.val t hpos
  have hcoe (n : ℕ) : (u n : EReal) = corFreeCost P z.val t n :=
    corFreeCost_coe_toReal P z.val t n (hfinite n)
  have hnonneg (n : ℕ) : 0 ≤ u n := EReal.toReal_nonneg (corFreeCost_nonneg P _ _ _)
  have hsub : Subadditive u := by
    intro n m
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add, hcoe, hcoe, hcoe]
    apply corFreeCost_concat hP
    rw [Nat.cast_add, add_mul]
  have hbdd : BddBelow (range fun n : ℕ => u n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hnonneg n) (Nat.cast_nonneg _)⟩
  have hlim : Tendsto (corRealRateTerm P μ k z.val a) atTop (𝓝 (hsub.lim / r)) := by
    change Tendsto (fun n : ℕ => u n / ((n : ℝ) * r)) atTop (𝓝 (hsub.lim / r))
    simpa only [div_div] using (hsub.tendsto_lim hbdd).div_const r
  have hterm (n : ℕ) :
      (corRealRateTerm P μ k z.val a (n + 1) : EReal) = corRateTerm P μ k z a n :=
    corRateTerm_coe_real P μ k z a n (hfinite (n + 1))
  have hlimE : Tendsto (corRateTerm P μ k z a) atTop (𝓝 ((hsub.lim / r : ℝ) : EReal)) :=
    (EReal.tendsto_coe.mpr (hlim.comp (tendsto_add_atTop_nat 1))).congr hterm
  have he : corRate P μ k z a = ((hsub.lim / r : ℝ) : EReal) := by
    apply iInf_eq_of_forall_le_of_tendsto _ hlimE
    intro n
    rw [← hterm, EReal.coe_le_coe_iff]
    have hn := hsub.lim_le_div hbdd (Nat.succ_ne_zero n)
    simpa only [corRealRateTerm, div_div] using
      div_le_div_of_nonneg_right hn (show 0 ≤ r from Nat.cast_nonneg _)
  rw [he, EReal.toReal_coe]
  exact ⟨EReal.coe_lt_top _, hlimE, hlim⟩

end FPPLattice
