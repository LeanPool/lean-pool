/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Strip.Fields
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation

/-! Prescribed-path and translation estimates for tree edges. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set
open scoped NNReal ENNReal

theorem powTree_strip_endpoints {m : ℕ} (a i y : ℤ) :
    InStrip a (a + m) (vtx a i) ∧ InStrip a (a + m) (vtx (a + m) y) := by
  have hm := Int.natCast_nonneg m
  have h : a ≤ a + (m : ℤ) := by omega
  exact ⟨⟨le_rfl, h⟩, ⟨h, le_rfl⟩⟩

theorem powTree_strip_finite {m : ℕ} (hm : 2 ≤ m) (a i y : ℤ) (ω : Config 1) :
    stripTime a (a + m) ω (vtx a i) (vtx (a + m) y) ≠ ⊤ := by
  obtain ⟨hi, hy⟩ := powTree_strip_endpoints (m := m) a i y
  have hgap : a + 2 ≤ a + (m : ℤ) := by
    have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
    omega
  exact (stripTime_lt_top hgap ω hi hy).ne

theorem powTree_integrable_strip (F : Measure ℝ≥0)
    (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F)
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    {m : ℕ} (hm : 2 ≤ m) (a i y : ℤ) :
    Integrable (fun ω => (stripTime a (a + m) ω (vtx a i) (vtx (a + m) y)).toReal) P := by
  obtain ⟨hi, hy⟩ := powTree_strip_endpoints (m := m) a i y
  have hgap : a + 2 ≤ a + (m : ℤ) :=
    add_le_add_right (show (2 : ℤ) ≤ m by exact_mod_cast hm) a
  obtain ⟨γ, hγ, _, _⟩ := exists_isStripWalk_isPath_length_le hgap hi hy
  refine (IsIIDWeights.integrable_walkCost hP γ hF).mono'
    (measurable_stripTime a (a + m) _ _).ennreal_toReal.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  simpa only [ENNReal.coe_toReal] using
    ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost a (a + m) ω γ hγ)

theorem powTree_strip_path_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (m : ℕ), 2 ≤ m → ∀ a i y : ℤ, ∀ x : ℝ, 1 ≤ x →
      P {ω | C * (m + |(y : ℝ) - i| + 2) + D * x ^ 2 <
        (stripTime a (a + m) ω (vtx a i) (vtx (a + m) y)).toReal} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨C, c, hC, hc, htail⟩ := measure_walkCost_gt_le F hexp
  let L := Real.log (max C 1)
  have hL : 0 ≤ L := Real.log_nonneg (le_max_right ..)
  let D := (1 + L) / c
  have hD : 0 < D := by positivity
  refine ⟨C, D, hC, hD, ?_⟩
  intro m hm a i y x hx
  obtain ⟨hi, hy⟩ := powTree_strip_endpoints (m := m) a i y
  have hgap : a + 2 ≤ a + (m : ℤ) := add_le_add_right (show (2 : ℤ) ≤ m by exact_mod_cast hm) a
  obtain ⟨γ, hγ, hpath, hlen⟩ := exists_isStripWalk_isPath_length_le hgap hi hy
  have hlen' : (γ.length : ℝ) ≤ m + |(y : ℝ) - i| + 2 := by
    have he : ((l1Norm (vtx (a + m) y - vtx a i) : ℕ) : ℤ) = m + |y - i| := by
      simp only [l1Norm, Nat.cast_add, Int.natCast_natAbs, Fin.sum_univ_one]
      change |a + (m : ℤ) - a| + |y - i| = m + |y - i|
      rw [add_sub_cancel_left, abs_of_nonneg (Int.natCast_nonneg m)]
    exact_mod_cast (show (γ.length : ℤ) ≤ m + |y - i| + 2 by
      exact (Nat.cast_le.mpr hlen).trans_eq (by push_cast; rw [he]))
  have hwalk (ω : Config 1) :
      (stripTime a (a + m) ω (vtx a i) (vtx (a + m) y)).toReal ≤ (walkCost ω γ : ℝ) := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top
      (stripTime_le_walkCost a (a + m) ω γ hγ)
  refine (measure_mono ?_).trans ((htail P hP γ hpath.isTrail (D * x ^ 2) (by positivity)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω
    exact ((add_le_add_left (mul_le_mul_of_nonneg_left hlen' hC.le) _).trans_lt hω).trans_le
      (hwalk ω)
  · have hl : Real.exp L = max C 1 := Real.exp_log (zero_lt_one.trans_le (le_max_right ..))
    have hcd : c * D = 1 + L := by dsimp [D]; field_simp
    have hx₂ : x ≤ x ^ 2 := by nlinarith only [hx, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr
      hx)]
    have hx₁ : 1 ≤ x ^ 2 := one_le_pow₀ hx
    calc
      C * Real.exp (-(c * ((γ.length : ℝ) + D * x ^ 2))) ≤
          Real.exp L * Real.exp (-(c * ((γ.length : ℝ) + D * x ^ 2))) :=
        mul_le_mul_of_nonneg_right (by rw [hl]; exact le_max_left ..) (Real.exp_nonneg _)
      _ ≤ Real.exp (-x) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hprod := mul_le_mul_of_nonneg_left hx₁ hL
        have hlen₀ : 0 ≤ c * (γ.length : ℝ) := by positivity
        rw [mul_add, ← mul_assoc, hcd]
        nlinarith only [hprod, hx₂, hlen₀]

/-- Translation of the full configuration gives the same free passage-time law for any starting
vertex with the same displacement. -/
theorem powTree_measure_free_translate (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (u z : Vertex 1) (S : Set ℝ) (hS : MeasurableSet S) :
    P {ω | (passageTime ω u (z + u) : ℝ) ∈ S} =
      P {ω | (passageTime ω 0 z : ℝ) ∈ S} := by
  let A : Set (Config 1) := {ω | (passageTime ω 0 z : ℝ) ∈ S}
  have hm : MeasurableSet A :=
    ((continuous_subtype_val : Continuous ((↑) : ℝ≥0 → ℝ)).measurable.comp
      (measurable_passageTime 0 z)) hS
  have he : translate u ⁻¹' A = {ω | (passageTime ω u (z + u) : ℝ) ∈ S} := by
    ext ω
    simp only [A, mem_preimage, mem_ofPred_eq, passageTime_translate, zero_add]
  rw [← he]
  exact (IsIIDWeights.measurePreserving_translate hP u).measure_preimage hm.nullMeasurableSet

end FPPLattice
