/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.RegGreedy.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Tactic.Linarith

/-! Local oscillation of the flat strip profile on a translated starting face. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance.Infra.FPP

private theorem posLem_flat_translate (μ : PtNorm 1) (t : ℝ) (s : ℕ) (a i : ℤ)
    (ω : Config 1) :
    regFlat μ t (deriv (slopeCost μ) t) 0 s i (translate (vtx a 0) ω) =
      regFlat μ t (deriv (slopeCost μ) t) a (a + s) i ω := by
  let b := deriv (slopeCost μ) t
  have he (j : ℤ) := regGreedy_cost_translate μ t b a (Int.natCast_nonneg s) i j ω
  have h₀ (j : ℤ) := regGreedy_cost_translate μ t b 0 (Int.natCast_nonneg s) i j
    (translate (vtx a 0) ω)
  have heq : translate (vtx 0 i) (translate (vtx a 0) ω) = translate (vtx a i) ω := by
    rw [translate_translate]
    congr 1
    apply Prod.ext (by simp [vtx])
    funext k
    simp [vtx]
  simp only [add_zero, heq] at h₀
  simp only [regFlat]
  apply iInf_congr
  intro j
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = i + k := ⟨j - i, by omega⟩
  rw [← h₀, he, add_comm a]

/-- The probability of a large oscillation is bounded by the origin profile Hölder tail. -/
theorem posLem_measure_flat_oscillation {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (t : ℝ) (s : ℕ) (a : ℤ) {h w v α : ℝ} (hw : 0 < w) (hv : 0 ≤ v)
    (hα : 0 < α) (_hα' : α < 1 / 2) {p : ℝ≥0∞}
    (hH : P {ω | ∃ x ∈ Icc h (h + w), ∃ y ∈ Icc h (h + w), x ≠ y ∧
        v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
        |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 s i ω).toReal) x -
          linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 s i ω).toReal) y|} ≤ p) :
    P {ω | ∃ i j : ℤ, (i : ℝ) ∈ Icc h (h + w) ∧ (j : ℝ) ∈ Icc h (h + w) ∧
      v * Real.sqrt w <
        |(regFlat μ t (deriv (slopeCost μ) t) a (a + s) i ω).toReal -
          (regFlat μ t (deriv (slopeCost μ) t) a (a + s) j ω).toReal|} ≤ p := by
  let E : Set (Config 1) := {ω | ∃ i j : ℤ, (i : ℝ) ∈ Icc h (h + w) ∧ (j : ℝ) ∈ Icc h (h + w) ∧
    v * Real.sqrt w < |(regFlat μ t (deriv (slopeCost μ) t) 0 s i ω).toReal -
      (regFlat μ t (deriv (slopeCost μ) t) 0 s j ω).toReal|}
  have hE : MeasurableSet E := by
    have heq : E = ⋃ i : ℤ, ⋃ j : ℤ, ⋃ (_ : (i : ℝ) ∈ Icc h (h + w)),
        ⋃ (_ : (j : ℝ) ∈ Icc h (h + w)), {ω | v * Real.sqrt w <
          |(regFlat μ t (deriv (slopeCost μ) t) 0 s i ω).toReal -
            (regFlat μ t (deriv (slopeCost μ) t) 0 s j ω).toReal|} := by
      ext ω
      simp only [E, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨i, j, hi, hj, hz⟩ => ⟨i, j, hi, hj, hz⟩,
        fun ⟨i, j, hi, hj, hz⟩ => ⟨i, j, hi, hj, hz⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp
            ((regFlat_measurable ..).ereal_toReal.sub (regFlat_measurable ..).ereal_toReal))
  have heq : {ω | ∃ i j : ℤ, (i : ℝ) ∈ Icc h (h + w) ∧ (j : ℝ) ∈ Icc h (h + w) ∧
      v * Real.sqrt w <
        |(regFlat μ t (deriv (slopeCost μ) t) a (a + s) i ω).toReal -
          (regFlat μ t (deriv (slopeCost μ) t) a (a + s) j ω).toReal|} =
      translate (vtx a 0) ⁻¹' E := by
    ext ω
    simp only [mem_preimage, E, mem_ofPred_eq, posLem_flat_translate]
  rw [heq, (IsIIDWeights.measurePreserving_translate hP (vtx a 0)).measure_preimage
    hE.nullMeasurableSet]
  refine (measure_mono ?_).trans hH
  rintro ω ⟨i, j, hi, hj, hbad⟩
  have hij : (i : ℝ) ≠ j := by
    intro he
    have he' : i = j := by exact_mod_cast he
    subst j
    rw [sub_self, abs_zero] at hbad
    exact (not_lt_of_ge (mul_nonneg hv (Real.sqrt_nonneg _))) hbad
  have hdist : |(i : ℝ) - j| ≤ w :=
    abs_le.2 ⟨by linarith only [hi.1, hj.2], by linarith only [hi.2, hj.1]⟩
  have hpow : v * w ^ ((1 : ℝ) / 2 - α) * |(i : ℝ) - j| ^ α ≤ v * Real.sqrt w := by
    calc
      _ ≤ v * w ^ ((1 : ℝ) / 2 - α) * w ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist hα.le) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hw, sub_add_cancel, Real.sqrt_eq_rpow]
  refine ⟨i, hi, j, hj, hij, ?_⟩
  simpa only [linInterp_intCast] using hpow.trans_lt hbad

/-- A finite flat infimum is bounded by the corresponding strip cost to a specific endpoint. -/
theorem posLem_flat_le_strip (μ : PtNorm 1) (t : ℝ) (s : ℕ) (hs : 2 ≤ s)
    (a i j : ℤ) (ω : Config 1)
    (hfinite : ∃ k : ℤ, regFlat μ t (deriv (slopeCost μ) t) a (a + s) i ω =
        regStripCost μ t (deriv (slopeCost μ) t) a (a + s) i k ω ∧
      regStripCost μ t (deriv (slopeCost μ) t) a (a + s) i k ω ≠ ⊤) :
    (regFlat μ t (deriv (slopeCost μ) t) a (a + s) i ω).toReal ≤
      (stripTime a (a + s) ω (vtx a i) (vtx (a + s) j)).toReal -
      tangentLine μ t (deriv (slopeCost μ) t) (vtx (a + s) j - vtx a i) := by
  let b := deriv (slopeCost μ) t
  have hcols : a ≤ a + (s : ℤ) := by omega
  have hwidth : (2 : ℤ) ≤ |a + (s : ℤ) - a| := by
    rw [add_sub_cancel_left, abs_of_nonneg (Int.natCast_nonneg s)]
    exact_mod_cast hs
  have hstrip (k : ℤ) :
      regStripCost μ t b a (a + s) i k ω =
        (((stripTime a (a + s) ω (vtx a i) (vtx (a + s) k)).toReal -
          tangentLine μ t b (vtx (a + s) k - vtx a i) : ℝ) : EReal) := by
    rw [regStripCost_eq_coe μ t b hwidth, min_eq_left hcols, max_eq_right hcols,
      regForwardCharge, ite_eq_left hcols]
    simp only [regLinear, scLinear, tangentLine, mul_comm (slopeCost μ t)]
  obtain ⟨k, hk, _⟩ := hfinite
  have hle : regFlat μ t b a (a + s) i ω ≤ regStripCost μ t b a (a + s) i j ω := iInf_le _ j
  change regFlat μ t b a (a + s) i ω = _ at hk
  rw [hk, hstrip k, hstrip j, EReal.coe_le_coe_iff] at hle
  change (regFlat μ t b a (a + s) i ω).toReal ≤ _
  rw [hk, hstrip k, EReal.toReal_coe]
  exact hle

end FPPCurvature
