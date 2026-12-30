/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Interpolation
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Detour and flat-profile tail bounds for lattice starts (pl:2578–2585). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance.Infra.FPP

theorem rough_measure_translate_preimage_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (i : ℤ) (E : Set (Config 1)) :
    P ((translate (vtx 0 i)) ⁻¹' E) ≤ P E := by
  have hp := IsIIDWeights.measurePreserving_translate hP (vtx 0 i)
  exact (Measure.le_map_apply hp.measurable.aemeasurable E).trans_eq (congrArg (· E) hp.map_eq)

theorem rough_flat_pair_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b : ℝ) (N : ℕ) (i j : ℤ) (A c C θ v : ℝ) (hC : 0 ≤ C)
    (hA : scaleR μ N t ≤ A)
    (htail : P {ω | v * scaleR μ N t < |(regFlat μ t b 0 N 0 ω).toReal|} ≤
      ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) (hv : 0 ≤ v) :
    P {ω | 2 * A * v < |(regFlat μ t b 0 N i ω).toReal - (regFlat μ t b 0 N j ω).toReal|} ≤
      ENNReal.ofReal ((C + C) * Real.exp (-(c * v ^ θ))) := by
  let E (i : ℤ) : Set (Config 1) := {ω | v * scaleR μ N t < |(regFlat μ t b 0 N i ω).toReal|}
  have hE (i : ℤ) : P (E i) ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
    refine le_trans ?_ htail
    simpa only [E, Set.preimage_ofPred_eq, rough_regFlat_translate] using
      rough_measure_translate_preimage_le F P hP i (E 0)
  refine (measure_mono ?_).trans (rough_measure_union_tail P _ _ C C _ hC hC (hE i) (hE j))
  intro ω hω
  by_contra hn
  have hi : |(regFlat μ t b 0 N i ω).toReal| ≤ v * scaleR μ N t :=
    le_of_not_gt (fun h => hn (Or.inl h))
  have hj : |(regFlat μ t b 0 N j ω).toReal| ≤ v * scaleR μ N t :=
    le_of_not_gt (fun h => hn (Or.inr h))
  have htri := abs_sub (regFlat μ t b 0 N i ω).toReal (regFlat μ t b 0 N j ω).toReal
  change 2 * A * v < _ at hω
  linarith only [hω, htri, hi, hj, mul_le_mul_of_nonneg_left hA hv]

/-- The short detour uses a prescribed path in the first two columns of the strip. -/
theorem rough_detour_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ D c C : ℝ, 0 < D ∧ 0 < c ∧ 0 < C ∧
      ∀ t b κ : ℝ, 0 < κ → |b| ≤ μ.val (pt2 0 1) - κ →
      ∀ N : ℕ, 2 ≤ N → ∀ i j : ℤ, i ≠ j → ∀ v : ℝ, 1 ≤ v →
        P {ω | D * (|(i : ℝ) - j| + v) <
            |(regFlat μ t b 0 N i ω).toReal - (regFlat μ t b 0 N j ω).toReal|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * v))) := by
  obtain ⟨C, c, hC, hc, htail⟩ := measure_walkCost_gt_le F hU.exp_moment
  let R := μ.val (pt2 0 1)
  have hR : 0 ≤ R := apply_nonneg _ _
  let D := 3 * C + R + 1
  have hD : 0 < D := by dsimp [D]; linarith only [hC, hR]
  refine ⟨D, c, C, hD, hc, hC, fun t b κ hκ hb N hN i j hij v hv => ?_⟩
  let w := |(i : ℝ) - j|
  have hw : 1 ≤ w := by
    have hh : (1 : ℤ) ≤ |i - j| := Int.one_le_abs (sub_ne_zero.mpr hij)
    change (1 : ℝ) ≤ |(i : ℝ) - j|
    exact_mod_cast hh
  obtain ⟨ρ, hρ, hρpath, hlen⟩ := exists_isStripWalk_isPath_length_le
    (a := 0) (b := 2) (u := vtx 0 i) (v := vtx 0 j) (by omega)
    ⟨le_rfl, (by decide : (0 : ℤ) ≤ 2)⟩ ⟨le_rfl, (by decide : (0 : ℤ) ≤ 2)⟩
  have hlen' : (ρ.length : ℝ) ≤ w + 2 := by
    have hh : (l1Norm (vtx 0 j - vtx 0 i) : ℝ) = w := by
      simp only [l1Norm, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Nat.cast_add, Fin.sum_univ_one]
      change (↑((0 : ℤ) - 0).natAbs : ℝ) + ↑(j - i).natAbs = _
      rw [sub_self, Int.natAbs_zero, Nat.cast_zero, zero_add, Nat.cast_natAbs, Int.cast_abs,
        Int.cast_sub, abs_sub_comm]
    have h := (show (ρ.length : ℝ) ≤ (l1Norm (vtx 0 j - vtx 0 i) : ℝ) + 2 by exact_mod_cast hlen)
    rwa [hh] at h
  have hρ' : IsStripWalk 0 N ρ := fun d hd =>
    stripEdgeSet_mono le_rfl (by exact_mod_cast hN) (hρ d hd)
  let E : Set (Config 1) := {ω | C * ρ.length + v < (walkCost ω ρ : ℝ)}
  have hdom : {ω | D * (w + v) <
      |(regFlat μ t b 0 N i ω).toReal - (regFlat μ t b 0 N j ω).toReal|} ≤ᵐ[P] E := by
    filter_upwards [rough_regFlat_ae_attained F hU P hP μ hμ t b κ hκ hb N hN i,
      rough_regFlat_ae_attained F hU P hP μ hμ t b κ hκ hb N hN j] with ω hi hj hω
    by_contra hn
    have hcost : (walkCost ω ρ : ℝ) ≤ C * ρ.length + v := le_of_not_gt (fun h => hn h)
    have h₁ := rough_regFlat_prepend_le μ t b N hN i j ω hi.1 hi.2.1 hj.2.2 ρ hρ'
    have h₂ := rough_regFlat_prepend_le μ t b N hN j i ω hj.1 hj.2.1 hi.2.2 ρ.reverse hρ'.reverse
    rw [walkCost_reverse, abs_sub_comm (j : ℝ) i] at h₂
    have hh : (walkCost ω ρ : ℝ) + |b| * w ≤ D * (w + v) := by
      dsimp [D]
      nlinarith only [hcost, mul_le_mul_of_nonneg_left hlen' hC.le,
        mul_le_mul_of_nonneg_right (show |b| ≤ R by dsimp [R]; linarith only [hb,
          hκ]) (zero_le_one.trans hw),
        mul_nonneg hC.le (sub_nonneg.mpr hw), mul_nonneg hR (zero_le_one.trans hv),
        mul_nonneg hC.le (zero_le_one.trans hv), hw]
    exact (not_lt_of_ge (abs_sub_le_iff.mpr ⟨h₁.trans hh, h₂.trans hh⟩)) hω
  refine (measure_mono_ae hdom).trans ((htail P hP ρ hρpath.isTrail v (zero_le_one.trans hv)).trans
    ?_)
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith only [mul_nonneg hc.le (Nat.cast_nonneg ρ.length : (0 : ℝ) ≤ ρ.length)])) hC.le

end FPPCurvature
