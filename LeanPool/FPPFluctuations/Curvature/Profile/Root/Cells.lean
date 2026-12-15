/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! The all-walk estimate simultaneously on all height cells between the end columns. -/

@[expose] public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- A walk beginning in the strip pays for displacement, with a penalty depending on its start. -/
def ProfileRootCellsGood (μ : PtNorm 1) (t N a A b : ℝ) (ω : Config 1) : Prop :=
  ∀ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
    0 ≤ x.1 → (x.1 : ℝ) ≤ N → x.1 ≤ y.1 → (y.1 : ℝ) ≤ N →
      a * |lineOffset t 0 (y - x)| / scaleR μ N t -
        a / 2 * |lineOffset t 0 x| / scaleR μ N t - A * b * scaleR μ N t ≤
      reducedCost μ t (deriv (slopeCost μ) t) ω π

/-- Summing the probability of failure over all transverse cells (pl:2533–2534). -/
theorem exists_measure_profileRoot_cells_fail
    (h_allwalk_reducedCost_lower_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
      ∀ v : ℝ, 1 ≤ v →
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ a A C : ℝ, 0 < a ∧ 0 < A ∧ 0 < C ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℝ, 1 ≤ N → ∀ b : ℝ, 1 ≤ b →
        P {ω | ¬ ProfileRootCellsGood μ t N a A b ω} ≤
          ENNReal.ofReal (C * Real.exp (-(a * b))) := by
  obtain ⟨a, A, ha, hA, hall⟩ :=
    h_allwalk_reducedCost_lower_of_useful F hU P hP μ hμ
  let η := a / (2 * A)
  have hη : 0 < η := by dsimp [η]; positivity
  have heq : A * η = a / 2 := by dsimp [η]; field_simp
  let f (n : ℕ) := Real.exp (-(a * η) * n)
  have hsum : Summable f := by
    simpa only [f, mul_comm (-(a * η))] using
      Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (mul_pos ha hη))
  have hf (n : ℕ) : 0 ≤ f n := Real.exp_nonneg _
  have hmass : 0 < ∑' n, f n :=
    (Real.exp_pos _).trans_le (hsum.le_tsum 0 fun n _ => hf n)
  refine ⟨a, 2 * A + a / 2, 2 * A * (∑' n, f n), ha, by positivity, by positivity, ?_⟩
  intro t ht N hN b hb
  let Q := scaleR μ N t
  let W := scaleW μ N t
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hN) t).1
  have hW : 0 < W := sq_pos_of_pos hQ
  let E (i : ℤ) := {ω : Config 1 | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
    (0 : ℝ) ≤ x.1 ∧ (x.1 : ℝ) ≤ 0 + N ∧
      (i : ℝ) * W ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ (i : ℝ) * W + W ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω π <
        a * |lineOffset t 0 (y - x)| / Q +
        a * (max (-((y - x).1 : ℝ)) 0 / N) * Q -
        A * (b + η * |(i : ℝ)| + max ((y - x).1 : ℝ) 0 / N) * Q}
  let U (n : ℕ) := E (n : ℤ) ∪ E (-(n : ℤ))
  have hE (i : ℤ) : P (E i) ≤ ENNReal.ofReal
      (A * Real.exp (-(a * (b + η * |(i : ℝ)|)))) :=
    (hall t ht N hN 0 ((i : ℝ) * W) (b + η * |(i : ℝ)|)
      (hb.trans (le_add_of_nonneg_right (mul_nonneg hη.le (abs_nonneg _))))).1
  have hu (n : ℕ) : P (U n) ≤ ENNReal.ofReal (2 * A * Real.exp (-(a * b)) * f n) := by
    refine (measure_union_le _ _).trans ((add_le_add (hE _) (hE _)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [Int.cast_natCast, Int.cast_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ)
      ≤ n)]
    rw [show -(a * (b + η * (n : ℝ))) = -(a * b) + (-(a * η) * (n : ℝ)) by ring,
      Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    dsimp [f]
    ring_nf
    rfl
  refine (measure_mono (t := ⋃ n, U n) ?_).trans ((measure_iUnion_le _).trans ?_)
  · intro ω hω
    by_contra hout
    apply hω
    intro x y π hx hxN hxy hyN
    let i : ℤ := ⌊lineOffset t 0 x / W⌋
    have hi₀ : (i : ℝ) ≤ lineOffset t 0 x / W := Int.floor_le _
    have hi₁ : lineOffset t 0 x / W < (i : ℝ) + 1 := Int.lt_floor_add_one _
    have hcell₀ : (i : ℝ) * W ≤ lineOffset t 0 x := (le_div_iff₀ hW).mp hi₀
    have hcell₁ : lineOffset t 0 x ≤ (i : ℝ) * W + W := by
      have hh := (div_lt_iff₀ hW).mp hi₁
      rw [add_mul, one_mul] at hh
      exact hh.le
    have hi : |(i : ℝ)| ≤ |lineOffset t 0 x| / W + 1 := by
      rw [← show |lineOffset t 0 x / W| = |lineOffset t 0 x| / W by rw [abs_div, abs_of_pos hW]]
      apply abs_le.mpr
      exact ⟨by linarith only [hi₁, neg_abs_le (lineOffset t 0 x / W)],
        by linarith only [hi₀, le_abs_self (lineOffset t 0 x / W)]⟩
    have hgood : ω ∉ E i := by
      intro hbad
      apply hout
      refine mem_iUnion.mpr ⟨i.natAbs, ?_⟩
      rcases Int.natAbs_eq i with h | h
      · exact Or.inl (h ▸ hbad)
      · exact Or.inr (h ▸ hbad)
    have hbound := le_of_not_gt fun h => hgood ⟨x, y, π, by exact_mod_cast hx,
      by simpa only [zero_add] using hxN, hcell₀, hcell₁, h⟩
    have hdist : ((y - x).1 : ℝ) = (y.1 : ℝ) - x.1 := by simp
    have hxyR : (x.1 : ℝ) ≤ y.1 := by exact_mod_cast hxy
    have hxR : (0 : ℝ) ≤ x.1 := by exact_mod_cast hx
    rw [hdist, max_eq_right (by linarith), max_eq_left (by linarith), zero_div, mul_zero,
      zero_mul, add_zero] at hbound
    have hextra : ((y.1 : ℝ) - x.1) / N ≤ 1 :=
      (div_le_iff₀ (by linarith)).2 (by linarith only [hyN, hxR])
    have hdiv : |lineOffset t 0 x| / W * Q = |lineOffset t 0 x| / Q := by
      dsimp [W, scaleW, Q]
      field_simp [hQ.ne']
    have hpen : A * (b + η * |(i : ℝ)| + ((y.1 : ℝ) - x.1) / N) * Q ≤
        a / 2 * |lineOffset t 0 x| / Q + (2 * A + a / 2) * b * Q := by
      calc
        _ ≤ A * (b + η * (|lineOffset t 0 x| / W + 1) + 1) * Q := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hi hη.le) b) hextra) hA.le)
              hQ.le
        _ = a / 2 * |lineOffset t 0 x| / Q + (A * b + (a / 2 + A)) * Q := by
          rw [show A * (b + η * (|lineOffset t 0 x| / W + 1) + 1) * Q =
            (A * η) * (|lineOffset t 0 x| / W * Q) + (A * b + (A * η + A)) * Q by ring, heq, hdiv]
          ring
        _ ≤ _ := by
          apply add_le_add_right
          apply mul_le_mul_of_nonneg_right _ hQ.le
          nlinarith only [mul_nonneg (show 0 ≤ a / 2 + A by positivity) (sub_nonneg.mpr hb)]
    linarith only [hbound, hpen]
  · have hs := hsum.mul_left (2 * A * Real.exp (-(a * b)))
    refine (tsum_le_tsum hu).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs, tsum_mul_left]
    congr 1
    ring

end FPPCurvature
