/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import Mathlib.MeasureTheory.Order.Lattice
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Comparison
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Lattice.CorIncrement.Isometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Data.Int.Interval

/-! The terminal visit of a tilted minimizer and repair between the two outer cuts. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

theorem join_profileGap_translate {L m : ℕ} (hL : 1 ≤ L) (q : ℝ) (y : ℤ) (ω : Config 1) :
    |(layeredProfile L m q ω y).toReal - (corLinearExit 0 ((m * L : ℕ) : ℤ) q y ω).toReal| =
      |(layeredProfile L m q (translate (vtx 0 y) ω) 0).toReal -
        (corLinearExit 0 ((m * L : ℕ) : ℤ) q 0 (translate (vtx 0 y) ω)).toReal| := by
  have hc := corLinearExit_translate_height 0 ((m * L : ℕ) : ℤ) y q 0 ω
  simp only [corVtx, zero_mul, sub_zero, zero_add] at hc
  rw [hc]
  have hp : layeredProfile L m q ω y = layeredProfile L m q (translate (vtx 0 y) ω) 0 := by
    conv_lhs => rw [layeredProfile, ← (Equiv.addRight y).iInf_comp]
    conv_rhs => rw [layeredProfile]
    refine iInf_congr fun w => ?_
    have hw := layeredTime_translate hL 0 m 0 y 0 w ω
    simp only [add_zero, zero_add, zero_mul] at hw
    change (layeredTime L 0 m ω y (w + y) : EReal) +
      ((-(q * (((w + y : ℤ) : ℝ) - y)) : ℝ) : EReal) = _
    rw [hw, Int.cast_add, add_sub_cancel_right, Int.cast_zero, sub_zero]
  rw [hp]

theorem join_measurable_profileGap {L m : ℕ} (hm : 1 ≤ m * L) (μ : PtNorm 1)
    (t q : ℝ) (y : ℤ) :
    Measurable fun ω => |(layeredProfile L m q ω y).toReal -
      (corLinearExit 0 ((m * L : ℕ) : ℤ) q y ω).toReal| := by
  simp_rw [corLinearExit_eq_regFlat_add μ t q (m * L) hm]
  exact continuous_abs.measurable.comp ((measurable_layeredProfile L m q y).ereal_toReal.sub
    ((regFlat_measurable μ t q 0 (m * L : ℕ) y).add_const _).ereal_toReal)

theorem join_profileGap_le_of_minimizer {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    (μ : PtNorm 1) (t q : ℝ) (ω : Config 1) {j : ℤ}
    (π : (latticeGraph 1).Walk (vtx 0 0) (vtx ((m * L : ℕ) : ℤ) j))
    (hbot : ⊥ < regFlat μ t q 0 (m * L : ℕ) 0 ω)
    (htop : regFlat μ t q 0 (m * L : ℕ) 0 ω < ⊤)
    (hmin : reducedCost μ t q ω π = (regFlat μ t q 0 (m * L : ℕ) 0 ω).toReal)
    {a : ℝ} (ha : 0 ≤ a)
    (hrepair : layeredTime L 0 m ω 0 j ≤
      (passageTime ω (cutSite L 0 0) (cutSite L m j) : ℝ≥0∞) + ENNReal.ofReal a) :
    |(layeredProfile L m q ω 0).toReal - (corLinearExit 0 ((m * L : ℕ) : ℤ) q 0 ω).toReal| ≤ a := by
  have hN := one_le_mul_of_one_le_of_one_le hm hL
  let D := (↑(m * L) : ℝ) * (slopeCost μ t - q * t)
  have he : corLinearExit 0 ((m * L : ℕ) : ℤ) q 0 ω =
      (((walkCost ω π : ℝ) - q * j : ℝ) : EReal) := by
    rw [corLinearExit_eq_regFlat_add μ t q _ hN, ← EReal.coe_toReal htop.ne hbot.ne',
      ← EReal.coe_add, ← hmin]
    congr 1
    change (walkCost ω π : ℝ) - tangentLine μ t q (vtx ((m * L : ℕ) : ℤ) j - vtx 0 0) + D = _
    simp only [tangentLine, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, vtx,
      sub_zero, Int.cast_natCast, D]
    ring
  have hl := join_corLinearExit_le_layeredProfile (m := m) (zero_lt_one.trans_le hL) q ω 0
  have hu := join_layeredProfile_le_walk_add q ω 0 j ha π hrepair
  simp only [Int.cast_zero, sub_zero] at hu
  rw [he] at hl ⊢
  have ht := (layeredProfile_lt_top hL hm q ω 0).ne
  have hb : layeredProfile L m q ω 0 ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hl
  have hl' := EReal.toReal_le_toReal hl (EReal.coe_ne_bot _) ht
  have hu' := EReal.toReal_le_toReal hu hb (EReal.coe_ne_top _)
  simp only [EReal.toReal_coe] at hl' hu' ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hl')]
  linarith only [hu']

theorem join_profileGap_tail {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t : ℝ)
    {κ : ℝ} (hκ : 0 < κ) (hq : |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (hN : 2 ≤ m * L) (ht : |t| ≤ 5 / 4) {b : ℝ}
    (hb : b * scaleW μ (m * L : ℕ) t ≤ (3 / 4) * (m * L : ℕ))
    {a : ℝ} (ha : 0 ≤ a) (R S : ℝ≥0∞)
    (hhits :
      P {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx ((m * L : ℕ) : ℤ) j)),
        ((IsStripWalk 0 (m * L : ℕ) π ∧ (walkCost ω π : ℝ) -
          tangentLine μ t (deriv (slopeCost μ) t) (vtx ((m * L : ℕ) : ℤ) j) =
            (regFlat μ t (deriv (slopeCost μ) t) 0 (m * L : ℕ) 0 ω).toReal) ∨
          (2 ≤ m * L ∧ j = round ((↑(m * L) : ℝ) * t) ∧ IsStripWalk 0 (m * L : ℕ) π ∧
            ((walkCost ω π : ℝ≥0) : ℝ≥0∞) =
              stripTime 0 (m * L : ℕ) ω (vtx 0 0) (vtx ((m * L : ℕ) : ℤ) j)) ∨
          (j = round ((↑(m * L) : ℝ) * t) ∧ walkCost ω π =
            passageTime ω (vtx 0 0) (vtx ((m * L : ℕ) : ℤ) j))) ∧
          ∃ z ∈ π.support, (↑(m * L) : ℝ) ≤ z.1 ∧
            (z.1 : ℝ) ≤ min (2 * (↑(m * L) : ℝ)) (m * L : ℕ) ∧
            b * scaleW μ (m * L : ℕ) t < |lineOffset t 0 z|} ≤ R)
    (hrepair : ∀ j : Finset.Icc (-(2 * ((m * L : ℕ) : ℤ))) (2 * ((m * L : ℕ) : ℤ)),
      P {ω | (passageTime ω (cutSite L 0 0) (cutSite L m j) : ℝ≥0∞) + ENNReal.ofReal a <
        layeredTime L 0 m ω 0 j} ≤ S) (y : ℤ) :
    P {ω | a < |(layeredProfile L m (deriv (slopeCost μ) t) ω y).toReal -
      (corLinearExit 0 ((m * L : ℕ) : ℤ) (deriv (slopeCost μ) t) y ω).toReal|} ≤
      R + ((4 * (m * L) + 1 : ℕ) : ℝ≥0∞) * S := by
  classical
  let N := m * L
  let q := deriv (slopeCost μ) t
  let I := Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))
  let E (j : I) := {ω | (passageTime ω (cutSite L 0 0) (cutSite L m j) : ℝ≥0∞) +
    ENNReal.ofReal a < layeredTime L 0 m ω 0 j}
  let H := {ω : Config 1 | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
    IsStripWalk 0 N π ∧ reducedCost μ t q ω π = (regFlat μ t q 0 N 0 ω).toReal ∧
      b * scaleW μ N t < |lineOffset t 0 (vtx N j)|}
  have hzero (j : ℤ) : vtx (N : ℤ) j - vtx 0 0 = vtx N j := by
    ext1
    · exact sub_zero _
    · funext i
      exact sub_zero _
  have hH : P H ≤ R := by
    refine (measure_mono ?_).trans hhits
    rintro ω ⟨j, π, hπ, hmin, hj⟩
    refine ⟨j, π, Or.inl ⟨hπ, ?_⟩, vtx N j, π.end_mem_support, ?_, ?_, hj⟩
    · rwa [reducedCost, hzero] at hmin
    · change (N : ℝ) ≤ ((N : ℤ) : ℝ)
      rw [Int.cast_natCast]
    · change ((N : ℤ) : ℝ) ≤ min (2 * (N : ℝ)) (N : ℝ)
      rw [Int.cast_natCast]
      exact le_min (by linarith only [Nat.cast_nonneg (α := ℝ) N]) le_rfl
  have hE : P (⋃ j : I, E j) ≤ (I.card : ℝ≥0∞) * S := by
    refine (measure_iUnion_le E).trans ?_
    have hsum := tsum_le_tsum (fun j : I => hrepair j)
    simpa only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      using hsum
  have hcard : I.card = 4 * N + 1 := by
    have hh := Int.card_Icc_of_le (a := -(2 * (N : ℤ))) (b := 2 * (N : ℤ)) (by omega)
    change (Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))).card = _
    omega
  have hA := rough_regFlat_ae_attained F hU P hP μ hμ t q κ hκ hq N hN 0
  have htail0 : P {ω | a < |(layeredProfile L m q ω 0).toReal -
      (corLinearExit 0 (N : ℤ) q 0 ω).toReal|} ≤ R + ((4 * N + 1 : ℕ) : ℝ≥0∞) * S := by
    refine (measure_mono_ae ?_).trans ((measure_union_le H (⋃ j, E j)).trans ?_)
    · filter_upwards [hA] with ω ⟨hbot, htop, j, π, hπ, hmin⟩ hbad
      by_cases hbad' : ω ∈ H
      · exact Or.inl hbad'
      have hj' : |lineOffset t 0 (vtx N j)| ≤ b * scaleW μ N t :=
        le_of_not_gt fun h => hbad' ⟨j, π, hπ, hmin, h⟩
      have hh := abs_add_le ((j : ℝ) - t * N) (t * N)
      rw [sub_add_cancel, abs_mul t, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at hh
      have hj'' : |(j : ℝ) - t * N| ≤ (3 / 4) * (N : ℝ) := by
        simpa only [lineOffset, vtx, sub_zero, Int.cast_natCast] using hj'.trans hb
      have hjoin : |(j : ℝ)| ≤ 2 * (N : ℝ) := by
        linarith only [hh, hj'', mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) N)]
      obtain ⟨hjlo, hjhi⟩ := abs_le.mp hjoin
      have hjI : j ∈ I := Finset.mem_Icc.mpr ⟨by exact_mod_cast hjlo, by exact_mod_cast hjhi⟩
      let z : I := ⟨j, hjI⟩
      apply Or.inr
      refine mem_iUnion.mpr ⟨z, ?_⟩
      change (passageTime ω (cutSite L 0 0) (cutSite L m j) : ℝ≥0∞) + ENNReal.ofReal a <
        layeredTime L 0 m ω 0 j
      exact lt_of_not_ge fun h => (not_lt_of_ge
        (join_profileGap_le_of_minimizer hL hm μ t q ω π hbot htop hmin ha h)) hbad
    · rw [← hcard]
      exact add_le_add hH hE
  let T := translate (vtx 0 y)
  have hT : MeasurePreserving T P P := IsIIDWeights.measurePreserving_translate hP _
  have he : {ω | a < |(layeredProfile L m q ω y).toReal -
      (corLinearExit 0 (N : ℤ) q y ω).toReal|} =
      T ⁻¹' {ω | a < |(layeredProfile L m q ω 0).toReal -
        (corLinearExit 0 (N : ℤ) q 0 ω).toReal|} := by
    ext ω
    change (a < _) ↔ a < |(layeredProfile L m q (T ω) 0).toReal -
      (corLinearExit 0 (N : ℤ) q 0 (T ω)).toReal|
    rw [join_profileGap_translate hL q y ω]
  rw [he]
  exact (hT.measure_preimage_le _).trans htail0

end FPPCurvature
