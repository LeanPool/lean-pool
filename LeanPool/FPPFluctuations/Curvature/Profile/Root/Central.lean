/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Profile.Root.Minimizers
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Geometry
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.Order.Round

/-! Upper-tail bounds from the rounded central crossing and width-one competitors. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

open CurvatureVariance.Infra.FPP

theorem profileRoot_abs_deriv_le (μ : PtNorm 1) (t : ℝ) :
    |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) := by
  have hLip : LipschitzWith (μ.val (pt2 0 1)).toNNReal (slopeCost μ) := by
    apply LipschitzWith.of_dist_le'
    intro x y
    simpa only [Real.dist_eq] using abs_slopeCost_sub_le μ x y
  simpa only [Real.norm_eq_abs, Real.coe_toNNReal _ (apply_nonneg μ.val _)] using
    norm_deriv_le_of_lipschitz (x₀ := t) hLip

/-- A common upper bound for the reduced costs of the three types of minimizer. -/
theorem exists_measure_profileRoot_total_fail
    (h_profile_compact_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ),
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
          v * scaleR μ s t <
            |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ D c C θ : ℝ, 0 < D ∧ 0 < c ∧ 0 < C ∧ 0 < θ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N → ∀ b : ℝ, 1 ≤ b →
        P {ω | ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω ∧
          ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
            IsProfileRootMinimizer μ t N ω π ∧
            D * b * scaleR μ N t < reducedCost μ t (deriv (slopeCost μ) t) ω π} ≤
          ENNReal.ofReal (C * Real.exp (-(c * b ^ θ))) := by
  obtain ⟨q, hq, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨cK, CK, θK, hcK, hCK, hθK, hcompact⟩ :=
    h_profile_compact_of_useful F hU P hP μ hμ (1 / q ^ 2)
  obtain ⟨A, cA, hA, hcA, hpres⟩ := measure_walkCost_gt_le F hU.exp_moment
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg μ.val _
  let L := |slopeCost μ 0| + (9 / 2) * V
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) hV)
  let D := max 1 ((3 * A + 1 + L) / q)
  have hD : 1 ≤ D := le_max_left _ _
  have hAD : 3 * A + 1 + L ≤ D * q := (div_le_iff₀ hq).mp (le_max_right _ _)
  let c := min cK cA
  let θ := min θK 1
  refine ⟨D, c, CK + 2 * A, θ, zero_lt_one.trans_le hD, lt_min hcK hcA,
    by positivity, lt_min hθK zero_lt_one, ?_⟩
  intro t ht N hN b hb
  let Q := scaleR μ N t
  let p := deriv (slopeCost μ) t
  let j₀ := round ((N : ℝ) * t)
  let x := vtx 0 0
  let y := vtx N j₀
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hqQ : q ≤ Q := (le_mul_of_one_le_right hq.le
    (Real.one_le_rpow hn (by norm_num))).trans (hgrowth t ht 1 N le_rfl hn).2.2
  have hQ : 0 < Q := hq.trans_le hqQ
  have hround := profileRoot_round_offset t N
  have hE (v d : ℝ) (hd : c ≤ d) (hv : b ^ θ ≤ v) :
      Real.exp (-(d * v)) ≤ Real.exp (-(c * b ^ θ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul hd hv (by positivity) ((lt_min hcK hcA).le.trans
      hd)))
  by_cases hN₂ : 2 ≤ N
  · have hrad : 1 ≤ (1 / q ^ 2) * scaleW μ N t := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hq), one_mul]
      exact pow_le_pow_left₀ hq.le hqQ 2
    refine (measure_mono (t := {ω | ∃ x' y' : Vertex 1, x'.1 = 0 ∧ y'.1 = 0 + N ∧
          |lineOffset t 0 x'| ≤ (1 / q ^ 2) * scaleW μ N t ∧
          |lineOffset t 0 y'| ≤ (1 / q ^ 2) * scaleW μ N t ∧ b * Q <
            |(stripTime x'.1 y'.1 ω x' y').toReal - tangentLine μ t p (y' - x')| +
            |(passageTime ω x' y' : ℝ) - tangentLine μ t p (y' - x')|}) ?_).trans
      ((hcompact t ht N hN₂ 0 0 b hb).trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro ω ⟨hbot, j, π, hmin, hcost⟩
      refine ⟨x, y, rfl, by simp [vtx, y], ?_, hround.trans
        ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans hrad), ?_⟩
      · have hx : lineOffset t 0 x = 0 := by simp [x, lineOffset, vtx]
        simpa only [hx, abs_zero] using zero_le_one.trans hrad
      have hbudget : b * Q ≤ D * b * Q :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith) hD) hQ.le
      have hpre := hbudget.trans_lt hcost
      have hstrip : stripTime 0 N ω x y < ⊤ :=
        stripTime_lt_top (by omega) ω ⟨le_rfl, Int.natCast_nonneg N⟩
          ⟨Int.natCast_nonneg N, le_rfl⟩
      rcases hmin with ⟨_, hmin⟩ | ⟨_, rfl, _, hmin⟩ | ⟨rfl, hmin⟩
      · have h := iInf_le (fun j => regStripCost μ t p 0 N 0 j ω) j₀
        have hfinite : regStripCost μ t p 0 N 0 j₀ ω =
            (((stripTime 0 N ω x y).toReal - tangentLine μ t p (y - x) : ℝ) : EReal) := by
          rw [profileRoot_regStripCost_eq, EReal.coe_sub]
          exact congrArg (fun q' : EReal => q' - (tangentLine μ t p (y - x) : EReal))
            (EReal.coe_ennreal_toReal hstrip.ne).symm
        rw [hfinite] at h
        have hle := EReal.toReal_le_toReal h hbot.ne' (EReal.coe_ne_top _)
        rw [EReal.toReal_coe] at hle
        change (regFlat μ t p 0 N 0 ω).toReal ≤ _ at hle
        rw [← hmin] at hle
        change b * Q < (walkCost ω π : ℝ) - tangentLine μ t p (vtx N j - vtx 0 0) at hpre
        have hj : vtx N j - vtx 0 0 = vtx N j := by rw [profileRoot_vtx_origin, sub_zero]
        rw [hj] at hpre
        exact ((hpre.trans_le hle).trans_le (le_abs_self _)).trans_le
          (le_add_of_nonneg_right (abs_nonneg _))
      · have he := congrArg ENNReal.toReal hmin
        rw [ENNReal.coe_toReal] at he
        change b * Q < (walkCost ω π : ℝ) - tangentLine μ t p (y - x) at hpre
        rw [he] at hpre
        exact (hpre.trans_le (le_abs_self _)).trans_le (le_add_of_nonneg_right (abs_nonneg _))
      · change b * Q < (walkCost ω π : ℝ) - tangentLine μ t p (y - x) at hpre
        rw [hmin] at hpre
        exact (hpre.trans_le (le_abs_self _)).trans_le (le_add_of_nonneg_left (abs_nonneg _))
    · exact (mul_le_mul_of_nonneg_left
        (hE _ cK (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le hb (min_le_left _ _)))
        hCK.le).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  · have hN₁ : N = 1 := by omega
    subst N
    obtain ⟨ρ, hρ, htrail, hlen⟩ := profileRoot_exists_unit_walk
    obtain ⟨σ, hpath, hslen⟩ := exists_isPath_length_eq_l1Dist x y
    have hj₀ : |(j₀ : ℝ)| ≤ 2 := by
      have hh := abs_add_le ((j₀ : ℝ) - t) t
      have hr : |(j₀ : ℝ) - t| ≤ 1 / 2 := by simpa [j₀, lineOffset, vtx] using hround
      rw [sub_add_cancel] at hh
      linarith only [hh, hr, ht]
    have hjz : |j₀| ≤ 2 := by exact_mod_cast hj₀
    have hslen' : σ.length ≤ 3 := by
      rw [hslen]
      apply Int.ofNat_le.mp
      rw [l1Dist_eq]
      simp [x, y, vtx]
      omega
    let U := {ω | A * ρ.length + b < (walkCost ω ρ : ℝ)}
    let E := {ω | A * σ.length + b < (walkCost ω σ : ℝ)}
    refine (measure_mono (t := U ∪ E) ?_).trans ((measure_union_le _ _).trans ?_)
    · rintro ω ⟨hbot, j, π, hmin, hcost⟩
      by_contra hout
      have hu : (walkCost ω ρ : ℝ) ≤ A * ρ.length + b :=
        le_of_not_gt (fun h => hout (Or.inl h))
      have he : (walkCost ω σ : ℝ) ≤ A * σ.length + b :=
        le_of_not_gt (fun h => hout (Or.inr h))
      have hcharge (k : ℤ) (hk : |(k : ℝ)| ≤ 2) :
          -tangentLine μ t p (vtx 1 k - vtx 0 0) ≤ L := by
        have h := profileRoot_abs_unit_charge_le μ t ht
        have h₀ := neg_le_abs (tangentLine μ t p (vtx 1 0 - vtx 0 0))
        have h₁ := neg_le_abs (p * (k : ℝ))
        rw [abs_mul] at h₁
        have hp : |p| ≤ V := profileRoot_abs_deriv_le μ t
        have hm := mul_le_mul hp hk (abs_nonneg _) hV
        have hid : tangentLine μ t p (vtx 1 k - vtx 0 0) =
            tangentLine μ t p (vtx 1 0 - vtx 0 0) + p * (k : ℝ) := by
          simp only [tangentLine, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_zero,
            sub_self, Int.cast_one, Int.cast_zero, mul_one, zero_sub]
          ring
        dsimp [L, V] at *
        rw [hid]
        linarith only [h, h₀, h₁, hm]
      have hbudget : 3 * A + b + L ≤ D * b * Q := by
        have h := mul_le_mul_of_nonneg_right
          (hAD.trans (mul_le_mul_of_nonneg_left hqQ (by linarith))) (show 0 ≤ b by linarith)
        have h' := mul_nonneg (show 0 ≤ 3 * A + L by positivity) (sub_nonneg.mpr hb)
        nlinarith only [h, h']
      apply (not_lt_of_ge ?_) hcost
      rcases hmin with ⟨_, hmin⟩ | ⟨hhh, _, _, _⟩ | ⟨rfl, hmin⟩
      · have h := profileRoot_regFlat_le_walk μ t p 1 0 ω ρ hρ
        have h' := EReal.toReal_le_toReal h hbot.ne' (EReal.coe_ne_top _)
        rw [EReal.toReal_coe, ← hmin] at h'
        change reducedCost μ t p ω π ≤ _
        have hh : vtx 1 j - vtx 0 0 = vtx 1 j := by rw [profileRoot_vtx_origin, sub_zero]
        unfold reducedCost
        change (walkCost ω π : ℝ) - tangentLine μ t p (vtx 1 j - vtx 0 0) ≤ _
        rw [hh]
        rw [hlen, Nat.cast_one, mul_one] at hu
        have hc := hcharge 0 (by norm_num)
        rw [reducedCost] at h'
        change (walkCost ω π : ℝ) - tangentLine μ t p (vtx 1 j) ≤
          (walkCost ω ρ : ℝ) - tangentLine μ t p (vtx 1 0 - vtx 0 0) at h'
        change (walkCost ω π : ℝ) - tangentLine μ t p (vtx 1 j) ≤ D * b * Q
        linarith only [h', hu, hc, hbudget, hA]
      · omega
      · have hraw : (walkCost ω π : ℝ) ≤ walkCost ω σ := by
          rw [hmin]
          have hxy : y = vtx 1 (round ((1 : ℝ) * t)) := by simp [y, j₀]
          have h := passageTime_le_walkCost ω σ
          rw (occs := .pos [1]) [hxy] at h
          exact_mod_cast h
        have hlenR : (σ.length : ℝ) ≤ 3 := by exact_mod_cast hslen'
        have hh := mul_le_mul_of_nonneg_left hlenR hA.le
        have hc := hcharge j₀ hj₀
        have hred : reducedCost μ t p ω π =
            (walkCost ω π : ℝ) - tangentLine μ t p (vtx 1 j₀ - vtx 0 0) := by
          simp only [reducedCost, j₀, Nat.cast_one, Int.natCast_one]
        rw [hred]
        linarith only [hc, hbudget, hraw, he, hh]
    · have hB : b ^ θ ≤ b :=
        (Real.rpow_le_rpow_of_exponent_le hb (min_le_right _ _)).trans_eq (Real.rpow_one _)
      have hd (n : ℕ) : Real.exp (-(cA * ((n : ℝ) + b))) ≤ Real.exp (-(c * b ^ θ)) :=
        hE _ _ (min_le_right _ _) (hB.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
      have htρ := (hpres P hP ρ htrail b (by linarith)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hd ρ.length) hA.le))
      have htσ := (hpres P hP σ hpath.isTrail b (by linarith)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hd σ.length) hA.le))
      refine (add_le_add htρ htσ).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        rw [← add_mul, ← two_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCK.le) (Real.exp_nonneg _))

end FPPCurvature
