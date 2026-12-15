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
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Geometry
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Algebra.Order.Round

/-! Fluctuations of the tilted strip minimum (pl:2520–2526). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- A stretched-exponential tail at the origin for the reduced tilted minimum. -/
theorem profile_flat_of_useful_of_inputs
    (h_many_reducedCost_lower_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 1 ≤ s → ∀ a : ℤ, ∀ h : ℝ,
      (∀ k : ℝ, 1 ≤ k → k ≤ s →
        P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
            x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + scaleW μ s t ∧ y.1 = a + s ∧
            reducedCost μ t (deriv (slopeCost μ) t) ω π <
              c * |lineOffset t 0 (y - x)| / scaleR μ (s / k) t - C * k * scaleR μ (s / k) t} ≤
          ENNReal.ofReal (C * Real.exp (-(c * k)))) ∧
      (∀ v : ℝ, 1 ≤ v →
        P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
            x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + scaleW μ s t ∧ y.1 = a + s ∧
            reducedCost μ t (deriv (slopeCost μ) t) ω π <
              c * |lineOffset t 0 (y - x)| / scaleR μ s t - C * v * scaleR μ s t} ≤
          ENNReal.ofReal (C * Real.exp (-(c * v)))))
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
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      ∀ B : ℝ, 1 ≤ B →
      P {ω | B * scaleR μ N t < |(regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))) := by
  obtain ⟨cM, CM, hcM, hCM, hmany⟩ :=
    h_many_reducedCost_lower_of_useful F hU P hP μ hμ
  obtain ⟨q, hq, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  have hQ (t : ℝ) (ht : |t| ≤ 5 / 4) (N : ℕ) (hN : 1 ≤ N) : q ≤ scaleR μ N t := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact (le_mul_of_one_le_right hq.le (Real.one_le_rpow hn (by norm_num))).trans
      (hgrowth t ht 1 N le_rfl hn).2.2
  obtain ⟨cK, CK, θK, hcK, hCK, hθK, hcompact⟩ :=
    h_profile_compact_of_useful F hU P hP μ hμ (1 / q ^ 2)
  obtain ⟨A, cA, hA, hcA, hpres⟩ := measure_walkCost_gt_le F hU.exp_moment
  let L := |slopeCost μ 0| + (5 / 2) * μ.1 (pt2 0 1)
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (apply_nonneg μ.1 _))
  let D := max (max 1 CM) ((A + 1 + L) / q)
  have hD : 1 ≤ D := (le_max_left 1 CM).trans (le_max_left _ _)
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hMD : CM ≤ D := (le_max_right 1 CM).trans (le_max_left _ _)
  have hAD : A + 1 + L ≤ D * q := (div_le_iff₀ hq).mp (le_max_right _ _)
  let θ := min 1 θK
  let d := min (min cM cK) cA
  have hθ : 0 < θ := lt_min zero_lt_one hθK
  have hd : 0 < d := lt_min (lt_min hcM hcK) hcA
  let C₀ := CM + CK + A
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hvPow (v : ℝ) (hv : 1 ≤ v) : v ^ θ ≤ v :=
    (Real.rpow_le_rpow_of_exponent_le hv (min_le_left _ _)).trans_eq (Real.rpow_one _)
  have hcompare (v e s : ℝ) (hv : 1 ≤ v) (he : d ≤ e) (hs : v ^ θ ≤ s) :
      Real.exp (-(e * s)) ≤ Real.exp (-(d * v ^ θ)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul he hs (Real.rpow_nonneg (by linarith) _) (hd.le.trans he))
  have htail (t : ℝ) (ht : |t| ≤ 5 / 4) (N : ℕ) (hN : 1 ≤ N) (v : ℝ) (hv : 1 ≤ v) :
      P {ω | D * v * scaleR μ N t < |(regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal|} ≤
        ENNReal.ofReal (C₀ * Real.exp (-(d * v ^ θ))) := by
    let Q := scaleR μ N t
    let p := deriv (slopeCost μ) t
    let E := {ω : Config 1 | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
      x.1 = 0 ∧ (0 : ℝ) ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ 0 + scaleW μ N t ∧ y.1 = 0 + N ∧
        reducedCost μ t p ω π <
          cM * |lineOffset t 0 (y - x)| / Q - CM * v * Q}
    have hqQ : q ≤ Q := hQ t ht N hN
    have hQpos : 0 < Q := hq.trans_le hqQ
    have hW : 0 ≤ scaleW μ N t := sq_nonneg Q
    have hE : P E ≤ ENNReal.ofReal (CM * Real.exp (-(d * v ^ θ))) :=
      ((hmany t ht N hN 0 0).2 v hv).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hcompare v cM v hv
          ((min_le_left _ _).trans (min_le_left _ _)) (hvPow v hv)) hCM.le))
    have hlo (ω : Config 1) (hω : ω ∉ E) :
        ((-(D * v * Q) : ℝ) : EReal) ≤ regFlat μ t p 0 N 0 ω := by
      apply profileRoot_le_regFlat
      intro j π _hπ
      have hh := le_of_not_gt (fun h => hω ⟨vtx 0 0, vtx N j, π, rfl, by simp [vtx],
        by simpa only [vtx, Int.cast_zero, zero_add] using hW, by simp [vtx], h⟩)
      have hh' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMD (by linarith : 0 ≤ v)) hQpos.le
      exact (show -(D * v * Q) ≤ _ from by
        linarith only [hh', div_nonneg (mul_nonneg hcM.le (abs_nonneg
          (lineOffset t 0 (vtx N j - vtx 0 0)))) hQpos.le]).trans hh
    have hfinish (U : Set (Config 1)) (hU' : P U ≤
        ENNReal.ofReal ((CK + A) * Real.exp (-(d * v ^ θ))))
        (hhi : ∀ ω ∉ U, regFlat μ t p 0 N 0 ω ≤ ((D * v * Q : ℝ) : EReal)) :
        P {ω | D * v * Q < |(regFlat μ t p 0 N 0 ω).toReal|} ≤
          ENNReal.ofReal (C₀ * Real.exp (-(d * v ^ θ))) := by
      refine (measure_mono (t := E ∪ U) ?_).trans ((measure_union_le _ _).trans ?_)
      · intro ω hω
        by_contra hout
        have hlow := hlo ω (fun h => hout (Or.inl h))
        have hupp := hhi ω (fun h => hout (Or.inr h))
        have hl := EReal.toReal_le_toReal hlow (EReal.coe_ne_bot _)
          (hupp.trans_lt (EReal.coe_lt_top _)).ne
        have hu := EReal.toReal_le_toReal hupp
          ((EReal.bot_lt_coe _).trans_le hlow).ne' (EReal.coe_ne_top _)
        exact (not_lt_of_ge (abs_le.mpr ⟨by simpa only [EReal.toReal_coe] using hl,
          by simpa only [EReal.toReal_coe] using hu⟩)) hω
      · refine (add_le_add hE hU').trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        dsimp [C₀]
        ring_nf
        rfl
    by_cases hN₂ : 2 ≤ N
    · let j := round ((N : ℝ) * t)
      let x := vtx 0 0
      let y := vtx N j
      let U := {ω : Config 1 | ∃ x' y' : Vertex 1, x'.1 = 0 ∧ y'.1 = 0 + N ∧
        |lineOffset t 0 x'| ≤ (1 / q ^ 2) * scaleW μ N t ∧
        |lineOffset t 0 y'| ≤ (1 / q ^ 2) * scaleW μ N t ∧ v * Q <
          |(stripTime x'.1 y'.1 ω x' y').toReal - tangentLine μ t p (y' - x')| +
          |(passageTime ω x' y' : ℝ) - tangentLine μ t p (y' - x')|}
      apply hfinish U
      · refine (hcompact t ht N hN₂ 0 0 v hv).trans (ENNReal.ofReal_le_ofReal ?_)
        exact (mul_le_mul_of_nonneg_left (hcompare v cK (v ^ θK) hv
          ((min_le_left _ _).trans (min_le_right _ _))
          (Real.rpow_le_rpow_of_exponent_le hv (min_le_right _ _))) hCK.le).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA.le) (Real.exp_nonneg _))
      · intro ω hω
        have hrad : 1 ≤ (1 / q ^ 2) * scaleW μ N t := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hq), one_mul]
          exact pow_le_pow_left₀ hq.le hqQ 2
        have hh : ¬ v * Q <
            |(stripTime 0 N ω x y).toReal - tangentLine μ t p (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t p (y - x)| := by
          intro h
          apply hω
          refine ⟨x, y, rfl, by simp [y, vtx], ?_, ?_, h⟩
          · have hx : lineOffset t 0 x = 0 := by simp [x, lineOffset, vtx]
            simpa only [hx, abs_zero] using zero_le_one.trans hrad
          · exact (profileRoot_round_offset t N).trans ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans hrad)
        have hfin : stripTime 0 N ω x y < ⊤ :=
          stripTime_lt_top (by omega) ω ⟨le_rfl, Int.natCast_nonneg N⟩
            ⟨Int.natCast_nonneg N, le_rfl⟩
        refine (iInf_le (fun j => regStripCost μ t p 0 N 0 j ω) j).trans ?_
        rw [profileRoot_regStripCost_eq, ← EReal.coe_ennreal_toReal hfin.ne,
          ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hcost := le_abs_self ((stripTime 0 N ω x y).toReal - tangentLine μ t p (y - x))
        have hscale := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by linarith : 0 ≤ v) hD) hQpos.le
        linarith only [hcost, le_of_not_gt hh, abs_nonneg ((passageTime ω x y : ℝ) -
          tangentLine μ t p (y - x)), hscale]
    · have hN₁ : N = 1 := by omega
      obtain ⟨π, hπ, htrail, hlen⟩ := profileRoot_exists_unit_walk
      let U := {ω : Config 1 | A * π.length + v < (walkCost ω π : ℝ)}
      apply hfinish U
      · refine (hpres P hP π htrail v (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hs : v ^ θ ≤ (π.length : ℝ) + v :=
          (hvPow v hv).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
        exact (mul_le_mul_of_nonneg_left (hcompare v cA _ hv (min_le_right _ _) hs) hA.le).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCK.le) (Real.exp_nonneg _))
      · intro ω hω
        subst N
        refine (profileRoot_regFlat_le_walk μ t p 1 0 ω π hπ).trans (EReal.coe_le_coe ?_)
        have hbound : (walkCost ω π : ℝ) ≤ A + v := by
          simpa only [hlen, Nat.cast_one, mul_one] using (le_of_not_gt hω : (walkCost ω π : ℝ) ≤
            A * π.length + v)
        have hcharge : -tangentLine μ t p (vtx 1 0 - vtx 0 0) ≤ L :=
          (neg_le_abs _).trans (profileRoot_abs_unit_charge_le μ t ht)
        have hbudget := mul_le_mul_of_nonneg_right
          (hAD.trans (mul_le_mul_of_nonneg_left hqQ hDpos.le)) (show 0 ≤ v by linarith)
        have hextra := mul_nonneg (add_nonneg hA.le hL) (sub_nonneg.mpr hv)
        change (walkCost ω π : ℝ) - tangentLine μ t p (vtx 1 0 - vtx 0 0) ≤ _
        nlinarith only [hbound, hcharge, hbudget, hextra]
  let c := d / D ^ θ
  let C := max C₀ (Real.exp d)
  have hc : 0 < c := div_pos hd (Real.rpow_pos_of_pos hDpos _)
  refine ⟨c, C, θ, hc, hC₀.trans_le (le_max_left _ _), hθ, fun t ht N hN B hB => ?_⟩
  by_cases hBD : D ≤ B
  · have hv : 1 ≤ B / D := (le_div_iff₀ hDpos).2 (by simpa only [one_mul] using hBD)
    have hmul : D * (B / D) = B := by rw [mul_comm, div_mul_cancel₀ _ hDpos.ne']
    have hh := htail t ht N hN (B / D) hv
    rw [hmul] at hh
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have heq : d * (B / D) ^ θ = c * B ^ θ := by
      rw [Real.div_rpow (by linarith : 0 ≤ B) hDpos.le]
      dsimp [c]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  · refine (prob_le_one (μ := P)).trans ?_
    have hb : c * B ^ θ ≤ d := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hDpos _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (le_of_not_ge hBD) hθ.le)
        hd.le
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = Real.exp d * Real.exp (-d) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ C * Real.exp (-(c * B ^ θ)) :=
        mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (neg_le_neg hb))
          (Real.exp_nonneg _) ((Real.exp_pos _).le.trans (le_max_right _ _))

end FPPCurvature
