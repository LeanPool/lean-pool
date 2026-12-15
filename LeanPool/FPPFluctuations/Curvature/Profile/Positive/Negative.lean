/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.RegMean.Tail
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! The negative-part moments of an attained strip minimum from d:many (pl:2406). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

private theorem positive_reducedCost_eq (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
    (n : ℕ) (y : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx n y)) :
    reducedCost μ t b ω π = (walkCost ω π : ℝ) - regLinear μ t b (vtx 0 0) (vtx n y) := by
  rw [regLinear_vtx]
  simp only [reducedCost, tangentLine, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, vtx,
    Int.cast_natCast, Int.cast_zero, sub_zero]
  ring

/-- At the origin, the one-window bound controls the negative part at the crossing scale. -/
theorem positive_origin_negative_moments (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hmany : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 1 ≤ s → ∀ v : ℝ, 1 ≤ v →
        P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
            x.1 = 0 ∧ (0 : ℝ) ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ 0 + scaleW μ s t ∧ y.1 = 0 + s ∧
            reducedCost μ t (deriv (slopeCost μ) t) ω π <
              c * |lineOffset t 0 (y - x)| / scaleR μ s t - C * v * scaleR μ s t} ≤
          ENNReal.ofReal (C * Real.exp (-(c * v))))
    (hatt : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      ∀ᵐ ω ∂P, ∃ y : ℤ, regFlat μ t (deriv (slopeCost μ) t) 0 s 0 ω =
        regStripCost μ t (deriv (slopeCost μ) t) 0 s 0 y ω) :
    ∀ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      (∫⁻ ω, ENNReal.ofReal
        ((max 0 (-(regFlat μ t (deriv (slopeCost μ) t) 0 s 0 ω).toReal)) ^ k) ∂P) ≤
        ENNReal.ofReal (B * scaleR μ s t ^ k) := by
  intro k
  obtain ⟨B, hB, hmoment⟩ := regMean_exists_lintegral_pow_le C c hC hc 1 k
  refine ⟨B * C ^ k, by positivity, ?_⟩
  intro t ht n hn
  have hn₁ : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans_le hn₁
  let b := deriv (slopeCost μ) t
  let q := scaleR μ n t
  have hq : 0 < q := (Provider.scaleR_spec μ hnR t).1
  let X (ω : Config 1) := (regFlat μ t b 0 n 0 ω).toReal
  let V (ω : Config 1) := max 0 (-(X ω))
  have hmV : Measurable V := measurable_const.max (regFlat_measurable μ t b 0 n 0).ereal_toReal.neg
  have htV (j : ℕ) : P {ω | (C * q) * ((j : ℝ) + 1) ^ 1 < V ω} ≤
      ENNReal.ofReal (C * Real.exp (-c * j)) := by
    let u : ℝ := j + 1
    have hu : 1 ≤ u := le_add_of_nonneg_left (Nat.cast_nonneg j)
    refine (measure_mono_ae ?_).trans ((hmany t ht n hn₁ u hu).trans ?_)
    · have hpaths := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F hW.2 P hP
      filter_upwards [hatt t ht n hn, hpaths] with ω hω hgeo hcut
      have hn₀ := Int.natCast_nonneg n
      have hnI : 2 ≤ |(n : ℤ) - 0| := by
        rw [sub_zero, abs_of_nonneg hn₀]
        exact_mod_cast hn
      obtain ⟨y, hy⟩ := hω
      obtain ⟨π, _, _, hπ⟩ := hgeo 0 n (by exact_mod_cast hn) (vtx 0 0) (vtx n y)
        ⟨le_rfl, hn₀⟩ ⟨hn₀, le_rfl⟩
      have hx : X ω = reducedCost μ t b ω π := by
        dsimp only [X]
        rw [hy, regStripCost_eq_coe μ t b hnI 0 y ω, min_eq_left hn₀, max_eq_right hn₀,
          ← hπ, ENNReal.coe_toReal, regForwardCharge, ite_eq_left hn₀, EReal.toReal_coe,
          positive_reducedCost_eq]
      change (C * q) * u ^ 1 < max 0 (-(X ω)) at hcut
      rw [pow_one, mul_right_comm] at hcut
      have hxlt := (lt_max_iff.mp hcut).resolve_left (not_lt.mpr (by positivity))
      refine ⟨vtx 0 0, vtx n y, π, rfl, by norm_num [vtx], ?_, by simp only [zero_add]; rfl, ?_⟩
      · simpa only [vtx, Int.cast_zero, zero_add] using (scaleW_pos μ hnR t).le
      · rw [← hx]
        have hgain := div_nonneg (mul_nonneg hc.le
          (abs_nonneg (lineOffset t 0 (vtx n y - vtx 0 0)))) hq.le
        linarith only [hxlt, hgain]
    · apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
      dsimp [u]
      linarith only [hc]
  exact (hmoment P hmV (fun _ => le_max_left _ _) (C * q) (by positivity) htV).trans_eq
    (by rw [mul_pow, mul_assoc])

end FPPCurvature
