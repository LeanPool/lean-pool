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
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.IntCaps.Edge
import LeanPool.FPPFluctuations.Lattice.ScScale.Decay
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Linarith

/-!
# Simultaneous free connections to an intrinsic cap

The two directions share the same chart, depth cutoff, and tail constant.
The normalized cost uses the symmetric secant of the actual physical width.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

/-- The intrinsic cap estimate conditional on the published intrinsic pair tail. -/
theorem int_free_connect_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_int_pair_tail :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
          ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w →
            envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤ q ^ 2 →
          ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
          ∀ v : ℝ, 1 ≤ v →
            P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
                Real.sqrt (|(j - t * m) / w|)) <
              |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
                m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
        ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
        0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t
          ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          let b := symmSecant μ t (w / n)
          P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
            |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
            (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
              C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  intro K hK
  have hK₀ := zero_lt_one.trans_le hK
  have hρ : (0 : ℝ) < 1 / 10 := by norm_num
  have hρ' : (1 / 10 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨D, hD, hpair⟩ := h_int_pair_tail F hexp hatom P hP μ hμ K hK
  obtain ⟨c, _, hc, _, hQlow⟩ := envelopeB_bounds μ hρ hρ'.le
  obtain ⟨L, hL, hthreshold⟩ := scCell_edge_threshold μ hρ hρ' (div_pos hc hK₀)
    (show 0 < 2 * D by positivity)
  obtain ⟨C, hC, hsum⟩ := scCell_sum_thresholds hρ hL
  have hC₀ := zero_lt_one.trans_le hC
  have hS := h_strictConvex F hexp hatom P hP μ hμ
  obtain ⟨s₀, _, hwidth⟩ := envelopeB_le_mul_sqrt μ hS hρ hρ' (inv_pos.mpr hK₀)
  let θ : ℝ := 1 / 32
  have hθ : 0 < θ := by norm_num [θ]
  have hθ' : θ ≤ 1 / 8 := by norm_num [θ]
  refine ⟨2 * C, θ, by positivity, hθ, le_rfl, ?_⟩
  intro a ha ha₁
  obtain ⟨N, hN⟩ := exists_nat_ge (max s₀ (32 / a))
  refine ⟨max 1 N, le_max_left .., ?_⟩
  intro t ht n hn q w hq hw hR hqu hql heq x v hv b
  have hn₁ : 1 ≤ n := (le_max_left ..).trans hn
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hn₀ := zero_lt_one.trans_le hnR
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
  have hphys : 32 ≤ (n : ℝ) * a := by
    have hh := (div_le_iff₀ ha).1 ((le_max_right s₀ (32 / a)).trans (hN.trans hNn))
    linarith only [hh]
  have ht₄ := ht.trans (by norm_num : (1 : ℝ) ≤ 4)
  have hB := (hwidth n ((le_max_left s₀ (32 / a)).trans (hN.trans hNn)) t ht₄).2
  have hq' : q ≤ Real.sqrt n := calc
    _ ≤ K * envelopeB μ (1 / 10) 1 n t := hqu
    _ ≤ K * (K⁻¹ * Real.sqrt n) := mul_le_mul_of_nonneg_left hB hK₀.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hK₀.ne', one_mul]
  have hwq := (int_width_bounds μ hn₀ hw t hR heq).2.1.trans
    (int_width_bounds μ hn₀ hw t hR heq).2.2
  have hwn : w ≤ (n : ℝ) := hwq.trans ((pow_le_pow_left₀ hq.le hq' 2).trans_eq
    (Real.sq_sqrt hn₀.le))
  have hlow : c / K * (1 * 1) ^ 2 * (n : ℝ) ^ (1 / 10 : ℝ) ≤ q := by
    have hh := ((hQlow t ht₄ 1 n le_rfl hnR).1).trans hql
    rw [mul_comm K q] at hh
    have hh' := (div_le_iff₀ hK₀).2 hh
    simpa only [one_mul, one_pow, div_mul_eq_mul_div, mul_one] using hh'
  have hb : |b| + q / w ≤ μ.val (pt2 0 1) :=
    intCaps_abs_secant_add_le μ hn₀ hw heq
  let T := 2 * C * a ^ (1 / 10 : ℝ) * v ^ 2
  have hcore (back : Bool) :
      P {ω | ∃ d : Vertex 1, |scCoordR n d - a| ≤ θ * a ∧ |scCoordY t w d| ≤ θ * a ∧
        T * q < intCapsCost μ t b x back ω 0 d} ≤ ENNReal.ofReal (Real.exp (-v)) := by
    let H (j : ℕ) := 2 * θ * scCellScale a j * q +
      L * (scCellScale a j) ^ (1 / 10 : ℝ) * q * scCellTail 1 (v + scCellTrialRate * (j + 1))
    have hbudget (J : ℕ) : (∑ j ∈ Finset.range (J + 1), H j) ≤ T * q := by
      refine (hsum ha hθ.le hq le_rfl hv J).trans ?_
      have hv₂ : 1 ≤ v ^ 2 := one_le_pow₀ hv
      have htail' : scCellTail 1 v = v ^ 2 := by
        rw [scCellTail, div_one, max_eq_right (by nlinarith only [hv, sq_nonneg (v - 1)])]
      have hap : a ≤ a ^ (1 / 10 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ha ha₁
          (by norm_num : (1 / 10 : ℝ) ≤ 1)
      have hax : θ * a ≤ a ^ (1 / 10 : ℝ) * v ^ 2 := calc
        _ ≤ a := mul_le_of_le_one_left ha.le (by norm_num [θ])
        _ ≤ _ := hap.trans (le_mul_of_one_le_right (by positivity) hv₂)
      rw [htail']
      apply mul_le_mul_of_nonneg_right _ hq.le
      dsimp only [T]
      linarith only [mul_le_mul_of_nonneg_left hax hC₀.le]
    refine intCaps_connector_cover x back hn₀ hw hwn (ht.trans (by norm_num)) ha hθ.le hθ' hphys
      H hbudget ?_
    intro j p z y hj hgeom
    have hlink := hpair t ht n hn₁ q (q ^ 2) hq (by positivity) hql le_rfl
    refine intCaps_link_tail μ ht hw hwn hwq hq hD ha hθ' hlink ?_ x back j p z y
      (v + scCellTrialRate * (j + 1)) (scCell_trial_parameter_ge hv j) hj hgeom
    intro k s z' y' u hu hk hs hs' hy hr
    have hh := hthreshold hn₀ hw hlow le_rfl le_rfl hu heq (Or.inl rfl) hb
      (scCellScale_pos ha k) ((scCellScale_le ha.le k).trans ha₁) hk hθ' hs hs' hy hr
    simpa only [one_mul] using hh
  let E (back : Bool) := {ω | ∃ d : Vertex 1, |scCoordR n d - a| ≤ θ * a ∧
    |scCoordY t w d| ≤ θ * a ∧ T * q < intCapsCost μ t b x back ω 0 d}
  refine (measure_mono (t := E false ∪ E true) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add (hcore false) (hcore true)).trans ?_))
  · rintro ω ⟨d, hdx, hdy, hbad⟩
    have hX : |scCoordR n d - a| ≤ θ * a := by
      rw [scCoordR, div_sub' hn₀.ne', abs_div, abs_of_pos hn₀, div_le_iff₀ hn₀, mul_comm (n : ℝ) a]
      exact hdx
    have hY : |scCoordY t w d| ≤ θ * a := by
      rw [scCoordY, abs_div, abs_of_pos hw, div_le_iff₀ hw]
      exact hdy
    rcases hbad with hf | hr
    · left
      refine ⟨d, hX, hY, ?_⟩
      simpa only [intFreeCost, lt_div_iff₀ hq, intCapsCost, intCaps_place_zero, intCapsPlace,
        Bool.false_eq_true, ite_false, add_zero, add_sub_cancel_left, sub_zero, T] using hf
    · right
      refine ⟨d, hX, hY, ?_⟩
      simpa only [intFreeCost, lt_div_iff₀ hq, intCapsCost, intCaps_place_zero, intCapsPlace,
        ite_true, sub_sub_cancel, sub_zero, passageTime_symm ω x (x - d), T] using hr
  · rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), ← two_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith only [hC])
      (Real.exp_nonneg _))

end FPPLattice
