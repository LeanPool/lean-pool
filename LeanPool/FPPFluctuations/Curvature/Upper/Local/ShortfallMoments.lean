/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Local.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Near
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Far
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Tail
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Geometry
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Curvature.Upper.Cell.Extend
import Mathlib.Tactic.Linarith

/-! Moments of the global shortfall with one coefficient for all windows and penalties. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- The uniform shortfall moment bound, conditional on the CB-CELL extension estimate. -/
theorem upper_local_moments_uniform_of_inputs
    (h_measure_exists_upperExtend_lt_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2)
    (D Cw a₁ K c₁ : ℝ) (_hD : 0 < D) (_hCw : 0 < Cw) (_ha₁ : 1 ≤ a₁) (_hc₁ : 0 < c₁),
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ a₀ : ℝ, 0 < θ → θ ≤ θ₀ → 0 < a₀ → a₀ ≤ a₁ →
      ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ (n : ℕ) (Z x t a : ℝ), n₁ ≤ n → a₀ ≤ a → a ≤ a₁ → 1 ≤ Z → 1 ≤ x →
        |t| ≤ 1 →
        UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
        Z ^ 2 * scWidth μ n t (envelopeB μ ρ Z n t) ≤ envelopeB μ ρ Z n t ^ 2 →
        scWidth μ n t (envelopeB μ ρ Z n t) ≤ Cw * n →
        ∀ (o : Vertex 1) (r₁ y₁ r₂ y₂ : ℝ), c₁ * a ≤ r₂ - r₁ + 2 * a →
          |t + scWidth μ n t (envelopeB μ ρ Z n t) / n * ((y₂ - y₁) / (r₂ - r₁ + 2 * a))| ≤ K →
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ q₁ q₂ : Vertex 1,
              |scCoordR n (q₁ - o) - r₁| ≤ θ * a ∧
              |scCoordY t (scWidth μ n t (envelopeB μ ρ Z n t)) (q₁ - o) - y₁| ≤ θ * a ∧
              |scCoordR n (q₂ - o) - r₂| ≤ θ * a ∧
              |scCoordY t (scWidth μ n t (envelopeB μ ρ Z n t)) (q₂ - o) - y₂| ≤ θ * a ∧
              ((passageTime ω q₁ q₂ : ℝ) - scLinear μ t
                  (symmSecant μ t (scWidth μ n t (envelopeB μ ρ Z n t) / n)) (q₂ - q₁)) /
                  envelopeB μ ρ Z n t <
                (r₂ - r₁ + 2 * a) * reducedSlopeCost μ t
                    (scWidth μ n t (envelopeB μ ρ Z n t) / n)
                    ((y₂ - y₁) / (r₂ - r₁ + 2 * a)) - C * θ * a -
                  C * max (v / x) ((v / x) ^ 2) *
                    (a ^ ρ + scPairWeight ρ (r₂ - r₁ + 2 * a) (y₂ - y₁)) -
                  C / envelopeB μ ρ Z n t} ≤
            ENNReal.ofReal (C * Real.exp (-v)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (D X₀ Cw cq κ₀ : ℝ) (hD : 0 < D) (_hX₀ : 1 ≤ X₀) (hCw : 0 < Cw) (hcq : 0 < cq) (hκ₀ : 0 < κ₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ H ε : ℝ, 0 < H → 0 < ε →
      ∀ k : ℕ, ∃ (C : ℝ) (n₁ : ℕ), ∀ (n : ℕ) (Z x t : ℝ) (σ : ℤ), n₁ ≤ n →
      1 ≤ Z → 1 ≤ x → x ≤ X₀ → |t| ≤ 1 → (σ = 0 ∨ σ = 1 ∨ σ = -1) → 0 ≤ σ * t →
      UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
      Z ^ 2 * upperWidth μ ρ Z n t ≤ envelopeB μ ρ Z n t ^ 2 →
      cq * envelopeB μ ρ Z n t ≤ upperWidth μ ρ Z n t →
      upperWidth μ ρ Z n t ≤ Cw * n →
      |upperForm μ t (upperSecant μ ρ Z n t) (point (corVtx σ 0 1))| ≤ corVertical μ σ - κ₀ →
      ∀ o : Vertex 1,
        ∫⁻ ω, upperLocalShortfall μ σ n t (envelopeB μ ρ Z n t) (upperWidth μ ρ Z n t)
            (upperSecant μ ρ Z n t) c ε H o ω ^ k ∂P ≤ ENNReal.ofReal C := by
  let c := min 1 (κ₀ * cq / 16)
  have hc : 0 < c := lt_min one_pos (by positivity)
  refine ⟨c, hc, ?_⟩
  intro H ε hH hε k
  obtain ⟨q, hq, hwidth⟩ := scWidth_bounds μ hρ hρ'.le
  obtain ⟨T, Bf, bf, Nf, hT, hBf, hbf, hfar⟩ :=
    upper_local_far_tail F hF P hP μ hμ hH hCw hcq hκ₀ hε hq
  obtain ⟨Bn, bn, L, Nn, hBn, hbn, hL, hNn, hnear⟩ :=
    upper_local_near_tail_of_inputs h_measure_exists_upperExtend_lt_le F hF P hP μ hμ
      ρ hρ hρ' hD hCw hH hT hε hq
  obtain ⟨N, hN⟩ := exists_nat_ge Nf
  let b := min bf bn
  have hb : 0 < b := lt_min hbf hbn
  let E := Real.exp (b * (1 + L) ^ (1 / 4 : ℝ))
  have hE : 0 < E := Real.exp_pos _
  let B := Bf + Bn + E
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨C, hmoment⟩ := upper_local_moment_of_tail P hB.le hb k
  refine ⟨C, max Nn N, ?_⟩
  intro n Z x t σ hn hZ hx _hx' ht hσ hst hprof hw₂ hqw hwN hstrict o
  have hnN := (le_max_left Nn N).trans hn
  have hnN' : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right Nn N).trans hn
  have hn₁ := hNn.trans hnN
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hnR₀ := zero_lt_one.trans_le hnR
  let Q := envelopeB μ ρ Z n t
  let w := upperWidth μ ρ Z n t
  let p := upperSecant μ ρ Z n t
  have hQ : q ≤ Q := calc
    q = q * 1 := by rw [mul_one]
    _ ≤ q * Z ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hZ) hq.le
    _ ≤ q * Z ^ 2 * (n : ℝ) ^ ρ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hnR
      hρ.le)
    _ ≤ _ := (hwidth n Z t hn₁ hZ (ht.trans (by norm_num))).1
  have hw : 0 < w := (scWidth_spec μ hnR₀ (hq.trans_le hQ) t).1
  obtain ⟨hs, hlam, hlam'⟩ := upper_local_lambda_bounds hσ ht hst
  apply hmoment _ (measurable_upperLocalShortfall μ σ n t Q w p c ε H o)
  intro l hl
  by_cases hlarge : L ≤ l
  · rw [upper_local_shortfall_level μ σ n t Q w p c ε H l o hl]
    have hf := hfar σ hnR (hN.trans hnN') hQ hw hqw hwN hs hlam hlam' ht hstrict
      (min_le_right 1 (κ₀ * cq / 16)) o l hl
    have hh := hnear n Z x t σ hnN hZ hx ht hs hlam hlam' hprof hQ hw₂ hwN c
      (min_le_left 1 (κ₀ * cq / 16)) o l hlarge
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add hf hh).trans ?_))
    · rintro ω ⟨q₁, q₂, hdom, hbad⟩
      rcases le_or_gt ((w / (1 + σ * t)) *
        |upperAdaptedY σ n t w (q₂ - o) - upperAdaptedY σ n t w (q₁ - o)|) (T * n) with h | h
      · exact Or.inr ⟨q₁, q₂, hdom, h, hbad⟩
      · exact Or.inl ⟨q₁, q₂, hdom, h, hbad⟩
    · let u := (1 + l) ^ (1 / 4 : ℝ)
      have hu : 0 ≤ u := by dsimp [u]; positivity
      have hex {β : ℝ} (hβ : b ≤ β) : Real.exp (-(β * u)) ≤ Real.exp (-(b * u)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hβ hu))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change Bf * Real.exp (-(bf * u)) + Bn * Real.exp (-(bn * u)) ≤ B * Real.exp (-(b * u))
      calc
        _ ≤ Bf * Real.exp (-(b * u)) + Bn * Real.exp (-(b * u)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hex (min_le_left _ _)) hBf.le)
            (mul_le_mul_of_nonneg_left (hex (min_le_right _ _)) hBn.le)
        _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE.le) (Real.exp_pos _).le
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hex : Real.exp (-(b * (1 + L) ^ (1 / 4 : ℝ))) ≤ Real.exp (-(b * (1 + l) ^ (1 / 4 : ℝ))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith only [lt_of_not_ge hlarge]) (by norm_num))
          hb.le))
    calc
      1 = E * Real.exp (-(b * (1 + L) ^ (1 / 4 : ℝ))) := by
        dsimp only [E]
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (add_nonneg hBf.le hBn.le))
        hex (Real.exp_pos _).le hB.le

/-- The (u:global) shortfall has bounded moments with a coefficient `c` independent of
the window `H` and the penalty `ε`, as used in the visit bound at pl:1047. -/
theorem upper_local_moments_uniform (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (D X₀ Cw cq κ₀ : ℝ) (hD : 0 < D) (hX₀ : 1 ≤ X₀) (hCw : 0 < Cw) (hcq : 0 < cq) (hκ₀ : 0 < κ₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ H ε : ℝ, 0 < H → 0 < ε →
      ∀ k : ℕ, ∃ (C : ℝ) (n₁ : ℕ), ∀ (n : ℕ) (Z x t : ℝ) (σ : ℤ), n₁ ≤ n →
      1 ≤ Z → 1 ≤ x → x ≤ X₀ → |t| ≤ 1 → (σ = 0 ∨ σ = 1 ∨ σ = -1) → 0 ≤ σ * t →
      UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
      Z ^ 2 * upperWidth μ ρ Z n t ≤ envelopeB μ ρ Z n t ^ 2 →
      cq * envelopeB μ ρ Z n t ≤ upperWidth μ ρ Z n t →
      upperWidth μ ρ Z n t ≤ Cw * n →
      |upperForm μ t (upperSecant μ ρ Z n t) (point (corVtx σ 0 1))| ≤ corVertical μ σ - κ₀ →
      ∀ o : Vertex 1,
        ∫⁻ ω, upperLocalShortfall μ σ n t (envelopeB μ ρ Z n t) (upperWidth μ ρ Z n t)
            (upperSecant μ ρ Z n t) c ε H o ω ^ k ∂P ≤ ENNReal.ofReal C :=
  upper_local_moments_uniform_of_inputs measure_exists_upperExtend_lt_le F hF P hP μ hμ ρ hρ hρ'
    D X₀ Cw cq κ₀ hD hX₀ hCw hcq hκ₀

end FPPCurvature
