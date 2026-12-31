/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Local.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Record.Core
import LeanPool.FPPFluctuations.Curvature.Upper.Record.Trial
import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Estimates
import LeanPool.FPPFluctuations.Curvature.Upper.Local.UniformMoments
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Geometry
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds

/-! Scale, chart, and shortfall bounds for the penalized strip minimum (pl:1092). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

private theorem upper_tight_tendsto_length (n : ℕ → ℕ) (Q x : ℕ → ℝ) (C X₀ : ℝ)
    (hC : 0 < C) (hX : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hQ : Tendsto Q atTop atTop)
    (hupper : ∀ᶠ j in atTop, Q j ≤
      C * (Real.sqrt (n j * Real.log (2 + n j)) + Real.sqrt (n j * x j) + x j)) :
    Tendsto n atTop atTop := by
  apply tendsto_atTop.2
  intro L
  let B := C * (Real.sqrt (L * Real.log (2 + L)) + Real.sqrt (L * X₀) + X₀)
  filter_upwards [hupper, hQ.eventually_gt_atTop B] with j hj hjB
  by_contra! h
  have hL : (n j : ℝ) ≤ L := by exact_mod_cast h.le
  have hlog : Real.log (2 + n j) ≤ Real.log (2 + L) :=
    Real.log_le_log (by positivity) (add_le_add_right hL 2)
  have hlog₀ : 0 ≤ Real.log (2 + n j) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n j)])
  obtain ⟨hx₁, hx₂⟩ := hX j
  have hx₀ : 0 ≤ x j := zero_le_one.trans hx₁
  apply hjB.not_ge
  refine hj.trans ?_
  dsimp only [B]
  gcongr

theorem upper_tight_regime (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (hσ : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.val (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j)))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / ((1 + σ * ((y j : ℝ) / n j)) * n j)) atTop (𝓝 h)) :
    let t (j : ℕ) := (y j : ℝ) / n j
    let Z (j : ℕ) := A j * x j
    let Q (j : ℕ) := envelopeB μ ρ (Z j) (n j) (t j)
    let w (j : ℕ) := upperWidth μ ρ (Z j) (n j) (t j)
    let p (j : ℕ) := upperSecant μ ρ (Z j) (n j) (t j)
    let Λ (j : ℕ) := 1 + (σ : ℝ) * t j
    let W (j : ℕ) := w j / Λ j
    let H := h + 1
    ∃ c B cq Cw : ℝ, 0 < c ∧ 0 < cq ∧ 0 < Cw ∧ |σ| ≤ 1 ∧ Tendsto n atTop atTop ∧
      Tendsto Q atTop atTop ∧ Tendsto W atTop atTop ∧
      ∀ᶠ j in atTop, 1 ≤ Z j ∧ |t j| ≤ 1 ∧ 1 ≤ Λ j ∧ Λ j ≤ 2 ∧
        0 < Q j ∧ 0 < W j ∧ 2 ≤ N j ∧ (N j : ℝ) / (Λ j * n j) ≤ H ∧
        Z j ^ 2 * w j ≤ Q j ^ 2 ∧ cq * Q j ≤ w j ∧ w j ≤ Cw * n j ∧
        |p j| + Q j / w j ≤ μ.val (pt2 0 1) ∧
        UpperTailProfile P μ ρ 1 (x j) (fun s => Z j * max 1 (((s : ℝ) / n j) ^ ((1 - ρ) / 4))) ∧
        ∫⁻ ω, upperLocalShortfall μ σ (n j) (t j) (Q j) (w j) (p j) c (1 / 4) H 0 ω ∂P ≤
          ENNReal.ofReal B := by
  intro t Z Q w p Λ W H
  have ht (j : ℕ) : |t j| ≤ 1 := by
    have hj : 0 < (n j : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hn j)
    exact (abs_div _ _).trans_le (by rw [abs_of_pos hj]; exact (div_le_one₀ hj).mpr (hy j))
  have hAx : ∀ᶠ j in atTop, 1 ≤ A j ∧ x j ≤ Z j := by
    filter_upwards [hA.eventually_ge_atTop 1] with j hj
    exact ⟨hj, le_mul_of_one_le_left (zero_le_one.trans (hx j).1) hj⟩
  have hZ : Tendsto Z atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hA
    filter_upwards [hA.eventually_ge_atTop 0] with j hj
    exact le_mul_of_one_le_right hj (hx j).1
  obtain ⟨c₁, C₁, hc₁, hC₁, hscales⟩ := upper_failure_scales F hF P hP μ hμ ρ hρ hρ'
  have hsc : ∀ᶠ j in atTop,
      Q j ≤ C₁ * (Real.sqrt (n j * Real.log (2 + n j)) + Real.sqrt (n j * x j) + x j) ∧
      c₁ * Z j ^ 2 ≤ Q j := by
    filter_upwards [hAx] with j hj
    obtain ⟨hu, hl, _⟩ := hscales (n j) (Z j) (x j) (y j) (hn j)
      ((hx j).1.trans hj.2) (hx j).1 hj.2 (hy j) (hfail j)
    have hnj : (1 : ℝ) ≤ n j := by exact_mod_cast hn j
    exact ⟨hu, (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hnj hρ.le)).trans hl⟩
  have hQt : Tendsto Q atTop atTop :=
    tendsto_atTop_mono' atTop (hsc.mono fun _ hj => hj.2)
      (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hZ).const_mul_atTop hc₁)
  have hnt := upper_tight_tendsto_length n Q x C₁ X₀ hC₁ hx hQt (hsc.mono fun _ hj => hj.1)
  obtain ⟨κ₀, cq, Cw, hκ₀, hcq, hCw, hchart, hsc⟩ :=
    upper_strict_eventually F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ
  have hsig : |σ| ≤ 1 := by rcases hchart with rfl | rfl | rfl <;> norm_num
  have hΛ : ∀ᶠ j in atTop, 1 ≤ Λ j ∧ Λ j ≤ 2 := by
    filter_upwards [hsc] with j hj
    exact (upper_local_lambda_bounds hchart (ht j) hj.1).2
  have hWt : Tendsto W atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hQt.const_mul_atTop (half_pos hcq))
    filter_upwards [hsc, hΛ, hQt.eventually_gt_atTop 0] with j hj hl hq
    apply (le_div_iff₀ (zero_lt_one.trans_le hl.1)).mpr
    calc
      _ ≤ (cq / 2 * Q j) * 2 :=
        mul_le_mul_of_nonneg_left hl.2 (mul_nonneg (half_pos hcq).le hq.le)
      _ = cq * Q j := by ring
      _ ≤ w j := hj.2.2.2.1
  have hNtR : Tendsto (fun j => (N j : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _
      ((tendsto_natCast_atTop_atTop.comp hnt).const_mul_atTop (half_pos hh))
    filter_upwards [hΛ, hN.eventually_const_lt (half_lt_self hh)] with j hj hNj
    have hn' : 0 < (n j : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hn j)
    have hk := (lt_div_iff₀ (mul_pos (zero_lt_one.trans_le hj.1) hn')).mp hNj
    calc
      h / 2 * (n j : ℝ) = (h / 2 * 1) * (n j : ℝ) := by rw [mul_one]
      _ ≤ (h / 2 * Λ j) * (n j : ℝ) := by gcongr; exact hj.1
      _ ≤ N j := by simpa only [mul_assoc] using hk.le
  have hNt : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [hNtR.eventually_ge_atTop (m : ℝ)] with j hj
    exact_mod_cast hj
  have hX₀ := (hx 0).1.trans (hx 0).2
  obtain ⟨c, hc, hmoment⟩ := upper_local_moments F hF P hP μ hμ ρ hρ hρ'
    1 X₀ Cw cq κ₀ zero_lt_one hX₀ hCw hcq hκ₀ H (1 / 4) (by dsimp [H]; positivity) (by norm_num)
  obtain ⟨B, n₁, hB⟩ := hmoment 1
  obtain ⟨_, _, hwidth⟩ := scWidth_bounds μ hρ hρ'.le
  refine ⟨c, B, cq, Cw, hc, hcq, hCw, hsig, hnt, hQt, hWt, ?_⟩
  filter_upwards [hAx, hsc, hΛ, hQt.eventually_gt_atTop 0, hWt.eventually_gt_atTop 0,
    hNt.eventually_ge_atTop 2, hN.eventually_lt_const (lt_add_one h), hnt.eventually_ge_atTop n₁]
      with
    j hax hsc hΛ hQ hW hNj hH hn₁
  obtain ⟨hsign, hgap, hsq, hlow, hupp⟩ := hsc
  have hZj := (hx j).1.trans hax.2
  have hrec := upperTailProfile_of_upperRecordTail P μ hρ hρ' hax.1 (hx j).1 (hreg j)
  have hb := hB (n j) (Z j) (x j) (t j) σ hn₁ hZj (hx j).1 (hx j).2 (ht j) hchart
    hsign hrec hsq hlow hupp hgap 0
  have hp := (hwidth (n j) (Z j) (t j) (hn j) hZj ((ht j).trans (by norm_num))).2.2.2
  exact ⟨hZj, ht j, hΛ.1, hΛ.2, hQ, hW, hNj, hH.le, hsq, hlow, hupp, hp, hrec, by simpa only
    [pow_one] using hb⟩

end FPPCurvature
