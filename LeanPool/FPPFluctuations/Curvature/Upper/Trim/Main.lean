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
import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Estimates
import LeanPool.FPPFluctuations.Curvature.Upper.Record.Trial
import LeanPool.FPPFluctuations.Curvature.Upper.Trim.Comparison
import LeanPool.FPPFluctuations.Curvature.Upper.Trim.Tail
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Uniform trimming for the penalized upper strip problem, pl:1081–1086. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

private theorem upper_trim_penalty_differentiable (μ : PtNorm 1) (mode : ScPenaltyChoice)
    (lam p wQ : ℝ) (hlam : 0 < lam) (i : Fin 2) (s : ℝ) :
    DifferentiableAt ℝ (upperPenalty μ mode lam p wQ i) s := by
  have hs : DifferentiableAt ℝ (fun r : ℝ => Real.sqrt (lam ^ 2 + r ^ 2)) s :=
    ((differentiableAt_const (lam ^ 2)).add (differentiableAt_id.pow 2)).sqrt
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg s)).ne'
  cases mode with
  | symm M =>
      exact hs.const_mul M
  | asymm δ =>
      exact ((hs.const_mul (μ.val (pt2 0 1) - δ)).sub
        (differentiableAt_id.const_mul ((if i = 0 then 1 else -1) * p))).const_mul wQ

private theorem upper_trim_tendsto_length (n : ℕ → ℕ) (Q x : ℕ → ℝ) (C X₀ : ℝ)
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

private theorem upper_trim_error_eventually (n : ℕ → ℕ) (Q : ℕ → ℝ)
    (hn : Tendsto n atTop atTop) (hn₁ : ∀ j, 1 ≤ n j) {ρ c K η : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hK : 0 < K) (hη : 0 < η)
    (hQ : ∀ᶠ j in atTop, c * (n j : ℝ) ^ ρ ≤ Q j) :
    ∀ᶠ j in atTop, 2 * (K * Real.log (2 + n j) ^ 2) / Q j ≤ η := by
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have harg : Tendsto (fun j => (2 : ℝ) + n j) atTop atTop :=
    tendsto_atTop_add_const_left _ 2 hnR
  let ε := η * c / (2 * K * (3 : ℝ) ^ ρ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he := harg.eventually ((isLittleO_log_rpow_rpow_atTop 2 hρ).bound hε)
  filter_upwards [he, hQ] with j hj hq
  have hnj : (1 : ℝ) ≤ n j := by exact_mod_cast hn₁ j
  have hQpos : 0 < Q j := (mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)).trans_le hq
  change ‖Real.log (2 + (n j : ℝ)) ^ (2 : ℝ)‖ ≤ ε * ‖(2 + (n j : ℝ)) ^ ρ‖ at hj
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast] at hj
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)] at hj
  have hp : (2 + (n j : ℝ)) ^ ρ ≤ (3 : ℝ) ^ ρ * (n j : ℝ) ^ ρ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hρ.le
  have hεeq : (2 * K) * (ε * (3 : ℝ) ^ ρ) = η * c := by
    dsimp [ε]
    field_simp
  apply (div_le_iff₀ hQpos).mpr
  calc
    _ ≤ (2 * K) * (ε * ((3 : ℝ) ^ ρ * (n j : ℝ) ^ ρ)) := by
      rw [← mul_assoc 2 K]
      exact mul_le_mul_of_nonneg_left (hj.trans (mul_le_mul_of_nonneg_left hp hε.le))
        (by positivity)
    _ = η * (c * (n j : ℝ) ^ ρ) := by
      rw [← mul_assoc ε, ← mul_assoc, hεeq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hη.le

/-- (u:trim) (pl:1081–1086): free walks between the faces, inside a polynomial box, cost at least
`U_N(a,b) − o_P(1)`, uniformly over walks and centers. -/
theorem upper_trim (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
    (hN : Tendsto (fun j => (N j : ℝ) / ((1 + σ * ((y j : ℝ) / n j)) * n j)) atTop (𝓝 h))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => σ = 0 ∧ 0 < δ ∧ 4 * δ < d) (K₀ η : ℝ) (_hK₀ : 0 < K₀) (hη : 0 < η) :
    Tendsto (fun j => P {ω | ∃ (i k : ℤ) (γ : (latticeGraph 1).Walk (corVtx σ 0 i) (corVtx σ (N j)
    k))
        (a b : ℝ), (∀ q ∈ γ.support, |(q.1 : ℝ)| ≤ (n j : ℝ) ^ K₀ ∧ |(q.2 0 : ℝ)| ≤ (n j : ℝ) ^ K₀)
        ∧
        ((((walkCost ω γ : ℝ) - upperForm μ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y
        j : ℝ) / n j))
            (point (corVtx σ (N j) k - corVtx σ 0 i))) / (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ)
            / n j)) +
          upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) (upperWidth
          μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n
          j))) 0 ((i : ℝ) / (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j :
          ℝ) / n j))) - a) +
          upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) (upperWidth
          μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n
          j))) 1
            (((k : ℝ) - ((y j : ℝ) / n j) * N j / (1 + σ * ((y j : ℝ) / n j))) / (upperWidth μ ρ (A
            j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j : ℝ) / n j))) - b) : ℝ) : EReal) <
          upperPenalized μ σ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0 (N j)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
          (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
          (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 1)
            ω a b - (η : EReal)}) atTop (𝓝 0) := by
  let t (j : ℕ) : ℝ := (y j : ℝ) / n j
  let Z (j : ℕ) := A j * x j
  let Q (j : ℕ) := envelopeB μ ρ (Z j) (n j) (t j)
  let w (j : ℕ) := upperWidth μ ρ (Z j) (n j) (t j)
  let p (j : ℕ) := upperSecant μ ρ (Z j) (n j) (t j)
  let φ (j : ℕ) := upperPenalty μ mode lam (p j) (w j / Q j)
  have hZ : Tendsto Z atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hA
    filter_upwards [hA.eventually_ge_atTop 0] with j hj
    exact le_mul_of_one_le_right hj (hx j).1
  obtain ⟨c, C, hc, hC, hscale⟩ := upper_failure_scales F hF P hP μ hμ ρ hρ hρ'
  have hsc : ∀ᶠ j in atTop,
      Q j ≤ C * (Real.sqrt (n j * Real.log (2 + n j)) + Real.sqrt (n j * x j) + x j) ∧
      c * Z j ^ 2 * (n j : ℝ) ^ ρ ≤ Q j := by
    filter_upwards [hA.eventually_ge_atTop 1] with j hj
    have hxZ : x j ≤ Z j := le_mul_of_one_le_left (zero_le_one.trans (hx j).1) hj
    obtain ⟨hu, hl, _⟩ := hscale (n j) (Z j) (x j) (y j) (hn j)
      ((hx j).1.trans hxZ) (hx j).1 hxZ (hy j) (hfail j)
    exact ⟨hu, hl⟩
  have hscaleLower : ∀ᶠ j in atTop,
      c * Z j ^ 2 ≤ Q j ∧ c * (n j : ℝ) ^ ρ ≤ Q j := by
    filter_upwards [hsc, hZ.eventually_ge_atTop 1] with j hj hjZ
    have hnj : (1 : ℝ) ≤ n j := by exact_mod_cast hn j
    have hnp : 1 ≤ (n j : ℝ) ^ ρ := Real.one_le_rpow hnj hρ.le
    have hZp : 1 ≤ Z j ^ 2 := one_le_pow₀ hjZ
    exact ⟨(le_mul_of_one_le_right (by positivity) hnp).trans hj.2,
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hZp)
        (Real.rpow_nonneg (by positivity) _)).trans hj.2⟩
  have hQt : Tendsto Q atTop atTop :=
    tendsto_atTop_mono' atTop (hscaleLower.mono fun _ hj => hj.1)
      (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hZ).const_mul_atTop hc)
  have hnt := upper_trim_tendsto_length n Q x C X₀ hC hx hQt (hsc.mono fun _ hj => hj.1)
  have hQpos : ∀ᶠ j in atTop, 0 < Q j := hQt.eventually_gt_atTop 0
  obtain ⟨_, _, _, _, _, _, hchart, _⟩ :=
    upper_strict_eventually F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ
  have hchart' : |σ| ≤ 1 := by
    rcases hchart with rfl | rfl | rfl <;> norm_num
  have hNpos : ∀ᶠ j in atTop, 0 < N j := by
    filter_upwards [hN.eventually_const_lt hh] with j hj
    by_contra! hz
    have he : N j = 0 := Nat.eq_zero_of_le_zero hz
    simp only [he, Nat.cast_zero, zero_div, lt_self_iff_false] at hj
  obtain ⟨κ, hκ, hpen⟩ := upper_penalty_estimates F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ mode lam hlam hlam₁ hmode
  obtain ⟨D, hD⟩ := exists_nat_ge K₀
  obtain ⟨K, hK, htail⟩ :=
    upper_trim_measure_face_failure_le F hF.assumptionW P hP μ hμ κ hκ D
  have herr := upper_trim_error_eventually n Q hnt hn hρ hc hK hη
    (hscaleLower.mono fun _ hj => hj.2)
  have hbound : Tendsto (fun j => ENNReal.ofReal ((2 + (n j : ℝ))⁻¹)) atTop (𝓝 0) := by
    have harg : Tendsto (fun j => (2 : ℝ) + n j) atTop atTop :=
      tendsto_atTop_add_const_left _ 2 (tendsto_natCast_atTop_atTop.comp hnt)
    have hInv : Tendsto (fun j => (2 + (n j : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp harg
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal hInv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hQpos, hNpos, hpen, herr] with j hq hjN hjpen hjerr
  refine (measure_mono ?_).trans (htail (n j) (hn j) σ hchart' (N j))
  rintro ω ⟨i, k, γ, a, b, hbox, hbad⟩
  by_contra hgood
  let E := K * Real.log (2 + n j) ^ 2
  let R := (2 + (n j : ℝ)) ^ D
  have hface (l u v : ℤ) (hl : l = 0 ∨ l = (N j : ℤ)) (hu : |(u : ℝ)| ≤ R)
      (hv : |(v : ℝ)| ≤ R) :
      (corVertical μ σ - κ) * |(v : ℝ) - u| - E ≤
        (passageTime ω (corVtx σ l u) (corVtx σ l v) : ℝ) :=
    le_of_not_gt fun hlt => hgood ⟨l, u, v, hl, hu, hv, hlt⟩
  have hR : (n j : ℝ) ^ K₀ ≤ R := by
    have hnj : (1 : ℝ) ≤ n j := by exact_mod_cast hn j
    calc
      _ ≤ (n j : ℝ) ^ (D : ℝ) := Real.rpow_le_rpow_of_exponent_le hnj hD
      _ = (n j : ℝ) ^ D := Real.rpow_natCast ..
      _ ≤ R := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hcomp := upper_trim_penalized_le μ σ hchart' (t j) (p j) (Q j) (w j) hq
    (N j) hjN (φ j 0) (φ j 1) ω a b (corVertical μ σ - κ) E R γ
    (fun q hqmem => (hbox q hqmem).2.trans hR)
    (upper_trim_penalty_differentiable μ mode lam (p j) (w j / Q j) hlam 0)
    (upper_trim_penalty_differentiable μ mode lam (p j) (w j / Q j) hlam 1)
    (fun s => (hjpen s).2.2.1) (fun s => (hjpen s).2.2.2) hface
  apply hbad.not_ge
  apply EReal.sub_le_of_le_add
  refine hcomp.trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  exact add_le_add_right hjerr _

end FPPCurvature
