/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Gauss.Grid
import LeanPool.FPPFluctuations.Curvature.Brownian.Gauss.Scales
import Mathlib.MeasureTheory.Integral.Prod

/-! Noisy moves followed by the Gaussian comparison on the original sites. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal BigOperators

private theorem gauss_noisyMin_flat (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {j : ℕ} (y : Fin j → ℤ) (u : Fin j → ℝ) (v : Fin j → ℝ≥0) :
    noisyMin P (fun _ _ => 0) y u v =
      ∫ ξ, ⨅ i, u i + ∑ l ∈ Finset.Iio i, ξ l ∂(Measure.pi fun i => gaussianReal 0 (v i)) := by
  unfold noisyMin
  simp only [add_zero, sub_zero]
  rw [integral_fun_snd (fun ξ : Fin j → ℝ => ⨅ i, u i + ∑ l ∈ Finset.Iio i, ξ l),
    probReal_univ, one_smul]

private theorem gauss_siteGap_nonneg {r : ℕ} {y : Fin (r + 1) → ℤ} (hy : StrictMono y)
    (i : Fin (r + 1)) : 0 ≤ gaussSiteGap y i := by
  unfold gaussSiteGap
  split_ifs with h
  · exact sub_nonneg.mpr (hy.monotone (by change i.val ≤ i.val + 1; omega))
  · exact le_rfl

private theorem gauss_residual_stddev {σ R : ℝ} (hσ : 0 ≤ σ) (hR : 0 ≤ R)
    (vStep : ℝ≥0) {s t b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hb : 0 ≤ b) (hbR : b ≤ R)
    (heq : s - t = σ ^ 2 - b * vStep) :
    |Real.sqrt s - Real.sqrt t| ≤ σ + Real.sqrt (vStep : ℝ) * Real.sqrt R := by
  have hbvStep : 0 ≤ b * (vStep : ℝ) := by positivity
  have he : |s - t| ≤ σ ^ 2 + (vStep : ℝ) * R := by
    rw [heq, abs_le]
    have h := mul_le_mul_of_nonneg_right hbR (NNReal.coe_nonneg vStep)
    constructor <;> nlinarith only [h, hbvStep, sq_nonneg σ]
  refine (gauss_sqrt_diff_le hs ht).trans ((Real.sqrt_le_sqrt he).trans ?_)
  rw [← Real.sqrt_mul (NNReal.coe_nonneg vStep)]
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · have hh := Real.sq_sqrt (show 0 ≤ (vStep : ℝ) * R by positivity)
    have hmul := mul_nonneg hσ (Real.sqrt_nonneg ((vStep : ℝ) * R))
    nlinarith only [hh, hmul]

/-- Comparison from any uniform one-move estimate and a bound on the oscillation over the
shortened span. The error tracks each of the two variance couplings and the move count. -/
theorem gauss_layered_minimum_bound (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {r : ℕ} (G : Config 1 → ℤ → ℝ) (hG : ∀ y, Integrable (G · y) P)
    (hmean : ∀ y, (∫ ω, G ω y ∂P) = ∫ ω, G ω 0 ∂P)
    (u : Fin (r + 1) → ℝ) (y : Fin (r + 1) → ℤ)
    (A S E σ H : ℝ) (hS : 0 < S) (hE : 0 ≤ E) (hσ : 0 ≤ σ)
    (d : ℤ) (hd : 0 < d) (vStep : ℝ≥0)
    (hy : ∀ i, |(y i : ℝ)| ≤ A)
    (hs : ∀ i : Fin (r + 1), i.val + 1 < r + 1 → S ≤ (gaussSiteGap y i : ℝ))
    (hmove : ∀ z : Fin (r + 1) → ℤ, StrictMono z →
      (∀ i, |(z i : ℝ)| ≤ A) → ∀ w : Fin (r + 1) → ℝ≥0, (∀ i, σ ^ 2 ≤ (w i : ℝ)) →
      ∀ i : Fin (r + 1), i.val + 1 < r + 1 →
      S + d ≤ (gaussSiteGap z i : ℝ) →
      |noisyMin P G (fun a => if a ≤ i then z a + d else z a) u
        (fun a => if a = i then w a + vStep * (d.toNat : ℝ≥0) else w a) -
        noisyMin P G z u w| ≤ E)
    (hspan : ∀ z : Fin (r + 1) → ℤ, StrictMono z → (∀ i, |(z i : ℝ)| ≤ A) →
      (z (Fin.last r) : ℝ) - z 0 ≤ (r + 1 : ℝ) * (S + d) →
      ∃ D : Config 1 → ℝ, Integrable D P ∧
        (∀ᵐ ω ∂P, ∀ i, |G ω (z i) - G ω (z 0)| ≤ D ω) ∧ ∫ ω, D ω ∂P ≤ H) :
    |(∫ ω, ⨅ i, u i + G ω (y i) - G ω 0 ∂P) -
      ∫ ξ, ⨅ i, u i + gridWalk ξ (y i) ∂gaussIncrLaw (GridEdge ⌈A⌉₊) vStep| ≤
      (∫ c, |c| ∂gaussianReal 0 1) *
        (2 * ((r + 1 : ℝ) * σ) + Real.sqrt (vStep : ℝ) * ((r + 1 : ℝ) * Real.sqrt (S + d))) +
        2 * A / d * E + H := by
  classical
  let v : Fin (r + 1) → ℝ≥0 := fun _ => Real.toNNReal (σ ^ 2)
  have hv (i : Fin (r + 1)) : (v i : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  let τ : ℝ≥0 := vStep * (d.toNat : ℝ≥0)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdN : (d.toNat : ℝ) = (d : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hd.le
  let R := S + (d : ℝ)
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨z, c, hz, hzw, hzg, hc, hcost⟩ :=
    gauss_shorten_sites P G u A S E hS hE d hd τ v (σ ^ 2) hmove y hy hs fun i => (hv i).ge
  obtain ⟨D, hD, hDb, hDI⟩ := hspan z hz hzw (by
    refine (gauss_span_le z fun i hi => (hzg i hi).2.le).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith : (r : ℝ) ≤ r + 1) hR.le)
  have hym : StrictMono y := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hi : i.castSucc.val + 1 < r + 1 := i.succ.isLt
    have hh := hS.trans_le (hs i.castSucc hi)
    rw [gaussSiteGap, dite_eq_left hi, Int.cast_sub, sub_pos] at hh
    exact_mod_cast hh
  have hyK (i : Fin (r + 1)) : |y i| ≤ (⌈A⌉₊ : ℤ) := by
    have hh := (hy i).trans (Nat.le_ceil A)
    exact_mod_cast hh
  let w (i : Fin (r + 1)) := ((gaussSiteGap y i).toNat : ℝ≥0) * vStep
  let v' (i : Fin (r + 1)) := v i + (c i : ℝ≥0) * τ
  let M := ∫ c, |c| ∂gaussianReal 0 1
  have hM : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hstart := gauss_noisyMin_variance_le P G hG y u (fun _ => 0) v
  rw [gauss_noisyMin_zero P G hG] at hstart
  have hstart' : _ ≤ M * ((r + 1 : ℝ) * σ) := hstart.trans (by
    simp only [hv, NNReal.coe_zero, Real.sqrt_zero, Real.sqrt_sq hσ, zero_sub, abs_neg,
      abs_of_nonneg hσ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_succ, M]
    exact le_rfl)
  have hcost' : _ ≤ 2 * A / d * E := hcost.trans (by
    have h := (abs_le.mp (hy (Fin.last r))).2
    have h' := (abs_le.mp (hy 0)).1
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith only [h, h']) hdR.le) hE)
  have hcollapse := (gauss_noisyMin_collapse P G hG z u v' (z 0) (hmean _) D hD hDb).trans hDI
  rw [← gauss_noisyMin_flat P z u v'] at hcollapse
  have hvar (i : Fin (r + 1)) :
      |Real.sqrt (v' i : ℝ) - Real.sqrt (w i : ℝ)| ≤
        σ + Real.sqrt (vStep : ℝ) * Real.sqrt R := by
    have hb : 0 ≤ (gaussSiteGap z i : ℝ) := by exact_mod_cast gauss_siteGap_nonneg hz i
    have hbR : (gaussSiteGap z i : ℝ) ≤ R := by
      by_cases hi : i.val + 1 < r + 1
      · exact (hzg i hi).2.le
      · simpa only [gaussSiteGap, dite_eq_right hi, Int.cast_zero] using hR.le
    apply gauss_residual_stddev hσ hR.le vStep (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hb hbR
    have hLen : ((gaussSiteGap y i).toNat : ℝ) = (gaussSiteGap y i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (gauss_siteGap_nonneg hym i)
    have hstep := congrArg (Int.cast : ℤ → ℝ) (hc i)
    push_cast at hstep
    simp only [v', τ, w, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hv, hdN, hLen]
    rw [← hstep]
    ring
  have hend := gauss_noisyMin_variance_le P (fun _ _ => 0) (fun _ => integrable_zero _ _ _) z u v' w
  rw [gauss_noisyMin_flat P z u w, ← gauss_gridWalk_minimum y hym hyK u vStep] at hend
  have hend' : _ ≤ M * ((r + 1 : ℝ) * (σ + Real.sqrt (vStep : ℝ) * Real.sqrt R)) :=
    hend.trans (mul_le_mul_of_nonneg_left (by
      calc
        _ ≤ ∑ _i : Fin (r + 1), (σ + Real.sqrt (vStep : ℝ) * Real.sqrt R) :=
          Finset.sum_le_sum fun i _ => hvar i
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_succ]) hM)
  have hcost'' : |noisyMin P G y u v - noisyMin P G z u v'| ≤ 2 * A / d * E := by
    rw [abs_sub_comm]
    exact hcost'
  have ht := (abs_sub_le _ (noisyMin P G y u v) _).trans
    (add_le_add hstart' ((abs_sub_le _ (noisyMin P G z u v') _).trans
      (add_le_add hcost'' ((abs_sub_le _ (noisyMin P (fun _ _ => 0) z u v') _).trans
        (add_le_add hcollapse hend')))))
  refine ht.trans_eq ?_
  change M * ((r + 1 : ℝ) * σ) +
      (2 * A / d * E + (H + M * ((r + 1 : ℝ) * (σ + Real.sqrt (vStep : ℝ) * Real.sqrt R)))) = _
  ring

end FPPCurvature
