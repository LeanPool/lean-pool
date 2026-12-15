/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Calculus
public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Localization
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space

/-! Uniform derivative estimates from the square moment of differences on common windows. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter CurvatureVariance FPPLattice
open scoped NNReal ContDiff Topology

private theorem smooth_power_mul_tail_bounded {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r →
      r ^ 2 * Real.exp (-(c * r ^ θ) / 2) ≤ B / r := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / θ) (c / 2)
    (by positivity)).comp (tendsto_rpow_atTop hθ)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max 1 (A ^ 3), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro r hr
  have hr' := zero_lt_one.trans_le hr
  apply (le_div_iff₀ hr').mpr
  rw [mul_right_comm, ← pow_succ]
  by_cases hra : A ≤ r
  · have he := (hA r hra).le
    change (r ^ θ) ^ (3 / θ) * Real.exp (-(c / 2) * r ^ θ) ≤ 1 at he
    rw [← Real.rpow_mul hr'.le, show θ * (3 / θ) = 3 by field_simp, Real.rpow_ofNat,
      show -(c / 2) * r ^ θ = -(c * r ^ θ) / 2 by ring] at he
    exact he.trans (le_max_left _ _)
  · have hE : Real.exp (-(c * r ^ θ) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [show 0 ≤ c * r ^ θ by positivity])
    exact ((mul_le_mul_of_nonneg_left hE (by positivity)).trans (by
      simpa only [mul_one] using pow_le_pow_left₀ hr'.le (le_of_not_ge hra) 3)).trans
        (le_max_right _ _)

private theorem smooth_bounded_of_dyadic (g : ℝ → ℝ) {A B : ℝ} (hB : 0 ≤ B)
    (hbase : ∀ R : ℝ, 2 ≤ R → R ≤ 4 → |g R| ≤ A)
    (hstep : ∀ R : ℝ, 4 ≤ R → |g R - g (R / 2)| ≤ B / (R / 2)) :
    ∀ R : ℝ, 2 ≤ R → |g R| ≤ A + B := by
  have h (m : ℕ) : ∀ R : ℝ, ⌈R⌉₊ = m → 2 ≤ R → |g R| ≤ A + B * (1 - 2 / R) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro R hm hR
      have hR' : 0 < R := by linarith
      by_cases h₄ : R ≤ 4
      · exact (hbase R hR h₄).trans (le_add_of_nonneg_right
          (mul_nonneg hB (sub_nonneg.mpr ((div_le_iff₀ hR').mpr (by linarith)))))
      · have hhalf : 2 ≤ R / 2 := by linarith
        have hceil : ⌈R / 2⌉₊ < m := by
          have h₁ := Nat.ceil_lt_add_one (show 0 ≤ R / 2 by linarith)
          have h₂ := Nat.le_ceil R
          rw [hm] at h₂
          exact_mod_cast (show (⌈R / 2⌉₊ : ℝ) < m by linarith)
        have h₁ := ih _ hceil (R / 2) rfl hhalf
        calc
          |g R| ≤ |g R - g (R / 2)| + |g (R / 2)| := by
            simpa only [sub_add_cancel] using abs_add_le (g R - g (R / 2)) (g (R / 2))
          _ ≤ B / (R / 2) + (A + B * (1 - 2 / (R / 2))) :=
            add_le_add (hstep R (le_of_not_ge h₄)) h₁
          _ = _ := by ring
  intro R hR
  exact (h _ R rfl hR).trans (add_le_add_right (mul_le_of_le_one_right hB
    (sub_le_self 1 (show 0 ≤ 2 / R by positivity))) A)

theorem smooth_jGauss_upper (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (cσ Cσ : ℝ) (hcσ : 0 < cσ) (hcC : cσ ≤ Cσ) (j : ℕ) (hj : j ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ σ : ℝ, cσ ≤ σ → σ ≤ Cσ → ∀ R : ℝ, 2 ≤ R →
        ContDiff ℝ (⊤ : ℕ∞) (jGauss μ P (k ^ 20) t σ R) ∧
        ∀ x : ℝ, |x| ≤ 1 → |iteratedDeriv j (jGauss μ P (k ^ 20) t σ R) x| ≤ C := by
  obtain ⟨C, c, θ, hC, hc, hθ, k₀, _, hloc⟩ :=
    smooth_gaussMaximum_moments F hU P hP μ hμ Cσ (hcσ.trans_le hcC)
  obtain ⟨A, hA, hest⟩ := smooth_exists_abs_iteratedDeriv_gridExpectation_le j
  obtain ⟨B, hB, htail⟩ := smooth_power_mul_tail_bounded hc hθ
  let L : ℝ := 8 / cσ ^ 2 + 1
  let D : ℝ := A * L ^ 2 * Real.sqrt C
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D * 16 + D * B, by positivity, k₀, ?_⟩
  intro k hk t ht σ hσ₀ hσC
  let W := scaleW μ (↑(k ^ 20 : ℕ)) t
  let v := Real.toNNReal (σ ^ 2 / W)
  have hσ := hcσ.trans_le hσ₀
  obtain ⟨hW, hm⟩ := hloc k hk t ht
  change 4 ≤ W at hW
  have hW' : 0 < W := by linarith
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  let K (R : ℝ) := ⌈R * W⌉₊
  let G (R : ℝ) := P.prod (gaussIncrLaw (GridEdge (K R)) v)
  let f (R' R : ℝ) (hR : 0 ≤ R) := smoothGaussMaximum (K := K R') μ (k ^ 20) t hR hW'.le
  have hK (R : ℝ) (hR : 1 ≤ R) : 1 ≤ K R := by
    have hh := Nat.le_ceil (R * W)
    change R * W ≤ (K R : ℝ) at hh
    have h₁ : 1 ≤ W := by linarith
    exact_mod_cast (one_le_mul_of_one_le_of_one_le hR h₁).trans hh
  have hshift (R' R : ℝ) (hR : 0 ≤ R) (hRR' : R ≤ R') (x b : ℝ)
      (z : Config 1 × (GridEdge (K R') → ℝ)) :
      f R' R hR (x + b) z = f R' R hR x (z.1, z.2 + fun _ => b / W) :=
    smooth_gaussMaximum_shift μ (k ^ 20) t hR hW'
      ((mul_le_mul_of_nonneg_right hRR' hW'.le).trans (Nat.le_ceil _)) x b z
  have hrep (R' R : ℝ) (hR : 0 ≤ R) (hRR' : R ≤ R') :
      jGauss μ P (k ^ 20) t σ R = fun x => ∫ z, f R' R hR x z ∂G R' :=
    funext (smooth_jGauss_eq_integral_larger_window μ P _ t σ hR hW'
      (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hRR' hW'.le)))
  have hmem (R' R : ℝ) (hR' : 1 ≤ R') (hR : 1 ≤ R) (x : ℝ) (hx : |x| ≤ 2) :
      MemLp (f R' R (zero_le_one.trans hR) x) 2 (G R') := by
    apply (memLp_two_iff_integrable_sq
      (smooth_measurable_gaussMaximum μ _ t _ hW'.le x).aestronglyMeasurable).mpr
    exact (hm σ hσ hσC _ (hK R' hR') x hx R hR).1
  have hcd (R : ℝ) (hR : 1 ≤ R) : ContDiff ℝ (⊤ : ℕ∞) (jGauss μ P (k ^ 20) t σ R) := by
    have hR₀ := zero_le_one.trans hR
    rw [hrep R R hR₀ le_rfl]
    exact smooth_gridExpectation_contDiff P (hK R hR) hW' hv _ (hshift R R hR₀ le_rfl)
      (hmem R R hR hR 0 (by norm_num))
  have hvar (R' R : ℝ) (hR : 1 ≤ R) (hR' : 1 ≤ R') (hRR' : R' ≤ 2 * R) :
      (smoothGridScoreVariance (K R') W v : ℝ) ^ ((j : ℝ) / 2) ≤ L ^ 2 * R ^ 2 := by
    have hvEq : (v : ℝ) = σ ^ 2 / W := Real.coe_toNNReal _ (by positivity)
    have hKbound : (K R' : ℝ) ≤ (2 * R + 1) * W := by
      have ha := Nat.ceil_lt_add_one (show 0 ≤ R' * W by positivity)
      change (K R' : ℝ) < R' * W + 1 at ha
      nlinarith only [ha, mul_le_mul_of_nonneg_right hRR' hW'.le, hW]
    have hS : (smoothGridScoreVariance (K R') W v : ℝ) ≤ (L - 1) * R := by
      rw [smoothGridScoreVariance, Real.coe_toNNReal _ (by positivity), hvEq]
      have hd : W ^ 2 * (σ ^ 2 / W) = W * σ ^ 2 := by field_simp
      rw [hd]
      apply (div_le_iff₀ (by positivity)).mpr
      have hsq := pow_le_pow_left₀ hcσ.le hσ₀ 2
      have hDen : 8 * R * W ≤ 8 / cσ ^ 2 * (R * (W * σ ^ 2)) := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (sq_pos_of_pos hcσ)).mpr
        have hprod := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 8 * R * W by positivity)
        convert hprod using 1
        ring
      have hLdef : L - 1 = 8 / cσ ^ 2 := by dsimp [L]; ring
      rw [hLdef, mul_assoc]
      have haux := mul_le_mul_of_nonneg_right (show 2 * (2 * R + 1) ≤ 8 * R by linarith) hW'.le
      exact (mul_le_mul_of_nonneg_left hKbound (by norm_num)).trans
        ((by linarith only [haux] : 2 * ((2 * R + 1) * W) ≤ 8 * R * W).trans hDen)
    have hexp : (j : ℝ) / 2 ≤ 2 := by
      have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
      linarith
    have h1 : 1 ≤ L * R := by
      have hL' : 1 ≤ L := by dsimp [L]; linarith only [show 0 ≤ 8 / cσ ^ 2 by positivity]
      exact one_le_mul_of_one_le_of_one_le hL' hR
    calc
      _ ≤ (L * R) ^ ((j : ℝ) / 2) := Real.rpow_le_rpow (by positivity)
        (hS.trans (by nlinarith only [hR])) (by positivity)
      _ ≤ (L * R) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hexp
      _ = _ := by rw [Real.rpow_two, mul_pow]
  intro R hR
  refine ⟨hcd R (by linarith), ?_⟩
  intro x hx₁
  have hx : |x| ≤ 2 := hx₁.trans (by norm_num)
  let g (r : ℝ) := iteratedDeriv j (jGauss μ P (k ^ 20) t σ r) x
  apply smooth_bounded_of_dyadic g (A := D * 16) (B := D * B) (by positivity) ?_ ?_ R hR
  · intro r hr hr₄
    have hr₁ : 1 ≤ r := by linarith
    have hr₀ := zero_le_one.trans hr₁
    dsimp only [g]
    rw [hrep r r hr₀ le_rfl]
    refine (hest P (hK r hr₁) hW' hv _ (hshift r r hr₀ le_rfl) x
      (hmem r r hr₁ hr₁ x hx)).trans ?_
    have hM := (hm σ hσ hσC (K r) (hK r hr₁) x hx r hr₁).2.1
    change ∫ z, f r r hr₀ x z ^ 2 ∂G r ≤ C at hM
    have hvb := hvar r r hr₁ hr₁ (by linarith)
    have hrb : r ^ 2 ≤ 16 := (pow_le_pow_left₀ hr₀ hr₄ 2).trans_eq (by norm_num)
    calc
      _ ≤ A * (L ^ 2 * r ^ 2) * Real.sqrt C := by gcongr
      _ = D * r ^ 2 := by dsimp only [D]; ring
      _ ≤ D * 16 := mul_le_mul_of_nonneg_left hrb hD.le
  · intro r hr
    let l := r / 2
    have hl : 1 ≤ l := by dsimp [l]; linarith
    have hr₁ : 1 ≤ r := by linarith
    have hlr : l ≤ r := by dsimp [l]; linarith
    have hl₀ := zero_le_one.trans hl
    have hr₀ := zero_le_one.trans hr₁
    let fΔ (b : ℝ) (z : Config 1 × (GridEdge (K r) → ℝ)) :=
      f r r hr₀ b z - f r l hl₀ b z
    have hΔ b d z : fΔ (b + d) z = fΔ b (z.1, z.2 + fun _ => d / W) := by
      simp only [fΔ, hshift r r hr₀ le_rfl, hshift r l hl₀ hlr]
    have hi (b : ℝ) (hb : |b| ≤ 2) :
        Integrable (f r r hr₀ b) (G r) ∧ Integrable (f r l hl₀ b) (G r) :=
      ⟨(hmem r r hr₁ hr₁ b hb).integrable (by norm_num),
        (hmem r l hr₁ hl b hb).integrable (by norm_num)⟩
    have hfun : (fun b => ∫ z, fΔ b z ∂G r) =ᶠ[𝓝 x]
        jGauss μ P (k ^ 20) t σ r - jGauss μ P (k ^ 20) t σ l := by
      have habs : Continuous (fun b : ℝ => |b|) := continuous_abs
      have hnear := habs.continuousAt.eventually_lt (continuousAt_const (y := (2 : ℝ)))
        (show |x| < 2 by linarith)
      filter_upwards [hnear] with b hb
      rw [Pi.sub_apply, hrep r r hr₀ le_rfl, hrep r l hl₀ hlr,
        ← integral_sub (hi b hb.le).1 (hi b hb.le).2]
    have he := hest P (hK r hr₁) hW' hv fΔ hΔ x
      ((hmem r r hr₁ hr₁ x hx).sub (hmem r l hr₁ hl x hx))
    rw [hfun.iteratedDeriv_eq j, iteratedDeriv_sub ((hcd r hr₁).of_le (by simp)).contDiffAt
      ((hcd l hl).of_le (by simp)).contDiffAt] at he
    refine he.trans ?_
    have hM := (hm σ hσ hσC (K r) (hK r hr₁) x hx l hl).2.2 r hlr
    change ∫ z, fΔ x z ^ 2 ∂G r ≤ _ at hM
    have hvb := hvar r l hl hr₁ (by dsimp [l]; linarith)
    calc
      _ ≤ A * (L ^ 2 * l ^ 2) * Real.sqrt (C * Real.exp (-(c * l ^ θ))) := by gcongr
      _ = D * (l ^ 2 * Real.exp (-(c * l ^ θ) / 2)) := by
        rw [Real.sqrt_mul hC.le, ← Real.exp_half]
        dsimp only [D]
        ring
      _ ≤ D * B / l := by rw [mul_div_assoc]; gcongr; exact htail l hl

end FPPCurvature
