/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Iterate.Defs
public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Iterate.Taylor
import LeanPool.FPPFluctuations.Curvature.Brownian.Iterate.Scale
import LeanPool.FPPFluctuations.Curvature.Brownian.Iterate.Dyadic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! Power-rate convergence of the dual second differences (pl:3286–3315). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem iterate_error_power {χ β l D n : ℝ} (hχ : 0 < χ)
    (hβ : β ≤ 1 / 4) (hβχ : β ≤ χ / 4) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hD : 0 < D) (hn : (l ^ (β - 1) / D) ^ 2 ≤ n) :
    n ^ (-χ) / (l ^ β) ^ 2 ≤ D ^ (2 * χ) * l ^ β := by
  have H := Real.rpow_le_rpow_of_nonpos (by positivity) hn (neg_nonpos.mpr hχ.le)
  have he : β ≤ (β - 1) * (2 * -χ) - β * 2 := by
    nlinarith [mul_nonneg hχ.le (show 0 ≤ 1 / 4 - β by linarith)]
  calc
    _ ≤ ((l ^ (β - 1) / D) ^ 2) ^ (-χ) / (l ^ β) ^ 2 := by gcongr
    _ = D ^ (2 * χ) * l ^ ((β - 1) * (2 * -χ) - β * 2) := by
      rw [← Real.rpow_natCast_mul (by positivity) 2 (-χ), Nat.cast_ofNat,
        Real.div_rpow (by positivity) hD.le, ← Real.rpow_mul hl.le,
        ← Real.rpow_mul_natCast hl.le β 2, Nat.cast_ofNat, Real.rpow_sub hl,
        show 2 * -χ = -(2 * χ) by ring, Real.rpow_neg hD.le, div_inv_eq_mul, mul_div_right_comm,
        mul_comm (l ^ ((β - 1) * -(2 * χ)) / l ^ (β * 2))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hl hl₁ he) (by positivity)

private theorem iterate_log_difference {s A B d e J : ℝ} (hs : 0 < s) (hd : 0 < d)
    (he : e ≤ d / 2) (hJ : d ≤ J) (hA : |s * A - J| ≤ e) (hB : |s * B - J| ≤ e) :
    0 < A ∧ |Real.log B - Real.log A| ≤ (d / 2)⁻¹ * (2 * e) := by
  have hAl : d / 2 ≤ s * A := by have := (abs_le.mp hA).1; linarith
  have hBl : d / 2 ≤ s * B := by have := (abs_le.mp hB).1; linarith
  have hAp : 0 < A := pos_of_mul_pos_right ((half_pos hd).trans_le hAl) hs.le
  have hBp : 0 < B := pos_of_mul_pos_right ((half_pos hd).trans_le hBl) hs.le
  have hlog := (convex_Ici (d / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.log) (f' := fun x => x⁻¹)
    (fun x hx => (Real.hasDerivAt_log ((half_pos hd).trans_le hx).ne').hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ((half_pos hd).trans_le hx))]
      exact inv_anti₀ (half_pos hd) hx) hAl hBl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.log_mul hs.ne' hAp.ne',
    Real.log_mul hs.ne' hBp.ne', add_sub_add_left_eq_sub] at hlog
  refine ⟨hAp, hlog.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  rw [abs_le] at hA hB ⊢
  constructor <;> linarith only [hA.1, hA.2, hB.1, hB.2]

/-- j:iterate, first part (pl:3286–3315), conditional on the Brownian comparison and smoothness
exports. The dual second differences converge at a power rate to a positive bounded limit. -/
theorem dualSecondDiff_tendsto_of_useful_of_inputs
    (h_dualProfileH_sub_jGauss_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ χ c C : ℝ, 0 < χ ∧ 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
          ∃ κ : ℝ, c ≤ κ ∧ κ ≤ C ∧ ∀ x : ℝ, |x| ≤ 1 →
            |dualProfileH μ (k ^ 20) t x -
                jGauss μ P (k ^ 20) t (Real.sqrt (2 * κ)) ((k : ℝ) ^ 20) x| ≤
              C * ((k : ℝ) ^ 20) ^ (-χ))
    (h_jGauss_curv_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (cσ Cσ : ℝ) (_hcσ : 0 < cσ) (_hcC : cσ ≤ Cσ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
          ∀ σ : ℝ, cσ ≤ σ → σ ≤ Cσ → ∀ R : ℝ, 2 ≤ R →
            ContDiff ℝ 3 (jGauss μ P (k ^ 20) t σ R) ∧
            ∀ x : ℝ, |x| ≤ 1 →
              c ≤ iteratedDeriv 2 (jGauss μ P (k ^ 20) t σ R) x ∧
              iteratedDeriv 2 (jGauss μ P (k ^ 20) t σ R) x ≤ C ∧
              |iteratedDeriv 3 (jGauss μ P (k ^ 20) t σ R) x| ≤ C)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ b₀ c C l₀ : ℝ, 0 < b₀ ∧ 0 < c ∧ 0 < C ∧ 0 < l₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
      c ≤ dualCurv μ (deriv (slopeCost μ) t) ∧ dualCurv μ (deriv (slopeCost μ) t) ≤ C ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ →
        |dualSecondDiff μ (deriv (slopeCost μ) t) l - dualCurv μ (deriv (slopeCost μ) t)| ≤
          C * l ^ b₀ := by
  obtain ⟨χ, cκ, E, hχ, hcκ, hE, k₁, hBM⟩ := h_dualProfileH_sub_jGauss_of_useful F hU P hP μ hμ
  have hcE : cκ ≤ E := by
    obtain ⟨κ, hc, hC, _⟩ := hBM k₁ le_rfl 0 (by norm_num)
    exact hc.trans hC
  obtain ⟨d, C₃, hd, hC₃, k₂, hSM⟩ := h_jGauss_curv_of_useful F hU P hP μ hμ
    (Real.sqrt (2 * cκ)) (Real.sqrt (2 * E)) (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (by linarith))
  let k₀ := max 2 (max k₁ k₂)
  obtain ⟨cQ, D, Y, hcQ, hD, hY, hselect⟩ :=
    iterate_select_scale F hU P hP μ hμ k₀ (le_max_left _ _)
  let β := min (1 / 4 : ℝ) (χ / 4)
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ₁ : β ≤ 1 / 4 := min_le_left _ _
  have hβχ : β ≤ χ / 4 := min_le_right _ _
  let H := 4096 * C₃ + 4 * E * D ^ (2 * χ)
  have hH : 0 < H := by dsimp [H]; positivity
  have hu : Tendsto (fun l : ℝ => l ^ β) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow hβ.ne'] using h
  have hy : Tendsto (fun l : ℝ => l ^ (β - 1)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  have hu₁ : Tendsto (fun l : ℝ => 2048 * l ^ β) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hu.const_mul 2048
  have hu₂ : Tendsto (fun l : ℝ => H * l ^ β) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hu.const_mul H
  have hevent : ∀ᶠ l : ℝ in 𝓝[>] 0,
      l ≤ 1 ∧ Y ≤ l ^ (β - 1) ∧ 2048 * l ^ β ≤ 1 ∧ H * l ^ β ≤ d / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
      hy.eventually (eventually_ge_atTop Y),
      hu₁.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      hu₂.eventually (Iic_mem_nhds (half_pos hd))] with l hl hly hw he
    exact ⟨hl.2.le, hly, hw, he⟩
  obtain ⟨ε, hε, hε'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hevent
  change 0 < ε at hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hsmall (a : ℝ) (ha : 0 < a) (had : a ≤ δ) :
      a ≤ 1 ∧ Y ≤ a ^ (β - 1) ∧ 2048 * a ^ β ≤ 1 ∧ H * a ^ β ≤ d / 2 :=
    hε' ⟨ha, had.trans_lt (by dsimp [δ]; linarith)⟩
  let A := fun t a => dualSecondDiff μ (deriv (slopeCost μ) t) a
  have hnormalize (t a : ℝ) (ht : |t| ≤ 1) (ha : 0 < a) (haδ : a ≤ δ) :
      ∃ (n : ℕ) (Q J : ℝ), 1 ≤ n ∧
        a ^ (β - 1) ≤ Q ∧ Q ≤ 1024 * a ^ (β - 1) ∧
        cQ * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Q ∧ d ≤ J ∧ J ≤ C₃ ∧
        ∀ b, a ≤ b → b ≤ 2 * a →
          |((n : ℝ) / Q ^ 3) * A t b - J| ≤ H * a ^ β := by
    obtain ⟨ha₁, hay, hau, _⟩ := hsmall a ha haδ
    obtain ⟨k, hk, hQlo, hQhi, hnlo, hquarter⟩ := hselect t ht (a ^ (β - 1)) hay
    let n := k ^ 20
    let Q := scaleR μ n t
    have hncast : (n : ℝ) = (k : ℝ) ^ 20 := by simp [n]
    have hn₂ : 2 ≤ n := (show 2 ≤ k from (le_max_left _ _).trans hk).trans
      (le_self_pow₀ (by omega : 1 ≤ k) (by decide))
    have hnr₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
    rw [← hncast] at hQlo hQhi hnlo hquarter
    have hQ : 0 < Q := (hY.trans_le hay).trans_le hQlo
    obtain ⟨κ, hκ, hκE, hcomp⟩ := hBM k ((le_max_left k₁ k₂).trans
      ((le_max_right 2 _).trans hk)) t ht
    let f := jGauss μ P n t (Real.sqrt (2 * κ)) n
    obtain ⟨hf, hder⟩ := hSM k ((le_max_right k₁ k₂).trans
      ((le_max_right 2 _).trans hk)) t ht (Real.sqrt (2 * κ)) (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_le_sqrt (by linarith)) (n : ℝ) hnr₂
    have hf' : ContDiff ℝ 3 f := hf
    have hzero := hder 0 (by norm_num)
    refine ⟨n, Q, iteratedDeriv 2 f 0, by omega, hQlo, hQhi, hquarter, hzero.1, hzero.2.1, ?_⟩
    intro b hab hb
    have hb₀ : 0 < b := ha.trans_le hab
    have hyu : a ^ (β - 1) * a = a ^ β := by
      rw [← Real.rpow_add_one ha.ne']
      congr 1
      ring
    have hwlo : a ^ β ≤ Q * b := calc
      _ = a ^ (β - 1) * a := hyu.symm
      _ ≤ Q * b := mul_le_mul hQlo hab ha.le hQ.le
    have hwhi : Q * b ≤ 2048 * a ^ β := calc
      _ ≤ (1024 * a ^ (β - 1)) * (2 * a) := mul_le_mul hQhi hb hb₀.le (by positivity)
      _ = 2048 * a ^ β := by rw [← hyu]; ring
    have hcomp' : ∀ x : ℝ, |x| ≤ 1 → |dualProfileH μ n t x - f x| ≤ E * (n : ℝ) ^ (-χ) := by
      intro x hx
      rw [hncast]
      simpa only [f, hncast] using hcomp x hx
    refine (iterate_normalized_sub_curvature μ n t b hQ hb₀ (hwhi.trans hau) f hf' C₃
      (E * (n : ℝ) ^ (-χ)) (fun x hx => (hder x hx).2.2) hcomp').trans ?_
    have hrate := iterate_error_power hχ hβ₁ hβχ ha ha₁ hD hnlo
    have hden : 4 * (E * (n : ℝ) ^ (-χ)) / (Q * b) ^ 2 ≤
        4 * E * ((n : ℝ) ^ (-χ) / (a ^ β) ^ 2) := by
      rw [← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hwlo _)
    calc
      _ ≤ 2 * C₃ * (2048 * a ^ β) + 4 * E * (D ^ (2 * χ) * a ^ β) :=
        add_le_add (mul_le_mul_of_nonneg_left hwhi (by positivity))
          (hden.trans (mul_le_mul_of_nonneg_left hrate (by positivity)))
      _ = H * a ^ β := by dsimp [H]; ring
  let B := 1024 * δ ^ (β - 1)
  have hB : 0 < B := by dsimp [B]; positivity
  let m := (d / 2) * Y ^ 3 / (B / cQ) ^ 4
  let M := (C₃ + d / 2) * B ^ 3
  have hm : 0 < m := by dsimp [m]; positivity
  have hbase (t : ℝ) (ht : |t| ≤ 1) : m ≤ A t δ ∧ A t δ ≤ M := by
    obtain ⟨n, Q, J, hn, hQlo, hQhi, hquarter, hJlo, hJhi, hnorm⟩ :=
      hnormalize t δ ht hδ le_rfl
    have hYQ := (hsmall δ hδ le_rfl).2.1.trans hQlo
    have hQ := hY.trans_le hYQ
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnp : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
    have hnhi : (n : ℝ) ≤ (B / cQ) ^ 4 := calc
      _ = (((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4) := by
        rw [← Real.rpow_mul_natCast hnp.le]
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hcQ).2
        ((mul_comm _ _).trans_le (hquarter.trans hQhi))) _
    have hh := abs_le.mp (hnorm δ le_rfl (by linarith))
    have he := (hsmall δ hδ le_rfl).2.2.2
    have hlo : d / 2 ≤ ((n : ℝ) / Q ^ 3) * A t δ := by linarith
    have hhi : ((n : ℝ) / Q ^ 3) * A t δ ≤ C₃ + d / 2 := by linarith
    have hsolve : A t δ = (((n : ℝ) / Q ^ 3) * A t δ) * (Q ^ 3 / n) := by
      field_simp
    rw [hsolve]
    constructor
    · change d / 2 * Y ^ 3 / (B / cQ) ^ 4 ≤ _
      rw [mul_div_assoc]
      exact mul_le_mul hlo (div_le_div₀ (by positivity)
        (pow_le_pow_left₀ hY.le hYQ _) hnp hnhi) (by positivity) (le_trans (by positivity) hlo)
    · exact (mul_le_mul hhi (div_le_div₀ (by positivity)
        (pow_le_pow_left₀ hQ.le hQhi _) zero_lt_one hn₁) (by positivity) (by positivity)).trans_eq
        (by
          simp only [div_one, M, B])
  have hlocal (t a b : ℝ) (ht : |t| ≤ 1) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a)
      (hbδ : b ≤ δ) :
      0 < A t a ∧ |Real.log (A t b) - Real.log (A t a)| ≤ ((d / 2)⁻¹ * (2 * H)) * b ^ β := by
    have haδ := hab.trans hbδ
    obtain ⟨n, Q, J, hn, hQlo, _, _, hJlo, _, hnorm⟩ := hnormalize t a ht ha haδ
    have hQ := hY.trans_le ((hsmall a ha haδ).2.1.trans hQlo)
    have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h := iterate_log_difference (div_pos hnp (pow_pos hQ _)) hd
      (hsmall a ha haδ).2.2.2 hJlo (hnorm a le_rfl (by linarith)) (hnorm b hab hb)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [mul_assoc, show 2 * (H * a ^ β) = (2 * H) * a ^ β by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hab hβ.le) (by positivity)) (by
      positivity)
  obtain ⟨c, C, hc, hC, hlimit⟩ := iterate_limit_of_log_steps A hβ
    (K := (d / 2)⁻¹ * (2 * H)) (by positivity) hδ hm
    (fun t ht a ha haδ => (hlocal t a a ht ha le_rfl (by linarith) haδ).1)
    hbase (fun t ht a b ha hab hb hbδ => (hlocal t a b ht ha hab hb hbδ).2)
  refine ⟨β, c, C, δ, hβ, hc, hC, hδ, fun t ht => ?_⟩
  obtain ⟨V, hV, hlow, hhigh, hrate⟩ := hlimit t ht
  have hcurv : dualCurv μ (deriv (slopeCost μ) t) = V := hV.limUnder_eq
  exact hcurv.symm ▸ ⟨hlow, hhigh, hrate⟩

end FPPCurvature
