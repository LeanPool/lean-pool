/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorFill.Upper
import LeanPool.FPPFluctuations.Lattice.CorFill.Lower
import LeanPool.FPPFluctuations.Lattice.CorFill.Refill
import LeanPool.FPPFluctuations.Lattice.CorFill.Scale
import LeanPool.FPPFluctuations.Lattice.LocTest.Tail
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Probability that a vertex fails the fine tests or the conditional mass threshold
(corridors.tex, lines 326–332). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem cor_measure_not_good_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℕ) (hK : 10 ≤ K) :
    ∃ (K' : ℕ) (U C c D : ℝ), K < K' ∧ 0 < U ∧ 2 ≤ C ∧ 0 < c ∧ 1 ≤ D ∧
      ∀ (k N : ℤ), |k| ≤ 1 → ∀ (L h : ℝ), 2 ≤ L → C * L ^ D ≤ h →
      let ℓ := ⌈L * h⌉₊
      10 * (ℓ : ℤ) ≤ N → ∀ x : Vertex 1, corInStrip k 0 N x →
        P {ω | ¬corGood P μ k N x (K * ℓ) (K' * ℓ) h (U * h) ω} ≤
          ENNReal.ofReal (C * Real.exp (-(c * h / L ^ D))) := by
  obtain ⟨K', M, c₁, hKK', hM, hc₁, hlower⟩ :=
    corFill_measure_not_lower_le F hexp hzero P hP μ hμ K (by omega)
  obtain ⟨a, B, c₀, ha, hB, hc₀, hupper⟩ :=
    corFill_measure_not_upper_le F hexp hzero P hP μ hμ
  obtain ⟨U, Q, T, hU, hQ, hT, hscales⟩ := corFill_fine_scales ha hB hM hc₀ hc₁ K hK
  let c := 1 / (2 * Q)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨R, hR⟩ := eventually_atTop.mp (locTest_eventually_power_mul_exp_le
    (q := 1 / 2) (by norm_num) hc 8)
  let A := 1 + B + 101 * (1 + M)
  let C := max (max 2 (max R T)) (A * (4 * K + 1)^4)
  have hC : 2 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hCR : R ≤ C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_left ..))
  have hCT : T ≤ C := (le_max_right ..).trans ((le_max_right ..).trans (le_max_left ..))
  refine ⟨K', U, C, c, 8, hKK', hU, hC, hc, by norm_num, ?_⟩
  intro k N hk L h hL hh ℓ hN x hx
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 < L := by linarith
  rw [Real.rpow_ofNat] at hh ⊢
  have hL8 : 1 ≤ L ^ (8 : ℕ) := one_le_pow₀ hL₁
  have hCh : C ≤ h := (le_mul_of_one_le_right (by linarith) hL8).trans hh
  have hh₁ : 1 ≤ h := by linarith
  have hh₀ : 0 < h := by linarith
  let v := h / (Q * L ^ (4 : ℕ))
  obtain ⟨m, n, δ, d, hm, hmN, hmr, hn, hv, hvr, hvc₀, hvc₁, hstep, hcost, hthreshold,
    hlowert, hub⟩ := hscales (L := L) (h := h) hL ((mul_le_mul_of_nonneg_right hCT (by
      positivity)).trans hh)
  have hmN' : (2 * (m : ℤ)) ≤ N := by
    have hmNInt : 2 * (m : ℤ) ≤ 10 * (ℓ : ℤ) := by exact_mod_cast hmN
    exact hmNInt.trans hN
  let Z := ENNReal.ofReal ((2 * (K * ℓ : ℝ) + 1)^4)
  let q := Real.exp (-v)
  have hdecay (j : ℕ) (b : ℝ) (hb : v ≤ b * j) : Real.exp (-(b * j)) ≤ q :=
    Real.exp_le_exp.mpr (neg_le_neg hb)
  have hlow : P {ω | ¬corFineLower μ k N x (K * ℓ) (K' * ℓ) h ∅ ω} ≤
      Z * ENNReal.ofReal ((1 + M) * q) := by
    refine (hlower k N hk x ℓ h v hv hlowert).trans (mul_le_mul_right ?_ _)
    rw [add_mul, one_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
    exact add_le_add (le_refl _) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdecay ℓ c₁
      hvc₁) hM.le))
  have hupp : P {ω | ¬corFineUpper μ k N x (K * ℓ) (U * h) ω} ≤
      Z * ENNReal.ofReal ((1 + B) * q) := by
    refine (hupper hk hmN' hx hm hmr hn hv (by simpa only [Nat.cast_mul] using hstep)
      hcost hthreshold hub).trans ?_
    rw [Nat.cast_mul]
    change Z * (ENNReal.ofReal q + ENNReal.ofReal (B * Real.exp (-(c₀ * m)))) ≤ _
    apply mul_le_mul_right
    rw [add_mul, one_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
    exact add_le_add (le_refl _) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdecay m c₀
      hvc₀) hB.le))
  have hfull := (corFill_measure_not_good_le_of_tests F P hP μ k N x (K * ℓ) (K' * ℓ) h (U * h))
  have hfull' : P {ω | ¬corGood P μ k N x (K * ℓ) (K' * ℓ) h (U * h) ω} ≤
      ENNReal.ofReal (((2 * (K * ℓ : ℝ) + 1)^4) * (A * q)) := by
    refine hfull.trans ((add_le_add hupp (add_le_add hlow (ENNReal.div_le_div_right hlow _))).trans
      ?_)
    rw [show (1 / 100 : ℝ≥0∞) = 100⁻¹ by rw [one_div], div_eq_mul_inv, inv_inv,
      mul_assoc, ← mul_add, ← mul_add]
    have h100 : ENNReal.ofReal (100 : ℝ) = 100 := by exact ENNReal.ofReal_natCast 100
    rw [← h100, ← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [A]
    ring_nf
    exact le_rfl
  refine hfull'.trans (ENNReal.ofReal_le_ofReal ?_)
  have hLh : L ≤ h := by
    have h₁ : L ≤ L ^ (8 : ℕ) := by
      simpa only [pow_one] using pow_le_pow_right₀ hL₁ (by decide : 1 ≤ 8)
    exact h₁.trans ((le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ C)).trans hh)
  have hell : (ℓ : ℝ) ≤ 2 * h^2 := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hL₀.le hh₀.le)
    dsimp only [ℓ]
    nlinarith only [hceil, mul_le_mul_of_nonneg_right hLh hh₀.le, hh₁, sq_nonneg (h - 1)]
  have hpoly : (2 * (K * ℓ : ℝ) + 1)^4 ≤ (4 * K + 1)^4 * h^8 := by
    rw [show (4 * (K : ℝ) + 1)^4 * h^8 = ((4 * K + 1) * h^2)^4 by ring]
    apply pow_le_pow_left₀ (by positivity)
    have h₁ := mul_le_mul_of_nonneg_left hell (by positivity : 0 ≤ 2 * (K : ℝ))
    nlinarith only [h₁, one_le_pow₀ hh₁ (n := 2)]
  have hcoef : c * h / L ^ (8 : ℕ) ≤ v / 2 := by
    have hL' := pow_le_pow_right₀ hL₁ (by decide : 4 ≤ 8)
    dsimp only [c, v]
    rw [div_div]
    calc
      _ = h / (Q * L ^ (8 : ℕ) * 2) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hh₀.le (by positivity) (by gcongr)
  have hsqrt : c * Real.sqrt h ≤ v / 2 := by
    dsimp only [c]
    rw [one_div, inv_mul_eq_div, mul_comm 2 Q, ← div_div]
    exact div_le_div_of_nonneg_right hvr (by norm_num)
  have hq : q ≤ Real.exp (-(c * Real.sqrt h)) * Real.exp (-(c * h / L ^ (8 : ℕ))) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have habs : h ^ (8 : ℕ) * Real.exp (-(c * Real.sqrt h)) ≤ 1 := by
    rw [Real.sqrt_eq_rpow]
    exact hR h (hCR.trans hCh)
  calc
    _ ≤ ((4 * K + 1)^4 * h^8) *
        (A * (Real.exp (-(c * Real.sqrt h)) * Real.exp (-(c * h / L ^ (8 : ℕ))))) := by
      have hA : 0 < A := by dsimp [A]; positivity
      exact mul_le_mul hpoly (mul_le_mul_of_nonneg_left hq hA.le) (by positivity) (by positivity)
    _ = (A * (4 * K + 1)^4) * (h^8 * Real.exp (-(c * Real.sqrt h))) *
        Real.exp (-(c * h / L ^ (8 : ℕ))) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      calc
        _ ≤ (A * (4 * K + 1)^4) * 1 := by
          apply mul_le_mul_of_nonneg_left habs
          dsimp only [A]
          positivity
        _ ≤ _ := by simpa only [mul_one] using le_max_right (max 2 (max R T)) _

end FPPLattice
