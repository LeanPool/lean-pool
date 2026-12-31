/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.PhaseLineReadback
public import LeanPool.C182DirectionalRank.PhaseProperBounds
import Mathlib.Tactic

/-! Signed full-hole contrast at the zero and pi phase settings. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory C182TriadOp U22V
open C182Joint (Config)
open scoped ENNReal

namespace C182FiniteTag

private theorem zero_phase_sector :
    ∃ q : ℂ, ‖q‖ = 1 ∧ q.re = 1/2 ∧ -(q^3) = 1 := by
  let t := Real.pi / 3
  let q := Complex.exp ((t : ℂ) * Complex.I)
  refine ⟨q, Complex.norm_exp_ofReal_mul_I t, ?_, ?_⟩
  · exact (Complex.exp_ofReal_mul_I_re t).trans Real.cos_pi_div_three
  · have triple : (3 : ℂ) * (t : ℂ) = (Real.pi : ℂ) := by
      exact_mod_cast (show (3 : ℝ) * t = Real.pi by dsimp [t]; ring)
    have eq : q^3 = -1 := by
      dsimp only [q]
      rw [← Complex.exp_natCast_mul]
      simpa only [Nat.cast_ofNat, ← mul_assoc, triple] using Complex.exp_pi_mul_I
    rw [eq, neg_neg]

/-- The printed positive endpoint contrast for a common transversal.
The same two physical witnesses give all proper-mask equalities, the signed
difference of irreducible excesses, and the full-hole log-ratio. -/
theorem actual_round_signed_endpoint_contrast
    {D : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Fin 3 → Set (Site (D + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (x nu : Site (D + 2)) (hnu : ‖nu‖ = 1)
    (hit : ∀ i, ∃ r : ℝ, x + r • nu ∈ Ω i) :
    let A : Set (Site (D+2)) := Metric.ball 0 a
    let S : Finset (Fin 3) := Finset.univ
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∃ P Q : Measure (Config (ProbePoint (D+2) S)),
        IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
        (∀ U : Finset (Fin 3), 0 < commonMaskedHole P U ∧
          commonMaskedHole P U = ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag (-1)) U Ω A R n) ∧
        (∀ U : Finset (Fin 3), 0 < commonMaskedHole Q U ∧
          commonMaskedHole Q U = ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag 1) U Ω A R n) ∧
        (∀ U : Finset (Fin 3), U ≠ S → commonMaskedHole P U = commonMaskedHole Q U) ∧
        nativePhaseJ3 P - nativePhaseJ3 Q = Real.log (commonMaskedHole Q S / commonMaskedHole P S) ∧
        c * R^(D+3) ≤ Real.log (commonMaskedHole Q S / commonMaskedHole P S) ∧
        Real.log (commonMaskedHole Q S / commonMaskedHole P S) ≤ C * R^(D+3) ∧
        c * R^(D+3) ≤ nativePhaseJ3 P ∧ nativePhaseJ3 P ≤ C * R^(D+3) ∧
        |nativePhaseJ3 Q| ≤ C * R^(D+2) := by
  classical
  intro A S
  obtain ⟨c, C, hc, hC, hBounds⟩ := actual_round_phase_uniform_crossover_of_dependent_pi a ha Ω
    op bound sep x nu hnu (transversal_pi_dependent Ω x nu hit)
  let hA : volume A ≠ ⊤ := (measure_ball_lt_top (μ := volume)).ne
  have hd : 0 < D+2 := by omega
  have meas (i : Fin 3) : MeasurableSet (Ω i) := (op i).measurableSet
  have ma : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have ab : Bornology.IsBounded A := Metric.isBounded_ball
  obtain ⟨K01, hK01, hPair01⟩ := actual_proper_phase_excess_ceiling hd Ω A meas bound sep hA ma ab
    {0, 1} (by decide)
  obtain ⟨K12, hK12, hPair12⟩ := actual_proper_phase_excess_ceiling hd Ω A meas bound sep hA ma ab
    {1, 2} (by decide)
  obtain ⟨K20, hK20, hPair20⟩ := actual_proper_phase_excess_ceiling hd Ω A meas bound sep hA ma ab
    {2, 0} (by decide)
  let K := K01+K12+K20
  have hK : 0 ≤ K := add_nonneg (add_nonneg hK01 hK12) hK20
  obtain ⟨q, hq, hqr, hqphase⟩ := zero_phase_sector
  let L := 1 + Real.log (2:ℝ)
  have hL : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by norm_num))
  let U := 2*C+C*L+K
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨c/2, U, by positivity, hU, ?_⟩
  filter_upwards [hBounds, eventually_ge_atTop (1:ℝ), eventually_ge_atTop (Real.log (2:ℝ)),
    eventually_ge_atTop (2*C*L/c), eventually_ge_atTop (2*K/c)] with R hR hR1 hRLog hLarge hLargeJ
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hp2 : 0 ≤ R^(D+2) := pow_nonneg hR0.le _
  have hp3 : 0 ≤ R^(D+3) := pow_nonneg hR0.le _
  have boundU : 2*C ≤ U := by dsimp [U]; linarith only [mul_nonneg hC.le hL.le, hK]
  obtain ⟨P, hP, hPm, hPl, hPu⟩ := hR 1 (by simp) (by norm_num)
  obtain ⟨Q, hQ, hQm, hQl, hQu⟩ := hR q hq hqr.ge
  have hPm' (U : Finset (Fin 3)) : 0 < commonMaskedHole P U ∧
      commonMaskedHole P U = ∑' n, (-1:ℝ)^n*modeCoefficient (unitPhaseTag (-1)) U Ω A R n := by
    simpa only [one_pow] using hPm U (Finset.subset_univ U)
  have hQm' (U : Finset (Fin 3)) : 0 < commonMaskedHole Q U ∧
      commonMaskedHole Q U = ∑' n, (-1:ℝ)^n*modeCoefficient (unitPhaseTag 1) U Ω A R n := by
    simpa only [hqphase] using hQm U (Finset.subset_univ U)
  have hPiEnv : nativePhaseEnvelope R (1-(1:ℂ).re) = 1+R := by
    simpa only [Complex.one_re, sub_self] using nativePhaseEnvelope_zero R
  have hZeroEnv : nativePhaseEnvelope R (1-q.re) = L := by
    rw [hqr, show (1:ℝ)-1/2 = 1/2 by norm_num,
      nativePhaseEnvelope_pos (by norm_num : (0:ℝ) < 1/2),
      show (1:ℝ)/(1/2) = 2 by norm_num, min_eq_right hRLog]
  rw [hPiEnv] at hPl hPu
  rw [hZeroEnv] at hQl hQu
  have hPairs (U : Finset (Fin 3)) (hU : U ≠ S) : commonMaskedHole P U = commonMaskedHole Q U :=
    actual_proper_unitPhase_mask_eq (-1) 1 (by simp) (by simp) Ω A R P Q
      (fun V _ => hPm' V) (fun V _ => hQm' V) U hU
  obtain ⟨hJ, hF⟩ := commonMasked_signed_triad_contrast P Q
    (fun U => (hPm' U).1) (fun U => (hQm' U).1) hPairs
  have pair_sum (z : ℂ) (hz : ‖z‖ = 1) (W : Measure (Config (ProbePoint (D+2) S)))
      (hm : ∀ V : Finset (Fin 3), commonMaskedHole W V =
        ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z) V Ω A R n) :
      let p :=
        nativePhaseExcessOn W {0, 1} + nativePhaseExcessOn W {1, 2} + nativePhaseExcessOn W {2, 0}
      0 ≤ p ∧ p ≤ K*R^(D+2) := by
    obtain ⟨h01, b01⟩ := hPair01 R hR0 z hz W hm
    obtain ⟨h12, b12⟩ := hPair12 R hR0 z hz W hm
    obtain ⟨h20, b20⟩ := hPair20 R hR0 z hz W hm
    exact ⟨add_nonneg (add_nonneg h01 h12) h20,
      by dsimp [K]; linarith only [b01, b12, b20]⟩
  obtain ⟨hPS0, hPS⟩ := pair_sum (-1) (by simp) P (fun V => (hPm' V).2)
  obtain ⟨hQS0, hQS⟩ := pair_sum 1 (by simp) Q (fun V => (hQm' V).2)
  have hQ0 : 0 ≤ commonMaskedExcess Q :=
    (mul_nonneg (mul_nonneg hc.le hp2) hL.le).trans hQl
  have hPiUp : commonMaskedExcess P ≤ U * R^(D+3) := by
    have small : C*(1+R) ≤ 2*C*R := by nlinarith only [hC, mul_nonneg hC.le (sub_nonneg.mpr hR1)]
    have weighted := mul_le_mul_of_nonneg_right small hp2
    have hStep : C*R^(D+2)*(1+R) ≤ (2*C)*R^(D+3) := by
      rw [show R^(D+3) = R^(D+2)*R from pow_succ R (D+2)]
      nlinarith only [weighted]
    exact hPu.trans (hStep.trans (mul_le_mul_of_nonneg_right boundU hp3))
  refine ⟨P, Q, hP, hQ, hPm', hQm', hPairs, hJ.trans hF, ?_, ?_, ?_, ?_, ?_⟩
  · have scale := (div_le_iff₀ hc).mp hLarge
    have small : (c/2)*R ≤ c*(1+R)-C*L := by nlinarith only [scale, hc]
    have weighted := mul_le_mul_of_nonneg_right small (pow_nonneg (zero_le_one.trans hR1) (D+2))
    rw [← hF, show D+3 = D+2+1 by omega, pow_succ]
    calc
      c / 2 * (R^(D+2)*R) ≤ c*R^(D+2)*(1+R) - C*R^(D+2)*L := by nlinarith only [weighted]
      _ ≤ commonMaskedExcess P - commonMaskedExcess Q := sub_le_sub hPl hQu
  · rw [← hF]
    exact (sub_le_self _ hQ0).trans hPiUp
  · have scale := (div_le_iff₀ hc).mp hLargeJ
    have small : (c/2)*R ≤ c*(1+R)-K := by nlinarith only [scale, hc]
    have weighted := mul_le_mul_of_nonneg_right small hp2
    rw [show R^(D+3) = R^(D+2)*R from pow_succ R (D+2), nativePhaseJ3]
    calc
      _ ≤ c*R^(D+2)*(1+R) - K*R^(D+2) := by nlinarith only [weighted]
      _ ≤ _ := by linarith only [hPl, hPS]
  · unfold nativePhaseJ3
    linarith only [hPiUp, hPS0]
  · have hUa : C*L ≤ U := by dsimp [U]; linarith only [hC, hK]
    have hUb : K ≤ U := by dsimp [U]; linarith only [hC, mul_nonneg hC.le hL.le]
    have hQupper : commonMaskedExcess Q ≤ U*R^(D+2) := by
      exact hQu.trans (by rw [mul_right_comm C]; exact mul_le_mul_of_nonneg_right hUa hp2)
    have hQU := hQS.trans (mul_le_mul_of_nonneg_right hUb hp2)
    rw [abs_le, nativePhaseJ3]
    exact ⟨by linarith only [hQ0, hQU], by linarith only [hQupper, hQS0]⟩

end C182FiniteTag
