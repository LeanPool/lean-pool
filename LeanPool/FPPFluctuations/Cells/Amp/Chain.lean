/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Cited.IsOs
import LeanPool.FPPFluctuations.Cells.Amp.Geometry
import LeanPool.FPPFluctuations.Cells.Amp.Moment
import LeanPool.FPPFluctuations.Cells.Amp.Steps
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.Chain
import Mathlib.Tactic.Positivity

/-! # The chain moment from short-step cell bounds -/

public section

open IsotropicVariance IsotropicVariance.Paper Set MeasureTheory ProbabilityTheory
open FPPFluctuations.Strip
open scoped ENNReal

namespace FPPFluctuations.Cells

private def ampRow {n : ℕ} (d : Fin n → ℤ) (i : Fin (n + 1)) : ℤ :=
  ∑ j : Fin n, if (j : ℕ) < (i : ℕ) then d j else 0

private theorem ampRow_zero {n : ℕ} (d : Fin n → ℤ) : ampRow d 0 = 0 := by
  simp [ampRow]

private theorem ampRow_sub {n : ℕ} (d : Fin n → ℤ) (i : Fin n) :
    ampRow d i.succ - ampRow d i.castSucc = d i := by
  classical
  rw [ampRow, ampRow, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin n, if j = i then d j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fin.val_succ, Fin.val_castSucc]
      rcases lt_trichotomy j i with hj | rfl | hj
      · have hji : (j : ℕ) < (i : ℕ) := hj
        simp [hji, Nat.lt_succ_of_lt hji, ne_of_lt hj]
      · simp
      · have hji : (i : ℕ) < (j : ℕ) := hj
        simp [show ¬ (j : ℕ) < (i : ℕ) + 1 by omega, show ¬ (j : ℕ) < (i : ℕ) by omega,
          ne_of_gt hj]
    _ = _ := by simp

private theorem ampRow_recovers {n : ℕ} (j : Fin (n + 1) → ℤ) (hj : j 0 = 0) :
    ampRow (fun i => j i.succ - j i.castSucc) = j := by
  funext i
  induction i using Fin.induction with
  | zero => rw [ampRow_zero, hj]
  | succ i ih =>
    have h := ampRow_sub (fun i => j i.succ - j i.castSucc) i
    rw [ih] at h
    exact sub_left_inj.mp h

private theorem amp_TRV_le_row {n : ℕ} (X : Setting 1) (a : ℝ) (ω : X.Ω) (Z : Fin n → ℝ)
    (hZ : ∀ i : Fin n, X.passTime ω (((i : ℝ) * a) • e₁) ((((i : ℝ) * a) + a) • e₁) ≤
      a + Z i) :
    X.TRV (n * a) ω - n * a ≤ ∑ i, Z i := by
  have h := Proofs.SlabComparison.passage_le_sum_chain X ω n
    (fun i : Fin (n + 1) => ((i : ℝ) * a) • e₁)
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_smul, Fin.val_last, Fin.val_castSucc,
    Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h
  change X.TRV (n * a) ω ≤ _ at h
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hZ i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hh
  linarith only [h, hh]

private theorem amp_row_cut_bound {n : ℕ} (hn : 1 ≤ n) (X : Setting 1)
    {a w Q p K : ℝ} (ha : 0 < a) (hw : 0 < w) (hQ : 1 ≤ Q) (ω : X.Ω)
    (Z : Fin n → ℤ → ℤ → ℝ)
    (hZ : ∀ (i : Fin n) (j k : ℤ) (x y : Pt 1),
      x ∈ vseg ((i : ℝ) * a) (j * w) w → y ∈ vseg ((i : ℝ) * a + a) (k * w) w →
      a + p * Q * |((k - j : ℤ) : ℝ)| - K * Q - Z i j k ≤ X.passTime ω x y) :
    ∃ d : Fin n → ℤ, (n * a - X.TRV (n * a) ω) / Q ≤
      n * (1 + K) + (∑ i, Z i (ampRow d i.castSucc) (ampRow d i.succ) / Q) -
        ∑ i, p * |(d i : ℝ)| := by
  obtain ⟨x, j, hj, hx, hsum⟩ := amp_exists_cut_cells X ω hn ha hw
  let d : Fin n → ℤ := fun i => j i.succ - j i.castSucc
  refine ⟨d, ?_⟩
  have he : ampRow d = j := ampRow_recovers j hj
  simp only [he]
  have hcut (i : Fin n) :
      a + p * Q * |(d i : ℝ)| - K * Q - Z i (j i.castSucc) (j i.succ) ≤
          X.passTime ω (x i.castSucc) (x i.succ) := by
    refine hZ i _ _ _ _ (hx i.castSucc) ?_
    simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hx i.succ
  have h := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcut i)).trans hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hQ0 := zero_lt_one.trans_le hQ
  rw [div_le_iff₀ hQ0]
  rw [← Finset.sum_div]
  have hmain : (n : ℝ) * a - X.TRV (n * a) ω ≤
      1 + n * K * Q + (∑ i, Z i (j i.castSucc) (j i.succ)) -
        (∑ i, p * |(d i : ℝ)|) * Q := by
    rw [← Finset.mul_sum]
    nlinarith only [h]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 1 ≤ (n : ℝ) * Q := by simpa only [one_mul] using mul_le_mul hnR hQ zero_le_one (by
    positivity)
  have he' : (n * (1 + K) + (∑ i, Z i (j i.castSucc) (j i.succ)) / Q -
      ∑ i, p * |(d i : ℝ)|) * Q =
      n * (1 + K) * Q + (∑ i, Z i (j i.castSucc) (j i.succ)) -
        (∑ i, p * |(d i : ℝ)|) * Q := by field_simp
  rw [he']
  nlinarith only [hmain, h₁]

private theorem amp_exp_chain_of_steps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
 {n b : ℕ} (hn : 1 ≤ n) (hb : 0 < b) (color : Fin n → Fin b)
    {K p η Q : ℝ} (hK : 0 ≤ K) (hp : 0 < p) (hη : 0 < η)
    (Z : Fin n → ℤ → ℤ → Ω → ℝ) (hm : ∀ i j k, Measurable (Z i j k))
    (hi : ∀ (j k : Fin n → ℤ) (r : Fin b),
      iIndepFun (fun i : {i // color i = r} => Z i.val (j i.val) (k i.val)) P)
    (hmom : ∀ i j k, ∫⁻ ω, ENNReal.ofReal (Real.exp ((b : ℝ) * (η * Z i j k ω / Q))) ∂P ≤ 2)
    (Y : Ω → ℝ)
    (hY : ∀ᵐ ω ∂P, Y ω / Q ≤ ∑ i, Z i 0 0 ω / Q ∧
      ∃ d : Fin n → ℤ, -Y ω / Q ≤
        n * (1 + K) + (∑ i, Z i (ampRow d i.castSucc) (ampRow d i.succ) ω / Q) -
          ∑ i, p * |(d i : ℝ)|) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (η * |Y ω| / Q)) ∂P ≤
      ENNReal.ofReal ((4 * Real.exp (η * (1 + K)) *
        (∑' d : ℤ, Real.exp (-(η * p) * |(d : ℝ)|))) ^ n) := by
  let W (d : ℤ) := ENNReal.ofReal (Real.exp (-(η * p) * |(d : ℝ)|))
  let G := ∑' d : ℤ, Real.exp (-(η * p) * |(d : ℝ)|)
  have hG := amp_summable_jump_weight (mul_pos hη hp)
  have hG1 : 1 ≤ G := by
    have h := hG.le_tsum (0 : ℤ) (fun i _ => (Real.exp_pos _).le)
    simpa only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero] using h
  have hG' : (∑' d, W d) = ENNReal.ofReal G :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hG).symm
  let R (j k : Fin n → ℤ) (ω : Ω) :=
    ENNReal.ofReal (Real.exp (∑ i, η * Z i (j i) (k i) ω / Q))
  have hRm (j k : Fin n → ℤ) : Measurable (R j k) :=
    (Finset.measurable_fun_sum _ fun i _ => ((hm i _ _).const_mul η).div_const Q).exp.ennreal_ofReal
  have hR (j k : Fin n → ℤ) : ∫⁻ ω, R j k ω ∂P ≤ (2 : ℝ≥0∞) ^ n := by
    let f (i : Fin n) (ω : Ω) := η * Z i (j i) (k i) ω / Q
    have hf (i : Fin n) : Measurable (f i) := ((hm i _ _).const_mul η).div_const Q
    have hfi (r : Fin b) : iIndepFun (fun i : {i // color i = r} => f i.val) P :=
      (hi j k r).comp (fun _ x => η * x / Q) (fun _ => (measurable_id.const_mul η).div_const Q)
    exact amp_lintegral_exp_colored hb color f hf hfi (fun i => hmom i _ _)
  let F (d : Fin n → ℤ) (ω : Ω) :=
    (∏ i, W (d i)) * R (fun i => ampRow d i.castSucc) (fun i => ampRow d i.succ) ω
  have hFm (d : Fin n → ℤ) : Measurable (F d) := (hRm _ _).const_mul _
  let E := ENNReal.ofReal (Real.exp (η * (1 + K)))
  let H := ENNReal.ofReal (Real.exp (η * (1 + K)) * G)
  have hE : E ^ n = ENNReal.ofReal (Real.exp (η * ((n : ℝ) * (1 + K)))) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    congr 2
    ring
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (η * |Y ω| / Q)) ≤
      R 0 0 ω + E ^ n * ∑' d, F d ω := by
    filter_upwards [hY] with ω hω
    by_cases h : 0 ≤ Y ω
    · refine le_add_right ((ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) :
        ENNReal.ofReal (Real.exp (η * |Y ω| / Q)) ≤ R 0 0 ω)
      have hh := mul_le_mul_of_nonneg_left hω.1 hη.le
      rw [abs_of_nonneg h, mul_div_assoc]
      simpa only [R, Pi.zero_apply, mul_div_assoc, Finset.mul_sum] using hh
    · obtain ⟨d, hd⟩ := hω.2
      refine le_add_left (le_trans ?_ (mul_le_mul_right (le_tsum _ d) _))
      have hh := mul_le_mul_of_nonneg_left hd hη.le
      have he : η * (n * (1 + K) + (∑ i, Z i (ampRow d i.castSucc) (ampRow d i.succ) ω / Q) -
          ∑ i, p * |(d i : ℝ)|) = η * (n * (1 + K)) +
            (∑ i, -(η * p) * |(d i : ℝ)|) + (∑ i, η * Z i (ampRow d i.castSucc) (ampRow d i.succ) ω
              / Q) := by
        simp only [← Finset.mul_sum, mul_div_assoc]
        ring
      rw [he] at hh
      rw [abs_of_neg (lt_of_not_ge h), hE]
      dsimp only [F, R]
      simp only [W, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ← Real.exp_sum, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by simpa only [mul_div_assoc,
        add_assoc] using hh))
  have hFm' : Measurable (fun ω => ∑' d, F d ω) := Measurable.tsum hFm
  have hsum : ∑' d, (∫⁻ ω, F d ω ∂P) ≤ (ENNReal.ofReal G) ^ n * 2 ^ n := by
    calc
      _ ≤ ∑' d : Fin n → ℤ, (∏ i, W (d i)) * (2 : ℝ≥0∞) ^ n := by
        apply tsum_le_tsum
        intro d
        dsimp only [F]
        rw [lintegral_const_mul _ (hRm _ _)]
        exact mul_le_mul_right (hR _ _) _
      _ = _ := by rw [ENNReal.tsum_mul_right, amp_tsum_jump_prod, hG']
  have hH : E * ENNReal.ofReal G = H := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hH1 : 1 ≤ H := by
    have h : 1 ≤ Real.exp (η * (1 + K)) := Real.one_le_exp (by positivity)
    rw [← ENNReal.ofReal_one]
    have hh := mul_le_mul h hG1 zero_le_one (Real.exp_pos _).le
    exact ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using hh)
  calc
    _ ≤ ∫⁻ ω, R 0 0 ω + E ^ n * ∑' d, F d ω ∂P := lintegral_mono_ae hpt
    _ ≤ (2 : ℝ≥0∞) ^ n + (2 * H) ^ n := by
      rw [lintegral_add_left (hRm _ _), lintegral_const_mul _ hFm', lintegral_tsum
        (fun d => (hFm d).aemeasurable)]
      refine add_le_add (hR _ _) ((mul_le_mul_right hsum _).trans_eq ?_)
      rw [mul_pow, ← mul_assoc, ← mul_pow, hH, mul_comm]
    _ ≤ (4 * H) ^ n := by
      have h := pow_le_pow_left (show (2 : ℝ≥0∞) ≤ 2 * H by
        simpa only [mul_one] using mul_le_mul_right hH1 2) n
      have h₂ : (2 : ℝ≥0∞) ≤ 2 ^ n := by
        simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ≥0∞) ≤ 2 by norm_num) hn
      calc
        _ ≤ (2 * H) ^ n + (2 * H) ^ n := add_le_add h le_rfl
        _ = 2 * (2 * H) ^ n := (two_mul _).symm
        _ ≤ 2 ^ n * (2 * H) ^ n := mul_le_mul_left h₂ _
        _ = _ := by rw [← mul_pow, ← mul_assoc]; norm_num
    _ = _ := by
      have hbase : 4 * H = ENNReal.ofReal (4 * Real.exp (η * (1 + K)) * G) := by
        rw [← show ENNReal.ofReal (4 : ℝ) = 4 by norm_num]
        dsimp only [H]
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]
      rw [hbase, ← ENNReal.ofReal_pow (by positivity)]

/-- Uniform small-parameter estimate for an arbitrary number of identical steps
at a scale where the two-cell estimate applies. -/
theorem amp_exists_chain_moment (m M C : ℝ) (hm : 0 < m) (hC : 0 < C) :
    ∃ η D : ℝ, 0 < η ∧ 1 ≤ D ∧ ∀ (X : Setting 1)
      (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n : ℕ), 1 ≤ n →
      ∀ a Q : ℝ, 1 ≤ Q → Q ≤ a →
      (∀ (t : ℝ) (j k : ℤ), |((k - j : ℤ) : ℝ)| * Real.sqrt (a * Q) ≤ (4 + 4 / m) * a →
        Cited.IsOs X.P 1 (C * Q) (cellDev X (vseg t (j * Real.sqrt (a * Q)) (Real.sqrt (a * Q)))
          (vseg (t + a) (k * Real.sqrt (a * Q)) (Real.sqrt (a * Q))))) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (η * |X.TRV (n * a) ω - n * a| / Q)) ∂X.P ≤
        ENNReal.ofReal (D ^ n) := by
  let B : ℝ := 4 + 4 / m
  let R := (M * (B + 2) + 1) / m + 3
  let K := 2 / (B + 3)
  let p := min (m / 4) (1 / (B + 3))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp : 0 < p := lt_min (by positivity) (by positivity)
  obtain ⟨b, hbR⟩ := exists_nat_gt (max (2 * R + 1) 0)
  have hb : 0 < b := by exact_mod_cast (le_max_right _ _).trans_lt hbR
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let η : ℝ := 1 / ((b : ℝ) * C)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηC : (b : ℝ) * η * C ≤ 1 := by dsimp [η]; field_simp; exact le_rfl
  let D := 4 * Real.exp (η * (1 + K)) * (∑' d : ℤ, Real.exp (-(η * p) * |(d : ℝ)|))
  have hD : 1 ≤ D := by
    have hs := (amp_summable_jump_weight (mul_pos hη hp)).le_tsum (0 : ℤ)
      (fun i _ => (Real.exp_pos _).le)
    rw [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero] at hs
    have he := Real.one_le_exp (show 0 ≤ η * (1 + K) by positivity)
    dsimp [D]
    calc
      (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  refine ⟨η, D, hη, hD, ?_⟩
  intro X hρ n hn a Q hQ hQa hcell
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have ha := hQ.trans hQa
  have ha0 : 0 < a := hQ0.trans_le hQa
  let w := Real.sqrt (a * Q)
  have hw : 0 < w := Real.sqrt_pos_of_pos (mul_pos ha0 hQ0)
  have hwQ : w ^ 2 = a * Q := Real.sq_sqrt (mul_nonneg ha0.le hQ0.le)
  have hQw : Q ≤ w := by nlinarith only [hwQ, hw, hQ0, mul_le_mul_of_nonneg_right hQa hQ0.le]
  have hwa : w ≤ a := by nlinarith only [hwQ, hw, ha0, mul_le_mul_of_nonneg_left hQa ha0.le]
  obtain ⟨color, Z, hZm, hZi, hZmom, hZae⟩ := amp_exists_step_errors X hm hρ
    (R := R) (n := n) rfl hb ((le_max_left _ _).trans_lt hbR) ha hQ0 hw hQw hwa hwQ hC hη hηC hcell
  refine amp_exp_chain_of_steps hn hb color hK hp hη Z hZm hZi hZmom _ ?_
  filter_upwards [hZae] with ω hω
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (amp_TRV_le_row X a ω _ hω.2) hQ0.le
  · rw [neg_sub]
    exact amp_row_cut_bound hn X ha0 hw hQ ω (fun i j k => Z i j k ω) hω.1

end FPPFluctuations.Cells
