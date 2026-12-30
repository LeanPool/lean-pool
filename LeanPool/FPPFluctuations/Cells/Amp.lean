/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
public import LeanPool.FPPFluctuations.Record.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Cited.IsOs
import LeanPool.FPPFluctuations.Cells.Pair
import LeanPool.FPPFluctuations.Cells.Amp.Chain
import LeanPool.FPPFluctuations.Cells.Amp.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Bounds
import Mathlib.Tactic.Positivity

/-! # Pointwise amplification and moments over multiple trial-scale lengths -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory
open FPPFluctuations.Record
open scoped ENNReal

namespace FPPFluctuations.Cells

universe u

private theorem amp_rho_pos : 0 < rhoExp := by norm_num [rhoExp]

private theorem amp_trial_A_ge_one {X : Setting 1} {L A : ℝ} (h : TrialScale X L A) :
    1 ≤ A :=
  (Real.one_le_rpow h.1 amp_rho_pos.le).trans h.2.1

private theorem amp_trialQ_bounds {X : Setting 1} {L A s : ℝ} (h : TrialScale X L A)
    (hs : 1 ≤ s) (hsL : s ≤ L) : 1 ≤ trialQ L A s ∧ trialQ L A s ≤ A := by
  have hL : 0 < L := zero_lt_one.trans_le h.1
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hA := amp_trial_A_ge_one h
  constructor
  · rw [trialQ, Real.div_rpow hs0 hL.le]
    have h₁ := Real.one_le_rpow hs amp_rho_pos.le
    have h₂ : (1 : ℝ) ≤ A / L ^ rhoExp := (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr
      (by simpa only [one_mul] using h.2.1)
    rw [div_mul_eq_mul_div, mul_div_assoc]
    simpa only [one_mul] using mul_le_mul h₁ h₂ zero_le_one (by positivity)
  · have h₁ : (s / L) ^ rhoExp ≤ 1 := Real.rpow_le_one (div_nonneg hs0 hL.le)
      ((div_le_iff₀ hL).mpr (by simpa only [one_mul] using hsL)) amp_rho_pos.le
    simpa only [trialQ, one_mul] using mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hA)

private theorem amp_exp_moment_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b θ η : ℝ} (ha : 0 < a) (hb : 0 < b) (h : θ * b ≤ η * a) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |X ω| / a)) ∂P) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (η * |X ω| / b)) ∂P := by
  apply lintegral_mono
  intro ω
  apply ENNReal.ofReal_le_ofReal ∘ Real.exp_le_exp.mpr
  rw [div_le_div_iff₀ ha hb]
  simpa only [mul_right_comm _ |X ω|] using mul_le_mul_of_nonneg_right h (abs_nonneg (X ω))

private theorem amp_TRV_sub_le {m M l : ℝ} (X : Setting 1) (hm : 0 < m)
    (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hl : 0 ≤ l) (ω : X.Ω) :
    |X.TRV l ω - l| ≤ (M + 1) * l := by
  have ht := Infra.TimeConstant.passage_bounds hm.le (hρ ω) (0 : Pt 1) (l • e₁)
  have he : dist (0 : Pt 1) (l • e₁) = l := by simpa only [zero_add, zero_smul] using
    (amp_axis_step_dist 0 l hl)
  rw [he] at ht
  change m * l ≤ X.TRV l ω ∧ X.TRV l ω ≤ M * l at ht
  have hp := (mul_nonneg hm.le hl).trans ht.1
  have hM : 0 ≤ M := hm.le.trans ((hρ ω 0).1.trans (hρ ω 0).2)
  rw [abs_sub_le_iff]
  constructor <;> nlinarith only [hp, ht.2, hl, mul_nonneg hM hl]

private theorem amp_cell_centers {B a w : ℝ} (hw : 0 ≤ w) {j k : ℤ}
    (h : |((k - j : ℤ) : ℝ)| * w ≤ B * a) :
    |(k : ℝ) * w - j * w| ≤ B * a := by
  rw [← sub_mul, abs_mul, abs_of_nonneg hw, ← Int.cast_sub]
  exact h

/-- At fixed fractions of a trial scale, the point deviation has a uniform
exponential moment at every fixed parameter. -/
theorem lintegral_exp_abs_TRV_of_trialScale (m M : ℝ) : ∀ c₁ θ : ℝ, 0 < c₁ → c₁ ≤ 1 → 0 < θ →
    ∃ C ε₀ L₀ : ℝ, 0 < ε₀ ∧ ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ l : ℝ, c₁ * L ≤ l → l ≤ L →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |X.TRV l ω - l| / trialQ L A l)) ∂X.P ≤ ENNReal.ofReal C
      := by
  intro c₁ θ hc₁ _h₁ hθ
  by_cases hm : 0 < m
  swap
  · exact ⟨1, 1, 1, one_pos, fun _ _ h => (hm h).elim⟩
  let B : ℝ := 4 + 4 / m
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨c, C, ε, L₀, hc, hC, hε, hcell⟩ := isOs_cellDev_of_trialScale m M B hB
  obtain ⟨η, D, hη, _hD, hchain⟩ := amp_exists_chain_moment m M C hm hC
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max (1 / c) 1) ((θ / η) ^ (1 / rhoExp)))
  have hnR : (0 : ℝ) < n := zero_lt_one.trans
    ((le_max_right (1 / c) 1).trans_lt ((le_max_left _ _).trans_lt hn))
  have hnNat : 1 ≤ n := by exact_mod_cast hnR
  have hnρ : θ ≤ η * (n : ℝ) ^ rhoExp := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (θ / η) ^ (1 / rhoExp))
      ((le_max_right _ _).trans hn.le) amp_rho_pos.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ θ / η), one_div_mul_cancel amp_rho_pos.ne',
      Real.rpow_one] at h
    simpa only [mul_comm η] using (div_le_iff₀ hη).mp h
  let T := max 1 L₀
  refine ⟨D ^ n, min ε (c₁ / n), max T (n * T / c₁), lt_min hε (div_pos hc₁ hnR), ?_⟩
  intro X hx _ hρ L A hL htrial hA l hll hlu
  have hL0 := zero_lt_one.trans_le htrial.1
  let a := l / n
  have hal : (n : ℝ) * a = l := by dsimp [a]; field_simp
  have hTa : T ≤ a := by
    have h := (div_le_iff₀ hc₁).mp ((le_max_right T _).trans hL)
    rw [le_div_iff₀ hnR]
    nlinarith only [h, hll]
  have ha1 : 1 ≤ a := (le_max_left 1 L₀).trans hTa
  have han : a ≤ l := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnNat
    rw [← hal]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn1 (zero_le_one.trans ha1)
  have haL := han.trans hlu
  have hac : a ≤ c * L := by
    have hnc := (div_le_iff₀ hc).mp ((le_max_left (1 / c) 1).trans
      ((le_max_left _ _).trans hn.le))
    have hncL := mul_le_mul_of_nonneg_right hnc hL0.le
    rw [div_le_iff₀ hnR]
    nlinarith only [hncL, hlu]
  have hεA : A ≤ ε * L := hA.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hL0.le)
  have hAa : A ≤ a := by
    have h := hA.trans (mul_le_mul_of_nonneg_right (min_le_right ε (c₁ / n)) hL0.le)
    rw [le_div_iff₀ hnR]
    have h' := (le_div_iff₀ hnR).mp (by simpa only [div_mul_eq_mul_div] using h)
    exact h'.trans hll
  obtain ⟨hQ, hQA⟩ := amp_trialQ_bounds htrial ha1 haL
  have hQl := (amp_trialQ_bounds htrial (ha1.trans han) hlu).1
  have hscale : trialQ L A l = (n : ℝ) ^ rhoExp * trialQ L A a := by
    conv_lhs => rw [← hal, trialQ, mul_div_assoc, Real.mul_rpow hnR.le (div_nonneg
      (zero_le_one.trans ha1) hL0.le)]
    rw [trialQ, mul_assoc]
  have hs := hchain X hρ n hnNat a (trialQ L A a) hQ (hQA.trans hAa)
    (fun t j k hs => hcell X hx hm hρ L A ((le_max_right 1 L₀).trans ((le_max_left T _).trans hL))
      htrial hεA a ((le_max_right 1 L₀).trans hTa) hac t _ _
      (amp_cell_centers (Real.sqrt_nonneg _) hs))
  rw [hal] at hs
  refine (amp_exp_moment_mono (zero_lt_one.trans_le hQl) (zero_lt_one.trans_le hQ) ?_).trans hs
  rw [hscale, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hnρ (zero_le_one.trans hQ)

/-- The window from kL to 2kL is covered by a fixed multiple of k short
steps. At bounded reference lengths or large trial scales the density bounds suffice. -/
theorem lintegral_exp_chain_le (m M : ℝ) : ∃ θ C : ℝ, 0 < θ ∧ ∀ (X : Setting.{u} 1)
    (_ : X.IsNormalized) (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ),
    TrialScale X L A → ∀ (k : ℕ), 1 ≤ k → ∀ l : ℝ, (k : ℝ) * L ≤ l → l ≤ 2 * k * L →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |X.TRV l ω - l| / A)) ∂X.P ≤ ENNReal.ofReal (C ^ k) := by
  by_cases hm : 0 < m
  swap
  · exact ⟨1, 1, zero_lt_one, fun _ _ h => (hm h).elim⟩
  let B : ℝ := 4 + 4 / m
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨c, C, ε, L₀, hc, hC, hε, hcell⟩ := isOs_cellDev_of_trialScale m M B hB
  obtain ⟨η, D, hη, hD, hchain⟩ := amp_exists_chain_moment m M C hm hC
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / c) 2)
  have hN2 : (2 : ℝ) ≤ N := (le_max_right _ _).trans hN.le
  have hN0 : (0 : ℝ) < N := by linarith only [hN2]
  let T := max 1 L₀
  have hT : 1 ≤ T := le_max_left _ _
  let δ := min ε (1 / (N : ℝ))
  have hδ : 0 < δ := lt_min hε (by positivity)
  let H := max ((N : ℝ) * T) (1 / δ)
  let F := Real.exp (η * ((M + 1) * (2 * H)))
  refine ⟨η, max (D ^ N) F, hη, ?_⟩
  intro X hx _ hρ L A htrial k hk l hll hlu
  have hL : 0 < L := zero_lt_one.trans_le htrial.1
  have hA := amp_trial_A_ge_one htrial
  have hA0 := zero_lt_one.trans_le hA
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hkR
  have hl : 0 ≤ l := (mul_nonneg hk0.le hL.le).trans hll
  by_cases hgood : (N : ℝ) * T ≤ L ∧ A ≤ δ * L
  · let n := N * k
    have hn : 1 ≤ n := by
      have hNn : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith only [hN2])
      exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (Nat.ne_of_gt hNn) (Nat.ne_of_gt hk))
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    let a := l / n
    have hal : (n : ℝ) * a = l := by dsimp [a]; field_simp
    have haT : T ≤ a := by
      rw [le_div_iff₀ hn0]
      have h := mul_le_mul_of_nonneg_left hgood.1 hk0.le
      simpa only [n, Nat.cast_mul, mul_left_comm, mul_comm, mul_assoc] using h.trans hll
    have ha1 := hT.trans haT
    have haN : a ≤ 2 * L / N := by
      apply (le_div_iff₀ hN0).mpr
      apply le_of_mul_le_mul_left _ hk0
      calc
        (k : ℝ) * (a * N) = l := by rw [← hal]; simp only [n, Nat.cast_mul]; ring
        _ ≤ _ := by nlinarith only [hlu]
    have haL : a ≤ L := by
      refine haN.trans ((div_le_iff₀ hN0).mpr ?_)
      rw [mul_comm L (N : ℝ)]
      exact mul_le_mul_of_nonneg_right hN2 hL.le
    have hac : a ≤ c * L := by
      have h := (div_le_iff₀ hc).mp ((le_max_left _ _).trans hN.le)
      apply haN.trans
      rw [div_le_iff₀ hN0]
      nlinarith only [mul_le_mul_of_nonneg_right h hL.le]
    have hAa : A ≤ a := by
      have h := hgood.2.trans (mul_le_mul_of_nonneg_right (min_le_right ε (1 / (N : ℝ))) hL.le)
      rw [one_div_mul_eq_div] at h
      rw [le_div_iff₀ hn0]
      have hh := mul_le_mul_of_nonneg_left ((le_div_iff₀ hN0).mp h) hk0.le
      exact (by simpa only [n, Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hh : A * n ≤
      k * L).trans hll
    obtain ⟨hQ, hQA⟩ := amp_trialQ_bounds htrial ha1 haL
    have hεL := hgood.2.trans (mul_le_mul_of_nonneg_right (min_le_left ε _) hL.le)
    have hL₀ : L₀ ≤ L := (le_max_right 1 L₀).trans (haT.trans haL)
    have hs := hchain X hρ n hn a (trialQ L A a) hQ (hQA.trans hAa)
      (fun t j k hs => hcell X hx hm hρ L A hL₀ htrial hεL a ((le_max_right 1 L₀).trans haT)
        hac t _ _ (amp_cell_centers (Real.sqrt_nonneg _) hs))
    rw [hal] at hs
    refine ((amp_exp_moment_mono hA0 (zero_lt_one.trans_le hQ)
      (mul_le_mul_of_nonneg_left hQA hη.le)).trans hs).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [n]
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
  · have hLA : L / A ≤ H := by
      by_cases hLT : L < (N : ℝ) * T
      · exact ((div_le_iff₀ hA0).mpr (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hA hL.le)).trans
            (hLT.le.trans (le_max_left _ _))
      · have hlarge : δ * L ≤ A := (lt_of_not_ge (fun h => hgood ⟨le_of_not_gt hLT, h⟩)).le
        refine ((div_le_iff₀ hA0).mpr ?_).trans (le_max_right _ _)
        rw [one_div_mul_eq_div, le_div_iff₀ hδ, mul_comm]
        exact hlarge
    have hstep (ω : X.Ω) : η * |X.TRV l ω - l| / A ≤ (k : ℝ) * (η * ((M + 1) * (2 * H))) := by
      have hM : 0 < M := hm.trans_le ((hρ ω 0).1.trans (hρ ω 0).2)
      rw [div_le_iff₀ hA0]
      have hup := (amp_TRV_sub_le X hm hρ hl ω).trans (mul_le_mul_of_nonneg_left hlu (by
      positivity))
      have hLH := (div_le_iff₀ hA0).mp hLA
      have hbound := mul_le_mul_of_nonneg_left hLH (show 0 ≤ η * (M + 1) * (2 * k) by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hup hη.le, hbound]
    calc
      _ ≤ ∫⁻ _ω, ENNReal.ofReal (F ^ k) ∂X.P := by
        apply lintegral_mono
        intro ω
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [F]
        rw [← Real.exp_natCast_mul]
        exact Real.exp_le_exp.mpr (hstep ω)
      _ ≤ _ := by
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) _)

end FPPFluctuations.Cells
