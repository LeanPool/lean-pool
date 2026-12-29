/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Exp.Defs
import LeanPool.FPPFluctuations.Cells.Amp
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Induction.Tools
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanPool.FPPFluctuations.Tube.Tails

/-! # Exponential moments and tails for point-to-point passage times

The chained moment bound applies at a trial scale and hence at the envelope.
The envelope growth estimate then gives a tail bound at a comparable length.
-/

public section

open FPPFluctuations.Record FPPFluctuations.Cells
open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open scoped ENNReal Topology

namespace FPPFluctuations.Exp

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The envelope is nondecreasing at lengths at least one. -/
theorem envelope_mono_of_one_le (X : Setting.{u} 1) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    envelope X s ≤ envelope X t := by
  have ht := hs.trans hst
  have hs0 := zero_le_one.trans hs
  have ht0 := zero_lt_one.trans_le ht
  have hρ : 0 ≤ rhoExp := by norm_num [rhoExp]
  have henv := (trialScale_envelope X ht).2.1
  have hfactor : (s / t) ^ rhoExp ≤ 1 :=
    Real.rpow_le_one (div_nonneg hs0 ht0.le) ((div_le_one ht0).2 hst) hρ
  exact (envelope_le_trialQ X hs hst).trans
    (by simpa only [trialQ, one_mul] using
      mul_le_mul_of_nonneg_right hfactor ((Real.rpow_nonneg ht0.le _).trans henv))

/-- (moment) at an arbitrary trial scale (l.369–373 with R2-1): `k` steps of length `L`, trial `A`.
This is the form reused by `tailup` (l.808–810). -/
theorem lintegral_exp_moment_of_trialScale (m M : ℝ) : ∃ θ C ε₀ L₀ : ℝ, 0 < θ ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L → ∀ k : ℕ, 1 ≤ k →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |X.TRV (k * L) ω - k * L| / A)) ∂X.P ≤
        ENNReal.ofReal (C ^ k) := by
  obtain ⟨θ, C, hθ, hchain⟩ := lintegral_exp_chain_le m M
  refine ⟨θ, C, 1, 1, hθ, zero_lt_one, ?_⟩
  intro X hx hm hX L A _ htrial _ k hk
  apply hchain X hx hm hX L A htrial k hk (k * L) le_rfl
  have hprod : 0 ≤ (k : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans htrial.1)
  rw [mul_assoc]
  linarith only [hprod]

/-- **Lemma `exp`, (moment)** at growth.tex l.361–364:
`E exp(θ|T_l − l|/R(l/k)) ≤ C^k` for `l/k` large. -/
theorem lintegral_exp_moment (m M : ℝ) : ∃ θ C : ℝ, 0 < θ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M),
    ∃ L₀ : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ l : ℝ, L₀ ≤ l / k →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |X.TRV l ω - l| / envelope X (l / k))) ∂X.P ≤
        ENNReal.ofReal (C ^ k) := by
  obtain ⟨θ, C, ε, L₀, hθ, hε, hmoment⟩ := lintegral_exp_moment_of_trialScale m M
  refine ⟨θ, C, hθ, fun X hx hm hX => ?_⟩
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1
    ((tendsto_envelope_div X hx hm hX).eventually (gt_mem_nhds hε))
  refine ⟨max (max 1 L₀) L₁, fun k hk l hl => ?_⟩
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL : 1 ≤ l / (k : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hl)
  have hL0 : L₀ ≤ l / (k : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hl)
  have hsmall : envelope X (l / k) ≤ ε * (l / k) :=
    (div_le_iff₀ (zero_lt_one.trans_le hL)).mp (hL₁ _ ((le_max_right _ _).trans hl)).le
  have h := hmoment X hx hm hX (l / k) (envelope X (l / k))
    hL0 (trialScale_envelope X hL) hsmall k hk
  rwa [mul_div_cancel₀ _ hk0] at h

/-- Rounding the number of steps up to at least one covers bounded and large `k` with
the same moment estimate. -/
private theorem exp_step_count {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ γ * k / 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ γ * k + 1 := by
  let y := γ * (k : ℝ)
  let j := max 1 ⌊y⌋₊
  have hy : 0 ≤ y := mul_nonneg hγ.le (Nat.cast_nonneg _)
  have hj : 1 ≤ j := le_max_left _ _
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjf : (⌊y⌋₊ : ℝ) ≤ j := by exact_mod_cast (le_max_right 1 ⌊y⌋₊)
  refine ⟨j, hj, max_le hk (Nat.floor_le_of_le ?_), ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ1 (Nat.cast_nonneg k)
  · linarith only [Nat.lt_floor_add_one y, hj1, hjf]
  · change ((max 1 ⌊y⌋₊ : ℕ) : ℝ) ≤ y + 1
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hy]) ((Nat.floor_le hy).trans (by linarith))

private theorem exp_envelope_ratio_bound {X : Setting.{u} 1} {CR s t H : ℝ}
    (hg : EnvelopeGrowth X CR) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hH : 1 ≤ H) (hrel : t / s ≤ H) :
    envelope X t ≤ (max 1 CR * H ^ ((7 : ℝ) / 10)) * envelope X s := by
  have henv : 0 ≤ envelope X s :=
    (Real.rpow_nonneg (zero_le_one.trans hs) _).trans (trialScale_envelope X hs).2.1
  have hpow : 1 ≤ H ^ ((7 : ℝ) / 10) := Real.one_le_rpow hH (by norm_num)
  by_cases hst : s ≤ t
  · refine (hg s t hs hst).trans (mul_le_mul_of_nonneg_right ?_ henv)
    have hts : 0 ≤ t / s := div_nonneg (zero_le_one.trans ht) (zero_le_one.trans hs)
    exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hts hrel (by norm_num))
      (Real.rpow_nonneg hts _) (zero_le_one.trans (le_max_left _ _))
  · exact (envelope_mono_of_one_le X ht (le_of_not_ge hst)).trans
      (le_mul_of_one_le_left henv
        (by
          simpa only [mul_one] using
            (mul_le_mul (le_max_left 1 CR) hpow zero_le_one
              (zero_le_one.trans (le_max_left 1 CR)))))

/-- (tail) conditional on the growth bound of `ratio` with constant `CR`
(growth.tex l.365–378). -/
theorem measure_abs_TRV_gt_of_growth (m M : ℝ) : ∀ CR B ν : ℝ, 0 < B → 0 < ν →
    ∃ C c : ℝ, 0 < c ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M),
    EnvelopeGrowth X CR → ∃ L₀ : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ l : ℝ, L₀ ≤ l / k →
      ∀ d₀ : ℝ, 0 ≤ d₀ → d₀ ≤ B * l → ∀ u : ℝ, ν ≤ u →
        X.P {ω | u * k * envelope X (l / k) < |X.TRV d₀ ω - d₀|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * u * k))) := by
  intro CR B ν _ hν
  obtain ⟨θ, C, hθ, hmoment⟩ := lintegral_exp_moment m M
  let D := max 1 (Real.log (max 1 |C|))
  let β : ℝ := 7 / 10
  let H := max 1 (2 * B)
  let K := max 1 CR * H ^ β
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hH : 1 ≤ H := le_max_left _ _
  have hK : 0 < K := mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hH) _)
  let δ := min 1 (θ * ν / (2 * K * D))
  let γ := δ ^ (10 / 3 : ℝ)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hγ : 0 < γ := Real.rpow_pos_of_pos hδ _
  have hγ1 : γ ≤ 1 := Real.rpow_le_one hδ.le (min_le_left _ _) (by norm_num)
  have hsplit : γ = γ ^ β * δ := by
    dsimp [γ, β]
    rw [← Real.rpow_mul hδ.le, ← Real.rpow_add_one hδ.ne']
    norm_num
  let c := θ * γ ^ β / (2 * K)
  have hc : 0 < c := by dsimp [c]; positivity
  have hbudget : D * γ ≤ c * ν := by
    have hδbound := (le_div_iff₀ (show 0 < 2 * K * D by positivity)).mp
      (min_le_right 1 (θ * ν / (2 * K * D)))
    have hcore : D * δ ≤ θ * ν / (2 * K) := by
      apply (le_div_iff₀ (by positivity)).2
      calc
        D * δ * (2 * K) = δ * (2 * K * D) := by ring
        _ ≤ _ := hδbound
    calc
      D * γ = (D * δ) * γ ^ β := by nth_rw 1 [hsplit]; ring
      _ ≤ (θ * ν / (2 * K)) * γ ^ β :=
        mul_le_mul_of_nonneg_right hcore (Real.rpow_nonneg hγ.le _)
      _ = c * ν := by dsimp [c]; ring
  refine ⟨Real.exp D, c, hc, fun X hx hm hX hg => ?_⟩
  obtain ⟨T, hT⟩ := hmoment X hx hm hX
  obtain ⟨P, hP, hdet⟩ := Proofs.Induction.abs_TRV_sub_le X
  have hρ : 0 < rhoExp := by norm_num [rhoExp]
  obtain ⟨S, hS⟩ := eventually_atTop.1 <|
    (tendsto_rpow_atTop hρ).eventually_ge_atTop (P * max 1 T / ν)
  refine ⟨max 1 S, fun k hk l hl d hd hdB u hu => ?_⟩
  let s := l / (k : ℝ)
  have hs : 1 ≤ s := (le_max_left _ _).trans hl
  have hs0 := zero_lt_one.trans_le hs
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have henv : 0 < envelope X s :=
    (Real.rpow_pos_of_pos hs0 _).trans_le (trialScale_envelope X hs).2.1
  have hu0 := hν.trans_le hu
  by_cases hdlarge : max 1 T ≤ d / (k : ℝ)
  swap
  · have hsmall : d < max 1 T * k := (div_lt_iff₀ hk0).mp (lt_of_not_ge hdlarge)
    have hbase : P * max 1 T ≤ ν * envelope X s := calc
      _ ≤ s ^ rhoExp * ν := (div_le_iff₀ hν).mp (hS s ((le_max_right _ _).trans hl))
      _ ≤ ν * envelope X s := by
        rw [mul_comm _ ν]
        exact mul_le_mul_of_nonneg_left (trialScale_envelope X hs).2.1 hν.le
    have hempty : {ω | u * k * envelope X s < |X.TRV d ω - d|} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro ω hω
      have hcut : P * d ≤ (ν * envelope X s) * k := calc
        _ ≤ P * (max 1 T * k) := mul_le_mul_of_nonneg_left hsmall.le hP.le
        _ = (P * max 1 T) * k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbase hk0.le
      have hcut' : P * d ≤ u * k * envelope X s := calc
        _ ≤ (ν * envelope X s) * k := hcut
        _ ≤ (u * envelope X s) * k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu henv.le) hk0.le
        _ = _ := by ring
      exact (not_lt_of_ge ((hdet d hd ω).trans hcut')) hω
    change X.P {ω | u * k * envelope X s < |X.TRV d ω - d|} ≤ _
    rw [hempty, measure_empty]
    exact bot_le
  obtain ⟨j, hj, hjk, hjlow, hjup⟩ := exp_step_count hγ hγ1 hk
  let t := d / (j : ℝ)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hTt : max 1 T ≤ t :=
    hdlarge.trans (div_le_div_of_nonneg_left hd hj0 (by exact_mod_cast hjk))
  have ht : 1 ≤ t := (le_max_left _ _).trans hTt
  have henvt : 0 < envelope X t :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _).trans_le (trialScale_envelope X ht).2.1
  have htHs : t / s ≤ H / γ := by
    rw [div_le_div_iff₀ hs0 hγ]
    have hls : (k : ℝ) * s = l := mul_div_cancel₀ _ hk0.ne'
    have hmul : γ * d ≤ (H * s) * j := calc
      _ ≤ γ * (B * l) := mul_le_mul_of_nonneg_left hdB hγ.le
      _ = (2 * B * s) * (γ * k / 2) := by rw [← hls]; ring
      _ ≤ (H * s) * j :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hs0.le)
          hjlow (by positivity) (by positivity)
    dsimp [t]
    rw [div_mul_eq_mul_div, div_le_iff₀ hj0]
    simpa only [mul_comm d γ] using hmul
  have hscale : envelope X t ≤ (K / γ ^ β) * envelope X s := by
    have hHγ : 1 ≤ H / γ := (le_div_iff₀ hγ).2 (by simpa only [one_mul] using hγ1.trans hH)
    have h := exp_envelope_ratio_bound hg hs ht hHγ htHs
    rwa [Real.div_rpow (zero_le_one.trans hH) hγ.le, ← mul_div_assoc] at h
  have hrate : 2 * c ≤ θ / envelope X t * envelope X s := by
    have hgβ := Real.rpow_pos_of_pos hγ β
    have hcross := (le_div_iff₀ hgβ).mp
      (show envelope X t ≤ K * envelope X s / γ ^ β by rwa [div_mul_eq_mul_div] at hscale)
    rw [div_mul_eq_mul_div, le_div_iff₀ henvt]
    calc
      2 * c * envelope X t = (θ / K) * (envelope X t * γ ^ β) := by dsimp [c]; ring
      _ ≤ θ / K * (K * envelope X s) := mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = θ * envelope X s := by rw [← mul_assoc, div_mul_cancel₀ _ hK.ne']
  have hbound := hT j hj d ((le_max_right _ _).trans hTt)
  have hCD : |C| ≤ Real.exp D := by
    calc
      _ ≤ max 1 |C| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |C|)) :=
        (Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_max_right _ _)
  have hmoment' : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ / envelope X t * |X.TRV d ω - d|)) ∂X.P ≤
      ENNReal.ofReal (Real.exp (D * j)) := by
    simp_rw [div_mul_eq_mul_div]
    refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_comm D, Real.exp_natCast_mul]
    calc
      C ^ j ≤ |C ^ j| := le_abs_self _
      _ = |C| ^ j := abs_pow _ _
      _ ≤ (Real.exp D) ^ j := pow_le_pow_left₀ (abs_nonneg _) hCD _
  have hq : 2 * c * u * k ≤ (θ / envelope X t) * (u * k * envelope X s) := calc
    _ = (2 * c) * (u * k) := by ring
    _ ≤ (θ / envelope X t * envelope X s) * (u * k) :=
      mul_le_mul_of_nonneg_right hrate (mul_nonneg hu0.le hk0.le)
    _ = _ := by ring
  have hcost : D * (j : ℝ) ≤ c * u * k + D := calc
    _ ≤ D * (γ * k + 1) := mul_le_mul_of_nonneg_left hjup hD.le
    _ = (D * γ) * k + D := by ring
    _ ≤ (c * ν) * k + D :=
      add_le_add (mul_le_mul_of_nonneg_right hbudget hk0.le) le_rfl
    _ ≤ c * u * k + D :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hc.le) hk0.le) le_rfl
  let x := u * k * envelope X s
  let a := θ / envelope X t
  have ha : 0 < a := div_pos hθ henvt
  change X.P {ω | x < |X.TRV d ω - d|} ≤ _
  calc
    _ ≤ X.P {ω | x ≤ |X.TRV d ω - d|} := by
      apply measure_mono
      intro ω hω
      exact (show x < |X.TRV d ω - d| from hω).le
    _ ≤ ENNReal.ofReal (Real.exp (D * j) * Real.exp (-a * x)) :=
      Tube.tube_measure_ge_of_lintegral (Proofs.Induction.aemeasurable_abs_TRV_sub X d)
        ha hmoment'
    _ ≤ ENNReal.ofReal (Real.exp D * Real.exp (-(c * u * k))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        change 2 * c * u * k ≤ a * x at hq
        linarith only [hcost, hq]))

end FPPFluctuations.Exp
