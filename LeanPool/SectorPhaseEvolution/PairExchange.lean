/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.SectorPhaseEvolution.PreparedBridge
public import LeanPool.SectorPhaseEvolution.Stability
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mean relaxation with a separate local exchange

Sectors zero and one exchange an additional fraction of their density difference.
The extra transfers change the multiplier for the pair contrast and cancel in
the pair's midpoint. The combined step preserves the common mean. Its two modes
give a sharp joint variance-stability region for the global and local coupling.
-/

namespace LeanPool.SectorPhaseEvolution

public section

/-- Apply the uniform mean step and an additional symmetric exchange between sectors zero and one.
Both transfers are evaluated on the initial state. -/
@[expose] def pairExchangeStep (p : SectorParams) (exchange : Rat) (s : SectorState) :
    SectorState :=
  ⟨fun
    | 0 => (step p s).x 0 - exchange * (s.x 0 - s.x 1)
    | 1 => (step p s).x 1 + exchange * (s.x 0 - s.x 1)
    | i + 2 => (step p s).x (i + 2)⟩

/-- Squared-deviation sum of the antisymmetric mode on sectors zero and one. -/
@[expose] def pairContrastEnergy (s : SectorState) : Rat :=
  2 * ((s.x 0 - s.x 1) / 2) ^ 2

/-- Squared-deviation sum after replacing the first two sectors by their midpoint. -/
@[expose] def remainingVariance (p : SectorParams) (s : SectorState) : Rat :=
  2 * ((deviation p s 0 + deviation p s 1) / 2) ^ 2 +
    sumTo (fun i => deviation p s (i + 2) ^ 2) (p.sectors - 2)

private theorem sumTo_prefix_two (f : Nat → Rat) (n : Nat) :
    sumTo f (n + 2) = f 0 + f 1 + sumTo (fun i => f (i + 2)) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
      rw [show n + 1 + 2 = n + 2 + 1 by omega, sumTo_succ, ih, sumTo_succ, add_assoc]

/-- The local exchange transfers density only between the first two sectors. -/
theorem mean_pairExchangeStep {p : SectorParams} (hn : 2 ≤ p.sectors)
    (exchange : Rat) (s : SectorState) :
    mean p (pairExchangeStep p exchange s) = mean p s := by
  have htotal : total p (pairExchangeStep p exchange s) = total p (step p s) := by
    simp only [total]
    rw [← Nat.sub_add_cancel hn, sumTo_prefix_two, sumTo_prefix_two]
    simp only [pairExchangeStep]
    ring
  calc
    mean p (pairExchangeStep p exchange s) = mean p (step p s) := by simp only [mean, htotal]
    _ = mean p s := mean_step (by omega) s

/-- The contrast and the remaining centered coordinates decompose the full squared-deviation sum. -/
theorem variance_eq_contrast_add_remaining {p : SectorParams} (hn : 2 ≤ p.sectors)
    (s : SectorState) :
    variance p s = pairContrastEnergy s + remainingVariance p s := by
  have hsplit := sumTo_prefix_two (fun i => deviation p s i ^ 2) (p.sectors - 2)
  rw [Nat.sub_add_cancel hn] at hsplit
  simp only [variance, ← pow_two]
  rw [hsplit]
  simp only [pairContrastEnergy, remainingVariance, deviation]
  ring

private theorem remainingVariance_nonnegative (p : SectorParams) (s : SectorState) :
    0 ≤ remainingVariance p s := by
  unfold remainingVariance
  refine add_nonneg (mul_nonneg (by norm_num) (_root_.sq_nonneg _)) ?_
  exact sumTo_nonneg (fun i _ => _root_.sq_nonneg (deviation p s (i + 2)))

private theorem remainingVariance_pairExchangeStep {p : SectorParams} (hn : 2 ≤ p.sectors)
    (exchange : Rat) (s : SectorState) :
    remainingVariance p (pairExchangeStep p exchange s) = factor p ^ 2 * remainingVariance p s := by
  have hpair :
      deviation p (pairExchangeStep p exchange s) 0 +
        deviation p (pairExchangeStep p exchange s) 1 =
        factor p * (deviation p s 0 + deviation p s 1) := by
    simp only [deviation_apply p (pairExchangeStep p exchange s),
      mean_pairExchangeStep hn exchange s]
    simp only [pairExchangeStep, step_eq_mean_add_factor]
    ring
  have htail (i : Nat) :
      deviation p (pairExchangeStep p exchange s) (i + 2) =
        factor p * deviation p s (i + 2) := by
    rw [deviation_apply, mean_pairExchangeStep hn exchange s]
    change (step p s).x (i + 2) - mean p s = factor p * deviation p s (i + 2)
    rw [← mean_step (by omega) s]
    exact deviation_step (by omega) s (i + 2)
  have hscaled :
      sumTo (fun i => deviation p (pairExchangeStep p exchange s) (i + 2) ^ 2) (p.sectors - 2) =
        factor p ^ 2 * sumTo (fun i => deviation p s (i + 2) ^ 2) (p.sectors - 2) := by
    rw [← sumTo_mul_left]
    exact sumTo_congr (fun i _ => by rw [htail]; ring)
  rw [remainingVariance, remainingVariance, hpair, hscaled]
  ring

private theorem pairContrastEnergy_pairExchangeStep (p : SectorParams)
    (exchange : Rat) (s : SectorState) :
    pairContrastEnergy (pairExchangeStep p exchange s) =
      (factor p - 2 * exchange) ^ 2 * pairContrastEnergy s := by
  simp only [pairContrastEnergy, pairExchangeStep, step_eq_mean_add_factor, deviation]
  ring

/-- The contrast multiplier is one minus the global coupling minus twice the local exchange.
The remaining variance scales with the square of the uniform mean multiplier. -/
theorem variance_pairExchangeStep {p : SectorParams} (hn : 2 ≤ p.sectors)
    (exchange : Rat) (s : SectorState) :
    variance p (pairExchangeStep p exchange s) =
      (factor p - 2 * exchange) ^ 2 * pairContrastEnergy s +
        factor p ^ 2 * remainingVariance p s := by
  rw [variance_eq_contrast_add_remaining hn, pairContrastEnergy_pairExchangeStep,
    remainingVariance_pairExchangeStep hn]

private theorem pairContrastEnergy_split (c : Rat) : pairContrastEnergy (splitState c 1) = 2 := by
  simp only [pairContrastEnergy, splitState_zero, splitState_one]
  ring

private theorem remainingVariance_split {p : SectorParams} (hn : 2 ≤ p.sectors) :
    remainingVariance p (splitState p.critical 1) = 0 := by
  have h := variance_eq_contrast_add_remaining hn (splitState p.critical 1)
  rw [variance_split_of_two_le hn, pairContrastEnergy_split] at h
  linarith

private theorem exists_positive_remainingVariance {p : SectorParams} (hn : 3 ≤ p.sectors) :
    ∃ s : SectorState, pairContrastEnergy s = 0 ∧ 0 < remainingVariance p s := by
  let s : SectorState := ⟨fun i => if i = 2 then 1 else 0⟩
  have hcontrast : pairContrastEnergy s = 0 := by norm_num [pairContrastEnergy, s]
  have hpositive : 0 < variance p s := by
    apply (variance_pos_iff s).2
    intro huniform
    have hzero := huniform 0 (by omega)
    have htwo := huniform 2 (by omega)
    norm_num [s] at hzero htwo
    linarith
  rw [variance_eq_contrast_add_remaining (by omega) s, hcontrast, zero_add] at hpositive
  exact ⟨s, hcontrast, hpositive⟩

private theorem pairExchange_square_band {p : SectorParams} (hn : 3 ≤ p.sectors) (exchange : Rat) :
    (∀ s : SectorState, variance p (pairExchangeStep p exchange s) ≤ variance p s) ↔
      factor p ^ 2 ≤ 1 ∧ (factor p - 2 * exchange) ^ 2 ≤ 1 := by
  have htwo : 2 ≤ p.sectors := by omega
  constructor
  · intro h
    obtain ⟨s, hcontrast, hpositive⟩ := exists_positive_remainingVariance hn
    have hremaining := h s
    rw [variance_pairExchangeStep htwo, variance_eq_contrast_add_remaining htwo s,
      hcontrast] at hremaining
    simp only [mul_zero, zero_add] at hremaining
    have hsplit := h (splitState p.critical 1)
    rw [variance_pairExchangeStep htwo,
      variance_eq_contrast_add_remaining htwo (splitState p.critical 1),
      pairContrastEnergy_split, remainingVariance_split htwo] at hsplit
    constructor
    · by_contra! hbad
      have hstrict := mul_lt_mul_of_pos_right hbad hpositive
      linarith
    · linarith
  · rintro ⟨hremaining, hcontrast⟩ s
    rw [variance_pairExchangeStep htwo, variance_eq_contrast_add_remaining htwo s]
    have hpair_nonnegative : 0 ≤ pairContrastEnergy s :=
      mul_nonneg (by norm_num) (_root_.sq_nonneg _)
    have hpair := mul_le_mul_of_nonneg_right hcontrast hpair_nonnegative
    have hrest := mul_le_mul_of_nonneg_right hremaining (remainingVariance_nonnegative p s)
    simpa only [one_mul] using add_le_add hpair hrest

/-- For at least three sectors, variance is nonincreasing for every initial state exactly when
the global coupling and the combined coupling of the local contrast both lie in [0, 2]. -/
theorem pairExchange_variance_band_iff {p : SectorParams} (hn : 3 ≤ p.sectors) (exchange : Rat) :
    (∀ s : SectorState, variance p (pairExchangeStep p exchange s) ≤ variance p s) ↔
      (0 ≤ p.coupling ∧ p.coupling ≤ 2) ∧
        (0 ≤ p.coupling + 2 * exchange ∧ p.coupling + 2 * exchange ≤ 2) := by
  rw [pairExchange_square_band hn, pow_two, pow_two, factor_sq_le_one_iff, sq_le_one_iff]
  unfold factor
  constructor
  · rintro ⟨hp, hlower, hupper⟩
    exact ⟨hp, by linarith, by linarith⟩
  · rintro ⟨hp, hlower, hupper⟩
    exact ⟨hp, by linarith, by linarith⟩

end

end LeanPool.SectorPhaseEvolution
