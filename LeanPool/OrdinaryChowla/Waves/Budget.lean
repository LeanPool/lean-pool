/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.Scales
public import LeanPool.OrdinaryChowla.Raising.Budget
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform entropy budget at fixed accuracy -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Ladder Band Entropy.Row Real

/-- A fixed-width subband, bounded away from both the smallest primes
and the detection scale. -/
structure Strip (D H : ℕ) (P : Finset ℕ) (δ κ : ℝ) : Prop where
  pos : 0 < D
  prime : ∀ p ∈ P, p.Prime
  nonempty : P.Nonempty
  range : ∀ p ∈ P, D < p ∧ (p : ℝ) < D * (2 : ℝ) ^ (width δ)
  coprime : ∀ p ∈ P, p.Coprime (D * H)
  small : (↑(2 * D) : ℝ) ≤ root H
  count : (D : ℝ) ≤ 8 * log D * (primes D).card
  dense : ((primes D).card : ℝ) ≤ κ * P.card
  cap : ∀ p ∈ P, weight P p * (primes D).card ≤ κ

variable {D H A : ℕ} {P : Finset ℕ} {δ κ X : ℝ}

/-- Raising stage with the width fixed by the error parameter. -/
def stage (D H : ℕ) (P : Finset ℕ) (X δ : ℝ) : Stage := ⟨P, D, H, X, width δ⟩
/-- Sample count rounded up from the square of the logarithm of the block length. -/
def trials (H : ℕ) := ⌈(log H) ^ 2⌉₊
/-- Logarithmic exponent sufficient for the required lower bound on prime count. -/
def degree (A : ℕ) := 2 * (A + 4) + 2

theorem Strip.twice (s : Strip D H P δ κ) (h : 1 ≤ root H) :
    2 * D ≤ H := by
  have hr := le_self_pow₀ (n:=100) h (by decide)
  rw [root_pow] at hr
  exact_mod_cast s.small.trans hr

theorem Strip.card (s : Strip D H P δ κ) (h : 1 ≤ root H)
    (hA : log H ^ degree A ≤ (D : ℝ)) (hl : 1 ≤ log H) (hk : 8 * κ ≤ log H) :
    (log H ^ (A + 4)) ^ 2 ≤ (P.card : ℝ) := by
  have hd := s.pos
  have hp : 0 < log H := by linarith
  have hu := Real.log_le_log (show (0 : ℝ) < D by positivity)
    (show (D : ℝ) ≤ H by exact_mod_cast (show D ≤ H by have := s.twice h; omega))
  have ht : (0 : ℝ) ≤ log D := Real.log_nonneg (by exact_mod_cast hd)
  have hdens := mul_le_mul_of_nonneg_left s.dense (show 0 ≤ 8 * log H by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < log H ^ 2 by positivity)
  calc
    _ = log H ^ degree A := by rw [degree, ← pow_mul, ← pow_add, mul_comm (A + 4) 2, add_comm 2]
    _ ≤ _ := hA
    _ ≤ _ := s.count
    _ ≤ 8 * log H * (primes D).card := by gcongr
    _ ≤ _ := hdens
    _ = (8 * κ) * log H * P.card := by ring
    _ ≤ _ := by rw [sq]; gcongr

theorem trials_range (hl : 1 ≤ log H) :
    (log H) ^ 2 ≤ (trials H : ℝ) ∧ (trials H : ℝ) ≤ 2 * log H ^ 2 := by
  refine ⟨Nat.le_ceil _, ?_⟩
  unfold trials
  linarith [Nat.ceil_lt_add_one (sq_nonneg (log H)), one_le_pow₀ (n := 2) hl]

theorem Strip.cap_bound (s : Strip D H P δ κ) (h : 1 ≤ root H)
    (hl : 1 ≤ log H) (A : ℕ) :
    let M := (stage D H P X δ).messageCap (trials H * log H ^ A)
    1 ≤ M ∧ M ≤ 3 * log H ^ (A + 2) := by
  have hp := s.pos
  have hu : 2 * (D : ℝ) ≤ H := by exact_mod_cast s.twice h
  have hl' := Real.log_le_log (by positivity) hu
  have h₁ : 1 ≤ (trials H : ℝ) := (one_le_pow₀ hl).trans (trials_range hl).1
  have h₂ : 1 ≤ (D : ℝ) := by exact_mod_cast hp
  have h₃ := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * D)
  dsimp only [stage, Stage.messageCap]
  refine ⟨le_add_of_nonneg_of_le h₃ (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hl)), ?_⟩
  have h₄ := mul_le_mul_of_nonneg_right (trials_range hl).2
    (pow_nonneg (show 0 ≤ log H by linarith) A)
  have h₅ := le_self_pow₀ hl (show A + 2 ≠ 0 by omega)
  rw [pow_add] at h₅ ⊢
  linarith

theorem Strip.overlap (s : Strip D H P δ κ) (h : 1 ≤ root H) :
    overlapCap (D * H) D ≤ 5 := by
  have hd := s.pos
  have hu := s.twice h
  have hH : 0 < H := by omega
  have h₁ : (D : ℝ) ≤ H := by exact_mod_cast (show D ≤ H by omega)
  unfold overlapCap
  push_cast
  refine add_le_of_le_sub_left ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem Strip.info (s : Strip D H P δ κ) (h : 1 ≤ root H) (hl : 1 ≤ log H)
    (hc : (log H ^ (A + 4)) ^ 2 ≤ (P.card : ℝ)) :
    (stage D H P X δ).infoError ((stage D H P X δ).messageCap
      (trials H * log H ^ A)) ≤ 9 / log H ^ 2 := by
  have hp : 0 < log H := by linarith
  have hpos := lt_of_lt_of_le (by positivity : 0 < (log H ^ (A + 4)) ^ 2) hc
  have ho := s.overlap h
  have hb : Real.sqrt (overlapCap (D * H) D / P.card) ≤ 3 / (log H ^ (A + 4)) := by
    refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    rw [div_pow]
    exact (div_le_div_of_nonneg_right ho hpos.le).trans (by gcongr; norm_num)
  let T := stage D H P X δ
  have h₁ := (s.cap_bound (X:=X) h hl A).2
  change T.messageCap _ * Real.sqrt (overlapCap (D * H) D / P.card) + 0 ≤ _
  rw [add_zero]
  refine (mul_le_mul h₁ hb (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [show A + 4 = A + 2 + 2 by omega, pow_add _ (A + 2) 2]
  field_simp
  exact le_of_eq (by ring)

/-- Approximation at a fixed accuracy is needed only for sufficiently
dense subbands at the admissible auxiliary sizes. -/
def SmallApprox (W : Waves) : Prop :=
  ∀ δ : ℝ, Small δ → ∀ κ : ℝ, 0 < κ → ∃ L : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ D : ℕ, log H ^ L ≤ (D : ℝ) → ∀ P : Finset ℕ, Strip D H P δ κ →
      Approximation W P (D * H) (exp (-z δ))

variable {W : Waves} {t : ℝ}

theorem strip_drift (s : Strip D H P δ κ) (hd : Small δ) (hH : 0 < H) (t : ℝ) (ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, (stage D H P X δ).Valid ∧
      (stage D H P X δ).drift * D ^ 2 ≤ t := by
  have hξ : 0 < (2 : ℝ) ^ (width δ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (pow_pos hd.pos _))
  have hD := s.pos
  let C := 32 * (↑((stage D H P 0 δ).span) : ℝ)
  have hlim := (tendsto_const_nhds (x:=C) (f:=atTop (α:=ℝ))).div_atTop
    (tendsto_id.const_mul_atTop (by positivity : 0 < (D : ℝ)))
  have hh : Tendsto (fun X : ℝ => (stage D H P X δ).drift) atTop (𝓝 0) := hlim
  have hh' := hh.mul_const ((D : ℝ) ^ 2)
  rw [zero_mul] at hh'
  filter_upwards [hh.eventually (gt_mem_nhds hξ), hh'.eventually (gt_mem_nhds ht),
    eventually_gt_atTop 0] with X hx hx' hx₀
  exact ⟨⟨s.prime, s.nonempty, s.pos, hH, hx₀, width_nonneg δ, hd.width_one,
    fun p hp => (s.range p hp).1.le, fun p hp => (s.range p hp).2.le, s.coprime, hx.le⟩, hx'.le⟩

theorem least_trials (hH : 4 ≤ H) (hl : 1 ≤ log H) (hb : 9 ≤ log H * t ^ 2) :
    log (4 * H) ≤ trials H * t ^ 2 ∧ 9 / log H ^ 2 ≤ t ^ 2 := by
  have hl' : 0 < log H := by linarith
  have hx := Real.log_le_log (by norm_num : (0 : ℝ) < 4)
    (show (4 : ℝ) ≤ H by exact_mod_cast hH)
  constructor
  · rw [Real.log_mul (by norm_num) (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (trials_range hl).1 (sq_nonneg t))
    linarith only [hx, hl', mul_le_mul_of_nonneg_left hb hl'.le]
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hb, hl, mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ log H * t ^ 2)]

theorem strip_budget (s : Strip D H P δ κ) (hd : Small δ)
    (h : 1 ≤ root H) (hH : 4 ≤ H) (hl : 1 ≤ log H)
    (hk : 8 * κ ≤ log H) (hA : log H ^ degree A ≤ (D : ℝ))
    (hb : 9 ≤ log H * exp (-z δ) ^ 2)
    (hg : (stage D H P X δ).drift * D ^ 2 ≤ exp (-z δ)) :
    (stage D H P X δ).Budget (z δ) (trials H) (exp (-z δ)) (log H ^ A) (exp (-z δ)) := by
  have hz : 100 ≤ z δ := by
    unfold z
    linarith [hd.inv_sq_large (by decide : 2 ≤ 100)]
  have hn : 0 < trials H := by
    have ht := lt_of_lt_of_le (zero_lt_one.trans_le hl) (le_self_pow₀ hl (by decide : 2 ≠ 0))
    exact_mod_cast (ht.trans_le (trials_range hl).1)
  have hc := s.card h hA hl hk
  have hh := least_trials hH hl hb
  refine Stage.Budget.of_bounds hz hn (exp_pos _).le le_rfl hh.1
    (s.cap_bound h hl A).1 ((s.info h hl hc).trans hh.2) hg ?_
  have hp := lt_of_lt_of_le (by linarith : 0 < log H) (le_self_pow₀ hl
    (show A + 4 ≠ 0 by omega))
  have hc' := lt_of_lt_of_le (by positivity) hc
  have hu := Real.exp_le_one_iff.mpr (show -z δ ≤ 0 by linarith)
  have he := exp_pos (-z δ)
  have h₁ : exp (-z δ) ^ 2 ≤ exp (-z δ) := by nlinarith
  have h₂ : log H ≤ (P.card : ℝ) := by
    exact (le_self_pow₀ hl (show A + 4 ≠ 0 by omega)).trans
      ((le_self_pow₀ (one_le_pow₀ hl) (by decide : 2 ≠ 0)).trans hc)
  change (P.card : ℝ)⁻¹ ≤ _
  rw [inv_le_iff_one_le_mul₀ hc']
  linarith [mul_le_mul h₂ h₁ (sq_nonneg _) hc'.le]

end Chowla.Wave
