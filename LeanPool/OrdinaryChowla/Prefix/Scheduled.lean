/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bins.Supply
public import LeanPool.OrdinaryChowla.Prefix.Candidate
public import LeanPool.OrdinaryChowla.Prefix.Scale
public import LeanPool.OrdinaryChowla.Sample.Large
public import LeanPool.OrdinaryChowla.Sample.Loss
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The prefix cut on the scheduled slots -/

@[expose] public section
noncomputable section

/-! ## Multiplying the rounded stage lengths

The time parameter is built out of the integer parts of the individual
stages. Rounding is taken before multiplying across stages. The same
calculation applies to a prefix or a suffix of any number of stages.
-/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

namespace Block

variable {r k Q P K : ℕ}

/-- The product of the rounded stage multipliers. -/
def step (b : Fin r × Fin k → Bin) : ℕ :=
  ∏ j : Fin r, ⌊Fixed.X (fun i => b (j, i))⌋₊

theorem step_pos (b : Fin r × Fin k → Bin) : 0 < step b := by
  refine prod_pos fun j _ => Nat.floor_pos.mpr ?_
  exact one_le_prod₀ fun i _ => (b (j, i)).hx

theorem step_le_X (b : Fin r × Fin k → Bin) : (step b : ℝ) ≤ Fixed.X b := by
  rw [step, Nat.cast_prod, Fixed.X, Fintype.prod_prod_type]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ =>
    Nat.floor_le (Fixed.X_pos (fun i => b (j, i))).le

theorem d_eq (b : Fin r × Fin k → Bin) (c : Fixed.Choice b) :
    Fixed.d b c = ∏ j, Fixed.d (fun i => b (j, i)) (fun i => c (j, i)) :=
  Fintype.prod_prod_type (fun a => (c a).val)

theorem step_le_d (b : Fin r × Fin k → Bin) (c : Fixed.Choice b) : step b ≤ Fixed.d b c :=
  Nat.cast_le (α := ℝ) |>.mp ((step_le_X b).trans (Fixed.X_le b c))

theorem d_le_step {L : ℝ} (b : Fin r × Fin k → Bin) (c : Fixed.Choice b)
    (h : ∀ j : Fin r, (Fixed.d (fun i => b (j, i)) (fun i => c (j, i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => b (j, i))⌋₊) :
    (Fixed.d b c : ℝ) ≤ L ^ r * (step b : ℝ) := by
  rw [d_eq, Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => h j)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, step, Nat.cast_prod]

theorem budget_le {v : ℝ} (s : Fin r × Fin k → Slot)
    (hv : 0 < v) (h : ∀ i, v ≤ (s i).V) :
    StageBins.budget s ≤ 8 * r * k / v := by
  refine (sum_le_sum (s := univ) (fun i _ =>
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) hv (h i))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  ring

theorem step_upper {L : ℝ} (hL : L ^ r ≤ 3 / 2) (Q : ℕ)
    (b : Fin r × Fin k → Bin) (c : Fixed.Choice b)
    (h : ∀ j : Fin r, (Fixed.d (fun i => b (j, i)) (fun i => c (j, i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => b (j, i))⌋₊) :
    2 * Q * Fixed.d b c ≤ 3 * (Q * step b) := by
  have hd := (d_le_step b c h).trans
    (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (step b)))
  have he : 2 * (Q : ℝ) * Fixed.d b c ≤ 3 * (Q * (step b : ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  exact_mod_cast he

theorem length_le {y z : ℝ} (b : Fin r × Fin k → Bin)
    (hQ : (Q : ℝ) ^ 2 ≤ y) (hX : y * Fixed.X b ≤ z) :
    Q ^ 2 * step b ≤ ⌊z⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (mul_le_mul hQ (step_le_X b) (Nat.cast_nonneg _) ((sq_nonneg _).trans hQ)).trans hX

/-- The prefix scale with sharp integer stage lengths. -/
def scale (s : Fin r × Fin k → Slot) {L : ℝ} (hL : L ^ r ≤ 3 / 2)
    (hs : StageBins.Separate s) (hQ : 2 ≤ Q)
    (hl : ∀ p ∈ StageBins.S s, 2 * Q < p) (ht : 3 * K < P)
    (hH : ∀ a, Q ^ 2 * step (chosen s a) ≤ K)
    (h : ∀ (a : Label s) (c : Fixed.Choice (chosen s a)) (j : Fin r),
      (Fixed.d (fun i => chosen s a (j, i)) (fun i => c (j, i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => chosen s a (j, i))⌋₊) : Scale s Q P K where
  H a := Q ^ 2 * step (chosen s a)
  T a := Q * step (chosen s a)
  separate := hs
  start := hQ
  lower := hl
  top := ht
  time_pos a := Nat.mul_pos (by omega) (step_pos _)
  time_le a := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_self _)
  length := hH
  lo a c := Nat.mul_le_mul_left Q (step_le_d _ c)
  hi a c := step_upper hL Q _ c (h a c)

end Block

end Chowla.Prefix

end

/-! ## Prefix costs on the ordinary schedule

The prefix reciprocal budget goes to zero uniformly over all choices of
bins. The cap is the product of the stage caps with the initial cap.
-/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
namespace Block

variable {Q r : ℕ}

/-- Quantitative reciprocal budget using only the lower bound on each slot. -/
theorem early_budget (a : Large Q) (s : Fin (h Q) × Fin (k Q) → Slot)
    (hs : ∀ i, log (u Q) ^ 10 ≤ (s i).V) :
    StageBins.budget s ≤ 4848 / log (u Q) := by
  have hw := a.wq
  refine (budget_le s (by positivity) hs).trans ?_
  rw [div_le_div_iff₀ (by positivity) hw]
  have h₁ := mul_le_mul a.hhi a.khi (Nat.cast_nonneg (k Q)) (by positivity)
  have h₂ := pow_le_pow_right₀ a.w1 (show 3 ≤ 10 by decide)
  linarith only [mul_le_mul_of_nonneg_right h₁ hw.le, h₂]

/-- A single threshold for Q suffices, independently of the slots chosen. -/
theorem early_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ s : Fin (h Q) × Fin (k Q) → Slot,
      (∀ i, log (u Q) ^ 10 ≤ (s i).V) →
      exp (StageBins.budget s) - 1 ≤ ε ^ 2 := by
  have he : 0 < log (ε ^ 2 + 1) := log_pos (by linarith only [sq_pos_of_pos hε])
  filter_upwards [large, log_u_atTop.eventually_ge_atTop (4848 / log (ε ^ 2 + 1))]
    with Q a hw s hs
  rw [sub_le_iff_le_add]
  have ht : 4848 / log (u Q) ≤ log (ε ^ 2 + 1) := by
    rw [div_le_iff₀ a.wq, mul_comm]
    exact (div_le_iff₀ he).mp hw
  exact (exp_le_exp.mpr ((early_budget a s hs).trans ht)).trans_eq (exp_log (by positivity))

theorem B_eq (Q : ℕ) (B₀ : ℝ) (r : ℕ) :
    B Q B₀ r = B₀ * ∏ j : Fin r, (R Q j.val) ^ 2 := by
  induction r with
  | zero => simp [B]
  | succ r ih =>
    rw [B_succ, ih, Fin.prod_univ_castSucc, ← mul_assoc]
    rfl

theorem cap_eq (b : Fin r × Fin (k Q) → Bin) :
    Fixed.cap b = ∏ j : Fin r, Fixed.cap (fun i => b (j, i)) :=
  Fintype.prod_prod_type (fun x => (b x).cap)

theorem cap_le (b : Fin r × Fin (k Q) → Bin) {B₀ : ℝ} (hB : 0 ≤ B₀)
    (hc : ∀ j : Fin r, Fixed.cap (fun i => b (j, i)) ≤ R Q j.val) :
    B₀ * (Fixed.cap b) ^ 2 ≤ B Q B₀ r := by
  rw [B_eq, cap_eq, ← prod_pow]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => sq_nonneg _)
      (fun j _ => pow_le_pow_left₀ (Fixed.cap_pos _).le (hc j) 2)) hB

end Block

end Chowla.Prefix

end

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)

namespace Scheduled

variable {Q P : ℕ}

/-- The maximum prefix length used as the record budget parameter. -/
abbrev cutoff (Q : ℕ) := ⌊X Q (h Q * k Q)⌋₊

/-- The prefix slots, ordered by stage and by position within the stage. -/
abbrev slots (s : Bins.Supply Q) := s.block (h Q)

theorem cutoff_lower (a : Ranges Q) : Q ^ 2 ≤ cutoff Q := by
  apply Nat.le_floor
  rw [Nat.cast_pow]
  refine le_trans ?_ (a.base.trans (X_mono Q (Nat.zero_le _)))
  exact pow_le_pow_left₀ (Nat.cast_nonneg Q) (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (by norm_num)) 2

theorem cutoff_large (a : Ranges Q) : 200 ≤ cutoff Q := by
  apply Nat.le_floor
  refine le_trans ?_ (a.large.trans (X_mono Q (Nat.zero_le _)))
  norm_num

theorem top (a : Ranges Q) (hp : cutoff Q ^ 6 ≤ P) : 3 * cutoff Q < P := by
  have hk := cutoff_large a
  have h : 3 * cutoff Q < cutoff Q ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact h.trans_le ((Nat.pow_le_pow_right (by omega) (show 2 ≤ 6 by decide)).trans hp)

/-- Every prefix slot has early-slot reciprocal mass. -/
theorem volume (s : Bins.Supply Q) (i : Fin (h Q) × Fin (k Q)) :
    log (u Q) ^ 10 ≤ (slots s i).V := by
  have hi : i.1.val * k Q + i.2.val < h Q * k Q := by
    have hmul := Nat.mul_le_mul_right (k Q) (show i.1.val + 1 ≤ h Q from i.1.isLt)
    rw [Nat.succ_mul] at hmul
    exact (Nat.add_lt_add_left i.2.isLt _).trans_le hmul
  simpa only [v, ite_eq_left hi] using s.volume (i.1.val * k Q + i.2.val)

/-- The same initial threshold works for every possible supply of slots. -/
theorem budget_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ s : Bins.Supply Q, exp (StageBins.budget (slots s)) - 1 ≤ ε ^ 2 := by
  filter_upwards [Block.early_eventually hε] with Q h s
  exact h (slots s) (volume s)

theorem step_range (a : Large Q) : Sample.Schedule.L Q ^ h Q ≤ 3 / 2 :=
  (pow_le_pow_right₀ (L_ge_one Q) a.hm).trans a.L_m

theorem length (s : Bins.Supply Q) (b : Label (slots s)) :
    Q ^ 2 * Block.step (chosen (slots s) b) ≤ cutoff Q := by
  exact Block.length_le _ ((pow_le_pow_left₀ (Nat.cast_nonneg _)
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)) 2).trans
    s.ranges.base) (s.block_X _ b)

theorem cap (a : Large Q) (s : Bins.Supply Q) (b : Label (slots s))
    {B₀ : ℝ} (hB : 0 ≤ B₀) :
    B₀ * (Fixed.cap (chosen (slots s) b)) ^ 2 ≤ B Q B₀ (h Q) :=
  Block.cap_le _ hB fun j => s.stage_cap j.val (j.isLt.trans_le a.hm) (fun i => b (j, i))

end Scheduled

end Chowla.Prefix
