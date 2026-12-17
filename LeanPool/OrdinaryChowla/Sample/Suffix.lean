/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Fitting
public import LeanPool.OrdinaryChowla.Ascent.Segment
public import LeanPool.OrdinaryChowla.Prefix.Scheduled
public import LeanPool.OrdinaryChowla.Bins.Last
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The rounded suffix and its common prime band -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)
open Chowla.Prefix.Scheduled (cutoff cutoff_large)

/-- Pair of indices for a late group and a position in that group. -/
abbrev Tail (Q : ℕ) := Fin (m Q - h Q) × Fin (k Q)
/-- Position in the full schedule corresponding to a tail index. -/
def offset (Q : ℕ) (i : Tail Q) : ℕ := (i.1.val + h Q) * k Q + i.2.val

theorem offset_injective (Q : ℕ) : Function.Injective (offset Q) := by
  intro x y hxy
  have hcmp (x y : Tail Q) (hlt : x.1.val < y.1.val) : offset Q x < offset Q y := by
    have hu := Nat.mul_le_mul_right (k Q) (show x.1.val + h Q + 1 ≤ y.1.val + h Q by omega)
    rw [Nat.succ_mul] at hu
    unfold offset
    exact (Nat.add_lt_add_left x.2.isLt _).trans_le (hu.trans (Nat.le_add_right _ _))
  have hf : x.1.val = y.1.val := by
    rcases lt_trichotomy x.1.val y.1.val with lt | eq | gt
    · exact ((hcmp _ _ lt).ne hxy).elim
    · exact eq
    · exact ((hcmp _ _ gt).ne hxy.symm).elim
  unfold offset at hxy
  rw [hf] at hxy
  exact Prod.ext (Fin.ext hf) (Fin.ext (Nat.add_left_cancel hxy))

theorem offset_lo (Q : ℕ) (i : Tail Q) : h Q * k Q ≤ offset Q i :=
  (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)

theorem offset_hi (Q : ℕ) (i : Tail Q) : offset Q i < n Q := by
  have hu := Nat.mul_le_mul_right (k Q) (show i.1.val + h Q + 1 ≤ m Q by
    have := i.1.isLt
    omega)
  rw [Nat.succ_mul] at hu
  exact (Nat.add_lt_add_left i.2.isLt _).trans_le hu

theorem card_tail_le (Q : ℕ) : Fintype.card (Tail Q) ≤ n Q := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem hm_lt : h Q < m Q := by
  have hh : (h Q : ℝ) < m Q := by linarith only [a.hhi, a.small₁, a.hw, mlo Q]
  exact_mod_cast hh

theorem card_tail : 3 ≤ Fintype.card (Tail Q) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hk : (3 : ℝ) ≤ k Q := by linarith only [klo Q, a.hw]
  exact (show 3 ≤ k Q by exact_mod_cast hk).trans
    (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt a.hm_lt))

variable (s : Bins.Supply Q) (b : Label (s.segment (h Q) (m Q - h Q)))

theorem suffix_separate :
    StageBins.Separate (s.segment (h Q) (m Q - h Q)) :=
  by
    have := a.hm
    exact s.selection_separate _ (offset_injective Q)

theorem suffix_band : Bins.SeparatedBand (cutoff Q) (s.factor (h Q) (m Q - h Q) b)
    (chosen (s.segment (h Q) (m Q - h Q)) b) := by
  let d := s.factor (h Q) (m Q - h Q) b
  let v : Fin (m Q - h Q) → ℝ :=
    fun i => Fixed.X (chosen (s.stage (i.val + h Q)) (fun t => b (i, t)))
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (s.factor_pos ..)
  have hd' : (d : ℝ) = ∏ i, (⌊v i⌋₊:ℝ) := by
    unfold d Bins.Supply.factor
    rw [Nat.cast_prod]
    rfl
  have hv : Fixed.X (chosen (s.segment (h Q) (m Q - h Q)) b) = ∏ i, v i := by
    rw [Fixed.X, Fintype.prod_prod_type]
    rfl
  have hx : (cutoff Q : ℝ) ≤ X Q (h Q * k Q) := Nat.floor_le (X_pos ..).le
  refine ⟨(show 4 ≤ 200 by decide).trans (cutoff_large a.ranges), a.card_tail,
    s.selection_lower (offset Q) (offset_lo Q) hx b, ?_, ?_⟩
  · rw [hv, hd']
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun _ _ => Nat.floor_le (Fixed.X_pos _).le)
  · have ht : 1 + 1 / (n Q : ℝ) ^ 2 ≤ L Q :=
      le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (Nat.succ_ne_zero _)
    have hc := (pow_le_pow_right₀ (L_ge_one Q) (Nat.sub_le (m Q) (h Q))).trans a.L_m
    rw [hv]
    calc
      _ ≤ ∏ i, L Q * (⌊v i⌋₊:ℝ) := by
        refine prod_le_prod₀ (fun _ _ => (Fixed.X_pos _).le) (fun i _ => ?_)
        exact (s.stage_rounding (i.val + h Q) (fun t => b (i, t))).trans
          (mul_le_mul_of_nonneg_right ht (by positivity))
      _ = L Q ^ (m Q - h Q) * (d : ℝ) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hd']
      _ < _ := mul_lt_mul_of_pos_right (hc.trans_lt (by norm_num)) hd

theorem suffix_max :
    (s.factor (h Q) (m Q - h Q) b : ℝ) ≤ X Q (n Q) :=
  (a.suffix_band s b).lo.trans (s.selection_X _ (offset_injective Q) (offset_hi Q) b)

theorem suffix_d (c : Fixed.Choice (chosen (s.segment (h Q) (m Q - h Q)) b)) :
    Fixed.d (chosen (s.segment (h Q) (m Q - h Q)) b) c ≤ 3 * s.factor (h Q) (m Q - h Q) b := by
  apply (a.suffix_band s b).d_upper c
  apply (s.selection_d_le (offset Q) b c).trans
  apply mul_le_mul_of_nonneg_right _ (Fixed.X_pos _).le
  apply le_trans _ a.L_m
  rw [L, ← pow_mul]
  apply pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
  apply le_trans (card_tail_le Q)
  rw [n, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem suffix_cap : Fixed.cap (chosen (s.segment (h Q) (m Q - h Q)) b) ≤ radius Q := by
  rw [Fixed.cap, Fintype.prod_prod_type]
  apply le_trans _ (a.suffix (fun i : Fin (m Q - h Q) => i.val + h Q)
    (by rw [Fintype.card_fin]; exact Nat.sub_le _ _))
  refine prod_le_prod₀ (fun _ _ => (Fixed.cap_pos _).le) (fun i _ => ?_)
  exact s.stage_cap (i.val + h Q) (by have := i.isLt; omega) (fun t => b (i, t))

omit a in theorem suffix_volume (i : Tail Q) :
    (n Q : ℝ) ^ 6 ≤ (s.segment (h Q) (m Q - h Q) i).V := by
  have hv := s.volume (offset Q i)
  rw [v, ite_eq_right (not_lt.mpr (offset_lo Q i))] at hv
  exact hv

theorem suffix_budget :
    StageBins.budget (s.segment (h Q) (m Q - h Q)) ≤ 8 / (n Q : ℝ) ^ 5 := by
  have hn := a.nq
  calc
    _ ≤ ∑ _i : Tail Q, 8 / (n Q : ℝ) ^ 6 := by
      refine sum_le_sum fun i _ => div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (suffix_volume s i)
    _ ≤ n Q * (8 / (n Q : ℝ) ^ 6) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_tail_le Q)) (by positivity)
    _ = _ := by field_simp

theorem suffix_error :
    exp (StageBins.budget (s.segment (h Q) (m Q - h Q))) - 1 ≤ 1 / u Q := by
  have hu := a.uq
  have hn := a.nq
  have h₁ : 16 * u Q ≤ (n Q : ℝ) ^ 5 := by
    have h₂ : 16 ≤ u Q ^ 4 := by linarith only [pow_le_pow_left₀ (by norm_num) a.hu 4]
    apply le_trans _ (pow_le_pow_left₀ hu.le a.nlo 5)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h₂ hu.le
  have h₂ : 2 * (8 / (n Q : ℝ) ^ 5) ≤ 1 / u Q := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hu]
    linarith only [h₁]
  apply le_trans (sub_le_sub (exp_le_exp.mpr (a.suffix_budget s)) (le_refl (1 : ℝ)))
  exact exp_error (by positivity) h₂ (div_le_self (by norm_num) a.u1)

end Large
end Chowla.Sample.Schedule
