/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paper.Lengths.Box.Slice
public import LeanPool.OrdinaryChowla.Paper.Lengths.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Uniformity from the iterated limit by Cauchy–Schwarz alone -/

@[expose] public section
open Filter Finset
open scoped BigOperators

namespace Chowla
open Reverse

namespace Paper.Lengths.Box

variable {j h r H X t : ℕ} {δ : ℝ}

theorem shift (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hx : 0 < X) (ht : t ≤ 2 * X)
    (h₁ : dyadic X f < δ) (h₂ : dyadic (2 * X) f < δ) :
    (𝔼 n ∈ Ico X (2 * X), f (n + t)) ≤ 3 * δ := by
  rw [dyadic, div_lt_iff₀ (by positivity)] at h₁ h₂
  rw [expect_eq_sum_div_card, Nat.card_Ico, show 2 * X - X =
    X by omega, div_le_iff₀ (by positivity)]
  have hinj : Set.InjOn (fun u => u + t) (Ico X (2 * X) : Finset ℕ) :=
    fun _ _ _ _ he => Nat.add_right_cancel he
  rw [← sum_image hinj]
  refine (sum_le_sum_of_subset_of_nonneg
    (t := Ico X (2 * (2 * X))) ?_ (fun i _ _ => hf i)).trans ?_
  · intro i hi
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    obtain ⟨h₃, h₄⟩ := mem_Ico.mp hu
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · rw [← sum_Ico_consecutive f (by omega : X ≤ 2 * X) (by omega : 2 * X ≤ 2 * (2 * X))]
    push_cast at h₂
    linarith

/-- For a short length `h = j*r`, the two short means at X and 2X
control every long mean for `h ≤ H ≤ X`. The term `h/H` pays only
for windows crossing a boundary of the zero extension. -/
theorem dyadic_comparison (hj : 2 ≤ j) (hr : 0 < r) (hh : h = j * r) (hH : h ≤ H) (hx : H ≤ X)
    (h₁ : dyadic X (blockNorm j h) < δ) (h₂ : dyadic (2 * X) (blockNorm j h) < δ) :
    ((1 / (2 * (j : ℝ))) ^ j * (1 / 2) ^ (2 ^ j)) * dyadic X (blockNorm j H) ^ (2 ^ j) ≤ 3 * δ +
      (h : ℝ) / H := by
  have hj' : 0 < j := by omega
  have hpos := (Nat.mul_pos hj' hr).trans_eq hh.symm
  have hH' := hpos.trans_le hH
  have hx' := hH'.trans_le hx
  let : NeZero h := ⟨hpos.ne'⟩
  let : NeZero H := ⟨hH'.ne'⟩
  have hcost : 0 < cost j := by unfold cost; positivity
  refine (mul_le_mul_of_nonneg_left (dyadic_pow_le hx' (blockNorm_nonneg hj' H) _) hcost.le).trans
    ?_
  have he (n : ℕ) : cost j * blockNorm j H n ^ (2 ^ j) ≤
      (𝔼 t ∈ range (2 * H), blockNorm j h (n + t)) + (h : ℝ) / H := by
    rw [expect_eq_sum_div_card, card_range, Nat.cast_mul, Nat.cast_ofNat]
    exact interval_bound hj hr hh hH n
  have hm := expect_le_expect (s := Ico X (2 * X)) (fun n _ => he n)
  rw [expect_add_distrib, expect_const (show (Ico X (2 * X)).Nonempty from ⟨X, mem_Ico.mpr
    ⟨le_rfl, by omega⟩⟩), expect_comm, ← mul_expect, expect_eq_sum_div_card, Nat.card_Ico,
    show 2 * X - X = X by omega] at hm
  refine hm.trans (add_le_add_left ?_ _)
  exact expect_le ⟨0, mem_range.mpr (by omega)⟩ fun t ht =>
    shift _ (blockNorm_nonneg hj' h) hx' (by have := mem_range.mp ht; omega) h₁ h₂

end Paper.Lengths.Box

open Paper.Lengths.Box in
theorem LocalUniformity.allLengths (hu : LocalUniformity) : AllLengths := by
  intro j hj ε hε
  have hj' : 0 < j := by omega
  have hc : 0 < cost j := by unfold cost; positivity
  let δ := cost j * ε ^ (2 ^ j) / 8
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hu j hj δ hd)
  let h := j * (k + 1)
  have hp : 0 < h := Nat.mul_pos hj' (by omega)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hk h
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hj')))
  refine ⟨max (max N h) ⌈(h : ℝ) / δ⌉₊, ?_⟩
  intro X H hH hx
  simp only [max_le_iff] at hH
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hH
  have herr : (h : ℝ) / H ≤ δ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hp.trans_le h₂)), mul_comm]
    exact (div_le_iff₀ hd).mp (Nat.ceil_le.mp h₃)
  have ha := dyadic_comparison hj (Nat.succ_pos k) (rfl : h = _) h₂ hx (hN X
    (by omega)) (hN (2 * X) (by omega))
  change dyadic X (blockNorm j H) < ε
  by_contra! hbad
  have hz := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hbad (2 ^ j)) hc.le).trans ha
  unfold δ at hz herr hd
  linarith

theorem localUniformity_iff_allLengths : LocalUniformity ↔ AllLengths :=
  ⟨LocalUniformity.allLengths, AllLengths.localUniformity⟩

end Chowla
