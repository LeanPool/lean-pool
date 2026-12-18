/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paper.Lengths.Box.Local
public import LeanPool.OrdinaryChowla.Direct.Cyclic
public import LeanPool.OrdinaryChowla.Reverse.Gowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite cyclic windows -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Paper.Lengths.Box
open Direct Reverse

variable {j r h H N : ℕ}

theorem sum_val {M : Type*} [AddCommMonoid M] [NeZero N] (F : ℕ → M) :
    (∑ x : ZMod N, F x.val) = ∑ n ∈ range N, F n := by
  exact sum_nbij' ZMod.val Nat.cast (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ => mem_univ _) (fun x _ => ZMod.natCast_zmod_val x)
    (fun _ hn => ZMod.val_natCast_of_lt (mem_range.mp hn)) (fun _ _ => rfl)

/-- Indicator of the initial cyclic interval of length `r`. -/
def cut (r : ℕ) (x : ZMod N) : ℂ := if x.val < r then 1 else 0

theorem cut_mean [NeZero h] (hr : 0 < r) (hh : h = j * r) :
    ‖𝔼 x : ZMod (2 * h), cut r x‖ = 1 / (2 * (j : ℝ)) := by
  have hj : 0 < j := Nat.pos_of_ne_zero (fun he => NeZero.ne h (by simp [hh, he]))
  have hle : r ≤ 2 * h := by have := Nat.le_mul_of_pos_left r hj; omega
  let F (n : ℕ) : ℂ := if n < r then 1 else 0
  have he : (∑ n ∈ range (2 * h), F n) = (r : ℂ) := by
    rw [← sum_subset (range_mono hle) (fun n _ hn => by
      simp only [F, ite_eq_right (mt mem_range.mpr hn)])]
    exact (sum_congr rfl (g := fun _ => (1 : ℂ)) (fun _ hn =>
      ite_eq_left (mem_range.mp hn))).trans (by simp)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, show (∑ x : ZMod (2 * h), cut r x) = _ from
    (sum_val F).trans he, norm_div, Complex.norm_natCast, Complex.norm_natCast, hh]
  push_cast
  field_simp

/-- Length-`h` slice of the cyclic word starting at `x` and padded to length `2 * h`. -/
def slice (h : ℕ) (f : ZMod N → ℂ) (x : ZMod N) :=
  padded (2 * h) h (fun t => f (x + (t.toNat : ZMod N)))

theorem finite_bound [NeZero h] [NeZero N] (hj : 2 ≤ j) (hr : 0 < r)
    (hh : h = j * r) (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (1 / (2 * (j : ℝ))) ^ j * gowersNorm j f ^ (2 ^ j) ≤ 𝔼 x, gowersNorm j (slice h f x) := by
  rw [← cut_mean hr hh]
  refine average hj (fun x : ZMod (2 * h) => (x.val : ZMod N)) f hf (cut r)
    (by intro x; simp [cut]; split <;> simp) (slice h f) ?_
  intro x t ht
  have hsum : ∑ i, (t i).val < h := by
    refine lt_of_lt_of_eq (sum_lt_sum_of_nonempty
      (show (univ : Finset (Fin j)).Nonempty from ⟨⟨0, by omega⟩, mem_univ _⟩) ?_)
      (show (∑ _ : Fin j, r) = h by simp [hh])
    intro i hi
    by_contra! hi'
    exact ht (prod_eq_zero hi (ite_eq_right (not_lt.mpr hi')))
  have hv : (∑ i, t i).val = ∑ i, (t i).val := by
    have h1 := ZMod.val_natCast_of_lt (show ∑ i, (t i).val < 2 * h by omega)
    simpa using h1
  unfold slice padded
  rw [hv, ite_eq_left hsum]
  simp only [Int.toNat_natCast]
  rw [Nat.cast_sum]

/-- Boundary cost from the two intervals where a slice can cross a cutoff. -/
def loss (H h x : ℕ) : ℝ :=
  (if x ∈ Ico (H - h) H then 1 else 0) + (if x ∈ Ico (2 * H - h) (2 * H) then 1 else 0)

theorem loss_total (hh : h ≤ H) : ∑ x ∈ range (2 * H), loss H h x = 2 * h := by
  have he (a b : ℕ) (hb : b ≤ 2 * H) : (range (2 * H)).filter (· ∈ Ico a b) = Ico a b := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  simp only [loss, sum_add_distrib, sum_boole, he _ H (by omega), he _ (2 * H) le_rfl,
    Nat.card_Ico, show H - (H - h) = h by omega, show 2 * H - (2 * H - h) = h by omega]
  ring

end Chowla.Paper.Lengths.Box
