/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedArithmetic.Application
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Chowla.Levels

/-- The constant can be chosen before the bands, the number of marks,
the window lengths, or the integer shifts. -/
theorem uniform_direct (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
      {P U H N : ℝ}, Data A P U H N →
      ∀ {M n : ℕ} {p B L r : ℝ},
      Range (Fintype.card ι) n P U H N L r → Tests (2 ^ (d + 1)) C p B r →
      exp (exp r / r) ≤ P → P ≤ M → (M : ℝ) ≤ exp L →
      ∀ (a : ℤ) (f : ℕ → ℤ → ℂ), (∀ j ∈ range n, Allowed d c M p B (f j)) →
      (∑ j ∈ range n, corr M (v A (a + j)) (f j)) ≤ 5 * n * exp (-p / 16) := by
  obtain ⟨C, hC, hdet⟩ := detector d hd c
  refine ⟨C, hC, ?_⟩
  intro ι _ _ A P U H N h M n p B L r w ht hP hpM hm a f hf
  have Hf := w.feasible ht hP hpM hm
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  let q := (p + C) ^ C + B
  have hp := Hf.sizes.p_pos
  have hA : 1 ≤ exp (p / 2) := one_le_exp_iff.mpr (by positivity)
  have hc (j : ℕ) (hj : j ∈ range n) :=
    hdet p B hp.le (2 * M) M Hf.length _ (exp (-q)) hA (exp_pos _).le
      (highOrder (2 ^ (d + 1)) C p B) (v A (a + j)) (f j) (hf j hj)
  apply (h.sliding Hf.dimension Hf.width Hf.span
    (by positivity) (by positivity) Hf.sizes.rpos (exp_pos (-p / 8)) a f hc).trans
  exact Hf.sizes.recombine (Nat.cast_nonneg n) Hf.second Hf.high Hf.cube

theorem uniform_windows (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
      {P U H N : ℝ}, Data A P U H N →
      ∀ {M n : ℕ} {p B L r : ℝ},
      Range (Fintype.card ι) n P U H N L r → Tests (2 ^ (d + 1)) C p B r →
      exp (exp r / r) ≤ P → P ≤ M → (M : ℝ) ≤ exp L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a + n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a + n), ‖∑ i ∈ range M, ((ρ A (↑(x + i) : ℤ) - 1 : ℝ) : ℂ) * f x (x + i)‖)
        ≤ 5 * n * M * exp (-p / 16) := by
  obtain ⟨C, hC, hdet⟩ := uniform_direct d hd c
  refine ⟨C, hC, ?_⟩
  intro ι _ _ A P U H N h M n p B L r w ht hP hpM hm a f hf
  have hs (j : ℕ) (hj : j ∈ range n) := hf (a + j)
    (mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (mem_range.mp hj) _⟩)
  unfold AllowedOn at hs
  choose! g hg he using hs
  have hsum := hdet h w ht hP hpM hm a g hg
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  calc
    _ = (M : ℝ) * ∑ j ∈ range n, corr M (v A (a + j)) (g j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← Int.natCast_add]
      exact (corr_eq _ _ _ _ _ (he j hj)).symm
    _ ≤ M * (5 * n * exp (-p / 16)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem uniform_nu (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {S : Finset ℕ} {P Y H : ℝ}, BandBounds S P Y H →
      ∀ (j : ℕ) {M n : ℕ} {p B L r : ℝ},
      Range j n P 2 H (2 * Y) L r → Tests (2 ^ (d + 1)) C p B r →
      exp (exp r / r) ≤ P → P ≤ M → (M : ℝ) ≤ exp L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a + n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a + n), ‖∑ i ∈ range M, ((Band.ν S j (x + i) - 1 : ℝ) : ℂ) * f x (x + i)‖)
        ≤ 5 * n * M * exp (-p / 16) := by
  obtain ⟨C, hC, hdet⟩ := uniform_windows d hd c
  refine ⟨C, hC, ?_⟩
  intro S P Y H h j M n p B L r
  simpa only [Fintype.card_fin, ρ_repeat] using! hdet (h.repeat j) (M:=M) (n:=n) (p:=p) (B:=B)
    (L:=L) (r:=r)

theorem uniform_joint :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {S T : Finset ℕ} {P Y Z H : ℝ},
      BandBounds S P Y H → BandBounds T P Z H → Y ≤ Z → Disjoint S T →
      ∀ (j : ℕ) {M n : ℕ} {p L r : ℝ},
      Range (j + 1) n P 2 H (2 * Z) L r → Tests 4 C p 0 r →
      exp (exp r / r) ≤ P → P ≤ M → (M : ℝ) ≤ exp L →
      ∀ a : ℕ, (∑ x ∈ Ico a (a + n), |∑ i ∈ range M,
        (Band.ν S j (x + i) * Band.mark T (x + i) - 1)|)
        ≤ 5 * n * M * exp (-p / 16) := by
  obtain ⟨C, hC, hdet⟩ := uniform_windows 1 le_rfl 1
  refine ⟨C, hC, ?_⟩
  intro S T P Y Z H h hT hyz hd j M n p L r w ht hP hpM hm a
  have H' := hdet (h.pair hT hyz j 1) (M:=M) (n:=n) (p:=p) (B:=0) (L:=L) (r:=r)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at H'
  have hh := H' w ht hP hpM hm a (fun _ _ => 1) (fun x _ => allowed_one M
    (by linarith only [ht.p_lower]) x)
  simpa only [ρ_joint h.prime hT.prime hd, mul_one, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs] using! hh

end Chowla.MarkedArithmetic
