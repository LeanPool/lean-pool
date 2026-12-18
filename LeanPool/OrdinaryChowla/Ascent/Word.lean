/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Average
public import LeanPool.OrdinaryChowla.Erase.Prime
public import LeanPool.OrdinaryChowla.Law.Swap
public import LeanPool.OrdinaryChowla.Sample.Start
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Block codes and normalized ordinary risk -/

@[expose] public section
noncomputable section

/-! ## The first multiple and the positions along a divisor row

On the positive integers the first multiple at or after n has quotient
one plus the integer quotient of n−1. Under an ordinary cutoff each
lower sample is therefore repeated d times exactly.
-/

section

open Finset Chowla.Law Chowla.Erase
namespace Chowla.Ascent

/-- Quotient at the first multiple in the upper block. -/
def base (d n : ℕ) := (n - 1) / d + 1

variable {d n v H N : ℕ}

theorem hit_position (hd : 0 < d) (hn : 0 < n) (hh : d ∣ n + v) :
    n + v = d * (base d n + v / d) := by
  let r := (n - 1)%d + 1 + v%d
  have hr : n + v = r + d * ((n - 1) / d + v / d) := by
    rw [mul_add]
    unfold r
    have h₁ := Nat.mod_add_div (n - 1) d
    have h₂ := Nat.mod_add_div v d
    omega
  have hrd : d ∣ r := (Nat.dvd_add_left (dvd_mul_right d _)).mp (hr ▸ hh)
  have hrlo : d ≤ r := Nat.le_of_dvd (by unfold r; omega) hrd
  have hrhi : r < d + d := by
    unfold r
    have := Nat.mod_lt (n - 1) hd
    have := Nat.mod_lt v hd
    omega
  have hr' : r = d := by
    by_contra h
    have hx := Nat.le_of_dvd (show 0 < r - d by omega) (Nat.dvd_sub hrd (dvd_refl _))
    omega
  rw [hr, hr', base]
  ring

/-- Position in the preceding word read at a hit. -/
def index (hd : 0 < d) (hsize : N ≤ d * H) (v : Fin N) : Fin H :=
  ⟨v.val / d, (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [Nat.mul_comm]
    exact v.isLt.trans_le hsize)⟩

theorem sum_hits_le (hd : 0 < d) (hn : 0 < n) (hsize : N ≤ d * H)
    (w : Fin N → ℝ) (g : Fin H → ℝ)
    (hmiss : ∀ v : Fin N, ¬ d ∣ n + v.val → w v = 0)
    (hhit : ∀ v : Fin N, d ∣ n + v.val → w v = g (index hd hsize v))
    (hg : ∀ i, 0 ≤ g i) :
    ∑ v, w v ≤ ∑ i, g i := by
  let S := univ.filter fun v : Fin N => d ∣ n + v.val
  have hinj : Set.InjOn (index hd hsize) S := by
    intro v hv u hu he
    have h₁ := hit_position hd hn (mem_filter.mp hv).2
    have h₂ := hit_position hd hn (mem_filter.mp hu).2
    have he' : v.val / d = u.val / d := congrArg Fin.val he
    rw [he'] at h₁
    exact Fin.ext (Nat.add_left_cancel (h₁.trans h₂.symm))
  rw [← sum_subset (subset_univ S) (fun v hv h => hmiss v
    (fun hd' => h (mem_filter.mpr ⟨hv, hd'⟩)))]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (S.image (index hd hsize))) (fun i _ _ => hg i))
  rw [sum_image hinj]
  exact le_of_eq (sum_congr rfl fun v hv => hhit v (mem_filter.mp hv).2)

theorem sum_base (hd : 0 < d) (g : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range (d * N), g (base d (i + 1))) = d * ∑ j ∈ range N, g (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have he (i : ℕ) (hi : i ∈ range d) : g (base d (d * N + i + 1)) = g (N + 1) := by
      simp only [base, Nat.add_sub_cancel, Nat.mul_add_div hd,
        Nat.div_eq_of_lt (mem_range.mp hi), add_zero]
    rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]

theorem I_base (u : Cut) (t : ℕ) (hd : 0 < d) {g : Obs} (hg : Bdd g) :
    I u (d * t) (fun X n => g X (base d n)) = d * I u t g := by
  rw [← I_const_mul u t _ hg]
  have he : raw (d * t) (fun X n => g X (base d n)) =
      raw t (fun X n => (d : ℝ) * g X n) := by
    funext X
    rw [raw, raw, Nat.mul_assoc, sum_base hd (g X), ← mul_sum]
  unfold I
  rw [he]

end Chowla.Ascent

end

open Finset Chowla.Law Chowla.Entropy
namespace Chowla.Ascent

/-- A bounded code with a deterministic finite dictionary. -/
structure Code (H : ℕ) where
  /-- Available real-valued words of length `H`. -/
  book : Finset (Fin H → ℝ)
  /-- Word read at a specified scale and starting point. -/
  read : ℕ → ℕ → Fin H → ℝ
  mem : ∀ X n, read X n ∈ book
  bound : ∀ word ∈ book, ∀ i, |word i| ≤ 1

namespace Code

variable {H : ℕ} (a : Code H)

/-- Logarithm of twice the number of available words. -/
def cost : ℝ := Real.log (2 * (a.book.card : ℝ))

theorem card_pos : 0 < a.book.card := Finset.card_pos.mpr ⟨_, a.mem 0 0⟩
theorem card_le_exp : (a.book.card : ℝ) ≤ Real.exp a.cost := by
  have h : 0 < (a.book.card : ℝ) := by exact_mod_cast a.card_pos
  rw [cost, Real.exp_log (by positivity)]
  linarith

theorem abs_le (X n : ℕ) (i : Fin H) : |a.read X n i| ≤ 1 :=
  a.bound _ (a.mem X n) i

theorem bdd (i : Fin H) : Bdd (fun X n => a.read X n i) :=
  ⟨1, fun X n => a.abs_le X n i⟩

end Code

/-- A residue weight that is stable on multiplication by units. -/
structure Weight where
  /-- Period of the weight. -/
  M : ℕ
  pos : 0 < M
  /-- Value of the periodic weight at each position. -/
  W : ℕ → ℝ
  nonneg : ∀ z, 0 ≤ W z
  periodic : Haar.Depends M W
  invariant : ∀ d, Nat.Coprime d M → ∀ z, W (d * z) = W z
  mass : ∀ (u : Cut) (k : ℕ), I u k (fun _ n => W n) ≤ k

namespace Weight

variable (w : Weight)

instance : NeZero w.M := ⟨w.pos.ne'⟩

theorem bdd : Bdd (fun _ n => w.W n) := w.periodic.bdd

theorem mean_le (u : Cut) {m : ℕ} [NeZero m] (hd : w.M ∣ m) :
    Haar.mean m w.W ≤ 1 := by
  have h := w.mass u 1
  rw [Haar.I_eq_mean u 1 m (w.periodic.of_dvd hd), Nat.cast_one, one_mul] at h
  exact h

theorem mean_block (u : Cut) (k H : ℕ) :
    I u k (fun _ n => ∑ v : Fin H, w.W (n + v)) ≤ (k : ℝ) * H := by
  rw [I_sum u k univ (fun v : Fin H => fun _ n => w.W (n + v))
    (fun v _ => (w.periodic.shift v).bdd)]
  simp only [I_shift u k w.bdd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (w.mass u k) (Nat.cast_nonneg _)

end Weight

variable {H t : ℕ} (u : Cut)

/-- Weighted sum of squared prediction errors on a single block. -/
def blockLoss (f : Obs) (W : ℕ → ℝ) (a : Code H) : Obs :=
  fun X n => ∑ i : Fin H, W (n + i) * (f X (n + i) - a.read X n i) ^ 2

/-- Mean square loss normalized by both the cutoff and the block length. -/
def err (t : ℕ) (f : Obs) (W : ℕ → ℝ) (a : Code H) : ℝ :=
  I u t (blockLoss f W a) / (t * (H : ℝ))

theorem err_eq_risk (t : ℕ) (f : Obs) (W : ℕ → ℝ) (a : Code H) :
    err u t f W a = Sample.risk u t H f W a.read / (t * (H : ℝ)) := rfl

variable {f : Obs} {W : ℕ → ℝ}

theorem blockLoss_bdd (a : Code H) (hf : Bdd f) (hW : Bdd (fun _ n => W n)) :
    Bdd (blockLoss f W a) :=
  bdd_sum univ (fun i : Fin H => fun X n => W (n + i) * (f X (n + i) - a.read X n i) ^ 2)
    (fun i _ => (hW.comp (· + i.val)).mul (((hf.comp (· + i.val)).sub (a.bdd i)).sq))

theorem blockLoss_nonneg (a : Code H) (f : Obs) (hW : ∀ z, 0 ≤ W z) (X n : ℕ) :
    0 ≤ blockLoss f W a X n :=
  sum_nonneg fun _ _ => mul_nonneg (hW _) (sq_nonneg _)

theorem err_nonneg (t : ℕ) (a : Code H) (hf : Bdd f) (hW : Bdd (fun _ n => W n))
    (hW₀ : ∀ z, 0 ≤ W z) : 0 ≤ err u t f W a :=
  div_nonneg (I_nonneg u t (blockLoss_bdd a hf hW) (blockLoss_nonneg a f hW₀)) (by positivity)

theorem err_mixture {ι : Type*} [Fintype ι] (t : ℕ) (w : ι → ℝ) (W : ι → ℕ → ℝ)
    (a : Code H) (hf : Bdd f) (hW : ∀ j, Bdd (fun _ n => W j n)) :
    (∑ j, w j * err u t f (W j) a) = err u t f (Haar.mixture w W) a := by
  have h (X n : ℕ) : blockLoss f (Haar.mixture w W) a X n =
      ∑ j, w j * blockLoss f (W j) a X n := by
    simp only [blockLoss, Haar.mixture, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  unfold err
  rw [show blockLoss f (Haar.mixture w W) a = _ from funext (fun X => funext (h X))]
  rw [I_sum u t univ (fun j X n => w j * blockLoss f (W j) a X n)
    (fun j _ => (bdd_const _).mul (blockLoss_bdd a hf (hW j))), sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [I_const_mul u t _ (blockLoss_bdd a hf (hW j)), mul_div_assoc]

end Chowla.Ascent
