/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Reduction

/-! # Finite prefix data

The outer label is the prefix of bins. Its conditional label includes the
initial divisor and all the chosen primes. Different conditional labels may
have the same divisor. They will share their entire dictionary record.

The ordinary law is normalized by the original cutoff. For a prefix with
time parameter `T`, errors up to `16 * T` are divided by `T`.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

/-- The arithmetic data prior to sampling the final prime. -/
structure Family (B : Type*) (ι : B → Type*) [Fintype B] [∀ b, Fintype (ι b)] (P : ℕ) where
  /-- Distribution of the outer block label. -/
  q : B → ℝ
  /-- Conditional distribution of the inner index given the block. -/
  w : ∀ b, ι b → ℝ
  /-- Interval length assigned to each block. -/
  H : B → ℕ
  /-- Lower scale of the dilations in each block. -/
  T : B → ℕ
  /-- Dilation attached to each inner index. -/
  d : ∀ b, ι b → ℕ
  /-- Periodic inner weight invariant under the prescribed dilations. -/
  U : ∀ b, ι b → ℕ → ℝ
  /-- Block weight bounded by the mixture of marked inner weights. -/
  W : B → ℕ → ℝ
  /-- Common positive period of the inner weights. -/
  M : ℕ
  hM : 0 < M
  q_nonneg : ∀ b, 0 ≤ q b
  w_nonneg : ∀ b i, 0 ≤ w b i
  q_sum : ∑ b, q b = 1
  w_sum : ∀ b, ∑ i, w b i = 1
  T_pos : ∀ b, 0 < T b
  T_le : ∀ b, T b ≤ H b
  d_lo : ∀ b i, T b ≤ d b i
  d_hi : ∀ b i, d b i ≤ 3 * T b
  U_nonneg : ∀ b i n, 0 ≤ U b i n
  U_mod : ∀ b i x y, x ≡ y [MOD M] → U b i x = U b i y
  U_d : ∀ b i n, U b i (d b i * n) = U b i n
  U_p : ∀ p ∈ primes P, ∀ b i n, U b i (p * n) = U b i n
  W_nonneg : ∀ b n, 0 ≤ W b n
  W_le : ∀ b n, W b n ≤ ∑ i, w b i * (Erase.mark (d b i) n * U b i n)

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

/-- The full prefix weight before truncating the initial divisor law. -/
def full (b : B) (n : ℕ) : ℝ :=
  ∑ i, A.w b i * (Erase.mark (A.d b i) n * A.U b i n)

/-- Mean weight after dividing out the chosen divisors. -/
def R (n : ℕ) : ℝ :=
  ∑ b, A.q b * ∑ i, A.w b i * A.U b i n

/-- Clamp the common prediction to the unit interval. The clipping error
is paid by the distance of `R` from one. -/
def prediction (C : B → Obs) : Obs := fun X n =>
  clip (∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * (L (A.d b i) * C b X (A.d b i * n))))

/-- Ordinary error averaged over the prefix and over the final prime. -/
def cost (u : Cut) (f : Obs) (C : B → Obs) : ℝ :=
  ∑ b, A.q b * ((𝔼 p ∈ primes P, I u (16 * A.T b)
    (fun X n => A.W b n * |f X n - C b X (p * n)|)) / (A.T b : ℝ))

theorem prediction_unit (C : B → Obs) : UnitBound (A.prediction C) :=
  fun _ _ => abs_clip _

theorem d_pos (b : B) (i : ι b) : 0 < A.d b i :=
  (A.T_pos b).trans_le (A.d_lo b i)

theorem H_pos (b : B) : 0 < A.H b := (A.T_pos b).trans_le (A.T_le b)

theorem U_bdd (b : B) (i : ι b) : Bdd (fun _ n => A.U b i n) := by
  have h : Reads ∅ (fun _ n => A.U b i n) := by
    convert Reads.residue (J := ∅) A.M A.hM (A.U b i) using 1
    exact funext fun _ => funext fun n => A.U_mod b i _ _ (Nat.mod_modEq n A.M).symm
  exact h.bdd

theorem full_bdd (b : B) : Bdd (fun _ n => A.full b n) :=
  bdd_sum univ
    (fun i _ n => A.w b i * (Erase.mark (A.d b i) n * A.U b i n))
    fun i _ => (bdd_const _).mul ((bdd_mark _ 0).mul (A.U_bdd b i))

theorem W_bdd (b : B) : Bdd (fun _ n => A.W b n) := by
  obtain ⟨c, hc⟩ := A.full_bdd b
  refine ⟨c, fun X n => ?_⟩
  rw [abs_of_nonneg (A.W_nonneg b n)]
  exact (A.W_le b n).trans ((le_abs_self _).trans (hc X n))

theorem R_bdd : Bdd (fun _ n => A.R n) :=
  bdd_sum univ (fun b _ n => A.q b * ∑ i, A.w b i * A.U b i n)
    fun b _ => (bdd_const _).mul <|
      bdd_sum univ (fun i _ n => A.w b i * A.U b i n)
        fun i _ => (bdd_const _).mul (A.U_bdd b i)

end Family

end Chowla.Prefix
