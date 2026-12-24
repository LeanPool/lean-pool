/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.NativeSpectrum

/-! # Actual zero-start block normalization and its two terminal integers -/

@[expose] public section

namespace C200.Entropy.Pulse

/-- An incoming integer contribution at the next site and the one immediately before it. -/
abbrev Carry := ℤ × ℤ

/-- Canonical bit emitted when the current digit and first carry are combined. -/
def emit (x : ℤ) (c : Carry) : Bool := decide ((x + c.1) % 2 = 1)

/-- Signed integer quotient remaining once the emitted parity has been removed. -/
def quot (x : ℤ) (c : Carry) : ℤ := (x + c.1) / 2

/-- One step of the printed deepest-to-shallowest 2,-1,2 rewrite. -/
def carryStep (x : ℤ) (c : Carry) : Carry := (c.2 + quot x c, -2 * quot x c)

theorem digit_split (x : ℤ) (c : Carry) : x + c.1 = 2 * quot x c + U3.bit (emit x c) := by
  unfold emit quot U3.bit
  split <;> simp_all <;> omega

/-- The exact canonical binary block and the residual integer pair, for arbitrary incoming carry. -/
def normalize : (n : ℕ) → (Fin n → ℤ) → Carry → (Fin n → Bool) × Carry
  | 0, _, c => (fun i => i.elim0, c)
  | n + 1, x, c =>
    let y := x (Fin.last n)
    let z := normalize n (fun i => x i.castSucc) (carryStep y c)
    (Fin.snoc z.1 (emit y c), z.2)

/-- Native coefficient of site j (1-based) in the cyclic group at total register depth d.
At j=0 the coefficient is zero; outside j≤d no physical meaning is attached. -/
def weightAt (d j : ℕ) : U3.G d := (((2 : ℤ) ^ (d - j) * U3.F j : ℤ) : U3.G d)

@[simp] theorem weight_zero (d : ℕ) : weightAt d 0 = 0 := by simp [weightAt, U3.F]

/-- The dyadic move relation is also valid at the very first site, where it is a quotient
relation rather than an equality of real representatives. -/
theorem weight_recurrence {d j : ℕ} (h : 1 ≤ j) (hd : j ≤ d) :
    2 * weightAt d j = weightAt d (j - 1) - 2 * weightAt d (j - 2) := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      have e : d - 1 + 1 = d := by omega
      have hzero : ((((2 : ℤ) ^ d : ℤ) : U3.G d)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by norm_cast)
      change 2 * weightAt d 1 = weightAt d 0 - 2 * weightAt d 0
      rw [weight_zero, mul_zero, sub_zero]
      calc
        _ = (((2 : ℤ) ^ ((d - 1) + 1) : ℤ) : U3.G d) := by simp [weightAt, U3.F, pow_succ, mul_comm]
        _ = 0 := by rw [e]; exact hzero
    | succ j =>
      simp only [Nat.add_sub_cancel,
        show j + 1 + 1 - 2 = j by omega]
      let k := d - (j + 2)
      have h₀ : d - j = k + 2 := by dsimp [k]; omega
      have h₁ : d - (j + 1) = k + 1 := by dsimp [k]; omega
      change 2 * (((2 : ℤ) ^ k * U3.F (j + 2) : ℤ) : U3.G d) = _
      simp only [weightAt, h₀, h₁, U3.F.eq_3, Int.cast_mul, Int.cast_sub, Int.cast_pow,
        Int.cast_ofNat, pow_succ]
      ring

/-- Weighted native value of the sites in a contiguous window starting just after site s. -/
def blockValue (d s n : ℕ) (x : Fin n → ℤ) : U3.G d :=
  ∑ i : Fin n, (x i : U3.G d) * weightAt d (s + i.val + 1)

/-- The integer coordinate formula of U3.raw before reduction. -/
theorem raw_weight_sum (n : ℕ) (x : Fin n → ℤ) :
    U3.raw n x = ∑ i : Fin n, x i * (2 : ℤ) ^ (n - (i.val + 1)) * U3.F (i.val + 1) := by
  induction n with
  | zero => simp [U3.raw]
  | succ n ih =>
    rw [U3.raw, Fin.sum_univ_castSucc, ih, Finset.mul_sum]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    have term (i : Fin n) : 2 * (x i.castSucc * (2 : ℤ) ^ (n - (i.val + 1)) * U3.F (i.val + 1)) =
        x i.castSucc * (2 : ℤ) ^ (n + 1 - (i.val + 1)) * U3.F (i.val + 1) := by
      rw [show n + 1 - (i.val + 1) = n - (i.val + 1) + 1 by omega, pow_succ]; ring
    simp_rw [term]; ring

/-- The block at offset zero in its native depth equals the genuine charge U3.Q. -/
theorem blockValue_Q (n : ℕ) (x : Fin n → ℤ) : blockValue n 0 n x = U3.Q x := by
  unfold blockValue U3.Q
  rw [raw_weight_sum]
  push_cast; simp only [Nat.zero_add, weightAt, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  apply Finset.sum_congr rfl; intro i _; ring

/-- Weighted action of the two signed terminals just below a block. -/
def residual (d j : ℕ) (c : Carry) : U3.G d :=
  (c.1 : U3.G d) * weightAt d j + (c.2 : U3.G d) * weightAt d (j - 1)

/-- Emitting the parity preserves the exact weighted state, leaving the new pair one position
earlier. -/
theorem step_conservation {d j : ℕ} (hj : 1 ≤ j) (hd : j ≤ d) (x : ℤ) (c : Carry) :
    (x : U3.G d) * weightAt d j + residual d j c =
    (U3.bit (emit x c) : U3.G d) * weightAt d j + residual d (j - 1) (carryStep x c) := by
  have rel := weight_recurrence hj hd
  have spl := congrArg (fun z : ℤ => (z : U3.G d)) (digit_split x c)
  push_cast at spl
  simp only [residual, carryStep, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  rw [show j - 1 - 1 = j - 2 by omega]
  linear_combination weightAt d j * spl + (quot x c : U3.G d) * rel

/-- From any starting carry, an entire window is determined, in the global charge, by its
canonical local word and the two signed terminal integers at that window's shallow boundary. -/
theorem block_conservation {d s n : ℕ} (hd : s + n ≤ d) (x : Fin n → ℤ) (c : Carry) :
    blockValue d s n x + residual d (s + n) c =
      blockValue d s n (fun i => U3.bit ((normalize n x c).1 i)) + residual d s (normalize n x
        c).2 := by
  induction n generalizing c with
  | zero => simp [blockValue, normalize]
  | succ n ih =>
    let y := x (Fin.last n)
    let c' := carryStep y c
    have deep := step_conservation (j := s + n + 1) (by omega) (by omega : s + n + 1 ≤ d) y c
    have old := ih (by omega) (fun i => x i.castSucc) c'
    simp only [Nat.add_sub_cancel] at deep
    unfold blockValue at old ⊢
    simp only [Fin.sum_univ_castSucc, normalize, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.val_castSucc, Fin.val_last]
    change _ + (y : U3.G d) * _ + _ = _ + (U3.bit (emit y c) : U3.G d) * _ + _
    dsimp only [c', y] at old deep ⊢
    linear_combination old + deep

/-- The emitted local bits are indeed the unique U3 binary address of this zero-started input. -/
theorem local_address (n : ℕ) (x : Fin n → ℤ) :
    U3.addr ((normalize n x (0, 0)).1) = U3.Q x := by
  have eqv := block_conservation (d := n) (s := 0) (n := n) (by omega) x (0, 0)
  simp only [blockValue_Q, residual, Int.cast_zero, zero_mul, add_zero, zero_add, Nat.zero_sub,
    weight_zero, mul_zero] at eqv
  exact eqv.symm
end C200.Entropy.Pulse
