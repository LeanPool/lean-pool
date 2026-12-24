/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdNativeWork
public import LeanPool.ConservedThermalRegister.C200ColdBitDivision

/-! # The actual native cold probability rounding implemented by quadratic bit division -/

@[expose] public section

namespace C200.Coding.InnerBits
/-- Euclidean division and remainder specification including the actual Boolean cost. -/
theorem qr_div_mod (b a : List Bool) (bp : 0 < value b) :
    value (qr b a).q = value a / value b ∧
      value (qr b a).r = value a % value b ∧
        (qr b a).pay ≤ b.length + a.length * (16 * (b.length + 2)) :=
  by
  let z := qr b a
  have h := qr_ok b a bp
  have eq : value a = value z.r + value z.q * value b := h.value.trans (Nat.add_comm ..)
  have q : value a / value b = value z.q := by
    rw [eq, Nat.add_mul_div_right _ _ bp, Nat.div_eq_of_lt h.bound, zero_add]
  have r : value a % value b = value z.r := by
    rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h.bound]
  exact ⟨q.symm, r.symm, h.work⟩
end C200.Coding.InnerBits
namespace C200.Coding.Resource
open C200.Coding.InnerBits
/-- A sufficient unsigned input width for the *whole* normalization dividend or divisor. -/
def rowBits (b : ℕ) : ℕ :=
  4 * b + 10
/-- Round one native probability by concrete Boolean long division. The input dividend
and positive full-partition divisor are mathematically the exact integers from buildColdRow.
-/
def coldBitRound (b U n : ℕ) : QR :=
  qr (word (rowBits b) U) (word (rowBits b) n)
/-- No idealized floor division is charged: true native rounding equals the quotient
bits and the executed gate/structural cost is explicitly quadratic in the row precision. -/
theorem coldBitRound_spec {B : Box} (lo : 0 < B.cold) (hi : 0 < B.hot) (b : ℕ) (i : Sites b) :
    let v := fixedCell B b
    let U := denTicks v
    let N := 2 ^ b
    let r := coldBitRound b U (N * (v i).1)
    value r.q = remTicks N U v i ∧
      r.pay ≤ rowBits b + rowBits b * (16 * (rowBits b + 2)) := by
  let v:=fixedCell B b;let U:=denTicks v;let N:=2^b;let n:=N*(v i).1;let H:=rowBits b
  obtain ⟨up,ub,nb⟩:=row_operand_size lo hi b
  have ufit:U<2^H:=by
    calc
      _ ≤ (2*b+3)*gridSize b:=ub
      _ < 2 ^ (2 * b + 3) * gridSize b :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by unfold gridSize; positivity)
      _ ≤ 2 ^ H := by
        unfold gridSize
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by dsimp [H, rowBits]; omega)
  have nfit:n<2^H:=(nb i).trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp [H,rowBits];omega))
  have ds:=word_spec H U ufit;have ns:=word_spec H n nfit
  have bp:0<value (word H U):=ds.1.symm ▸ up
  have actual:=qr_div_mod (word H U) (word H n) bp
  rw [ds.1,ns.1,ds.2,ns.2] at actual
  exact ⟨actual.1,actual.2.2⟩
end C200.Coding.Resource
