/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DyadicSource

/-! # Signed dyadic bracket preparation via actual binary circuits
The two disjoint magnitude arms for each signed name are standard input tapes. No rational
inversion, normalization or lowest-terms oracle is called by the endpoint emitter. -/

@[expose] public section

namespace C200.Coding.InnerBits.Parameter.Dyadic
open C200.Coding.Resource
/-- The constant expression for three with the native addition gates. -/
def three : BExpr Bool :=
  .bin .plus (.bin .plus .one .one) .one
/-- Double the selected magnitude arm, adding three on the chosen side. -/
def enlarged (arm up : Bool) : BExpr Bool :=
  .bin .plus (.bin .plus (.arg arm) (.arg arm)) (if arm = up then three else .zero)
/-- Calculate the positive magnitude when pos=true, the negative magnitude otherwise.
The widened signed estimate is obtained by one bounded binary subtraction per output arm. -/
def armExpr (up pos : Bool) : BExpr Bool :=
  .bin .cut (enlarged pos up) (enlarged (!pos) up)
/-- Signed names represented by their disjoint positive and negative unsigned words. -/
def magnitude (z : ℤ) (pos : Bool) : ℕ :=
  if pos then z.toNat else (-z).toNat
private theorem armEq (z : ℤ) (up pos : Bool) :
    BExpr.eval (magnitude z) (armExpr up pos) = magnitude (center z up) pos := by
  cases up <;> cases pos <;>
      simp [armExpr, enlarged, three, BExpr.eval, center, magnitude] <;>
    omega
private theorem magnitude_bound (z : ℤ) (pos : Bool) : magnitude z pos ≤ z.natAbs := by
  cases pos <;> simp only [magnitude, Bool.false_eq_true, ite_false, ite_true] <;> omega
/-- Cache word for the shared power-of-two denominator: zeros followed by one, no multiply. -/
def twoWord (s : ℕ) : List Bool :=
  List.replicate s false ++ [true]
private theorem twoWord_valued (s : ℕ) : value (twoWord s) = 2 ^ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change value (List.replicate (s + 1) false ++ [true]) = _
    rw [List.replicate_succ, List.cons_append]
    change 0 + 2 * value (twoWord s) = _; rw [ih, pow_succ]; omega
/-- Exact sign split of one reduced numerator, plus the emitted common denominator tape. -/
structure EndWords where
  /-- The encoded positive magnitude of the signed endpoint. -/
  pos : EndpointWord
  /-- The encoded negative magnitude of the signed endpoint. -/
  neg : EndpointWord
  /-- The denominator word of the dyadic endpoint. -/
  den : List Bool
/-- Two arithmetic circuits on the raw signed fixed-point name and a wired single-bit shift.
-/
def emitEnd (z : ℤ) (h p : ℕ) (up : Bool) : EndWords :=
  ⟨BExpr.tape h (magnitude z) (armExpr up true),
    BExpr.tape h (magnitude z) (armExpr up false), twoWord (p + 3)⟩
/--
Endpoint fee includes both charged signed arithmetic arms and every output denominator bit. -/
def EndWords.cost (a : EndWords) : ℕ :=
  a.pos.pay + a.neg.pay + a.den.length
/-- Fixed syntax complexity of the two guard-bit endpoints independently. -/
def armCost (up : Bool) : ℕ :=
  BExpr.pay 1 (armExpr up true) + BExpr.pay 1 (armExpr up false)
/-- Genuine word emission for each reduced rational lower/upper endpoint, including negative
u and T names. Its assigned gate count grows only quadratically with raw signed input height.
-/
theorem emit_end_spec (f : ℕ → ℤ) (h p : ℕ) (fits : (f (p + 2)).natAbs < 2 ^ h) (up : Bool) :
    let out := emitEnd (f (p + 2)) h p up;
    let q := bound f p up
    value out.pos.bits = q.num.toNat ∧
      value out.neg.bits = (-q.num).toNat ∧
        value out.den = q.den ∧ out.cost ≤ armCost up * (h + 1) ^ 2 + (p + 4) :=
  by
  let z := f (p + 2)
  have g (j : Bool) : magnitude z j < 2 ^ h := (magnitude_bound z j).trans_lt fits
  obtain ⟨pv, _, pc⟩ := BExpr.tape_ok g (armExpr up true)
  obtain ⟨nv, _, nc⟩ := BExpr.tape_ok g (armExpr up false)
  obtain ⟨num, den⟩ := lowest_terms f p up
  dsimp only; rw [num, den]
  refine ⟨pv.trans (armEq z up true), nv.trans (armEq z up false), twoWord_valued _, ?_⟩
  have pBound := pc.trans (BExpr.pay_quadratic ..);
  have nBound := nc.trans (BExpr.pay_quadratic ..)
  simp only [EndWords.cost, emitEnd, twoWord, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, armCost, add_mul]
  dsimp only [z] at pBound nBound
  omega
end C200.Coding.InnerBits.Parameter.Dyadic
