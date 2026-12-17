/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DenseQuot
public import LeanPool.ConservedThermalRegister.C200WBCost

/-! # One executable outer decoder with metered row construction, solve and monic division -/

@[expose] public section

namespace C200.Coding.Resource
open Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

/-- Iterative powers, retaining the terminal x^n needed on the affine right-hand side. -/
def powerList (x : F) : (n : ℕ) → Vector F n × F × ℕ
  | 0 => (#v[], 1, 0)
  | n + 1 =>
    let (v, h, c) := powerList x n
    (v.push h, h * x, c + 1)
omit [DecidableEq F] in
private theorem powerList_spec (x : F) (n : ℕ) :
    (∀ i : Fin n, (powerList x n).1[i] = x ^ i.val) ∧ (powerList x n).2.1 = x ^ n ∧ (powerList x
      n).2.2 = n := by
  induction n with
  | zero => simp [powerList]
  | succ n ih =>
    obtain ⟨e, last, c⟩ := ih
    simp only [powerList, last, c, pow_succ, and_true]
    intro i
    by_cases h : i.val < n
    · simpa [Vector.getElem_push, h] using e ⟨i.val, h⟩
    · have ie : i.val = n := by omega
      simp [ie]

/-- Assemble a received equation eagerly, counting field multiplications and negations.
There is no independent repeated exponentiation for each entry. -/
def makeRow (b t : ℕ) (x y : F) : Row F (b + t) × ℕ :=
  let A := powerList x b
  let B := powerList x t
  (⟨pack (fun i => A.1[i]) (fun i => -(y * B.1[i])), y * B.2.1⟩, A.2.2 + B.2.2 + 2 * t + 1)

omit [DecidableEq F] in
private theorem makeRow_spec (b t : ℕ) (x y : F) :
    (makeRow b t x y).1 = wbRow b t x y ∧ (makeRow b t x y).2 = b + 3 * t + 1 := by
  obtain ⟨A, _, na⟩ := powerList_spec x b
  obtain ⟨B, endB, nb⟩ := powerList_spec x t
  simp only [makeRow, wbRow, A, B, endB, na, nb, true_and]
  omega

/-- All equation rows and the sum of their actual instrumented costs. -/
def makeRows {n : ℕ} (k t : ℕ) (a y : Fin n → F) : List (Row F ((k + t) + t)) × ℕ :=
  let out := List.ofFn (fun i => makeRow (k + t) t (a i) (y i))
  (out.map Prod.fst, (out.map Prod.snd).sum)
omit [DecidableEq F] in
private theorem makeRows_spec {n : ℕ} (k t : ℕ) (a y : Fin n → F) :
    (makeRows k t a y).1 = wbRows k t a y ∧ (makeRows k t a y).2 = n * (k + 4 * t + 1) := by
  simp only [makeRows, wbRows, List.map_ofFn, Function.comp_def]
  simp_rw [(makeRow_spec _ _ _ _).1, (makeRow_spec _ _ _ _).2]
  simp only [List.ofFn_const, List.sum_replicate, smul_eq_mul, mul_eq_mul_left_iff,
    Nat.add_right_cancel_iff, true_and]
  left
  omega

/-- Complete native outer decoder: power-stepped matrix assembly, measured Gaussian
elimination, and measured dense quotient. No semantic polynomial operations are performed. -/
def outerDecode {n : ℕ} (k t : ℕ) (a y : Fin n → F) : Vector F k × ℕ :=
  let (rows, r) := makeRows k t a y
  let (z, s) := solveMeter rows
  let (p, v) := denseQuot (Vector.ofFn (locatorCoeffs z)) k (Vector.ofFn (numeratorCoeffs z))
  (p, r + s + v)

/-- A uniform polynomial bound for *all* received words on the actually returned outer
vector, counting field operations and solver zero tests but not the implementation of a
field primitive. Includes interpolation matrix generation and final monic division. -/
theorem outerDecode_spec {n : ℕ} (k t : ℕ) (a y : Fin n → F) :
    (outerDecode k t a y).1 = (wbMessage k t a y).1 ∧
    (outerDecode k t a y).2 ≤ n * (k + 4 * t + 1) + 2 * (n + 1) * (k + t + t) * (k + t + t + 1) +
      2 * k * t := by
  obtain ⟨make, ct⟩ := makeRows_spec k t a y
  simp only [outerDecode, make, ct, solveMeter_value, wbMessage, wbSolve, denseQuot_count, true_and]
  have := wbSolveMeter_bound k t a y
  omega

/-- Robust outer recovery with a single receiver, the original error radius, and a
full finite-field-operation bound on its concrete coefficient output. -/
theorem outerDecode_recovers {n k t : ℕ} (a y : Fin n → F) (inj : Function.Injective a)
    (p : F[X]) (hp : p.natDegree < k) (S : Finset (Fin n)) (hs : S.card ≤ t)
    (correct : correctOutside a y p S) (radius : k + 2 * t ≤ n) :
    vpoly (outerDecode k t a y).1 = p ∧
    (outerDecode k t a y).2 ≤ n * (k + 4 * t + 1) + 2 * (n + 1) * (k + t + t) * (k + t + t + 1) +
      2 * k * t := by
  obtain ⟨e, b⟩ := outerDecode_spec k t a y
  exact ⟨e ▸ (wbMessage_recovers a y inj p hp S hs correct radius).1, b⟩
end C200.Coding.Resource
