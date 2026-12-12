/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Regime1Data

/-! # Integer arithmetic for the Regime I certificates -/

@[expose] public section

open Erdos36.Regime1Data

namespace Erdos36.Regime1Cert

/-! ### Basic Pure-Integer List & Matrix Operations -/

/-- Integer dot product obtained by pairing entries up to the shorter length. -/
def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotList xs ys

/-- Sum of the entries of an integer list. -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

/-- Sum of squared integer entries. -/
def sumSqList : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqList xs

/-- Squared Frobenius norm of the integer entries of a matrix. -/
def frobSqMat (M : List (List Int)) : Int :=
  sumList (M.map sumSqList)

/-- Entrywise addition of integer coefficient rows. -/
def addList : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

/-- Entrywise subtraction of integer coefficient rows. -/
def subList : List Int → List Int → List Int
  | [], ys => ys.map (- ·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: subList xs ys

/-- Scale an integer coefficient row by a common factor. -/
def scaleList (k : Int) (xs : List Int) : List Int := xs.map (k * ·)

/-- Row recurrence for multiplication by twice the second Chebyshev variable. -/
def shift2Row : List Int → List Int
  | [] => []
  | [a] => [0, 2 * a]
  | a :: b :: rest =>
    b :: (2 * a + rest.headD 0) :: addList (b :: rest) (rest.drop 1)

/-- Entrywise addition of integer coefficient matrices. -/
def addMat : List (List Int) → List (List Int) → List (List Int)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addList x y :: addMat xs ys

/-- Entrywise subtraction of integer coefficient matrices. -/
def subMat : List (List Int) → List (List Int) → List (List Int)
  | [], ys => ys.map (fun r => r.map (- ·))
  | xs, [] => xs
  | x :: xs, y :: ys => subList x y :: subMat xs ys

/-- Scale all coefficients of a matrix by an integer factor. -/
def scaleMat (k : Int) (M : List (List Int)) : List (List Int) :=
  M.map (scaleList k)

/-- Matrix row recurrence for multiplication by twice the first Chebyshev variable. -/
def shift2Rows : List (List Int) → List (List Int)
  | [] => []
  | [r0] => [[], scaleList 2 r0]
  | r0 :: r1 :: rest =>
    r1 :: addList (scaleList 2 r0) (rest.headD []) :: addMat (r1 :: rest) (rest.drop 1)

/-- Apply the coefficient recurrence for twice the difference of the variables. -/
def mulXY2Mat (M : List (List Int)) : List (List Int) :=
  subMat (shift2Rows M) (M.map shift2Row)

/-- Add a constant term to the first entry of the coefficient matrix. -/
def addE00 (c : Int) : List (List Int) → List (List Int)
  | [] => [[c]]
  | [] :: rest => [c] :: rest
  | (x :: xs) :: rest => ((x + c) :: xs) :: rest

/-- One backward bivariate Clenshaw recurrence step. -/
def triStep (c : Int) (M1 M2 : List (List Int)) : List (List Int) :=
  addE00 c (subMat (mulXY2Mat M1) (scaleMat 4 M2))

/-- Complete the Clenshaw recurrence to produce the kernel coefficients. -/
def finalStep (B1 B2 : List (List Int)) : List (List Int) :=
  addE00 (aInt.getD 0 0 * (2 ^ 81 : Int)) (subMat (mulXY2Mat B1) (scaleMat 8 B2))

/-- Read a coefficient of an integer matrix, with zero outside its stored rows. -/
def getMat (M : List (List Int)) (j l : Nat) : Int :=
  (M.getD j []).getD l 0

/-- Advance the two-matrix Clenshaw state through a block of indices. -/
def clenshawAdvance (r : Nat) : Nat → List (List Int) × List (List Int) → List (List Int) × List
  (List Int)
  | 0, st => st
  | n + 1, (M1, M2) =>
    let k := 80 - r
    let cScaled := if k % 2 == 0 then aInt.getD (k / 2) 0 * (2 ^ r : Int) else 0
    clenshawAdvance (r + 1) n (triStep cScaled M1 M2, M1)

/-- Compute the Clenshaw state after the given number of backward steps. -/
def clenshawState : Nat → List (List Int) × List (List Int)
  | 0 => ([], [])
  | r + 1 =>
    let (M1, M2) := clenshawState r
    let k := 80 - r
    let cScaled := if k % 2 == 0 then aInt.getD (k / 2) 0 * (2 ^ r : Int) else 0
    (triStep cScaled M1 M2, M1)

/-- Square of the common denominator of the Chebyshev weight. -/
def qDenSq : Int := qDen * qDen

theorem sumList_append (xs ys : List Int) : sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Int.add_assoc]

theorem frobSqMat_append (M1 M2 : List (List Int)) :
    frobSqMat (M1 ++ M2) = frobSqMat M1 + frobSqMat M2 := by
  simp [frobSqMat, List.map_append, sumList_append]

/-- Fixed-point scale 2^52 for the integer certificate. -/
def S52 : Int := 2 ^ 52

end Erdos36.Regime1Cert
