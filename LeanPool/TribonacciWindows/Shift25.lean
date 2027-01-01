/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 25

This generated certificate maps 53 windows of length 26 to 35 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift25
open Letter

private def windows (q : Fin 53) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 53) : Option (Fin 53) × Option (Fin 53) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 24, some 25), (some 26, some 27), (some 28, none),
      (some 29, some 30), (some 31, some 32), (some 33, some 34), (some 35, some 36),
      (some 37, some 38), (some 39, some 40), (some 41, none), (some 4, some 5), (some 6, none),
      (some 7, some 8), (some 9, some 10), (some 11, some 12), (some 13, some 14),
      (some 15, some 16), (some 17, some 18), (some 19, none), (some 20, some 21),
      (some 22, some 23), (some 0, some 1), (some 42, some 43), (some 44, some 45),
      (some 46, none), (some 47, some 48), (some 49, some 50), (some 51, some 52),
      (some 4, some 5), (some 6, none), (some 7, some 8), (some 9, some 10), (some 11, some 12),
      (some 13, some 14), (some 15, some 16), (some 17, some 18), (some 19, none),
      (some 20, some 21), (some 22, some 23)].getD q.val (none, none)

private def row (q : Fin 35) : Option (Fin 35) × Option (Fin 35) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 13), (some 14, some 3),
      (some 4, some 15), (some 16, none), (some 17, some 18), (some 19, some 10),
      (some 20, some 21), (some 22, some 23), (some 24, some 10), (some 25, some 12),
      (some 0, some 26), (some 27, some 28), (some 29, some 30), (some 4, some 5),
      (some 6, none), (some 7, some 8), (some 9, some 10), (some 4, some 15), (some 17, some 18),
      (some 31, some 3), (some 32, some 5), (some 33, none), (some 34, some 8),
      (some 24, some 10), (some 4, some 5), (some 7, some 8), (some 11, some 12),
      (some 0, some 13)].getD q.val (none, none)

private def machine : Machine 35 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [b, a, c, a, b, a, a, b, a, c, a, b, a, a, c, a, a, b, a, c, a, b, a, c, b, c, a,
      a, b, a, c, b, c, b, a].getD q.val a

private def data : Windows 53 35 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 3, 4, 15, 16, 17, 18, 19,
      10, 20, 21, 22, 23, 6, 7, 8, 24, 10, 25, 12, 0, 26, 27, 28, 29, 30, 16, 31, 3, 32, 5, 33,
      34, 8, 24, 10, 25, 12].getD q.val 0
  depth := 6

private theorem consistent : Consistent data 25 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 35) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, false, false, true],
      [true, false, false, true, false], [true, false, true, false, true],
      [true, false, true, true, false], [true, true, false, false, false],
      [true, true, false, false, true], [true, true, false, true, false],
      [true, false, false, false, true, false], [true, false, false, false, true, true],
      [true, false, false, true, false, false], [true, false, false, true, false, true],
      [true, false, true, false, true, false], [true, false, true, true, false, false],
      [true, true, false, false, false, true], [true, true, false, false, true, false],
      [true, true, false, false, true, true], [true, true, false, true, false, false],
      [true, true, false, true, false, true], [true, true, false, false, false, true, false],
      [true, true, false, false, true, false, false],
      [true, true, false, false, true, true, false],
      [true, true, false, true, false, false, false]].getD q.val []

private def tests : List (List Bool) := [[true, false], [], [false], [false, true, false],
      [false, false, true, false], [false, false], [true, true]]

private def recover (tag : Nat) : Option (Fin 35) :=
  (([(7147, 0), (3061, 1), (6639, 2), (2516, 3), (7019, 4), (2997, 5), (6759, 6), (11241, 7),
      (2037, 8), (6638, 9), (3540, 10), (11177, 11), (1973, 12), (3029, 13), (6623, 14),
      (2981, 15), (6775, 16), (7146, 17), (4054, 18), (5598, 19), (6631, 20), (2520, 21),
      (7015, 22), (3005, 23), (6634, 24), (11181, 25), (3045, 26), (6647, 27), (2536, 28),
      (6999, 29), (2989, 30), (6635, 31), (7023, 32), (6763, 33),
      (11237, 34)] : List (Nat × Fin 35)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 25 needs exactly 35 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 25 35 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift25
