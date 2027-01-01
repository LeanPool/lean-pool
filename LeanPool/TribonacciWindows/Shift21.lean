/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 21

This generated certificate maps 45 windows of length 22 to 33 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift21
open Letter

private def windows (q : Fin 45) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 45) : Option (Fin 45) × Option (Fin 45) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 24, none), (some 25, some 26),
      (some 27, some 28), (some 29, some 30), (some 31, some 32), (some 33, some 34),
      (some 35, some 36), (some 37, none), (some 11, some 12), (some 13, some 14),
      (some 15, some 16), (some 17, some 18), (some 19, none), (some 20, some 21),
      (some 22, some 23), (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 38, none),
      (some 39, some 40), (some 41, some 42), (some 43, some 44), (some 11, some 12),
      (some 13, some 14), (some 15, some 16), (some 17, some 18), (some 19, none),
      (some 20, some 21), (some 22, some 23)].getD q.val (none, none)

private def row (q : Fin 33) : Option (Fin 33) × Option (Fin 33) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 3), (some 10, some 11), (some 12, some 1), (some 13, some 14),
      (some 15, some 16), (some 17, some 18), (some 19, some 20), (some 0, some 1),
      (some 4, some 5), (some 21, none), (some 22, some 23), (some 24, some 3), (some 0, some 1),
      (some 2, some 25), (some 26, some 27), (some 28, none), (some 10, some 11),
      (some 12, some 1), (some 13, some 14), (some 15, some 16), (some 29, none),
      (some 7, some 30), (some 9, some 31), (some 32, some 11), (some 10, some 11),
      (some 13, some 14), (some 6, none), (some 17, some 18)].getD q.val (none, none)

private def machine : Machine 33 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [b, a, c, a, b, a, c, a, b, a, b, a, c, b, a, b, a, a, b, a, a, a, b, a, c, a, b,
      a, a, b, c, b, a].getD q.val a

private def data : Windows 45 33 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 10, 11, 12, 1, 13, 14, 15, 16, 6, 17, 18, 19,
      20, 21, 22, 23, 24, 3, 10, 11, 0, 1, 2, 25, 26, 27, 28, 29, 7, 30, 9, 31, 32,
      11].getD q.val 0
  depth := 5

private theorem consistent : Consistent data 21 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 33) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, true, false, false],
      [true, true, false, true], [true, false, false, false, false],
      [true, false, false, true, false], [true, false, false, true, true],
      [true, false, true, false, false], [true, false, true, false, true],
      [true, true, false, false, false], [true, true, false, false, true],
      [true, true, false, true, false], [true, true, false, true, true],
      [true, false, false, true, true, false], [true, false, true, false, false, false],
      [true, false, true, false, false, true], [true, false, true, false, true, false],
      [true, true, false, false, true, true], [true, true, false, true, false, false],
      [true, true, false, true, false, true], [true, true, false, true, true, false],
      [true, true, false, false, true, true, false],
      [true, true, false, true, false, false, true],
      [true, true, false, true, false, true, true],
      [true, true, false, true, true, false, false]].getD q.val []

private def tests : List (List Bool) := [[true, false], [], [false], [false, false, false],
      [true], [true, true], [false, false]]

private def recover (tag : Nat) : Option (Fin 33) :=
  (([(9643, 0), (8567, 1), (5613, 2), (8308, 3), (13978, 4), (8599, 5), (5549, 6), (9655, 7),
      (8553, 8), (9703, 9), (9883, 10), (8533, 11), (9647, 12), (5609, 13), (8276, 14),
      (13738, 15), (8631, 16), (9639, 17), (8570, 18), (6629, 19), (4180, 20), (5541, 21),
      (9659, 22), (8549, 23), (9711, 24), (8292, 25), (14234, 26), (8855, 27), (5525, 28),
      (5545, 29), (8557, 30), (8312, 31),
      (9879, 32)] : List (Nat × Fin 33)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 21 needs exactly 33 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 21 33 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift21
