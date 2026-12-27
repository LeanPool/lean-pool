/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 24

This generated certificate maps 51 windows of length 25 to 37 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift24
open Letter

private def windows (q : Fin 51) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 51) : Option (Fin 51) × Option (Fin 51) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 24), (some 25, some 26), (some 27, none),
      (some 28, some 29), (some 30, some 31), (some 32, some 33), (some 34, some 35),
      (some 36, some 37), (some 38, some 39), (some 40, none), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 41), (some 42, some 43), (some 44, none),
      (some 45, some 46), (some 47, some 48), (some 49, some 50), (some 6, none),
      (some 7, some 8), (some 9, some 10), (some 11, some 12), (some 13, some 14),
      (some 15, some 16), (some 17, some 18), (some 19, none), (some 20, some 21),
      (some 22, some 23)].getD q.val (none, none)

private def row (q : Fin 37) : Option (Fin 37) × Option (Fin 37) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 13), (some 14, some 15),
      (some 4, some 16), (some 17, none), (some 18, some 19), (some 20, some 21),
      (some 2, some 22), (some 23, some 24), (some 25, none), (some 9, some 26),
      (some 11, some 27), (some 0, some 28), (some 29, some 22), (some 30, some 31),
      (some 32, none), (some 6, none), (some 7, some 8), (some 9, some 10), (some 11, some 12),
      (some 17, none), (some 20, some 21), (some 2, some 33), (some 4, some 34),
      (some 35, some 36), (some 9, some 26), (some 11, some 27), (some 6, none),
      (some 9, some 10), (some 0, some 13), (some 14, some 15)].getD q.val (none, none)

private def machine : Machine 37 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, b, a, c, a, b, a, a, b, a, c, a, b, b, a, c, b, a, a, b, a, c, a, b, a, c, b,
      c, b, a, b, a, c, b, c, b, a].getD q.val a

private def data : Windows 51 37 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 15, 4, 16, 17, 18, 19, 20,
      21, 22, 23, 24, 25, 7, 8, 9, 26, 11, 27, 0, 28, 29, 22, 30, 31, 32, 33, 4, 34, 6, 35, 36,
      9, 26, 11, 27].getD q.val 0
  depth := 6

private theorem consistent : Consistent data 24 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 37) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, false, false, true],
      [true, false, false, true, false], [true, false, false, true, true],
      [true, false, true, false, true], [true, false, true, true, false],
      [true, true, false, false, false], [true, true, false, false, true],
      [true, true, false, true, false], [true, true, false, true, true],
      [true, false, false, false, true, true], [true, false, false, true, false, false],
      [true, false, false, true, false, true], [true, false, false, true, true, false],
      [true, false, true, false, true, true], [true, false, true, true, false, true],
      [true, true, false, false, false, true], [true, true, false, false, true, false],
      [true, true, false, true, false, false], [true, true, false, true, false, true],
      [true, true, false, true, true, false], [true, true, false, false, false, true, true],
      [true, true, false, false, true, false, true],
      [true, true, false, true, false, false, false],
      [true, true, false, true, false, false, true]].getD q.val []

private def tests : List (List Bool) := [[true], [], [true, true], [false, true],
      [false, true, true], [false, false, true, true], [false]]

private def recover (tag : Nat) : Option (Fin 37) :=
  (([(8118, 0), (8075, 1), (6070, 2), (6028, 3), (7606, 4), (7819, 5), (6582, 6), (8086, 7),
      (8011, 8), (6054, 9), (6092, 10), (7830, 11), (7755, 12), (8073, 13), (10165, 14),
      (14220, 15), (7818, 16), (6583, 17), (8102, 18), (8137, 19), (10085, 20), (14284, 21),
      (6020, 22), (7610, 23), (7815, 24), (6590, 25), (6088, 26), (7759, 27), (8074, 28),
      (6071, 29), (11705, 30), (7814, 31), (6591, 32), (6024, 33), (7823, 34), (8090, 35),
      (8007, 36)] : List (Nat × Fin 37)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 24 needs exactly 37 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 24 37 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift24
