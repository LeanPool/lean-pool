/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 22

This generated certificate maps 47 windows of length 23 to 35 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift22
open Letter

private def windows (q : Fin 47) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 47) : Option (Fin 47) × Option (Fin 47) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 3), (some 4, some 24), (some 25, none), (some 26, some 27),
      (some 28, some 29), (some 30, some 31), (some 32, some 33), (some 34, some 35),
      (some 36, some 37), (some 38, none), (some 9, some 10), (some 11, some 12),
      (some 13, some 14), (some 15, some 16), (some 17, some 18), (some 19, none),
      (some 20, some 21), (some 22, some 23), (some 0, some 1), (some 2, some 3),
      (some 4, some 39), (some 40, none), (some 41, some 42), (some 43, some 44),
      (some 45, some 46), (some 9, some 10), (some 11, some 12), (some 13, some 14),
      (some 15, some 16), (some 17, some 18), (some 19, none), (some 20, some 21),
      (some 22, some 23)].getD q.val (none, none)

private def row (q : Fin 35) : Option (Fin 35) × Option (Fin 35) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 13), (some 14, some 15),
      (some 16, some 5), (some 17, none), (some 18, some 19), (some 20, some 21),
      (some 2, some 3), (some 4, some 22), (some 23, none), (some 24, some 25),
      (some 11, some 26), (some 0, some 1), (some 27, some 3), (some 28, some 29),
      (some 30, none), (some 9, some 10), (some 11, some 12), (some 0, some 13),
      (some 14, some 15), (some 20, some 21), (some 4, some 31), (some 32, some 8),
      (some 33, some 34), (some 11, some 26), (some 9, some 10), (some 0, some 13),
      (some 16, some 5), (some 17, none)].getD q.val (none, none)

private def machine : Machine 35 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, c, a, b, a, c, a, b, a, a, b, a, c, b, a, b, a, a, b, a, a, b, a, b, a, c, b,
      a, a, a, b, b, c, b, a].getD q.val a

private def data : Windows 47 35 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 15, 16, 5, 17, 18, 19, 20,
      21, 22, 23, 24, 25, 9, 10, 11, 26, 0, 1, 27, 3, 28, 29, 30, 31, 6, 32, 8, 33, 34, 11,
      26].getD q.val 0
  depth := 5

private theorem consistent : Consistent data 22 where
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
      [true, false, false, true, false], [true, false, false, true, true],
      [true, false, true, false, false], [true, false, true, true, false],
      [true, true, false, false, false], [true, true, false, false, true],
      [true, true, false, true, false], [true, true, false, true, true],
      [true, false, false, true, false, true], [true, false, false, true, true, false],
      [true, false, true, false, false, false], [true, false, true, false, false, true],
      [true, false, true, true, false, true], [true, true, false, false, true, false],
      [true, true, false, true, false, false], [true, true, false, true, false, true],
      [true, true, false, true, true, false], [true, true, false, false, true, false, true],
      [true, true, false, true, false, false, false],
      [true, true, false, true, false, true, false],
      [true, true, false, true, false, true, true]].getD q.val []

private def tests : List (List Bool) := [[true], [false, true], [], [false, false, true],
      [true, true], [false], [false, false, false]]

private def recover (tag : Nat) : Option (Fin 35) :=
  (([(5855, 0), (9342, 1), (5783, 2), (9324, 3), (6873, 4), (5374, 5), (5847, 6), (5870, 7),
      (9302, 8), (5791, 9), (9320, 10), (6877, 11), (13430, 12), (9326, 13), (5781, 14),
      (10348, 15), (5851, 16), (5846, 17), (5871, 18), (9306, 19), (5525, 20), (10344, 21),
      (5342, 22), (5863, 23), (5854, 24), (9334, 25), (13414, 26), (5782, 27), (7897, 28),
      (6365, 29), (5862, 30), (5358, 31), (5886, 32), (5807, 33),
      (9304, 34)] : List (Nat × Fin 35)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 22 needs exactly 35 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 22 35 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift22
