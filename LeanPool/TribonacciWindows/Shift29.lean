/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 29

This generated certificate maps 61 windows of length 30 to 35 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift29
open Letter

private def windows (q : Fin 61) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 61) : Option (Fin 61) × Option (Fin 61) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 24, some 25), (some 26, some 27), (some 28, some 29), (some 30, none),
      (some 31, some 32), (some 33, some 34), (some 35, some 36), (some 37, some 38),
      (some 39, some 40), (some 41, some 42), (some 43, none), (some 0, some 1),
      (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8), (some 9, some 10),
      (some 11, some 12), (some 13, some 14), (some 15, some 16), (some 17, some 18),
      (some 19, none), (some 20, some 21), (some 44, some 45), (some 46, some 47),
      (some 48, some 49), (some 50, some 51), (some 52, none), (some 53, some 54),
      (some 55, some 56), (some 57, some 58), (some 41, some 42), (some 43, none),
      (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 59, some 60),
      (some 41, some 42), (some 43, none)].getD q.val (none, none)

private def row (q : Fin 35) : Option (Fin 35) × Option (Fin 35) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 1), (some 14, some 3),
      (some 15, some 5), (some 16, none), (some 17, some 8), (some 18, some 19),
      (some 20, some 21), (some 4, some 22), (some 23, some 8), (some 24, some 25),
      (some 26, some 27), (some 15, some 5), (some 28, none), (some 0, some 1), (some 2, some 3),
      (some 9, some 10), (some 13, some 1), (some 17, some 8), (some 9, some 29),
      (some 30, some 1), (some 31, some 32), (some 11, some 33), (some 28, none),
      (some 0, some 1), (some 4, some 5), (some 6, none), (some 34, some 29),
      (some 15, some 5)].getD q.val (none, none)

private def machine : Machine 35 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, a, b, a, b, a, c, b, c, a, b, a,
      c, a, a, c, b, a, a, c].getD q.val a

private def data : Windows 61 35 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 1, 14, 3, 15, 5, 16, 17, 8, 18, 19,
      20, 21, 2, 3, 4, 22, 6, 23, 8, 9, 10, 24, 25, 26, 27, 14, 3, 15, 5, 28, 9, 29, 30, 1, 31,
      32, 4, 22, 6, 23, 8, 9, 10, 11, 33, 34, 29].getD q.val 0
  depth := 6

private theorem consistent : Consistent data 29 where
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
      [true, true, false, false], [true, true, false, true], [true, false, false, false, false],
      [true, false, false, true, false], [true, false, true, false, false],
      [true, false, true, true, false], [true, true, false, false, false],
      [true, true, false, true, false], [true, true, false, true, true],
      [true, false, false, false, false, false], [true, false, false, false, false, true],
      [true, false, false, true, false, true], [true, false, true, false, false, false],
      [true, false, true, true, false, false], [true, false, true, true, false, true],
      [true, true, false, false, false, false], [true, true, false, false, false, true],
      [true, true, false, true, true, false], [true, false, true, true, false, true, true],
      [true, true, false, false, false, false, false],
      [true, true, false, false, false, true, false],
      [true, true, false, false, false, true, true],
      [true, true, false, true, true, false, true],
      [true, true, false, true, true, false, true, false]].getD q.val []

private def tests : List (List Bool) := [[true], [], [true, false, true], [false, false],
      [false, false, false], [true, true], [false], [false, true, false], [false, true],
      [false, false, false, false]]

private def recover (tag : Nat) : Option (Fin 35) :=
  (([(617145, 0), (758358, 1), (349879, 2), (348872, 3), (616869, 4), (762733, 5), (883125, 6),
      (748153, 7), (692822, 8), (349947, 9), (430660, 10), (764781, 11), (758614, 12),
      (613051, 13), (349878, 14), (620965, 15), (873910, 16), (612091, 17), (349943, 18),
      (381640, 19), (617141, 20), (758366, 21), (762729, 22), (748157, 23), (764773, 24),
      (762713, 25), (621237, 26), (762461, 27), (882101, 28), (381636, 29), (617149, 30),
      (349883, 31), (348868, 32), (766805, 33),
      (349951, 34)] : List (Nat × Fin 35)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 29 needs exactly 35 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 29 35 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift29
