/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 15

This generated certificate maps 33 windows of length 16 to 26 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift15
open Letter

private def windows (q : Fin 33) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 33) : Option (Fin 33) × Option (Fin 33) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 24), (some 25, some 26), (some 27, some 28),
      (some 29, some 30), (some 31, none), (some 22, some 23), (some 0, some 1),
      (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8), (some 9, some 10),
      (some 11, some 32), (some 22, some 23)].getD q.val (none, none)

private def row (q : Fin 26) : Option (Fin 26) × Option (Fin 26) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 13), (some 2, some 14),
      (some 15, some 5), (some 16, none), (some 17, some 18), (some 9, some 19),
      (some 2, some 3), (some 6, none), (some 7, some 8), (some 11, some 20), (some 21, some 22),
      (some 23, some 14), (some 24, none), (some 9, some 19), (some 0, some 1), (some 2, some 3),
      (some 4, some 5), (some 11, some 25), (some 9, some 19)].getD q.val (none, none)

private def machine : Machine 26 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, c, a, b, a, a, b, a, c, a, b, a, c, b, a, b, c, a, b, b, a, b, a, c, b,
      b].getD q.val a

private def data : Windows 33 26 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 2, 14, 15, 5, 16, 17, 18, 9, 19,
      20, 21, 22, 23, 14, 15, 5, 24, 25].getD q.val 0
  depth := 5

private theorem consistent : Consistent data 15 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 26) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, false, false, true],
      [true, false, false, true, true], [true, false, true, false, false],
      [true, false, true, true, false], [true, true, false, false, false],
      [true, true, false, false, true], [true, true, false, true, true],
      [true, false, true, true, false, true], [true, true, false, false, false, false],
      [true, true, false, false, false, true], [true, true, false, false, true, false],
      [true, true, false, true, true, false],
      [true, true, false, true, true, false, true]].getD q.val []

private def tests : List (List Bool) := [[true], [], [false, true], [false, false], [true, true],
      [false], [true, false], [false, false, true]]

private def recover (tag : Nat) : Option (Fin 26) :=
  (([(54903, 0), (58462, 1), (38517, 2), (34936, 3), (54631, 4), (62614, 5), (22123, 6),
      (54902, 7), (58461, 8), (39541, 9), (35928, 10), (62870, 11), (58526, 12), (58458, 13),
      (34932, 14), (54635, 15), (22125, 16), (55925, 17), (60505, 18), (34920, 19), (58518, 20),
      (54907, 21), (58454, 22), (38525, 23), (22122, 24),
      (58522, 25)] : List (Nat × Fin 26)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 15 needs exactly 26 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 15 26 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift15
