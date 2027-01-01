/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 12

This generated certificate maps 27 windows of length 13 to 22 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift12
open Letter

private def windows (q : Fin 27) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, a],
    [c, a, b, a, a, b, a, c, a, b, a, a, b],
    [a, b, a, a, b, a, c, a, b, a, a, b, a],
    [b, a, a, b, a, c, a, b, a, a, b, a, c],
    [a, a, b, a, c, a, b, a, a, b, a, c, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 27) : Option (Fin 27) × Option (Fin 27) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 1), (some 13, some 14),
      (some 15, some 16), (some 17, none), (some 18, some 19), (some 20, some 21),
      (some 4, some 5), (some 6, none), (some 7, some 8), (some 9, some 10), (some 11, some 12),
      (some 0, some 1), (some 22, some 23), (some 24, some 25), (some 26, none),
      (some 4, some 5), (some 6, none), (some 7, some 8), (some 9, some 10),
      (some 11, some 12)].getD q.val (none, none)

private def row (q : Fin 22) : Option (Fin 22) × Option (Fin 22) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 1), (some 13, some 3),
      (some 14, some 5), (some 15, none), (some 0, some 16), (some 17, some 10),
      (some 4, some 5), (some 7, some 8), (some 11, some 12), (some 18, some 19),
      (some 20, some 21), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10)].getD q.val (none, none)

private def machine : Machine 22 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [b, a, b, a, c, a, b, a, a, b, a, c, a, c, b, a, a, c, a, b, a, c].getD q.val a

private def data : Windows 27 22 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 3, 14, 5, 15, 0, 16, 17, 10, 18,
      19, 20, 21, 15].getD q.val 0
  depth := 4

private theorem consistent : Consistent data 12 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 22) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, false, true, false],
      [true, false, true, false, false], [true, false, true, true, false],
      [true, true, false, false, true], [true, true, false, true, false],
      [true, true, false, false, true, false], [true, true, false, false, true, true],
      [true, true, false, true, false, false],
      [true, true, false, true, false, true]].getD q.val []

private def tests : List (List Bool) := [[true, false], [], [false], [false, false], [true, true]]

private def recover (tag : Nat) : Option (Fin 22) :=
  (([(426, 0), (230, 1), (378, 2), (228, 3), (415, 4), (165, 5), (443, 6), (422, 7), (246, 8),
      (362, 9), (212, 10), (685, 11), (117, 12), (382, 13), (411, 14), (439, 15), (214, 16),
      (350, 17), (374, 18), (232, 19), (407, 20),
      (173, 21)] : List (Nat × Fin 22)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 12 needs exactly 22 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 12 22 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift12
