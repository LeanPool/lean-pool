/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 2

This generated certificate maps 7 windows of length 3 to 7 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift2
open Letter

private def windows (q : Fin 7) : List Letter :=
  ([[a, b, a],
    [b, a, c],
    [a, c, a],
    [c, a, b],
    [b, a, a],
    [a, a, b],
    [b, a, b]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 7) : Option (Fin 7) × Option (Fin 7) :=
  [(some 0, some 1), (some 2, some 3), (some 0, some 4), (some 5, none), (some 2, some 3),
      (some 0, some 6), (some 2, some 3)].getD q.val (none, none)

private def row (q : Fin 7) : Option (Fin 7) × Option (Fin 7) :=
  [(some 0, some 1), (some 2, some 3), (some 0, some 4), (some 5, none), (some 2, some 3),
      (some 0, some 6), (some 2, some 3)].getD q.val (none, none)

private def machine : Machine 7 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, c, a, b, a, b, b].getD q.val a

private def data : Windows 7 7 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6].getD q.val 0
  depth := 2

private theorem consistent : Consistent data 2 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 7) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, true], [true, true, false],
      [true, true, false, true]].getD q.val []

private def tests : List (List Bool) := [[], [true], [false, true]]

private def recover (tag : Nat) : Option (Fin 7) :=
  (([(61, 0), (27, 1), (53, 2), (34, 3), (25, 4), (58, 5),
      (26, 6)] : List (Nat × Fin 7)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 2 needs exactly 7 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 2 7 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift2
