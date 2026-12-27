/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 1

This generated certificate maps 5 windows of length 2 to 5 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift1
open Letter

private def windows (q : Fin 5) : List Letter :=
  ([[a, b],
    [b, a],
    [a, c],
    [c, a],
    [a, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 5) : Option (Fin 5) × Option (Fin 5) :=
  [(some 0, some 1), (some 2, some 3), (some 0, some 1), (some 4, none),
      (some 0, some 1)].getD q.val (none, none)

private def row (q : Fin 5) : Option (Fin 5) × Option (Fin 5) :=
  [(some 0, some 1), (some 2, some 3), (some 0, some 1), (some 4, none),
      (some 0, some 1)].getD q.val (none, none)

private def machine : Machine 5 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [b, a, c, a, a].getD q.val a

private def data : Windows 5 5 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4].getD q.val 0
  depth := 1

private theorem consistent : Consistent data 1 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 5) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, true, false]].getD q.val []

private def tests : List (List Bool) := [[], [false]]

private def recover (tag : Nat) : Option (Fin 5) :=
  (([(10, 0), (13, 1), (11, 2), (5, 3),
      (9, 4)] : List (Nat × Fin 5)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 1 needs exactly 5 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 1 5 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift1
