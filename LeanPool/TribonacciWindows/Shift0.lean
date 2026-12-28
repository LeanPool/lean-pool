/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 0

This generated certificate maps 3 windows of length 1 to 3 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift0
open Letter

private def windows (q : Fin 3) : List Letter :=
  ([[a],
    [b],
    [c]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 3) : Option (Fin 3) × Option (Fin 3) :=
  [(some 0, some 1), (some 0, some 2), (some 0, none)].getD q.val (none, none)

private def row (q : Fin 3) : Option (Fin 3) × Option (Fin 3) :=
  [(some 0, some 1), (some 0, some 2), (some 0, none)].getD q.val (none, none)

private def machine : Machine 3 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, b, c].getD q.val a

private def data : Windows 3 3 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2].getD q.val 0
  depth := 0

private theorem consistent : Consistent data 0 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 3) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, true]].getD q.val []

private def tests : List (List Bool) := [[]]

private def recover (tag : Nat) : Option (Fin 3) :=
  (([(1, 0), (2, 1), (3, 2)] : List (Nat × Fin 3)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 0 needs exactly 3 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 0 3 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift0
