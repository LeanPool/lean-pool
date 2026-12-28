/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 16

This generated certificate maps 35 windows of length 17 to 26 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift16
open Letter

private def windows (q : Fin 35) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 35) : Option (Fin 35) × Option (Fin 35) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 24, some 25), (some 26, some 27), (some 28, some 29),
      (some 30, some 31), (some 32, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 33, some 34), (some 20, some 21),
      (some 22, some 23)].getD q.val (none, none)

private def row (q : Fin 26) : Option (Fin 26) × Option (Fin 26) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 1), (some 14, some 15),
      (some 4, some 16), (some 17, none), (some 18, some 8), (some 2, some 19), (some 0, some 1),
      (some 4, some 5), (some 6, none), (some 9, some 10), (some 20, some 21),
      (some 22, some 23), (some 24, none), (some 18, some 8), (some 2, some 19),
      (some 0, some 1), (some 2, some 3), (some 25, some 12),
      (some 18, some 8)].getD q.val (none, none)

private def machine : Machine 26 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, b, c, a, b, a, a, b, a, c, a,
      b].getD q.val a

private def data : Windows 35 26 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 1, 14, 15, 4, 16, 17, 18, 8, 2, 19,
      20, 21, 22, 23, 14, 15, 4, 5, 24, 25, 12].getD q.val 0
  depth := 5

private theorem consistent : Consistent data 16 where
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
      [true, true, false, false], [true, true, false, true], [true, false, false, false, false],
      [true, false, false, true, false], [true, false, false, true, true],
      [true, false, true, false, true], [true, false, true, true, false],
      [true, true, false, false, false], [true, true, false, true, true],
      [true, false, true, true, false, false], [true, false, true, true, false, true],
      [true, true, false, false, false, false], [true, true, false, false, false, true],
      [true, true, false, true, true, false],
      [true, true, false, true, true, false, false]].getD q.val []

private def tests : List (List Bool) := [[false], [], [true, true], [false, false],
      [true, false, false], [true], [false, false, false]]

private def recover (tag : Nat) : Option (Fin 26) :=
  (([(13791, 0), (14150, 1), (10713, 2), (8389, 3), (13735, 4), (13642, 5), (5527, 6),
      (13790, 7), (15173, 8), (11737, 9), (8261, 10), (13678, 11), (13894, 12), (13787, 13),
      (10709, 14), (8393, 15), (13646, 16), (6549, 17), (15833, 18), (8325, 19), (13670, 20),
      (13898, 21), (13783, 22), (14158, 23), (5526, 24),
      (13674, 25)] : List (Nat × Fin 26)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 16 needs exactly 26 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 16 26 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift16
