/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 17

This generated certificate maps 37 windows of length 18 to 29 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift17
open Letter

private def windows (q : Fin 37) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 37) : Option (Fin 37) × Option (Fin 37) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 24), (some 25, some 26), (some 27, some 28), (some 29, some 30),
      (some 31, some 32), (some 33, none), (some 19, none), (some 20, some 21),
      (some 22, some 23), (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none),
      (some 7, some 8), (some 9, some 34), (some 35, some 36), (some 19, none),
      (some 20, some 21), (some 22, some 23)].getD q.val (none, none)

private def row (q : Fin 29) : Option (Fin 29) × Option (Fin 29) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 13), (some 14, some 3),
      (some 15, some 16), (some 17, none), (some 18, some 8), (some 19, some 20),
      (some 2, some 3), (some 4, some 5), (some 7, some 8), (some 9, some 21),
      (some 22, some 23), (some 24, some 13), (some 4, some 25), (some 26, none),
      (some 17, none), (some 18, some 8), (some 19, some 20), (some 0, some 1),
      (some 9, some 27), (some 11, some 28), (some 17, none),
      (some 19, some 20)].getD q.val (none, none)

private def machine : Machine 29 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, b, a, a, b, a, c, a, b, a, c, a, b, a, b, c, a, b, a, a, c, a, b, a, c, a, c,
      b, c].getD q.val a

private def data : Windows 37 29 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 3, 15, 16, 17, 18, 8, 19,
      20, 21, 22, 23, 24, 13, 14, 3, 4, 25, 26, 27, 11, 28].getD q.val 0
  depth := 5

private theorem consistent : Consistent data 17 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 29) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, false, false, true],
      [true, false, false, true, false], [true, false, true, false, false],
      [true, false, true, false, true], [true, false, true, true, false],
      [true, true, false, false, false], [true, true, false, true, false],
      [true, true, false, true, true], [true, false, true, false, true, true],
      [true, false, true, true, false, false], [true, false, true, true, false, true],
      [true, true, false, false, false, false], [true, true, false, true, false, true],
      [true, true, false, true, true, false], [true, true, false, true, false, true, true],
      [true, true, false, true, true, false, true]].getD q.val []

private def tests : List (List Bool) := [[true], [], [true, true], [false, false], [false],
      [false, true], [false, false, false], [false, false, true]]

private def recover (tag : Nat) : Option (Fin 29) :=
  (([(39254, 0), (38281, 1), (23157, 2), (39748, 3), (38234, 4), (38343, 5), (31102, 6),
      (39253, 7), (38537, 8), (23381, 9), (38540, 10), (38358, 11), (38283, 12), (38277, 13),
      (23161, 14), (38238, 15), (38341, 16), (31353, 17), (39765, 18), (23141, 19), (40780, 20),
      (38532, 21), (38362, 22), (38279, 23), (39262, 24), (38342, 25), (31103, 26), (38536, 27),
      (38287, 28)] : List (Nat × Fin 29)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 17 needs exactly 29 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 17 29 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift17
