/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 32

This generated certificate maps 67 windows of length 33 to 41 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift32
open Letter

private def windows (q : Fin 67) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a,
      a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a,
      b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b,
      a, c],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a,
      c, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c,
      a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      a, b],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a,
      b, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b,
      a, c],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a,
      c, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c,
      a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 67) : Option (Fin 67) × Option (Fin 67) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 24, some 25), (some 26, some 27), (some 28, some 29), (some 30, none),
      (some 31, some 32), (some 33, some 34), (some 35, some 36), (some 37, some 38),
      (some 39, some 40), (some 41, some 42), (some 43, none), (some 0, some 1),
      (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8), (some 9, some 10),
      (some 11, some 12), (some 13, some 14), (some 15, some 16), (some 17, some 18),
      (some 44, none), (some 45, some 46), (some 47, some 48), (some 49, some 50),
      (some 51, some 52), (some 53, some 54), (some 55, none), (some 56, some 57),
      (some 58, some 59), (some 60, some 61), (some 35, some 36), (some 37, some 38),
      (some 39, some 40), (some 41, some 42), (some 43, none), (some 0, some 1),
      (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8), (some 9, some 10),
      (some 11, some 12), (some 13, some 14), (some 15, some 16), (some 17, some 18),
      (some 62, none), (some 63, some 64), (some 65, some 66), (some 35, some 36),
      (some 37, some 38), (some 39, some 40), (some 41, some 42),
      (some 43, none)].getD q.val (none, none)

private def row (q : Fin 41) : Option (Fin 41) × Option (Fin 41) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 13), (some 14, some 3),
      (some 15, some 16), (some 17, none), (some 18, some 19), (some 20, some 21),
      (some 22, some 3), (some 23, some 5), (some 7, some 19), (some 24, some 25),
      (some 26, some 27), (some 28, some 13), (some 14, some 3), (some 4, some 29),
      (some 30, none), (some 4, some 5), (some 7, some 8), (some 15, some 16), (some 31, none),
      (some 32, some 8), (some 33, some 34), (some 35, some 1), (some 9, some 36),
      (some 37, some 38), (some 26, some 27), (some 28, some 13), (some 4, some 29),
      (some 30, none), (some 0, some 1), (some 39, none), (some 32, some 40), (some 33, some 21),
      (some 26, some 27), (some 14, some 3)].getD q.val (none, none)

private def machine : Machine 41 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [b, a, c, a, b, a, b, a, c, a, b, a, a, a, c, b, a, a, b, a, c, a, b, c, b, a, c,
      a, b, a, a, b, a, a, b, a, b, a, a, c, b].getD q.val a

private def data : Windows 67 41 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 3, 15, 16, 17, 18, 19, 20,
      21, 0, 1, 22, 3, 23, 5, 6, 7, 19, 24, 25, 26, 27, 28, 13, 14, 3, 4, 29, 30, 31, 32, 8, 33,
      34, 35, 1, 22, 3, 23, 5, 6, 7, 8, 9, 36, 37, 38, 39, 32, 40, 33, 21].getD q.val 0
  depth := 6

private theorem consistent : Consistent data 32 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 41) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, false, false, true],
      [true, false, false, true, false], [true, false, true, false, false],
      [true, false, true, false, true], [true, false, true, true, false],
      [true, true, false, false, false], [true, true, false, false, true],
      [true, true, false, true, false], [true, true, false, true, true],
      [true, false, false, false, true, false], [true, false, false, true, false, false],
      [true, false, true, false, true, false], [true, false, true, false, true, true],
      [true, false, true, true, false, false], [true, false, true, true, false, true],
      [true, true, false, false, false, false], [true, true, false, true, false, true],
      [true, true, false, true, true, false], [true, false, true, false, true, true, false],
      [true, false, true, true, false, false, false],
      [true, false, true, true, false, true, false],
      [true, false, true, true, false, true, true],
      [true, true, false, false, false, false, false],
      [true, true, false, true, false, true, true],
      [true, true, false, true, true, false, false],
      [true, true, false, true, true, false, true],
      [true, true, false, true, false, true, true, false],
      [true, true, false, true, true, false, false, true]].getD q.val []

private def tests : List (List Bool) := [[true, false], [], [false], [false, true, false],
      [false, false], [true, true, false], [true], [false, false, true, false],
      [false, false, false], [false, false, false, false]]

private def recover (tag : Nat) : Option (Fin 41) :=
  (([(711403, 0), (643702, 1), (693741, 2), (704996, 3), (719515, 4), (647829, 5), (431835, 6),
      (711398, 7), (643966, 8), (694758, 9), (639832, 10), (645799, 11), (643701, 12),
      (643686, 13), (693757, 14), (711323, 15), (643750, 16), (431605, 17), (711146, 18),
      (643958, 19), (695789, 20), (639316, 21), (693737, 22), (719519, 23), (694762, 24),
      (639844, 25), (653983, 26), (647765, 27), (711387, 28), (647831, 29), (431573, 30),
      (431609, 31), (711142, 32), (695781, 33), (639320, 34), (711399, 35), (639864, 36),
      (649879, 37), (643669, 38), (431613, 39),
      (643962, 40)] : List (Nat × Fin 41)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 32 needs exactly 41 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 32 41 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift32
