/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 34

This generated certificate maps 71 windows of length 35 to 44 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift34
open Letter

private def windows (q : Fin 71) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a,
      a, b, a, c],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a,
      b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b,
      a, c, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, b, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, a],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, a, b],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, a, b, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      a, b, a, c],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a,
      b, a, c, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b,
      a, c, a, b],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, c],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b, a, a],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a, a, b],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, b],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, b, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, c],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, c, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b, a, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, c],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, c, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c, a, b],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a, b, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b, a, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a, a, b],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a, b, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 71) : Option (Fin 71) × Option (Fin 71) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 24, some 25), (some 26, some 27), (some 28, some 29), (some 30, none),
      (some 31, some 32), (some 33, some 34), (some 35, some 36), (some 37, some 38),
      (some 39, some 40), (some 41, some 42), (some 43, none), (some 0, some 1),
      (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8), (some 9, some 10),
      (some 11, some 12), (some 13, some 14), (some 15, some 16), (some 44, some 45),
      (some 46, none), (some 47, some 48), (some 49, some 50), (some 51, some 52),
      (some 53, some 54), (some 55, some 56), (some 57, none), (some 58, some 59),
      (some 60, some 61), (some 62, some 63), (some 31, some 32), (some 33, some 34),
      (some 35, some 36), (some 37, some 38), (some 39, some 40), (some 41, some 42),
      (some 43, none), (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none),
      (some 7, some 8), (some 9, some 10), (some 11, some 12), (some 13, some 14),
      (some 15, some 16), (some 64, some 65), (some 66, none), (some 67, some 68),
      (some 69, some 70), (some 31, some 32), (some 33, some 34), (some 35, some 36),
      (some 37, some 38), (some 39, some 40), (some 41, some 42),
      (some 43, none)].getD q.val (none, none)

private def row (q : Fin 44) : Option (Fin 44) × Option (Fin 44) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 2, some 15),
      (some 16, some 17), (some 18, none), (some 19, some 1), (some 20, some 21),
      (some 22, some 1), (some 23, some 3), (some 24, none), (some 25, some 26),
      (some 27, some 28), (some 29, some 30), (some 13, some 14), (some 31, some 32),
      (some 33, none), (some 0, some 1), (some 4, some 5), (some 11, some 12),
      (some 13, some 14), (some 2, some 15), (some 34, some 35), (some 36, none),
      (some 7, some 37), (some 38, some 21), (some 7, some 8), (some 39, some 40),
      (some 41, some 12), (some 25, some 26), (some 27, some 28), (some 29, some 30),
      (some 2, some 3), (some 31, some 32), (some 42, some 35), (some 43, none),
      (some 7, some 1), (some 25, some 26), (some 29, some 30)].getD q.val (none, none)

private def machine : Machine 44 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, a, a, b, a, c, b, a, b, c, a, b, a,
      c, a, b, a, a, b, a, b, a, c, b, a, a, a, b, c, b].getD q.val a

private def data : Windows 71 44 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2, 15, 16, 17, 18, 19, 1, 20,
      21, 22, 1, 23, 3, 4, 5, 24, 25, 26, 27, 28, 29, 30, 13, 14, 2, 3, 31, 32, 33, 34, 35, 36,
      7, 37, 38, 21, 22, 1, 23, 3, 4, 5, 6, 7, 8, 39, 40, 41, 12, 42, 35, 43, 7, 1, 20,
      21].getD q.val 0
  depth := 6

private theorem consistent : Consistent data 34 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 44) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, false, false, false],
      [true, false, false, false, true], [true, false, false, true, true],
      [true, false, true, false, false], [true, false, true, false, true],
      [true, false, true, true, false], [true, true, false, false, false],
      [true, true, false, true, false], [true, true, false, true, true],
      [true, false, false, false, false, false], [true, false, false, false, true, false],
      [true, false, false, true, true, false], [true, false, true, false, false, false],
      [true, false, true, false, false, true], [true, false, true, false, true, false],
      [true, false, true, false, true, true], [true, false, true, true, false, false],
      [true, false, true, true, false, true], [true, true, false, true, false, false],
      [true, true, false, true, false, true], [true, true, false, true, true, false],
      [true, false, true, false, true, false, false],
      [true, false, true, false, true, false, true],
      [true, false, true, false, true, true, false],
      [true, false, true, true, false, false, true],
      [true, false, true, true, false, true, false],
      [true, true, false, true, false, true, false],
      [true, true, false, true, false, true, true],
      [true, true, false, true, true, false, false],
      [true, true, false, true, false, true, false, false],
      [true, true, false, true, false, true, true, false]].getD q.val []

private def tests : List (List Bool) := [[true, false], [], [false], [false, false, false],
      [true, true, false], [false, true, true, false], [true], [false, false],
      [false, false, true]]

private def recover (tag : Nat) : Option (Fin 44) :=
  (([(122878, 0), (169063, 1), (87529, 2), (99572, 3), (126362, 4), (89237, 5), (122350, 6),
      (106487, 7), (169065, 8), (108503, 9), (164948, 10), (122810, 11), (153701, 12),
      (122862, 13), (169079, 14), (99540, 15), (122278, 16), (105659, 17), (89573, 18),
      (106495, 19), (91865, 20), (99412, 21), (122874, 22), (87533, 23), (122342, 24),
      (106491, 25), (169061, 26), (104431, 27), (164980, 28), (126874, 29), (153685, 30),
      (126358, 31), (122010, 32), (89574, 33), (122282, 34), (105655, 35), (89581, 36),
      (169067, 37), (91861, 38), (104439, 39), (164964, 40), (122778, 41), (122286, 42),
      (89577, 43)] : List (Nat × Fin 44)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 34 needs exactly 44 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 34 44 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift34
