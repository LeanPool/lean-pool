/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 43

This generated certificate maps 89 windows of length 44 to 55 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift43
open Letter

private def windows (q : Fin 89) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c, a, b, a, a, b, a, c, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, c, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, c, a, b, a, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, c, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, c, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, c, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 89) : Option (Fin 89) × Option (Fin 89) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 24, some 25), (some 26, some 27), (some 28, some 29), (some 30, none),
      (some 31, some 32), (some 33, some 34), (some 35, some 36), (some 37, some 38),
      (some 39, some 40), (some 41, some 42), (some 43, none), (some 0, some 1),
      (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 44), (some 45, some 46),
      (some 47, some 48), (some 49, some 50), (some 51, some 52), (some 53, some 54),
      (some 55, none), (some 56, some 57), (some 58, some 59), (some 60, some 61),
      (some 62, some 63), (some 64, some 65), (some 66, none), (some 67, some 68),
      (some 69, some 70), (some 71, some 72), (some 15, some 16), (some 17, some 18),
      (some 19, none), (some 20, some 21), (some 22, some 23), (some 24, some 25),
      (some 26, some 27), (some 28, some 29), (some 30, none), (some 31, some 32),
      (some 33, some 34), (some 35, some 36), (some 37, some 38), (some 39, some 40),
      (some 41, some 42), (some 43, none), (some 0, some 1), (some 2, some 3), (some 4, some 5),
      (some 6, none), (some 7, some 73), (some 74, some 75), (some 76, some 77),
      (some 78, some 79), (some 80, some 81), (some 82, some 83), (some 84, none),
      (some 85, some 86), (some 87, some 88), (some 15, some 16), (some 17, some 18),
      (some 19, none), (some 20, some 21), (some 22, some 23), (some 24, some 25),
      (some 26, some 27), (some 28, some 29), (some 30, none), (some 31, some 32),
      (some 33, some 34), (some 35, some 36), (some 37, some 38), (some 39, some 40),
      (some 41, some 42), (some 43, none)].getD q.val (none, none)

private def row (q : Fin 55) : Option (Fin 55) × Option (Fin 55) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 1), (some 14, some 15),
      (some 16, some 5), (some 17, none), (some 18, some 19), (some 20, some 21),
      (some 22, some 1), (some 23, some 24), (some 25, none), (some 26, some 8),
      (some 27, some 28), (some 29, some 1), (some 30, some 31), (some 32, some 33),
      (some 34, none), (some 0, some 1), (some 7, some 35), (some 36, some 37),
      (some 38, some 39), (some 40, some 1), (some 18, some 41), (some 42, some 43),
      (some 0, some 1), (some 44, some 45), (some 46, none), (some 7, some 47),
      (some 48, some 37), (some 49, some 50), (some 14, some 15), (some 16, some 5),
      (some 17, none), (some 18, some 19), (some 20, some 21), (some 22, some 1),
      (some 30, some 31), (some 32, some 33), (some 34, none), (some 7, some 51),
      (some 36, some 52), (some 38, some 12), (some 53, some 15), (some 54, some 5),
      (some 18, some 41), (some 42, some 43), (some 14, some 15), (some 17, none),
      (some 23, some 24), (some 26, some 8)].getD q.val (none, none)

private def machine : Machine 55 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, a, b, a, c, a, b, a, a, b, a, c, a, b, b, a, c, b, a, a, b, a, c, c, a, b, a,
      c, a, b, b, a, c, a, b, b, a, c, a, b, a, c, a, b, c, a, b, b, a, a, b, c, b, c,
      b].getD q.val a

private def data : Windows 89 55 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 1, 14, 15, 16, 5, 17, 18, 19, 20,
      21, 22, 1, 2, 3, 23, 24, 25, 26, 8, 9, 10, 27, 28, 29, 1, 30, 31, 32, 33, 34, 35, 36, 37,
      38, 39, 40, 1, 14, 15, 16, 5, 17, 18, 41, 42, 43, 0, 1, 2, 3, 44, 45, 46, 7, 47, 48, 37,
      49, 50, 51, 36, 52, 38, 12, 13, 1, 53, 15, 54, 5, 17, 18, 41, 42, 43].getD q.val 0
  depth := 6

private theorem consistent : Consistent data 43 where
  start := by decide +kernel
  first := by decide +kernel
  initial := by decide +kernel
  output := by decide +kernel
  labels := by decide +kernel
  quotient := by decide +kernel
  windows := by decide +kernel
  split := by decide +kernel

private def access : Option (Fin 55) → List Bool
  | none => [true, true, true]
  | some q => [[], [true], [true, false], [true, true], [true, false, false],
      [true, false, true], [true, true, false], [true, false, false, false],
      [true, false, false, true], [true, false, true, false], [true, false, true, true],
      [true, true, false, false], [true, true, false, true], [true, false, false, false, false],
      [true, false, false, true, false], [true, false, false, true, true],
      [true, false, true, false, false], [true, false, true, true, false],
      [true, true, false, false, false], [true, true, false, false, true],
      [true, true, false, true, false], [true, true, false, true, true],
      [true, false, false, false, false, false], [true, false, false, true, false, false],
      [true, false, false, true, false, true], [true, false, false, true, true, false],
      [true, false, true, false, false, false], [true, false, true, true, false, false],
      [true, false, true, true, false, true], [true, true, false, false, false, false],
      [true, true, false, false, true, false], [true, true, false, false, true, true],
      [true, true, false, true, false, false], [true, true, false, true, false, true],
      [true, true, false, true, true, false], [true, false, false, true, false, false, true],
      [true, false, false, true, false, true, false],
      [true, false, false, true, false, true, true],
      [true, false, false, true, true, false, false],
      [true, false, false, true, true, false, true],
      [true, false, true, false, false, false, false],
      [true, false, true, true, false, false, true],
      [true, false, true, true, false, true, false],
      [true, false, true, true, false, true, true],
      [true, true, false, false, true, false, false],
      [true, true, false, false, true, false, true],
      [true, true, false, false, true, true, false],
      [true, true, false, true, false, false, true],
      [true, true, false, true, false, true, false],
      [true, true, false, true, true, false, false],
      [true, true, false, true, true, false, true],
      [true, true, false, false, true, false, false, true],
      [true, true, false, false, true, false, true, true],
      [true, true, false, true, false, false, true, false],
      [true, true, false, true, false, true, false, false]].getD q.val []

private def tests : List (List Bool) := [[false], [], [true], [true, true], [false, false],
      [false, false, true], [false, false, false], [false, false, false, false],
      [false, false, true, false], [false, true], [true, false], [false, true, false]]

private def recover (tag : Nat) : Option (Fin 55) :=
  (([(10900821, 0), (10917654, 1), (10937691, 2), (8820486, 3), (10909277, 4), (10901270, 5),
      (10904923, 6), (10901334, 7), (6724374, 8), (10933595, 9), (4628230, 10), (10901085, 11),
      (6789910, 12), (10900827, 13), (10151387, 14), (9082118, 15), (10909021, 16),
      (10380699, 17), (10900822, 18), (6725398, 19), (14345691, 20), (4889862, 21),
      (10900829, 22), (10909293, 23), (10901301, 24), (10904937, 25), (10901333, 26),
      (10901117, 27), (6789925, 28), (10900825, 29), (10413467, 30), (8819974, 31),
      (11957869, 32), (10901045, 33), (10380713, 34), (6724378, 35), (10933591, 36),
      (4628238, 37), (10901077, 38), (6789914, 39), (10900823, 40), (6725406, 41),
      (14345687, 42), (4889866, 43), (10909309, 44), (10901285, 45), (10904921, 46),
      (6724379, 47), (10933590, 48), (10901109, 49), (6789929, 50), (6724382, 51), (4628234, 52),
      (10151391, 53),
      (10909017, 54)] : List (Nat × Fin 55)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 43 needs exactly 55 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 43 55 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift43
