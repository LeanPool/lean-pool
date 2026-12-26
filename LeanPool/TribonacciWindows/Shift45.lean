/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 45

This generated certificate maps 93 windows of length 46 to 55 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift45
open Letter

private def windows (q : Fin 93) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b, a, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 93) : Option (Fin 93) × Option (Fin 93) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 24, some 25), (some 26, some 27), (some 28, some 29), (some 30, none),
      (some 31, some 32), (some 33, some 34), (some 35, some 36), (some 37, some 38),
      (some 39, some 40), (some 41, some 42), (some 43, none), (some 0, some 1),
      (some 2, some 3), (some 4, some 5), (some 44, none), (some 45, some 46),
      (some 47, some 48), (some 49, some 50), (some 51, some 52), (some 53, some 54),
      (some 55, some 56), (some 57, none), (some 58, some 59), (some 60, some 61),
      (some 62, some 63), (some 64, some 65), (some 66, some 67), (some 68, none),
      (some 69, some 70), (some 71, some 72), (some 73, some 74), (some 11, some 12),
      (some 13, some 14), (some 15, some 16), (some 17, some 18), (some 19, none),
      (some 20, some 21), (some 22, some 23), (some 24, some 25), (some 26, some 27),
      (some 28, some 29), (some 30, none), (some 31, some 32), (some 33, some 34),
      (some 35, some 36), (some 37, some 38), (some 39, some 40), (some 41, some 42),
      (some 43, none), (some 0, some 1), (some 2, some 3), (some 4, some 5), (some 75, none),
      (some 76, some 77), (some 78, some 79), (some 80, some 81), (some 82, some 83),
      (some 84, some 85), (some 86, some 87), (some 88, none), (some 89, some 90),
      (some 91, some 92), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 24, some 25), (some 26, some 27), (some 28, some 29), (some 30, none),
      (some 31, some 32), (some 33, some 34), (some 35, some 36), (some 37, some 38),
      (some 39, some 40), (some 41, some 42), (some 43, none)].getD q.val (none, none)

private def row (q : Fin 55) : Option (Fin 55) × Option (Fin 55) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 0, some 13), (some 14, some 15),
      (some 4, some 16), (some 17, none), (some 18, some 19), (some 20, some 21),
      (some 2, some 22), (some 23, some 24), (some 25, none), (some 9, some 26),
      (some 27, some 28), (some 0, some 29), (some 30, some 22), (some 31, some 32),
      (some 33, none), (some 34, none), (some 35, some 36), (some 37, some 38),
      (some 39, some 12), (some 40, none), (some 41, some 42), (some 43, some 21),
      (some 2, some 44), (some 45, some 46), (some 47, some 48), (some 37, some 49),
      (some 50, some 28), (some 11, some 12), (some 0, some 13), (some 14, some 15),
      (some 4, some 16), (some 17, none), (some 18, some 19), (some 27, some 28),
      (some 0, some 29), (some 30, some 22), (some 31, some 32), (some 51, none),
      (some 35, some 52), (some 37, some 10), (some 53, some 13), (some 54, some 15),
      (some 40, none), (some 41, some 42), (some 11, some 12), (some 14, some 15),
      (some 0, some 1), (some 23, some 24)].getD q.val (none, none)

private def machine : Machine 55 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [b, a, c, a, b, a, a, b, a, c, a, b, a, a, c, a, a, a, b, a, c, a, a, b, a, a, a,
      b, a, a, c, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, a, c, b, a, c, b, c,
      b].getD q.val a

private def data : Windows 93 55 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 15, 4, 16, 17, 18, 19, 20,
      21, 0, 1, 2, 22, 23, 24, 25, 7, 8, 9, 26, 27, 28, 0, 29, 30, 22, 31, 32, 33, 34, 35, 36,
      37, 38, 39, 12, 0, 13, 14, 15, 4, 16, 40, 41, 42, 43, 21, 0, 1, 2, 44, 45, 46, 34, 47, 48,
      37, 49, 50, 28, 51, 35, 52, 37, 10, 11, 12, 53, 13, 54, 15, 4, 16, 40, 41, 42, 43,
      21].getD q.val 0
  depth := 7

private theorem consistent : Consistent data 45 where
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
      [true, true, false, false], [true, true, false, true], [true, false, false, false, true],
      [true, false, false, true, false], [true, false, false, true, true],
      [true, false, true, false, true], [true, false, true, true, false],
      [true, true, false, false, false], [true, true, false, false, true],
      [true, true, false, true, false], [true, true, false, true, true],
      [true, false, false, false, true, true], [true, false, false, true, false, false],
      [true, false, false, true, false, true], [true, false, false, true, true, false],
      [true, false, true, false, true, true], [true, false, true, true, false, false],
      [true, false, true, true, false, true], [true, true, false, false, false, true],
      [true, true, false, false, true, false], [true, true, false, true, false, false],
      [true, true, false, true, false, true], [true, true, false, true, true, false],
      [true, false, false, false, true, true, false],
      [true, false, false, true, false, false, false],
      [true, false, false, true, false, false, true],
      [true, false, false, true, false, true, false],
      [true, false, false, true, false, true, true],
      [true, false, false, true, true, false, false],
      [true, false, true, false, true, true, false],
      [true, false, true, true, false, false, false],
      [true, false, true, true, false, false, true],
      [true, false, true, true, false, true, false],
      [true, true, false, false, false, true, true],
      [true, true, false, false, true, false, false],
      [true, true, false, false, true, false, true],
      [true, true, false, true, false, false, false],
      [true, true, false, true, false, false, true],
      [true, true, false, true, false, true, true],
      [true, true, false, true, true, false, false],
      [true, true, false, false, false, true, true, false],
      [true, true, false, false, true, false, false, true],
      [true, true, false, true, false, false, false, false],
      [true, true, false, true, false, false, true, false]].getD q.val []

private def tests : List (List Bool) := [[true, false], [], [false], [true, true, false],
      [false, true, true, false], [false, false, false], [false, false, true, true, false],
      [true], [false, false], [false, true]]

private def recover (tag : Nat) : Option (Fin 55) :=
  (([(416107, 0), (416053, 1), (420207, 2), (403732, 3), (416363, 4), (416565, 5), (424551, 6),
      (416171, 7), (415029, 8), (420335, 9), (402708, 10), (416683, 11), (415541, 12),
      (416054, 13), (878957, 14), (338196, 15), (416567, 16), (621157, 17), (416235, 18),
      (415030, 19), (880109, 20), (337172, 21), (403748, 22), (449115, 23), (432917, 24),
      (424535, 25), (402740, 26), (433051, 27), (415509, 28), (416055, 29), (616813, 30),
      (514650, 31), (432919, 32), (621141, 33), (424555, 34), (416167, 35), (415037, 36),
      (420327, 37), (402712, 38), (416679, 39), (621165, 40), (416231, 41), (415034, 42),
      (880101, 43), (403764, 44), (432731, 45), (416533, 46), (416183, 47), (415021, 48),
      (402744, 49), (433047, 50), (424559, 51), (415033, 52), (416111, 53),
      (878953, 54)] : List (Nat × Fin 55)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 45 needs exactly 55 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 45 55 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift45
