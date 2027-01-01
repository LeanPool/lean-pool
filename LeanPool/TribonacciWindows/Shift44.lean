/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowCertificate

/-!
# Tribonacci shift 44

This generated certificate maps 91 windows of length 45 to 44 live states.
The consistency checks justify arbitrary inputs. Access words and distinguishing
suffixes certify minimality, including reachability of the undefined state.
-/

namespace Tribonacci.Shift44
open Letter

private def windows (q : Fin 91) : List Letter :=
  ([[a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b, a],
    [a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, c],
    [b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, c, a],
    [a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, c, a, b],
    [c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, c, a, b, a],
    [a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, c, a, b, a, a],
    [b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, c, a, b, a, a, b],
    [a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a,
      a, b, a, c, a, b, a, c, a, b, a, a, b, a],
    [b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a,
      b, a, c, a, b, a, c, a, b, a, a, b, a, c],
    [a, c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b,
      a, c, a, b, a, c, a, b, a, a, b, a, c, a],
    [c, a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a,
      c, a, b, a, c, a, b, a, a, b, a, c, a, b],
    [a, b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c,
      a, b, a, c, a, b, a, a, b, a, c, a, b, a],
    [b, a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a,
      b, a, c, a, b, a, a, b, a, c, a, b, a, b],
    [a, a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b,
      a, c, a, b, a, a, b, a, c, a, b, a, b, a],
    [a, b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a,
      c, a, b, a, a, b, a, c, a, b, a, b, a, c],
    [b, a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c,
      a, b, a, a, b, a, c, a, b, a, b, a, c, a],
    [a, c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a,
      b, a, a, b, a, c, a, b, a, b, a, c, a, b],
    [c, a, b, a, c, a, b, a, a, b, a, c, a, b, a, b, a, c, a, b, a, a, b, a, c, a, b, a, c, a, b,
      a, a, b, a, c, a, b, a, b, a, c, a, b, a]] : List (List Letter)).getD q.val []

private def rawRow (q : Fin 91) : Option (Fin 91) × Option (Fin 91) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
      (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 24, some 25), (some 26, some 27), (some 28, some 29), (some 30, none),
      (some 31, some 32), (some 33, some 34), (some 35, some 36), (some 37, some 38),
      (some 39, some 40), (some 41, some 42), (some 43, none), (some 0, some 1),
      (some 2, some 3), (some 4, some 5), (some 6, none), (some 44, some 45), (some 46, some 47),
      (some 48, some 49), (some 50, some 51), (some 52, some 53), (some 54, some 55),
      (some 56, none), (some 57, some 58), (some 59, some 60), (some 61, some 62),
      (some 63, some 64), (some 65, some 66), (some 67, none), (some 68, some 69),
      (some 70, some 71), (some 72, some 73), (some 13, some 14), (some 15, some 16),
      (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23),
      (some 24, some 25), (some 26, some 27), (some 28, some 29), (some 30, none),
      (some 31, some 32), (some 33, some 34), (some 35, some 36), (some 37, some 38),
      (some 39, some 40), (some 41, some 42), (some 43, none), (some 0, some 1),
      (some 2, some 3), (some 4, some 5), (some 6, none), (some 74, some 75), (some 76, some 77),
      (some 78, some 79), (some 80, some 81), (some 82, some 83), (some 84, some 85),
      (some 86, none), (some 87, some 88), (some 89, some 90), (some 13, some 14),
      (some 15, some 16), (some 17, some 18), (some 19, none), (some 20, some 21),
      (some 22, some 23), (some 24, some 25), (some 26, some 27), (some 28, some 29),
      (some 30, none), (some 31, some 32), (some 33, some 34), (some 35, some 36),
      (some 37, some 38), (some 39, some 40), (some 41, some 42),
      (some 43, none)].getD q.val (none, none)

private def row (q : Fin 44) : Option (Fin 44) × Option (Fin 44) :=
  [(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 0, some 7),
      (some 2, some 8), (some 9, some 10), (some 11, some 12), (some 13, none),
      (some 0, some 14), (some 15, some 16), (some 17, some 18), (some 19, none),
      (some 20, some 21), (some 22, some 3), (some 23, some 18), (some 24, none),
      (some 25, some 26), (some 27, some 28), (some 29, some 30), (some 31, some 32),
      (some 33, some 34), (some 35, some 36), (some 37, some 38), (some 39, some 40),
      (some 0, some 1), (some 11, some 12), (some 4, some 5), (some 13, none), (some 0, some 14),
      (some 15, some 16), (some 0, some 1), (some 22, some 3), (some 23, some 18),
      (some 24, none), (some 31, some 26), (some 41, some 28), (some 0, some 42),
      (some 11, some 43), (some 31, some 32), (some 33, some 34), (some 4, some 5),
      (some 2, some 3), (some 19, none)].getD q.val (none, none)

private def machine : Machine 44 where
  start := 0
  step q bit := if bit then (row q).2 else (row q).1
  output q := [a, b, a, c, a, b, a, b, c, a, b, a, c, a, b, a, c, a, b, a, a, b, a, a, a, b, a,
      c, a, b, a, c, a, b, a, a, b, b, a, b, a, b, c, b].getD q.val a

private def data : Windows 91 44 where
  machine := machine
  start := 0
  step q bit := if bit then (rawRow q).2 else (rawRow q).1
  word := windows
  first q := (windows q).headD a
  project q := [0, 1, 2, 3, 4, 5, 6, 0, 7, 2, 8, 9, 10, 0, 1, 11, 12, 4, 5, 13, 0, 14, 15, 16, 0,
      1, 2, 3, 17, 18, 19, 0, 7, 2, 8, 20, 21, 0, 1, 22, 3, 23, 18, 24, 25, 26, 27, 28, 29, 30,
      0, 1, 11, 12, 4, 5, 13, 31, 32, 33, 34, 0, 1, 2, 3, 35, 36, 6, 37, 38, 27, 28, 39, 40, 31,
      26, 41, 28, 9, 10, 0, 42, 11, 43, 4, 5, 13, 31, 32, 33, 34].getD q.val 0
  depth := 7

private theorem consistent : Consistent data 44 where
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
      [true, false, true], [true, true, false], [true, false, false, true],
      [true, false, true, true], [true, true, false, false], [true, true, false, true],
      [true, false, false, true, false], [true, false, false, true, true],
      [true, false, true, true, false], [true, true, false, false, true],
      [true, true, false, true, false], [true, true, false, true, true],
      [true, false, false, true, false, false], [true, false, false, true, false, true],
      [true, false, false, true, true, false], [true, false, true, true, false, false],
      [true, false, true, true, false, true], [true, true, false, false, true, false],
      [true, true, false, true, false, false], [true, true, false, true, true, false],
      [true, false, false, true, false, false, false],
      [true, false, false, true, false, false, true],
      [true, false, false, true, false, true, false],
      [true, false, false, true, false, true, true],
      [true, false, false, true, true, false, false],
      [true, false, false, true, true, false, true],
      [true, false, true, true, false, false, false],
      [true, false, true, true, false, false, true],
      [true, false, true, true, false, true, false],
      [true, false, true, true, false, true, true],
      [true, true, false, false, true, false, false],
      [true, true, false, false, true, false, true],
      [true, true, false, true, false, false, false],
      [true, true, false, true, false, false, true],
      [true, true, false, true, true, false, false],
      [true, true, false, true, true, false, true],
      [true, true, false, false, true, false, true, false],
      [true, true, false, true, false, false, false, true],
      [true, true, false, true, false, false, true, true]].getD q.val []

private def tests : List (List Bool) := [[true], [], [true, true], [true, false, false, false],
      [false, false, false], [false, true, false, false, false], [false, false], [false],
      [false, false, true]]

private def recover (tag : Nat) : Option (Fin 44) :=
  (([(152950, 0), (152907, 1), (153974, 2), (153868, 3), (153014, 4), (153035, 5), (155062, 6),
      (87627, 7), (88844, 8), (153078, 9), (87755, 10), (158038, 11), (157964, 12), (163222, 13),
      (87883, 14), (223574, 15), (92940, 16), (169397, 17), (185801, 18), (171445, 19),
      (185845, 20), (104137, 21), (162134, 22), (169381, 23), (179605, 24), (152954, 25),
      (87623, 26), (153982, 27), (88836, 28), (153082, 29), (87751, 30), (152958, 31),
      (87879, 32), (223578, 33), (92932, 34), (185781, 35), (169417, 36), (152955, 37),
      (87622, 38), (185849, 39), (104133, 40), (153978, 41), (152911, 42),
      (157960, 43)] : List (Nat × Fin 44)).find? (fun p => p.1 == tag)).map Prod.snd

/-- Shift 44 needs exactly 44 live states, with the undefined state excluded. -/
public theorem exact_count : Exact 44 44 := by
  apply optimal machine (data.correct consistent) access tests
  · decide +kernel
  · have leftInv : ∀ q, recover (signature machine q tests) = q := by decide +kernel
    exact Function.LeftInverse.injective leftInv

end Tribonacci.Shift44
