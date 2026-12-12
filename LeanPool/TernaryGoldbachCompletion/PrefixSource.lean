/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.PrefixCheck

/-! # PrefixSource

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach
open WideGoldbach PrimeCoverage

/-- One small-prime table segment. Its offset is measured from the odd number three. -/
structure Segment where
  /-- The segment's starting index in the source-prime bitmap. -/
  start : Nat
  /-- The trial-division cutoff used to certify the segment primes. -/
  cutoff : Nat
  /-- The number of packed prime offsets in the segment. -/
  count : Nat
  /-- The packed offsets of the certified primes in the segment. -/
  code : Nat

/-- Decode the bitmap of prime offsets relative to the segment start. -/
def segmentBits (s : Segment) := marks (unpack s.count s.code)

/-- Check the size bounds and primality certificate for each source prime in a segment. -/
def segmentOK (s : Segment) : Bool :=
  let ps := entries (3 + 2 * s.start) (unpack s.count s.code)
  ps.all (fun p => decide (1 < p ∧ p < (s.cutoff + 1) ^ 2)) &&
    decide (Nat.Coprime ps.prod s.cutoff.factorial)

/-- Shift and combine the segment bitmaps into a source-prime bitmap. -/
def sourceBits : List Segment → Nat
  | [] => 0
  | s::ss => (segmentBits s <<< s.start) ||| sourceBits ss

theorem source_sound (ss : List Segment) (hc : ss.all segmentOK = true) :
    PrimeBitmap 3 (sourceBits ss) := by
  induction ss with
  | nil => exact PrimeBitmap.zero _
  | cons s rest ih =>
    obtain ⟨h, hr⟩ := splitAnd hc
    obtain ⟨hb, hp⟩ := splitAnd h
    exact PrimeBitmap.union
      (shift_chunk 3 s.start _ (table_chunk _ s.cutoff _ hb (of_decide_eq_true hp))) (ih hr)

end SmallGoldbach
