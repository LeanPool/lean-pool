/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.RingProperties.P98.Def
public import LeanPool.Dart.Proofs.RingTheorems.T184
public import LeanPool.Dart.Proofs.RingTheorems.T564

/-! # Database of Ring Theory logic entry 000265 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000265` (no citation recorded upstream): *"ring is commutative AND ring is local AND
ring is quasi-Frobenius `===>` ring is simple socle on the left and right."*

Raw DART: `hyps = ring_deduced("has",0,1) AND ring_deduced("has",0,23) AND
ring_deduced("has",0,19)`,
`concs = ring_deduced("has",1,98)`, all hypothesis side codes `0` (`P1`, `P23`, `P19` are all
`SymmetricRingProperty`s), conclusion side code `1` (two-sided), so the goal is
`P98.left R ∧ P98.right R`.

**Chain**, composing already-proved theorems:

1. `isArtinianRing_of_P19` (`DartLean/Slop/RingProperties/P19/Def.lean`, the
    Faith/Hopkins–Levitzki
   fact used throughout the QF-ring theory in this repo) turns the quasi-Frobenius hypothesis
   `P19 R` into `IsArtinianRing R`, i.e. `P63.left R`.
2. Commutativity (`P1 R = IsMulCommutative R`) transports that to the right via
   `RingProperty.right_of_isMulCommutative`, giving `P63.right R` — so `R` is Artinian on both
   sides.
3. `T184` (`LOG_000184`, commutative QF ⟹ Frobenius) turns `P1 R ∧ P19 R` into `P18 R`.
4. `T564` (`LOG_000564`, over a local two-sided-Artinian ring: simple socle on both sides `↔`
   Frobenius) is an iff whose `mpr` direction consumes exactly `P23 R`, the two-sided Artinian
   fact from steps 1–2, and the Frobenius fact from step 3, and returns (among other things) the
   two-sided simple-socle conclusion. -/
@[dart_ring_theorem]
theorem T265 : P1 R ∧ P23 R ∧ P19 R → P98.left R ∧ P98.right R := by
  rintro ⟨hcomm, hloc, hqf⟩
  have hart : P63.left R := isArtinianRing_of_P19 hqf
  have hartop : P63.right R := RingProperty.right_of_isMulCommutative hcomm hart
  have hfrob : P18 R := T184 ⟨hcomm, hqf⟩
  exact (T564.mpr ⟨hloc, ⟨hart, hartop⟩, hfrob⟩).2.2

end DartLean
