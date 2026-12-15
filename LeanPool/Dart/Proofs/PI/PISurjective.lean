/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P51.Def

/-! # PI along surjections and injections

P51: surjections/injections. `P51_of_surjective`, `P51_of_injective` (MP3/MP4).
-/

@[expose] public section

universe u

namespace DartLean

namespace P51

/-- **A homomorphic image of a PI ring is a PI ring.**  The *same* witness polynomial works: lift
the tuple along the surjection and use `evalPI_map`.

This is `MP4_P51` with the quotient replaced by an arbitrary surjective ring hom, which is what
one needs when the surjection is not presented as a quotient by a `TwoSidedIdeal` (e.g. the counit
`R93 ⊗_ℚ R93 ↠ R93` of `RING_000142`). -/
theorem P51_of_surjective {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (h : P51 R) : P51 S := by
  obtain ⟨n, P, hc, hid⟩ := h
  refine ⟨n, P, hc, fun r => ?_⟩
  choose r' hr' using fun i => hf (r i)
  have hr : r = fun i => f (r' i) := funext fun i => (hr' i).symm
  rw [hr, ← evalPI_map f, hid, map_zero]

/-- Contrapositive form: a ring with a non-PI homomorphic image is not PI. -/
theorem not_P51_of_surjective {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (h : ¬ P51 S) : ¬ P51 R :=
  fun hR => h (P51_of_surjective f hf hR)

end P51

end DartLean
