/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P106.Def
public import LeanPool.Dart.Proofs.RingProperties.P82.Def
public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.QuasiFrobenius.INQuasiFrobenius

/-! # Database of Ring Theory logic entry 000198 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000198`: *"ring is Ikeda-Nakayama on the left and right AND ring is perfect on the
right ===> ring is quasi-Frobenius."*

Side codes, transcribed literally: `PROP_000106` (Ikeda–Nakayama) has side code `1` (**L&R**), so
it appears as `P106.left R ∧ P106.right R`; `PROP_000082` (perfect) has side code `3` ("on the
right"), hence `P82.right R`; `PROP_000019` (quasi-Frobenius) is symmetric, so the conclusion is
the bare `P19 R`.

The mathematics is Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra **226** (2000),
1001–1010, **Theorem 13** (DART's `CITE_000036`), reproduced as Nicholson–Yousif,
*Quasi-Frobenius Rings*, Cambridge Tracts 158 (2003), **Theorem 6.39**, (5) ⟹ (1): *`R` is
quasi-Frobenius if and only if `R` is a left perfect, left and right IN ring.*  The published
statement says **left** perfect; DART's right-perfect form is the same theorem applied to `Rᵐᵒᵖ`
(the IN hypothesis is a mirror-invariant conjunction and `P19` is symmetric), so DART is correct
as recorded.

Accordingly the proof below is literally "N&Y Theorem 6.39 (5) ⟹ (1), read in `Rᵐᵒᵖ`": that
theorem is `IkedaNakayama.p19_of_p82_left_of_IN`, the result shared with `T199`.  It is fully
proved, in `DartLean/Slop/QuasiFrobenius/INQuasiFrobenius.lean` on top of
    `DartLean/Slop/QuasiFrobenius/NakayamaKasch.lean`
(N&Y Lemma 4.11 (4)) and `DartLean/Slop/Injectivity/AB5Star.lean` (N&Y Lemma 6.28 + Corollary
    6.27). -/
@[dart_ring_theorem]
theorem T198 : (P106.left R ∧ P106.right R) ∧ P82.right R → P19 R := by
  rintro ⟨⟨hINl, hINr⟩, hperf⟩
  refine (SymmetricRingProperty.symmetric_iff' R P19).mpr ?_
  exact IkedaNakayama.p19_of_p82_left_of_IN (R := Rᵐᵒᵖ) hperf hINr
    ((RingProperty.left_iff_right_op R).mp hINl)

end DartLean
