/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.RingProperties.P19.Basic

/-! # Database of Ring Theory logic entry 000079 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- **Noetherian on the right + dual (both sides) ⟹ quasi-Frobenius**, the converse half of
`LOG_000079`. This is Lam, *Lectures on Modules and Rings*, (15.1) (3) ⟹ (1) — DART's own
citation `CITE_000010` — mirrored into this project's left-handed convention.

Two steps, both in `DartLean/Slop/RingProperties/P19/Def.lean`:

* `isArtinianRing_of_P91_left`: `L ↦ r(L)` is strictly antitone (injective because `hL` recovers
  `L` from `r(L)`), so ACC on right ideals gives DCC on left ideals; Hopkins–Levitzki then
  returns `IsNoetherianRing R`. **This is why DART's one-sided Noetherian hypothesis suffices**,
  where Nicholson–Yousif Thm. 1.50 (5) asks for two-sided Noetherian: their extra hypothesis is
  redundant, not a DART error.
* `P19_of_isNoetherianRing_of_dual`: with `R` left Noetherian, every left ideal is
  `Ra₁ + ⋯ + Raₙ`, and the two double-annihilator conditions patch a linear map on it into right
  multiplication by a single element (Lam (15.3) and the induction of `P19.exists_mul_eq_of_dual`,
  applied to `Rᵐᵒᵖ`), which is Baer's criterion for `_R R`.

Note this direction cannot be obtained from `P19.symmetric`: its hypotheses are not a left QF
pair, so it is an independent theorem. -/
theorem T79_qf_of_noetherian_dual (hN : P64.right R) (hL : P91.left R) (hR : P91.right R) :
    P19 R :=
  have : IsArtinianRing R := isArtinianRing_of_P91_left hN hL
  P19_of_isNoetherianRing_of_dual inferInstance hL hR

/-- `LOG_000079` (`variety = 1`, `app = "ring"`, `active = true`):
"ring is quasi-Frobenius **<==>** ring is Noetherian on the right **AND** ring is dual on the left
and right".

Raw DART: `hyps = ring_deduced("has", 0, 19)`,
`concs = ring_deduced("has", 3, 64) AND ring_deduced("has", 1, 91)`. Side code `0` =
non-chiral (`PROP_000019` is flagged `symmetric`, and `P19` is a `SymmetricRingProperty` here);
side code `3` = **right**, so `PROP_000064` (Noetherian) appears as `P64.right R`; side code `1` =
**left and right**, so `PROP_000091` (dual ring) appears as the *conjunction*
`P91.left R ∧ P91.right R`. Both chiral properties are stated faithfully at DART's sides rather
than being silently flipped, matching the treatment of the sibling rules `LOG_000077`/`LOG_000078`
in `T77`/`T78`.

## Where the content lives

This repo defines `P19` (quasi-Frobenius) as the **left**-handed conjunction
`P64.left R ∧ P80.left R` (Noetherian + self-injective), and `P91` (dual ring) as
`l.ann (r.ann B) = B` for every left ideal `B`. So the rule splits into:

* **Forward.** `P64.right R` is `(P19.symmetric h).1`. The two dual conditions are
  `DartLean.P91_left_of_P19` applied to `R` and (via `P19.symmetric`) to `Rᵐᵒᵖ`.
* **Backward.** `T79_qf_of_noetherian_dual`, i.e. Lam (15.1) (3) ⟹ (1).

Both halves are genuine noncommutative ring theory (they are *the*
annihilator characterization of QF rings); both are fully proved, in
`DartLean/Slop/RingProperties/P19/Def.lean`, and are shared with `T80` (`LOG_000080`), which is
the same theorem with the sharper Noetherian hypothesis traded for a two-sided Artinian one.

## Accuracy of the rule

DART is **right, and sharper than the secondary literature**. Nicholson–Yousif Thm. 1.50 (5)
states the converse with `R` right *and left* Noetherian; DART (following its own citation, Lam
(15.1) (3), p. 409) asks only for right Noetherian, and the left-Noetherian half is indeed
recoverable — see `isArtinianRing_of_P91_left`. No hypothesis is missing. -/
@[dart_ring_theorem]
theorem T79 : P19 R ↔ P64.right R ∧ P91.left R ∧ P91.right R :=
  ⟨fun h => ⟨(P19.symmetric h).1, DartLean.P91_left_of_P19 h,
      DartLean.P91_left_of_P19 (R := Rᵐᵒᵖ) (P19.symmetric h)⟩,
    fun h => T79_qf_of_noetherian_dual h.1 h.2.1 h.2.2⟩

end DartLean
