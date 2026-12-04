/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P38.Def
public import LeanPool.Dart.Proofs.RingProperties.P77.Def
public import LeanPool.Dart.RingProperties.P173.Def
public import LeanPool.Dart.Proofs.RingTheorems.T4
public import LeanPool.Dart.Proofs.RingTheorems.T71
public import LeanPool.Dart.Proofs.RingTheorems.T75
public import LeanPool.Dart.Proofs.RingTheorems.T101
public import LeanPool.Dart.Proofs.RingTheorems.T134
public import LeanPool.Dart.Proofs.RingTheorems.T149
public import LeanPool.Dart.Proofs.RingTheorems.T178
public import LeanPool.Dart.Proofs.RingTheorems.T179
public import LeanPool.Dart.Proofs.RingTheorems.T180
public import LeanPool.Dart.Proofs.RingTheorems.T380
public import LeanPool.Dart.Proofs.RingTheorems.T528

/-! # Database of Ring Theory logic entry 000334 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000334`: *"ring is commutative AND ring is directly irreducible AND ring is serial
on the left and right `<==>` ring is valuation ring."*

`PROP_000001` (commutative) and `PROP_000038` (directly irreducible) carry side code `0` and are
`SymmetricRingProperty`s; `PROP_000077` (serial) carries side code `1` ("on the left and right"),
formalized as `P77.left R ∧ P77.right R`; `PROP_000173` (valuation ring) carries side code `0`
and is symmetric.

**Extra hypothesis `[Nontrivial R]`, not flagged per this repo's policy for it.** Every step below
that produces or consumes locality (`P23`, Mathlib's `IsLocalRing`, which extends `Nontrivial`)
needs it; `T71`/`T380` already carry the same side condition. DART's rule is not exercised
against the zero ring in its data.

**Forward direction** (`⟹`), composing eight already-formalized theorems:

1. `T4` (commutative `⟹` symmetric) → `T178` (symmetric `⟹` reversible) → `T179` (reversible
   `⟹` semicommutative) → `T180` (semicommutative `⟹` Abelian) chain commutativity down to
   `P40 R` (every idempotent central — automatic for a commutative ring, routed through the same
   four theorems the redundancy certificate names).
2. `T149` (strongly connected `↔` Abelian ∧ directly irreducible), used backwards, gives
   `P37 R`.
3. `T75` (serial `⟹` semiperfect) → `T101` (semiperfect `⟹` clean) → `T134` (clean `⟹`
   exchange) chain the left-serial hypothesis down to `P47 R`.
4. `T380` (exchange ∧ strongly connected `↔` local), used forwards, gives `P23 R`.
5. `T71` (uniserial `↔` local ∧ serial), used backwards on each side (`R` and `Rᵐᵒᵖ`, the latter
   via `P23.symmetric`), gives `P76.left R` and `P76.right R`.
6. `T528` (uniserial on both sides ∧ commutative `↔` valuation ring — itself `LOG_000525` read
   with a redundant two-sided hypothesis), used forwards, finishes.

**Backward direction** (`←`):

1. `T528`, used backwards, gives `P76.left R`, `P76.right R` and `P1 R`.
2. `T71`, used forwards on each side, gives `P23 R`/`P23 Rᵐᵒᵖ` and `P77.left R`/`P77.right R`.
3. Directly irreducibility is not part of the certificate's route here: a local ring's only
   idempotents are `0` and `1` (`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`),
   which is in particular `P38 R` (centrality of the idempotent is unused). -/
@[dart_ring_theorem]
theorem T334 [Nontrivial R] :
    P1 R ∧ P38 R ∧ (P77.left R ∧ P77.right R) ↔ P173 R := by
  have hntop : Nontrivial Rᵐᵒᵖ :=
    ⟨MulOpposite.op 0, MulOpposite.op 1, fun h => zero_ne_one (MulOpposite.op_injective h)⟩
  have := hntop
  constructor
  · rintro ⟨hcomm, hdi, hserialL, hserialR⟩
    have hab : P40 R := T180 (T179 (T178 (T4 hcomm)))
    have hstrong : P37 R := T149.mpr ⟨hab, hdi⟩
    have hsp : P25 R := T75_of_left hserialL
    have hclean : P52 R := T101 hsp
    have hexch : P47 R := T134 hclean
    have hlocal : P23 R := T380.mp ⟨hexch, hstrong⟩
    have huniL : P76.left R := T71.mpr ⟨hlocal, hserialL⟩
    have hlocalOp : P23 Rᵐᵒᵖ := P23.symmetric hlocal
    have huniR : P76.left Rᵐᵒᵖ := (T71 (R := Rᵐᵒᵖ)).mpr ⟨hlocalOp, hserialR⟩
    exact T528.mp ⟨⟨huniL, huniR⟩, hcomm⟩
  · intro hval
    obtain ⟨⟨huniL, huniR⟩, hcomm⟩ := T528.mpr hval
    obtain ⟨hlocal, hserialL⟩ := T71.mp huniL
    obtain ⟨hlocalOp, hserialR⟩ := (T71 (R := Rᵐᵒᵖ)).mp huniR
    have : IsLocalRing R := hlocal
    have hdi : P38 R := fun e he _ =>
      IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing he
    exact ⟨hcomm, hdi, hserialL, hserialR⟩

end DartLean
