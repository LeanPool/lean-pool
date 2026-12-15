/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P78.Def
public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.RingTheorems.T86
public import LeanPool.Dart.Proofs.RingTheorems.T89
public import LeanPool.Dart.Proofs.RingTheorems.T103
public import LeanPool.Dart.Proofs.RingTheorems.T132
public import LeanPool.Dart.Proofs.RingTheorems.T136

/-! # Database of Ring Theory logic entry 000088 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000088`: *"ring is pseudo-Frobenius on the right **and** ring is pseudo-Frobenius on
the left or right `===>` ring is semiperfect."*

**Stated without DART's redundant conjunct.** The first hypothesis (`ring_deduced("has", 3, 78)`)
already implies the second (`ring_deduced("has", 4, 78)`, its disjunction with the other side), so
`LOG_000088` carries exactly the content of the one-sided rule proved here. Following this repo's
conventions, DART's "on the right" is rendered `.left` (mirroring the whole rule at once).
`PROP_000025` (semiperfect) is a `SymmetricRingProperty`, so the conclusion is unsuffixed.

**Chain**: `P25 R` unfolds to `P24 R ∧ P25.LiftRad R` (semilocal ∧ lift/rad), and
`T103` (`LOG_000103`) repackages that as `P26 R ∧ P24 R` for a quotient-idempotent-indexed
`P26` ("lift/rad", stated slightly differently) — so both conjuncts can be produced independently
from `P78.left R = Module.Injective R R ∧ P103.left R`:

* **semilocal (`P24 R`).** `T86` (`LOG_000086`, PF `↔` essential socle ∧ self-injective ∧
  semilocal) hands this straight back as the third component of its `mp` direction — no new work.
* **lift/rad (`P26 R`).** Self-injectivity (`Module.Injective R R`, the first component of
  `P78.left R`) gives continuity by `T89` (`LOG_000089`), continuity gives semiregularity by
  `T136` (`LOG_000136`, Utumi's theorem), and `T132` (`LOG_000132`) splits semiregularity into
  exactly `P26 R ∧ P31 R` (lift/rad ∧ top regular); the first component is what is needed.

`T103.mpr` then recombines the two into `P25 R`. -/
@[dart_ring_theorem]
theorem T88 : P78.left R → P25 R := by
  intro h
  obtain ⟨hsi, hfc⟩ := id h
  have hcont : P92.left R := T89 hsi
  have hsemireg : P50 R := T136 (Or.inl hcont)
  have hlift : P26 R := (T132.mp hsemireg).1
  have hsemilocal : P24 R := (T86.mp h).2.2
  exact T103.mpr ⟨hlift, hsemilocal⟩

end DartLean
