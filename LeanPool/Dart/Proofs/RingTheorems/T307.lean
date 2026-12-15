/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P123.Def
public import LeanPool.Dart.Proofs.RingProperties.P126.Def
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! # Database of Ring Theory logic entry 000307 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000307`: *"ring is GCD domain `===>` ring is Schreier domain."*

Both `P123` and `P126` are `SymmetricRingProperty`s built with `ofCommRingProperty`, so no
sidedness is involved.

**Proof.** A Schreier domain (`P126`) is an integrally closed domain (`P127`) in which every
element is primal. Both halves are classical for a GCD domain:

* integrally closed: Mathlib's `GCDMonoid.toIsIntegrallyClosed`;
* primal: this is exactly Mathlib's `exists_dvd_and_dvd_of_dvd_mul`, the GCD-monoid statement
  that `k ∣ m * n` implies `k = d₁ * d₂` with `d₁ ∣ m` and `d₂ ∣ n` (the usual proof takes
  `d₁ = gcd k m`). -/
@[dart_ring_theorem]
theorem T307 : P123 R → P126 R := by
  dsimp [P123, P126, P127]
  rintro ⟨hcomm, hdom, hgcd⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, ⟨hcomm, hdom, GCDMonoid.toIsIntegrallyClosed⟩, ?_⟩
  obtain ⟨inst⟩ := hgcd
  let := inst
  intro a b c hdvd
  obtain ⟨d₁, d₂, h₁, h₂, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  exact ⟨d₁, d₂, rfl, h₁, h₂⟩

end DartLean
