/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.RingProperties.P79.Def
public import LeanPool.Dart.Proofs.RingProperties.P22.Def
public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.RingTheorems.T81
public import LeanPool.Dart.Proofs.RingTheorems.T82
public import LeanPool.Dart.Proofs.RingTheorems.T231
public import LeanPool.Dart.Proofs.RingTheorems.T78

/-! `LOG_000256` carries no citation in DART (`citation: []` in
`ringapp/logic/LOG_000256.yaml`), so there is no source to cross-check the statement against; the
classical content below is standard quasi-Frobenius-ring theory (Faith, *Lectures on Injective
Modules and Quasi-Frobenius Rings*; Nicholson–Yousif, *Quasi-Frobenius Rings*; Faith–Page,
*FPF Ring Theory*), not any single pinned theorem. -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]



namespace T256

/-- **Any Artinian ring has nil Jacobson radical** (`P22`). Mathlib packages "Artinian ⟹
semiprimary" as an instance (`Mathlib.RingTheory.Artinian.Module`,
`instIsSemiprimaryRingOfIsArtinianRing`);
`IsSemiprimaryRing.isNilpotent` gives `J(S)ⁿ = 0` for some `n`, which is (elementwise) stronger
than DART's `P22`. -/
theorem p22_of_isArtinianRing {S : Type u} [Ring S] (hS : IsArtinianRing S) : P22 S := by
  have := hS
  obtain ⟨n, hn⟩ := (IsSemiprimaryRing.isNilpotent (R := S))
  intro x hx
  refine ⟨n, ?_⟩
  have hxn : x ^ n ∈ (Ring.jacobson S) ^ n := Ideal.pow_mem_pow hx n
  rwa [hn, Submodule.zero_eq_bot, Ideal.mem_bot] at hxn

/-- **Any Artinian ring is semiperfect** (`P25`), via the same `IsSemiprimaryRing` instance:
`R ⧸ J(R)` is Artinian (`isSemisimpleRing_quotient_jacobson_iff_isArtinianRing`, since it is
already semisimple), and idempotents lift modulo `J(R)` because `J(R)` is a nilpotent (hence nil)
ideal (`IsSemiprimaryRing.isSemiperfectRing`, `DartLean/Slop/ChainConditions/Semiperfect.lean`). -/
theorem p25_of_isArtinianRing {S : Type u} [Ring S] (hS : IsArtinianRing S) : P25 S := by
  have := hS
  have hspf : IsSemiperfectRing S := IsSemiprimaryRing.isSemiperfectRing (R := S)
  exact ⟨isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mp hspf.1,
    P25.liftRad_iff.mpr hspf.2⟩

end T256

/-- DART `LOG_000256`: *"ring is quasi-Frobenius `<==>` ring is Artinian on the right AND ring is
finitely pseudo-Frobenius on the left."* Side code `3` (Artinian) reads `.right`, side code `2`
(FPF) reads `.left`, matching this repo's side-code convention directly; `P19` (quasi-Frobenius)
is `symmetric = true` so it is written bare, `P19 R`.

Unfolded: `P19 R ↔ IsArtinianRing Rᵐᵒᵖ ∧ P79.left R`.

**Forward direction (QF ⟹ right Artinian ∧ left FPF), fully proved, by composing existing
theorems — no new mathematics:**

* Right Artinian: `P19` is symmetric (`SymmetricRingProperty.symmetric_iff`), so `P19 R` gives
  `P19 Rᵐᵒᵖ`, and `isArtinianRing_of_P19` (`DartLean/Slop/RingProperties/P19/Def.lean`, Faith's
  theorem + Hopkins–Levitzki) turns *that* into `IsArtinianRing Rᵐᵒᵖ`.
* Left FPF: `T81` (`LOG_000081`, "QF ⟹ PF on both sides") gives `P78.left R`
  (left self-injective + left finitely cogenerated, i.e. *pseudo-Frobenius*); `T82`
  (`LOG_000082`, "PF ⟹ FPF") turns that into `P79.left R`.

**Backward direction (right Artinian ∧ left FPF ⟹ QF), fully proved, in two steps:**

* **Left self-injectivity** (`P80.left R`) comes from the Faith–Page structure theorem for
  semiperfect FPF rings (`T231`, `LOG_000231`: FPF + nil radical + semiperfect ⟹
  self-injective). The two side hypotheses `T231` needs beyond FPF are supplied by
  `T256.p22_of_isArtinianRing`/`p25_of_isArtinianRing` above, applied to `Rᵐᵒᵖ` (using the
  hypothesis `IsArtinianRing Rᵐᵒᵖ`) and transported to `R` along `P22`/`P25`'s own symmetry
  (both are `symmetric = true` in DART, and genuinely two-sided notions: nil-ness of the Jacobson
  radical and semiperfectness do not depend on which side you read them from).
* **Right Noetherian-ness** (`P64.right R`) is Hopkins–Levitzki applied to `Rᵐᵒᵖ`: a right
  Artinian ring is semiprimary (Mathlib's `instIsSemiprimaryRingOfIsArtinianRing`), and
  `IsSemiprimaryRing.isNoetherian_iff_isArtinian` then turns `IsArtinianRing Rᵐᵒᵖ` into
  `IsNoetherianRing Rᵐᵒᵖ`.

Those two facts are *exactly* the right-hand side of `T78` (`LOG_000078`, Faith's mixed-handed
characterization `QF ↔ right Noetherian ∧ left self-injective`; Lam, *Lectures on Modules and
Rings*, Theorem 15.1, opposite-ring form of condition (2), DaRT's `CITE_000010`), whose `mpr`
closes the goal. The
one genuinely nontrivial ingredient — right Noetherian + left self-injective ⟹ **left**
Noetherian — lives in `DartLean/Slop/Injectivity/FaithMixed.lean` and is reused here rather than
    redeveloped.

Note that the right-Artinian hypothesis is used *twice and for different things*: once (via
`Rᵐᵒᵖ`'s semiprimarity) to hand `T231` its nil-radical and semiperfect hypotheses, and once (via
Hopkins–Levitzki on `Rᵐᵒᵖ`) as the chain condition `T78` consumes. Reaching the `P64.left R`
    half *directly* through the
left-handed double-annihilator / Nakayama-permutation machinery of
`DartLean/Slop/Injectivity/NakayamaPermutation.lean` would be circular, since that needs left
    Artinian-ness — i.e. the conclusion.
Routing through `T78` avoids this: `FaithMixed` already does the left-Kasch
work starting from a *right* chain condition plus *left* self-injectivity.
-/
@[dart_ring_theorem]
theorem T256 : P19 R ↔ P63.right R ∧ P79.left R := by
  dsimp only [P63, RingProperty.right]
  constructor
  · intro h
    have hop : P19 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff R P19).mp h
    have hart : IsArtinianRing Rᵐᵒᵖ := isArtinianRing_of_P19 hop
    exact ⟨hart, T82 (T81 h).1⟩
  · rintro ⟨hart, hfpf⟩
    have hP22 : P22 R := (SymmetricRingProperty.symmetric_iff R P22).mpr
      (T256.p22_of_isArtinianRing hart)
    have hP25 : P25 R := (SymmetricRingProperty.symmetric_iff R P25).mpr
      (T256.p25_of_isArtinianRing hart)
    have hinj : P80.left R := T231 ⟨hfpf, hP22, hP25⟩
    have hartop : IsArtinianRing Rᵐᵒᵖ := hart
    have hnoeth : P64.right R := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mpr hartop
    exact T78.mpr ⟨hnoeth, hinj⟩

end DartLean
