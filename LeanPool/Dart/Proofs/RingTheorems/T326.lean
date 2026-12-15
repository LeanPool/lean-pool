/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P127.Def
public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P118.Def
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-! # Database of Ring Theory logic entry 000326 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000326`: "ring is normal domain <==> ring is domain AND ring is normal".

This is a genuine local-global statement, not a definitional unfolding. `P127` (normal domain) is
the *global* condition `IsDomain R ∧ IsIntegrallyClosed R`, while `P118` (normal) is the *local*
one — every `R_p` is an integrally closed domain — so the two directions are:

* `→` descent: a localization of an integrally closed domain at `p.primeCompl ≤ R⁰` is again an
  integrally closed domain (`isIntegrallyClosed_of_isLocalization`, plus
  `IsLocalization.isDomain_of_le_nonZeroDivisors` for the domain half).
* `←` ascent: an integral domain all of whose localizations at maximal ideals are integrally
  closed is itself integrally closed (`IsIntegrallyClosed.of_localization_maximal`). The domain
  hypothesis is genuinely needed here and is exactly what DART's left conjunct supplies —
  normality alone does not give it (`ℤ × ℤ` is normal but is not a domain). -/
@[dart_ring_theorem]
theorem T326 : P127 R ↔ P8 R ∧ P118 R := by
  dsimp [P127, P8, P118]
  constructor
  · rintro ⟨hcomm, hdom, hic⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have := hdom
    have := hic
    refine ⟨hdom, hcomm, fun p _ ↦ ⟨?_, ?_⟩⟩
    · exact IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.AtPrime p)
        p.primeCompl_le_nonZeroDivisors
    · exact isIntegrallyClosed_of_isLocalization (Localization.AtPrime p) p.primeCompl
        p.primeCompl_le_nonZeroDivisors
  · rintro ⟨hdom, hcomm, hloc⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have := hdom
    refine ⟨hcomm, hdom, IsIntegrallyClosed.of_localization_maximal ?_⟩
    intro p _ hmax
    exact (hloc p).2

end DartLean
