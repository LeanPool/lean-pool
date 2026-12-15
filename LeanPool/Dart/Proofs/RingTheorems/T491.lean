/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.RingProperties.P112.Def
public import LeanPool.Dart.Proofs.RingProperties.P159.Def
public import LeanPool.Dart.Proofs.Distributive.Arithmetical
public import LeanPool.Dart.Proofs.RingTheorems.T532
public import LeanPool.Dart.Proofs.Valuation.Prufer

/-! # Database of Ring Theory logic entry 000491 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000491`: *"ring is domain AND ring is arithmetical `===>` ring is Prufer domain."*

All three properties carry DART side code `0` and are `SymmetricRingProperty`s, so no sidedness
is involved. This is the standard characterization "Prüfer domain = arithmetical domain"
(Fuchs–Salce, *Modules over Non-Noetherian Domains*, III.1), assembled from three pieces already
in this repo:

* `distrib_iff_forall_localization_total` (Jensen's theorem) turns the distributive ideal lattice
  of `P159` into a linearly ordered ideal lattice in each `Localization.AtPrime 𝔪`;
* `preValuationRing_of_ideal_total` upgrades that to `PreValuationRing`, hence — the localization
  of a domain being a domain — to `ValuationRing`;
* `projective_of_fg_of_localization_valuationRing` (in `DartLean/Slop/Valuation/Prufer.lean`) turns
  "locally a valuation ring" into projectivity of every finitely generated ideal.

`IsDomain` already excludes the zero ring on both sides. -/
@[dart_ring_theorem]
theorem T491 : P8 R ∧ P159 R → P112 R := by
  dsimp [P8, P159, P112]
  rintro ⟨hdom, hcomm, hdist⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, hdom, fun I hI ↦ ?_⟩
  refine projective_of_fg_of_localization_valuationRing (fun 𝔪 hm ↦ ?_) I hI
  have := hm.isPrime
  have : IsDomain (Localization.AtPrime 𝔪) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔪.primeCompl_le_nonZeroDivisors
  have htot : ∀ I J : Ideal (Localization.AtPrime 𝔪), I ≤ J ∨ J ≤ I :=
    (distrib_iff_forall_localization_total R).mp hdist 𝔪
  exact { __ := preValuationRing_of_ideal_total htot }

end DartLean
