/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.RingProperties.P127.Def
public import LeanPool.Dart.RingProperties.P160.Def
public import LeanPool.Dart.Proofs.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # Database of Ring Theory logic entry 000512 -/

@[expose] public section

universe u

namespace DartLean

section Comm

variable {R : Type u} [CommRing R]

/-- `T512` over `[CommRing R]`, with Mathlib's `ringKrullDim`.

**Proof.** `¬ IsField R` comes from `ringKrullDim_eq_one_iff_of_isLocalRing_isDomain` (a field has
`ringKrullDim = 0`, not `1`). `Ring.DimensionLEOne R` unpacks straight from
`ringKrullDim R = 1` via `Ring.krullDimLE_one_iff_of_noZeroDivisors`. Together with
    `IsNoetherianRing R`
(collapsing the `.left`/`.right` disjunction using commutativity) and `IsIntegrallyClosed R`, this
assembles `IsDedekindDomain R` via `isDedekindDomain_iff`, and Mathlib's
`IsDiscreteValuationRing.TFAE` (Noetherian local domain, not a field: DVR ↔ Dedekind domain)
finishes it. -/
theorem T512_comm :
    (P1 R ∧ P23 R ∧ (P64.left R ∨ P64.right R) ∧ P127 R ∧ ringKrullDim R = 1) →
      P160 R := by
  rintro ⟨hcomm, hloc, hnoeth, hnorm, hd⟩
  obtain ⟨hcomm', hdom, hic⟩ := hnorm
  have hdom' : IsDomain R := hdom
  have hloc' : IsLocalRing R := hloc
  have hnoeth' : IsNoetherianRing R :=
    hnoeth.elim id (fun h => (RingProperty.left_iff_right_of_isMulCommutative
      (P := P64) hcomm).mpr h)
  have hnf : ¬ IsField R :=
    (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp hd).1
  have hdim1 : Ring.DimensionLEOne R :=
    ⟨fun hp0 hpp => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp
      (Ring.krullDimLE_iff.mpr hd.le) _ hp0 hpp⟩
  have hded : IsDedekindDomain R :=
    (isDedekindDomain_iff R (FractionRing R)).mpr
      ⟨hdom', hnoeth', hdim1, (isIntegrallyClosed_iff (FractionRing R)).mp hic⟩
  have hdvr : IsDiscreteValuationRing R := ((IsDiscreteValuationRing.TFAE R hnf).out 3 1).mp hded
  exact ⟨inferInstance, hdom', hdvr⟩

end Comm

section Ring

variable {R : Type u} [Ring R]

/-- DART `LOG_000512`: *"ring is commutative AND ring is local AND ring is Noetherian on the
left or right AND ring is normal domain AND has Krull dimension (classical) 1 `===>` ring is
discrete valuation ring."*

Stated over `[Ring R]` with `ringClassicalKrullDim`, DART's classical Krull dimension. The ring is
commutative by `P1`; there `ringClassicalKrullDim` is Mathlib's `ringKrullDim`
(`ringClassicalKrullDim_eq_ringKrullDim`), which reduces this to `T512_comm`. -/
@[dart_ring_theorem]
theorem T512 : (P1 R ∧ P23 R ∧ (P64.left R ∨ P64.right R) ∧ P127 R ∧
      ringClassicalKrullDim R = 1) → P160 R := by
  rintro ⟨hcomm, hloc, hnoeth, hnorm, hd⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact T512_comm
    ⟨hcomm, hloc, hnoeth, hnorm, (ringClassicalKrullDim_eq_ringKrullDim R).symm.trans hd⟩

end Ring

end DartLean
