/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P111.Def
public import LeanPool.Dart.RingProperties.P54.Def
public import LeanPool.Dart.Proofs.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.Zero

/-! # Database of Ring Theory logic entry 000515 -/

@[expose] public section

universe u

namespace DartLean

section Comm

variable {R : Type u} [CommRing R]

/-- `T515` over `[CommRing R]`, with Mathlib's `ringKrullDim`.

**Proof.** `IsDedekindDomain` carries `Ring.DimensionLEOne R`, which gives the Mathlib instance
`Ring.KrullDimLE 1 R`, so `ringKrullDim R ≤ 1`. For the converse inequality, mimic
`IsDiscreteValuationRing.ringKrullDim_eq_one`: if `ringKrullDim R < 1` then (via
`ENat.WithBot.lt_add_one_iff`) `Ring.KrullDimLE 0 R`, which for a domain forces `IsField R`
(`Ring.KrullDimLE.isField_of_isDomain`) — contradicting `¬ P54 R`. -/
theorem T515_comm : (P111 R ∧ ¬ P54 R) → ringKrullDim R = 1 := by
  rintro ⟨⟨hcomm, hded⟩, hnf⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDedekindDomain R := hded
  refine eq_of_le_of_not_lt (Ring.krullDimLE_iff.mp inferInstance) fun h => ?_
  have hkd0 : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (ENat.WithBot.lt_add_one_iff.mp h)
  exact hnf (@Ring.KrullDimLE.isField_of_isDomain R _ hkd0 _)

end Comm

section Ring

variable {R : Type u} [Ring R]

/-- DART `LOG_000515`: *"ring is Dedekind domain AND ring is not field `===>` has Krull
dimension (classical) 1."*

Stated over `[Ring R]` with `ringClassicalKrullDim`, DART's classical Krull dimension. The ring is
commutative by `P111`'s first component (a Dedekind domain is commutative); there
`ringClassicalKrullDim` is Mathlib's `ringKrullDim` (`ringClassicalKrullDim_eq_ringKrullDim`), which
reduces this to `T515_comm`. -/
@[dart_ring_theorem]
theorem T515 : (P111 R ∧ ¬ P54 R) → ringClassicalKrullDim R = 1 := by
  intro h
  let : CommRing R := @IsMulCommutative.instCommRing R _ h.1.1
  exact (ringClassicalKrullDim_eq_ringKrullDim R).trans (T515_comm h)

end Ring

end DartLean
