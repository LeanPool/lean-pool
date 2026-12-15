/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P134.Def

/-! # Database of Ring Theory logic entry 000354 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000354`: "ring is J-2 ===> ring is J-1".

Both `P134` (J-2) and `P141` (J-1) are `SymmetricRingProperty.ofCommRingProperty`, so each
unfolds to "`R` is commutative and ...". J-2 says every finitely generated `R`-algebra `A` has
`(regularLocus A)ᶜ` closed; J-1 says `regularLocus R` is open. Instantiating J-2 at the
finite-type `R`-algebra `A := R` itself gives `IsClosed (regularLocus R)ᶜ`, and
`IsClosed.isOpen_compl` plus `compl_compl` turns that into `IsOpen (regularLocus R)`. -/
@[dart_ring_theorem]
theorem T354 : P134 R → P141 R := by
  dsimp [P134, P141]
  rintro ⟨hcomm, h⟩
  refine ⟨hcomm, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have hclosed : IsClosed (regularLocus R)ᶜ := h R inferInstance
  simpa using hclosed.isOpen_compl

end DartLean
