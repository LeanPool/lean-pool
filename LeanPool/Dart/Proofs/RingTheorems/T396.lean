/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P143.Def
public import LeanPool.Dart.Proofs.RingProperties.P150.Def
public import TauCeti.RingTheory.Henselian.Basic

/-! # Database of Ring Theory logic entry 000396 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000396`: *"ring is complete local `===>` ring is Henselian local."*

Both properties are `SymmetricRingProperty`s (`ofCommRingProperty`), so no sidedness is involved.

**Proof.** A local ring complete for its maximal ideal is Henselian at it (Mathlib's
`IsAdicComplete.henselianRing`), hence a Henselian local ring
(`TauCeti.IsAdicComplete.henselianLocalRing`). -/
@[dart_ring_theorem]
theorem T396 : P143 R → P150 R := by
  dsimp [P143, P150]
  rintro ⟨hcomm, hloc, hcomplete⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let := hloc
  let := hcomplete
  exact ⟨hcomm, inferInstance⟩

end DartLean
