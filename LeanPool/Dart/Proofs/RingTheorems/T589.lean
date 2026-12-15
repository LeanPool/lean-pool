/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P178.Def
public import LeanPool.Dart.RingProperties.P10.Def
public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingTheorems.T42
public import LeanPool.Dart.Proofs.RingTheorems.T64
public import LeanPool.Dart.Proofs.RingTheorems.T582

/-! # Database of Ring Theory logic entry 000589 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000589`: "ring is subdirectly irreducible AND ring is reduced ===> ring is domain".

All three properties (`P178`, `P10`, `P8`) are `SymmetricRingProperty`s, so no sidedness
enters.

**Chain.** `P178 R` (subdirectly irreducible) supplies a nonzero monolith `I`, which in
particular forces `Nontrivial R` (if `R` were a subsingleton, every element of `I` would equal
`0`, forcing `I = ⊥` and contradicting `I ≠ ⊥`) — this is needed only to invoke `T64`, and is not
an extra hypothesis: it is derived from `P178 R` itself, not assumed. `T42` splits `P10 R`
(reduced) into 2-primal (`P34 R`) and elementwise-semiprime (`P11 R`); `T582` (subdirectly
irreducible + semiprime ⟹ prime) turns `P178 R ∧ P11 R` into `P9 R`; and `T64`
(domain ↔ 2-primal ∧ prime, given `Nontrivial R`) repackages `P34 R ∧ P9 R` as `P8 R`. -/
@[dart_ring_theorem]
theorem T589 : P178 R ∧ P10 R → P8 R := by
  rintro ⟨hsi, hred⟩
  obtain ⟨I, hI, hmin⟩ := hsi
  have hnt : Nontrivial R := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    apply hI
    apply le_antisymm _ bot_le
    intro x hx
    rw [TwoSidedIdeal.mem_bot]
    exact Subsingleton.elim x 0
  have := hnt
  obtain ⟨h34, h11⟩ := T42.mp hred
  have h9 : P9 R := T582 ⟨⟨I, hI, hmin⟩, h11⟩
  exact T64.mpr ⟨h34, h9⟩

end DartLean
