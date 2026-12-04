/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P73.Def
public import LeanPool.Dart.Proofs.RingProperties.P105.Def

/-! # `T619` — a right uniform, right nonsingular ring is a domain

DART `LOG_000619` (uncited): *"ring is uniform on the right AND ring is nonsingular on the right
===> ring is domain"*.  It is K. R. Goodearl, *Ring Theory: Nonsingular Rings and Modules*, Marcel
Dekker, 1976 (DaRT `PUB_000086`), **Corollary 3.25, (b) ⟹ (c), p. 90**: if `Z_r(R) = 0` and `R_R`
is uniform then `R` is an integral domain.  (Goodearl derives it via the maximal quotient ring; the
direct argument below is shorter.)

**Sides.**  Side code `3` is transcribed literally as `.right`; the proof is the left-handed
`P8_of_P105_left_of_P73_left`, transported through `Rᵐᵒᵖ`.  There `P105.left` is "every two
nonzero *left* ideals meet" and `P73.left` is "every `x` with essential *left* annihilator `l(x)`
is `0`" — the same side, which is exactly what the argument needs: `l(b)` is a left ideal.

**Proof.**  Let `a * b = 0` with `b ≠ 0`.  Then `a ∈ l(b)`.  If `a ≠ 0`, the left ideal `l(b)`
is nonzero, hence essential by uniformity, so `b` is left singular, hence `b = 0` by left
nonsingularity — contradiction.  So `R` has no zero divisors; `Nontrivial R` is part of
`P105` (a uniform module is nonzero).

Neither hypothesis can be dropped: `ℤ/4` is uniform but singular, and `k × k` is nonsingular but
not uniform. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- A left uniform, left nonsingular ring is a domain. -/
theorem P8_of_P105_left_of_P73_left (h105 : P105.left R) (h73 : P73.left R) : P8 R := by
  obtain ⟨hnt, huni⟩ := h105
  have hns : IsLeftNonsingular R := h73
  have : NoZeroDivisors R := by
    refine ⟨fun {a b} hab => or_iff_not_imp_right.mpr fun hb => ?_⟩
    by_contra ha
    refine hb (hns b fun K hK => huni _ K ?_ hK)
    intro hbot
    have : a ∈ leftAnnihilator ({b} : Set R) := mem_leftAnnihilator_singleton.mpr hab
    rw [hbot] at this
    exact ha this
  exact NoZeroDivisors.to_isDomain R

/-- DART `LOG_000619`: *right uniform ∧ right nonsingular ⟹ domain*. -/
@[dart_ring_theorem]
theorem T619 : P105.right R ∧ P73.right R → P8 R := fun ⟨h105, h73⟩ =>
  (SymmetricRingProperty.symmetric_iff R P8).mpr
    (P8_of_P105_left_of_P73_left (R := Rᵐᵒᵖ) h105 h73)

end DartLean
