/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P73.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def

/-! # Database of Ring Theory logic entry 000219 -/

@[expose] public section

namespace DartLean

/-- `LOG_000219`: "ring is nonsingular on the right AND ring is self-injective on the right
===> ring is von Neumann regular".

Both hypotheses are read *left*-handedly per this repo's convention (`P80 = Module.Injective R R`
is left self-injectivity, `P73` is left nonsingularity); the conclusion, von Neumann regularity,
is left-right symmetric, so this is the mirror image of DART's statement and is equally the
classical theorem of Johnson–Utumi (see Lam, *Lectures on Modules and Rings*, Thm. 7.52: a right
nonsingular right self-injective ring is von Neumann regular).

The whole content is the "Utumi core" `exists_isEssential_leftAnnihilator_sub` of
`DartLean/Slop/Annihilators/Singular.lean`: in a left self-injective ring, for every `a` there is
    `x` with
`a - a * x * a` in the left singular ideal. (Its proof: by Zorn choose a left ideal `C` maximal
disjoint from `L = l(a)`, so `L ⊕ C` is essential; right multiplication by `a` is injective on
`C`, and Baer's criterion inverts it by right multiplication by some `x`, i.e. `c * a * x = c`
on `C`; then all of `L ⊔ C` kills `a - a * x * a` on the left.) Left nonsingularity turns that
membership into `a = a * x * a`. -/
@[dart_ring_theorem]
theorem T219 {R : Type*} [Ring R] : P73.left R ∧ P80.left R → P14 R := by
  rintro ⟨hns, hinj⟩ a
  obtain ⟨x, hx⟩ := exists_isEssential_leftAnnihilator_sub hinj a
  exact ⟨x, sub_eq_zero.mp (hns _ hx)⟩

end DartLean
