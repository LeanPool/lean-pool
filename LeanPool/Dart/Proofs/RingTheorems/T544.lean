/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.Dimension.ClassicalKrullDimension

/-! # Database of Ring Theory logic entry 000544 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000544`: *"ring is Artinian on the left or right `===>` has Krull dimension
(classical) 0."*

Side code `4` ("left or right") on the hypothesis is the repo's disjunctive convention
`P63.left R ∨ P63.right R`, i.e. `IsArtinianRing R ∨ IsArtinianRing Rᵐᵒᵖ`; the conclusion
`ring_dim_deduced("0",0,1)` is `DIM_000001` two-sided.  Mathlib's `ringKrullDim` is commutative
only, so the conclusion uses `ringClassicalKrullDim` (`Order.krullDim` of the poset of prime
two-sided ideals), which `ringClassicalKrullDim_eq_ringKrullDim` shows agrees with `ringKrullDim`
on commutative rings.  The disjunction collapses because
`ringClassicalKrullDim_op : ringClassicalKrullDim Rᵐᵒᵖ = ringClassicalKrullDim R` — the conclusion
is genuinely left/right symmetric, so only the left case has to be proved.

**Added hypothesis `[Nontrivial R]`.** The zero ring is Artinian but has *no* prime two-sided
ideal at all, so its `ringClassicalKrullDim` is `⊥`, not `0`.

**Proof** (`ringClassicalKrullDim_eq_zero_of_isArtinianRing`, in
`DartLean.Slop.Dimension.ClassicalKrullDimension`).  `≥ 0` needs a prime two-sided ideal to exist:
    the core
`{a | a * R ⊆ m}` of a maximal left ideal `m` is one (`isPrimeIdeal_coreIdeal`, the elementwise
form of "a primitive ideal is prime").  For `≤ 0` one shows every prime two-sided ideal `P` is
maximal among two-sided ideals.  Writing `J = Ring.jacobson R`: `R` is semiprimary
(`IsArtinianRing` ⇒ `IsSemiprimaryRing`), so `J` is nilpotent, hence `J ≤ P`
(`le_of_pow_le_of_isPrimeIdeal`), and `R ⧸ J` is a semisimple `R`-module
(`isSemisimpleModule_quotient_jacobson_of_semiprimary`).  Given a two-sided `Q` with `P ≤ Q`, `Q ≠
    ⊤`, pick an
`R`-module complement `L` of the image of `Q` in `R ⧸ J` and split `1 = e + (1 - e)` with `e ∈ Q`;
then for `x ∈ Q` the class of `x * (1 - e)` lies in both the image of `Q` and in `L`, so
`x * (1 - e) ∈ J ≤ P`.  Applied to `x * r` this gives `x * r * (1 - e) ∈ P` for all `r`, so
primeness forces `x ∈ P` or `1 - e ∈ P`; the latter would give `1 ∈ Q`.  Hence `Q ≤ P`.

No Artin–Wedderburn theory is used: the complemented lattice of submodules of `R ⧸ J` suffices
(in place of "a prime semisimple ring is simple"). -/
@[dart_ring_theorem]
theorem T544 [Nontrivial R] : (P63.left R ∨ P63.right R) → ringClassicalKrullDim R = 0 := by
  rintro (h | h)
  · have : IsArtinianRing R := h
    exact ringClassicalKrullDim_eq_zero_of_isArtinianRing R
  · have : IsArtinianRing Rᵐᵒᵖ := h
    rw [← ringClassicalKrullDim_op R]
    exact ringClassicalKrullDim_eq_zero_of_isArtinianRing Rᵐᵒᵖ

end DartLean
