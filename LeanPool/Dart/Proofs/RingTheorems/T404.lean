/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P112.Def
public import LeanPool.Dart.Proofs.RingProperties.P153.Def
public import LeanPool.Dart.Proofs.Valuation.Prufer

/-! # Database of Ring Theory logic entry 000404 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000404`: *"ring is almost Dedekind domain `===>` ring is Prufer domain."*

Both properties carry DART side code `0` and are `SymmetricRingProperty`s, so no sidedness is
involved.

`P153` supplies the commutativity witness and `IsDomain`, which is exactly what `P112`'s first
conjunct needs, and then splits into two cases:

* `R` is a field — every ideal is `⊥` or `⊤`, both projective;
* every localization at a maximal ideal is a DVR — hence a `ValuationRing`, and
  `projective_of_fg_of_localization_valuationRing` (in `DartLean/Slop/Valuation/Prufer.lean`)
    turns that
  into projectivity of every finitely generated ideal.

`IsDomain` already excludes the zero ring on both sides. -/
@[dart_ring_theorem]
theorem T404 : P153 R → P112 R := by
  dsimp [P153, P112]
  rintro ⟨hcomm, hdom, hcase⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, hdom, fun I hI ↦ ?_⟩
  rcases hcase with hfield | hloc
  · -- a field: `I` is `⊥` or `⊤`
    rcases eq_or_ne I ⊥ with rfl | hI0
    · infer_instance
    · obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
      obtain ⟨y, hy⟩ := hfield.mul_inv_cancel hx0
      obtain rfl : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hxI (isUnit_iff_exists_inv.mpr ⟨y, hy⟩)
      exact Module.Projective.of_equiv' (Submodule.topEquiv (R := R) (M := R)).symm
  · -- locally a DVR, hence locally a valuation ring
    refine projective_of_fg_of_localization_valuationRing (fun 𝔪 hm ↦ ?_) I hI
    have := hm.isPrime
    have : IsDomain (Localization.AtPrime 𝔪) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔪.primeCompl_le_nonZeroDivisors
    have := hloc 𝔪 hm
    infer_instance

end DartLean
