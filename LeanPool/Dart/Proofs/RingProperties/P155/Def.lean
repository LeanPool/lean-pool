/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Polynomial.Opposites
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # Database of Ring Theory property 000155 -/

@[expose] public section

namespace DartLean

open Polynomial MulOpposite

/-- DART's `PROP_000155`, "Armendariz": whenever `(∑ aᵢxⁱ)(∑ bⱼxʲ) = 0` in `R[X]`, every
product `aᵢbⱼ` of coefficients vanishes.

Stated directly over `Polynomial R`, which Mathlib defines for any `[Ring R]` (commutativity
is not needed for the convolution product), matching DART's `commutative_only: false`.

DART flags `symmetric = true`, and that is genuine here: `Polynomial.opRingEquiv` gives
`R[X]ᵐᵒᵖ ≃+* Rᵐᵒᵖ[X]` coefficientwise, so a vanishing product in `Rᵐᵒᵖ[X]` is a vanishing
product in `R[X]` with the two factors swapped, and the conclusion `aᵢbⱼ = 0` swaps with it. -/
@[dart_property]
def P155 : SymmetricRingProperty where
  toPred R := ∀ f g : Polynomial R, f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j = 0
  well_defined {R S} _ _ φ h := by
    intro f g hfg i j
    have hmap : f.map (φ.symm : S →+* R) * g.map (φ.symm : S →+* R) = 0 := by
      rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
    have := h _ _ hmap i j
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at this
    have := congrArg φ this
    simpa using this
  symmetric {R} _ h := by
    intro F G hFG i j
    obtain ⟨f, rfl⟩ : ∃ f : Polynomial R, Polynomial.opRingEquiv R (op f) = F :=
      ⟨((Polynomial.opRingEquiv R).symm F).unop, by simp⟩
    obtain ⟨g, rfl⟩ : ∃ g : Polynomial R, Polynomial.opRingEquiv R (op g) = G :=
      ⟨((Polynomial.opRingEquiv R).symm G).unop, by simp⟩
    have hFc : ∀ n, (Polynomial.opRingEquiv R (op f)).coeff n = op (f.coeff n) := by
      intro n; simp
    have hGc : ∀ n, (Polynomial.opRingEquiv R (op g)).coeff n = op (g.coeff n) := by
      intro n; simp
    have hgf : g * f = 0 := by
      have h0 : (op f : (Polynomial R)ᵐᵒᵖ) * op g = 0 := by
        apply (Polynomial.opRingEquiv R).injective
        rw [map_mul, hFG, map_zero]
      rw [← op_mul] at h0
      exact op_injective (by simpa using h0)
    have := h g f hgf j i
    rw [hFc i, hGc j, ← op_mul, this, op_zero]

section

universe v w

/-- Heterogeneous transfer of `P155`'s predicate (Armendariz) along a ring isomorphism. -/
theorem P155.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ f g : Polynomial R, f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j = 0) :
    ∀ f g : Polynomial S, f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j = 0 := by
  intro f g hfg i j
  have hmap : f.map (φ.symm : S →+* R) * g.map (φ.symm : S →+* R) = 0 := by
    rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  have := h _ _ hmap i j
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at this
  have := congrArg φ this
  simpa using this

/-- `P155` is invariant under `ULift`. -/
theorem P155.ulift_iff : RingPropertyULifts.{v, w} P155 P155 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P155.of_ringEquiv ULift.ringEquiv h, fun h => P155.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
