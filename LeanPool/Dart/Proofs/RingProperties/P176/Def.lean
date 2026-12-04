/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000176 -/

@[expose] public section

universe u

namespace DartLean

/-- `PROP_000176`, "semi-Noetherian": DART states it as "`R` is right semi-Noetherian if every
nonzero submodule of `R_R` has a maximal submodule."

A maximal submodule of `N` is an `M < N` maximal among the proper submodules of `N`, spelled out
directly as `M ≤ N`, `M ≠ N`, and: any `M'` with `M ≤ M' ≤ N` is either `M` or `N`.

Per this project's left-handed convention the submodules of `R_R` are formalized as
Mathlib's `Ideal R` (`= Submodule R R`, the *left*-ideal lattice) rather than flipping to `Rᵐᵒᵖ`;
DART records `symmetric = false`, so this is a plain `RingProperty`. -/
@[dart_property]
def P176 : RingProperty.{u} where
  toPred R := ∀ N : Ideal R, N ≠ ⊥ →
    ∃ M : Ideal R, M ≤ N ∧ M ≠ N ∧ ∀ M' : Ideal R, M ≤ M' → M' ≤ N → M' = M ∨ M' = N
  well_defined {R S} _ _ φ h := by
    intro N hN
    set e := φ.idealComapOrderIso with he
    have hbot : e N ≠ ⊥ := by
      intro hc
      exact hN (e.injective (by rw [hc, ← e.map_bot]))
    obtain ⟨M, hMN, hMne, hmax⟩ := h (e N) hbot
    refine ⟨e.symm M, ?_, ?_, ?_⟩
    · exact e.symm_apply_le.mpr hMN
    · intro hc
      exact hMne (by rw [← hc, e.apply_symm_apply])
    · intro M' hM1 hM2
      have h1 : M ≤ e M' := e.symm_apply_le.mp hM1
      have h2 : e M' ≤ e N := e.map_rel_iff.mpr hM2
      rcases hmax (e M') h1 h2 with hc | hc
      · exact Or.inl (by rw [← hc, e.symm_apply_apply])
      · exact Or.inr (e.injective hc)

section

universe v w

/-- Heterogeneous transfer of `P176`'s predicate (semi-Noetherian) along a ring isomorphism. -/
theorem P176.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ N : Ideal R, N ≠ ⊥ →
      ∃ M : Ideal R, M ≤ N ∧ M ≠ N ∧ ∀ M' : Ideal R, M ≤ M' → M' ≤ N → M' = M ∨ M' = N) :
    ∀ N : Ideal S, N ≠ ⊥ →
      ∃ M : Ideal S, M ≤ N ∧ M ≠ N ∧ ∀ M' : Ideal S, M ≤ M' → M' ≤ N → M' = M ∨ M' = N := by
  intro N hN
  set e := φ.idealComapOrderIso with he
  have hbot : e N ≠ ⊥ := by
    intro hc
    exact hN (e.injective (by rw [hc, ← e.map_bot]))
  obtain ⟨M, hMN, hMne, hmax⟩ := h (e N) hbot
  refine ⟨e.symm M, ?_, ?_, ?_⟩
  · exact e.symm_apply_le.mpr hMN
  · intro hc
    exact hMne (by rw [← hc, e.apply_symm_apply])
  · intro M' hM1 hM2
    have h1 : M ≤ e M' := e.symm_apply_le.mp hM1
    have h2 : e M' ≤ e N := e.map_rel_iff.mpr hM2
    rcases hmax (e M') h1 h2 with hc | hc
    · exact Or.inl (by rw [← hc, e.symm_apply_apply])
    · exact Or.inr (e.injective hc)

/-- `P176` is invariant under `ULift`. -/
theorem P176.ulift_iff : RingPropertyULifts.{v, w} P176 P176 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P176.of_ringEquiv ULift.ringEquiv h, fun h => P176.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
