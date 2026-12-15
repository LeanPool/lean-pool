/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000177 -/

@[expose] public section

universe u

namespace DartLean

/-- `PROP_000177`, "semi-Artinian": DART states it as "`R` is right semi-Artinian if every
nonzero quotient of `R_R` contains a minimal submodule."

Rather than passing to the quotient module `R ⧸ N`, this is phrased on the submodule lattice
of `R` directly, using the (order-isomorphic) interval of submodules containing `N`: for every
proper `N` there is an `M` with `N < M` such that `M / N` is minimal in `R / N`, i.e. any `M'`
with `N ≤ M' ≤ M` is either `N` or `M`. "Nonzero quotient" is `N ≠ ⊤`.

Per this project's left-handed convention the submodules of `R_R` are formalized as
Mathlib's `Ideal R` (`= Submodule R R`, the *left*-ideal lattice) rather than flipping to `Rᵐᵒᵖ`;
DART records `symmetric = false`, so this is a plain `RingProperty`. -/
@[dart_property]
def P177 : RingProperty.{u} where
  toPred R := ∀ N : Ideal R, N ≠ ⊤ →
    ∃ M : Ideal R, N ≤ M ∧ M ≠ N ∧ ∀ M' : Ideal R, N ≤ M' → M' ≤ M → M' = N ∨ M' = M
  well_defined {R S} _ _ φ h := by
    intro N hN
    set e := φ.idealComapOrderIso with he
    have htop : e N ≠ ⊤ := by
      intro hc
      exact hN (e.injective (by rw [hc, ← e.map_top]))
    obtain ⟨M, hNM, hMne, hmin⟩ := h (e N) htop
    refine ⟨e.symm M, ?_, ?_, ?_⟩
    · exact e.le_symm_apply.mpr hNM
    · intro hc
      exact hMne (by rw [← hc, e.apply_symm_apply])
    · intro M' hM1 hM2
      have h1 : e N ≤ e M' := e.map_rel_iff.mpr hM1
      have h2 : e M' ≤ M := e.le_symm_apply.mp hM2
      rcases hmin (e M') h1 h2 with hc | hc
      · exact Or.inl (e.injective hc)
      · exact Or.inr (by rw [← hc, e.symm_apply_apply])

section

universe v w

/-- Heterogeneous transfer of `P177`'s predicate (semi-Artinian) along a ring isomorphism. -/
theorem P177.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ N : Ideal R, N ≠ ⊤ →
      ∃ M : Ideal R, N ≤ M ∧ M ≠ N ∧ ∀ M' : Ideal R, N ≤ M' → M' ≤ M → M' = N ∨ M' = M) :
    ∀ N : Ideal S, N ≠ ⊤ →
      ∃ M : Ideal S, N ≤ M ∧ M ≠ N ∧ ∀ M' : Ideal S, N ≤ M' → M' ≤ M → M' = N ∨ M' = M := by
  intro N hN
  set e := φ.idealComapOrderIso with he
  have htop : e N ≠ ⊤ := by
    intro hc
    exact hN (e.injective (by rw [hc, ← e.map_top]))
  obtain ⟨M, hNM, hMne, hmin⟩ := h (e N) htop
  refine ⟨e.symm M, ?_, ?_, ?_⟩
  · exact e.le_symm_apply.mpr hNM
  · intro hc
    exact hMne (by rw [← hc, e.apply_symm_apply])
  · intro M' hM1 hM2
    have h1 : e N ≤ e M' := e.map_rel_iff.mpr hM1
    have h2 : e M' ≤ M := e.le_symm_apply.mp hM2
    rcases hmin (e M') h1 h2 with hc | hc
    · exact Or.inl (e.injective hc)
    · exact Or.inr (by rw [← hc, e.symm_apply_apply])

/-- `P177` is invariant under `ULift`. -/
theorem P177.ulift_iff : RingPropertyULifts.{v, w} P177 P177 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P177.of_ringEquiv ULift.ringEquiv h, fun h => P177.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
