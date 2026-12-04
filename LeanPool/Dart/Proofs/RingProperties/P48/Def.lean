/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Jacobson.Radical

import TauCeti.RingTheory.Jacobson.MulOpposite

/-! # Database of Ring Theory property 000048 -/

@[expose] public section

namespace DartLean

open MulOpposite

namespace P48

/-- Jacobson-radical membership transfers along a ring isomorphism. -/
theorem mem_jacobson_map {R S : Type u} [Ring R] [Ring S] (φ : R ≃+* S) {x : R}
    (hx : x ∈ Ring.jacobson R) : φ x ∈ Ring.jacobson S := by
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
    (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  rw [← heq]
  exact Ideal.mem_map_of_mem _ hx

end P48

/-- DART `PROP_000048` (`I_0`, a.k.a. *semipotent*): "every right ideal not contained in `J(R)`
contains a nonzero idempotent".

Following this repo's left-handed convention (see `DartLean/RingProperty.lean`),
the predicate is stated for Mathlib's default one-sided ideals, i.e. `Ideal R = Submodule R R`
is the lattice of *left* ideals, and `Ring.jacobson R` is Mathlib's Jacobson radical (the
intersection of the maximal left ideals, packaged as a two-sided ideal).

**DART marks this `symmetric = true`**, and the `symmetric` field below is a real proof. It uses
two ingredients:

* the left/right symmetry of the Jacobson radical,
  `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`;
* the elementary "`e = x * a` idempotent ⟹ `a * e * x = (a * x) ^ 2` idempotent" trick. If
  `e = x * a` is a nonzero idempotent then `f := a * e * x` satisfies `f * f = f` (using
  `x * a = e` and `e * e = e`), lies in `a * R`, and is nonzero because `e = e ^ 3 = x * f * a`.

That is exactly the standard argument that semipotence is left-right symmetric: a left ideal
`I ⊄ J(R)` contains some `a ∉ J(R)`, and it suffices to find a nonzero idempotent in `R * a`
(resp. `a * R`). -/
@[dart_property]
def P48 : SymmetricRingProperty where
  toPred R := ∀ I : Ideal R, ¬ I ≤ Ring.jacobson R → ∃ e ∈ I, IsIdempotentElem e ∧ e ≠ 0
  well_defined {R S} _ _ φ h := by
    intro I hI
    obtain ⟨y, hyI, hyJ⟩ : ∃ y ∈ I, y ∉ Ring.jacobson S := by
      by_contra hc
      push Not at hc
      exact hI hc
    have hcomap : ¬ Ideal.comap (φ : R →+* S) I ≤ Ring.jacobson R := by
      intro hle
      refine hyJ ?_
      have hmem : φ.symm y ∈ Ideal.comap (φ : R →+* S) I :=
        Ideal.mem_comap.mpr (by simpa using hyI)
      simpa using P48.mem_jacobson_map φ (hle hmem)
    obtain ⟨e, heI, hee, he0⟩ := h _ hcomap
    refine ⟨φ e, Ideal.mem_comap.mp heI, ?_, ?_⟩
    · change φ e * φ e = φ e
      rw [← map_mul, hee]
    · simpa using he0
  symmetric {R} _ h := by
    intro I hI
    obtain ⟨y, hyI, hyJ⟩ : ∃ y ∈ I, y ∉ Ring.jacobson Rᵐᵒᵖ := by
      by_contra hc
      push Not at hc
      exact hI hc
    set a : R := unop y with ha
    have hyop : op a = y := rfl
    have haJ : a ∉ Ring.jacobson R :=
      fun hcon => hyJ (hyop ▸ TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hcon)
    -- Find a nonzero idempotent in the left ideal `R * a`.
    obtain ⟨e, hespan, hee, he0⟩ := h (Ideal.span {a}) (by
      intro hle
      exact haJ (hle (Ideal.mem_span_singleton_self a)))
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp hespan
    rw [smul_eq_mul] at hx
    -- `hx : x * a = e`
    refine ⟨op (a * e * x), ?_, ?_, ?_⟩
    · have : op (a * e * x) = (op x * op e) * y := by
        rw [← hyop]; simp [mul_assoc]
      rw [this]
      exact Ideal.mul_mem_left _ _ hyI
    · change op (a * e * x) * op (a * e * x) = op (a * e * x)
      rw [← op_mul]
      congr 1
      calc a * e * x * (a * e * x) = a * e * (x * a) * e * x := by noncomm_ring
        _ = a * e * x := by rw [hx, mul_assoc a e e, hee, mul_assoc a e e, hee]
    · -- `e = e * e * e = x * (a * e * x) * a`, so `a * e * x = 0` would force `e = 0`.
      intro hcon
      refine he0 ?_
      have hz : a * e * x = 0 := by rw [← op_eq_zero_iff]; exact hcon
      have h3 : x * (a * e * x) * a = e := by
        calc x * (a * e * x) * a = (x * a) * e * (x * a) := by noncomm_ring
          _ = e := by rw [hx, mul_assoc e e e, hee, hee]
      rw [hz] at h3
      simpa using h3.symm

end DartLean
