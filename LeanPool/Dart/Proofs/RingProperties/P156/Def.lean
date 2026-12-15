/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Database of Ring Theory property 000156 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000156` ("McCoy"). Following Nielsen, *Semi-commutativity and the McCoy
condition*, J. Algebra 298 (2006) 134–141:

> `R` is **right McCoy** when `f(x) g(x) = 0` over `R[x]`, with `f(x), g(x) ≠ 0`, implies there
> exists a nonzero `r ∈ R` with `f(x) r = 0`. We define **left McCoy** rings similarly.

So the left-handed condition — the one this repo's `.left` slot must carry — is: `f * g = 0`
with both nonzero implies `C r * g = 0` for some nonzero `r`, i.e. the *coefficients of `g`*
admit a common nonzero **left** annihilator.

The **right** McCoy sentence is `f * C r = 0`; see `T570`/`T418` for the downstream
statements. DART records
this property as `symmetric: false`, so `.left`/`.right` are tracked separately. -/
@[dart_property]
def P156 : RingProperty where
  toPred R := ∀ f g : Polynomial R, f ≠ 0 → g ≠ 0 → f * g = 0 →
    ∃ r : R, r ≠ 0 ∧ Polynomial.C r * g = 0
  well_defined {R S} _ _ φ h := by
    intro f g hf hg hfg
    set Φ := Polynomial.mapEquiv (φ.symm : S ≃+* R) with hΦ
    have hF : Φ f ≠ 0 := fun hc => hf (by simpa using congrArg Φ.symm hc)
    have hG : Φ g ≠ 0 := fun hc => hg (by simpa using congrArg Φ.symm hc)
    have hFG : Φ f * Φ g = 0 := by rw [← map_mul, hfg, map_zero]
    obtain ⟨r, hr, hgr⟩ := h (Φ f) (Φ g) hF hG hFG
    refine ⟨φ r, fun hc => hr (by simpa using congrArg φ.symm hc), ?_⟩
    apply Φ.injective
    rw [map_zero, map_mul]
    have : Φ (Polynomial.C (φ r)) = Polynomial.C r := by
      simp [hΦ, Polynomial.mapEquiv, Polynomial.map_C]
    rw [this, hgr]

section

universe v w

/-- Heterogeneous transfer of `P156`'s predicate (left McCoy) along a ring isomorphism. -/
theorem P156.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ f g : Polynomial R, f ≠ 0 → g ≠ 0 → f * g = 0 →
      ∃ r : R, r ≠ 0 ∧ Polynomial.C r * g = 0) :
    ∀ f g : Polynomial S, f ≠ 0 → g ≠ 0 → f * g = 0 →
      ∃ r : S, r ≠ 0 ∧ Polynomial.C r * g = 0 := by
  intro f g hf hg hfg
  set Φ := Polynomial.mapEquiv (φ.symm : S ≃+* R) with hΦ
  have hF : Φ f ≠ 0 := fun hc => hf (by simpa using congrArg Φ.symm hc)
  have hG : Φ g ≠ 0 := fun hc => hg (by simpa using congrArg Φ.symm hc)
  have hFG : Φ f * Φ g = 0 := by rw [← map_mul, hfg, map_zero]
  obtain ⟨r, hr, hgr⟩ := h (Φ f) (Φ g) hF hG hFG
  refine ⟨φ r, fun hc => hr (by simpa using congrArg φ.symm hc), ?_⟩
  apply Φ.injective
  rw [map_zero, map_mul]
  have : Φ (Polynomial.C (φ r)) = Polynomial.C r := by
    simp [hΦ, Polynomial.mapEquiv, Polynomial.map_C]
  rw [this, hgr]

/-- `P156` is invariant under `ULift`. -/
theorem P156.ulift_iff : RingPropertyULifts.{v, w} P156 P156 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P156.of_ringEquiv ULift.ringEquiv h, fun h => P156.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
