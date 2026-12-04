/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Jacobson.Ideal

/-! # Database of Ring Theory property 000097 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000097` ("T-nilpotent radical"): the Jacobson radical is T-nilpotent.

DART's definition: *"Has right T-nilpotent Jacobson radical. Recall a nonempty subset `S` of `R`
is right T-nilpotent if, for every sequence `{rᵢ | i ∈ ℕ} ⊆ S`, there exists an `n` such that
`rₙ rₙ₋₁ ⋯ r₀ = 0`. (The sequence of products is reversed for left T-nilpotent.)"*

Per this repo's left-handed convention we formalize the **left** T-nilpotent version, i.e. per
DART's parenthetical the products are taken in *index order*: for every sequence `f : ℕ → R` with
`f i ∈ Ring.jacobson R` for all `i`, there is an `n` with `f 0 * f 1 * ⋯ * f n = 0`. This is
spelled `(List.ofFn (fun i : Fin (n + 1) => f i)).prod`, since `List.ofFn` produces the entries in
index order `0, 1, …, n` and `List.prod` multiplies left-to-right.

`Ring.jacobson R` is Mathlib's Jacobson radical (the intersection of the maximal *left* ideals,
packaged as a two-sided ideal), as used in `P20`/`P21`/`P24`.

The predicate is stated directly here.

**DART marks this `symmetric = false`**, so this is a plain `RingProperty`: left and right
T-nilpotence of the radical genuinely differ (they are the two sides of the Bass "left/right
perfect" dichotomy), so consumers must go through `P97.left` / `P97.right`.

Invariance under a ring isomorphism `φ : R ≃+* S` is elementary: pull a sequence in
`Ring.jacobson S` back along `φ.symm` (using `Ideal.map_jacobson_of_surjective` at `I = ⊥` to see
that `φ.symm` carries the radical of `S` into the radical of `R`), apply the hypothesis, and push
the resulting vanishing product forward with `map_list_prod`. -/
@[dart_property]
def P97 : RingProperty where
  toPred R := ∀ f : ℕ → R, (∀ i, f i ∈ Ring.jacobson R) →
    ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0
  well_defined {R S} _ _ φ h := by
    intro g hg
    -- `φ.symm` maps the Jacobson radical of `S` into that of `R`.
    have heq : Ideal.map (φ.symm : S →+* R) (Ring.jacobson S) = Ring.jacobson R := by
      have := Ideal.map_jacobson_of_surjective (f := (φ.symm : S →+* R)) φ.symm.surjective
        (I := ⊥) (by simp)
      simpa [Ideal.jacobson_bot] using this
    have hf : ∀ i, φ.symm (g i) ∈ Ring.jacobson R := by
      intro i
      rw [← heq]
      exact Ideal.mem_map_of_mem _ (hg i)
    obtain ⟨n, hn⟩ := h (fun i => φ.symm (g i)) hf
    refine ⟨n, ?_⟩
    have := congrArg (φ : R →+* S) hn
    rwa [map_list_prod, map_zero, List.map_ofFn, Function.comp_def,
      show (fun i : Fin (n + 1) => (φ : R →+* S) (φ.symm (g i))) = fun i : Fin (n + 1) => g i from
        funext fun i => by simp] at this

section

universe v w

theorem P97_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P97 : RingProperty).left R) : (P97 : RingProperty).left S := by
  intro g hg
  have heq : Ideal.map (φ.symm : S →+* R) (Ring.jacobson S) = Ring.jacobson R := by
    have := Ideal.map_jacobson_of_surjective (f := (φ.symm : S →+* R)) φ.symm.surjective
      (I := ⊥) (by simp)
    simpa [Ideal.jacobson_bot] using this
  have hf : ∀ i, φ.symm (g i) ∈ Ring.jacobson R := by
    intro i
    rw [← heq]
    exact Ideal.mem_map_of_mem _ (hg i)
  obtain ⟨n, hn⟩ := h (fun i => φ.symm (g i)) hf
  refine ⟨n, ?_⟩
  have := congrArg (φ : R →+* S) hn
  rwa [map_list_prod, map_zero, List.map_ofFn, Function.comp_def,
    show (fun i : Fin (n + 1) => (φ : R →+* S) (φ.symm (g i))) = fun i : Fin (n + 1) => g i from
      funext fun i => by simp] at this

/-- `P97` ("T-nilpotent radical") is invariant under `ULift`. -/
theorem P97.ulift_iff : RingPropertyULifts.{v, w} P97 P97 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P97_transfer ULift.ringEquiv h, fun h => P97_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
