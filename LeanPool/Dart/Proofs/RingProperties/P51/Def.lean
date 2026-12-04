/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Star.Free

/-! # Database of Ring Theory property 000051 -/

@[expose] public section

namespace DartLean

open MulOpposite

namespace P51

/-- `ℤ⟨x₁,…,xₙ⟩`, the free associative unital `ℤ`-algebra on `n` indeterminates, realized as
the monoid algebra of the free monoid on `Fin n` over `ℤ`.  Its `MonoidAlgebra.coeff` is
literally "the coefficient of the word `w`". -/
abbrev FreeIntAlgebra (n : ℕ) := MonoidAlgebra ℤ (FreeMonoid (Fin n))

/-- Evaluation `P ↦ P (r₁, …, rₙ)` of a noncommutative integer polynomial at a tuple of ring
elements, as the `ℤ`-algebra map induced by `xᵢ ↦ rᵢ`. -/
noncomputable def evalPI {n : ℕ} {R : Type*} [Ring R] (r : Fin n → R) :
    FreeIntAlgebra n →ₐ[ℤ] R :=
  MonoidAlgebra.lift ℤ R (FreeMonoid (Fin n)) (FreeMonoid.lift r)

theorem evalPI_apply {n : ℕ} {R : Type*} [Ring R] (r : Fin n → R) (P : FreeIntAlgebra n) :
    evalPI r P = P.coeff.sum fun w c => c • FreeMonoid.lift r w :=
  MonoidAlgebra.lift_apply _ _

/-- Evaluation commutes with a ring hom applied to the tuple. -/
theorem evalPI_map {n : ℕ} {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (r : Fin n → R) (P : FreeIntAlgebra n) :
    φ (evalPI r P) = evalPI (fun i => φ (r i)) P := by
  have hlift : ∀ w : FreeMonoid (Fin n),
      φ (FreeMonoid.lift r w) = FreeMonoid.lift (fun i => φ (r i)) w := by
    have : ((φ : R →+* S) : R →* S).comp (FreeMonoid.lift r)
        = FreeMonoid.lift (fun i => φ (r i)) := FreeMonoid.hom_eq fun _ => rfl
    exact fun w => congrArg (fun f => (f : FreeMonoid (Fin n) →* S) w) this
  simp only [evalPI_apply, map_finsuppSum, map_zsmul, hlift]

/-- Reversing a word turns evaluation in `R` into evaluation in `Rᵐᵒᵖ`. -/
theorem freeMonoid_lift_reverse_op {n : ℕ} {R : Type*} [Ring R] (s : Fin n → R)
    (w : FreeMonoid (Fin n)) :
    FreeMonoid.lift (fun i => op (s i)) (star w) = op (FreeMonoid.lift s w) := by
  simp only [FreeMonoid.lift_apply, MulOpposite.op_list_prod, List.map_map,
    show FreeMonoid.toList (star w) = (FreeMonoid.toList w).reverse from rfl,
    List.map_reverse]
  rfl

theorem freeMonoid_reverse_injective {n : ℕ} :
    Function.Injective (star : FreeMonoid (Fin n) → FreeMonoid (Fin n)) :=
  star_involutive.injective

/-- The reversal `P ↦ Pᵒᵖ` of a noncommutative polynomial: reverse every word, keeping its
coefficient. -/
noncomputable def revPI {n : ℕ} (P : FreeIntAlgebra n) : FreeIntAlgebra n :=
  .ofCoeff (P.coeff.mapDomain star)

theorem coeff_revPI {n : ℕ} (P : FreeIntAlgebra n) (w : FreeMonoid (Fin n)) :
    (revPI P).coeff (star w) = P.coeff w :=
  Finsupp.mapDomain_apply_of_injective freeMonoid_reverse_injective _ _

theorem evalPI_revPI {n : ℕ} {R : Type*} [Ring R] (s : Fin n → R) (P : FreeIntAlgebra n) :
    evalPI (fun i => op (s i)) (revPI P) = op (evalPI s P) := by
  rw [evalPI_apply, evalPI_apply]
  change (P.coeff.mapDomain star).sum _ = _
  rw [Finsupp.sum_mapDomain_index_inj freeMonoid_reverse_injective]
  rw [show op (P.coeff.sum fun w c => c • FreeMonoid.lift s w)
      = MulOpposite.opAddEquiv (P.coeff.sum fun w c => c • FreeMonoid.lift s w) from rfl,
    map_finsuppSum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [freeMonoid_lift_reverse_op]
  exact (map_zsmul MulOpposite.opAddEquiv _ _).symm

end P51

open P51

/-- `PROP_000051`: `R` satisfies a polynomial identity (`R` is a PI-ring).  There is a
noncommutative integer polynomial `P ∈ ℤ⟨x₁,…,xₙ⟩` having at least one coefficient equal to `1`
**at a word of maximal length in its support** ("monic", McConnell–Robson §13.1.2), which vanishes
under every substitution of `n` elements of `R`.

**Why "monic".** DART's prose only asks for *some* coefficient `1`. The two readings define the
same class of rings. Given such an identity `P`, substituting `xᵢ ↦ k • xᵢ` for `k = 0, …, deg P`
and inverting the Vandermonde matrix over `ℤ` shows that `Δ • P_d` is an identity for each
homogeneous part `P_d` (`Δ ≠ 0` the Vandermonde determinant). So `R ⧸ T`, `T = {t | Δ • t = 0}`,
satisfies the homogeneous part through the coefficient-`1` word, which is monic. `T` is a finite
product of `p`-primary ideals `T_p` of bounded exponent, each PI: `P` mod `p` yields a monic
identity of `T_p ⧸ p T_p`, and `p T_p` is nilpotent (McConnell–Robson 13.1.7). An extension of a
PI ideal by a PI quotient is PI (multilinearize both identities and compose). We use the monic
form because it is the literature's (McConnell–Robson, *Noncommutative Noetherian Rings*,
13.1.2/13.1.6) and is what multilinearization (13.1.9) consumes.

Symmetry: if `P` is an identity for `R` then the word-reversal `revPI P` — which has the same
multiset of coefficients (so the same maximal length, and still a coefficient `1` there) — is an
identity for `Rᵐᵒᵖ`. -/
@[dart_property]
def P51 : SymmetricRingProperty where
  toPred R := ∃ (n : ℕ) (P : FreeIntAlgebra n),
    (∃ w, P.coeff w = 1 ∧ ∀ v ∈ P.coeff.support, v.toList.length ≤ w.toList.length) ∧
    ∀ r : Fin n → R, evalPI r P = 0
  well_defined {R S} _ _ φ h := by
    obtain ⟨n, P, hc, hid⟩ := h
    refine ⟨n, P, hc, fun r => ?_⟩
    have := congrArg φ (hid fun i => φ.symm (r i))
    rw [evalPI_map φ, map_zero] at this
    simpa using this
  symmetric {R} _ h := by
    obtain ⟨n, P, ⟨w, hw, hmax⟩, hid⟩ := h
    refine ⟨n, revPI P, ⟨star w, by rw [coeff_revPI, hw], fun v hv => ?_⟩,
      fun r => ?_⟩
    · classical
      have hv2 : v ∈ P.coeff.support.image star := by
        rwa [← Finsupp.mapDomain_support_of_injective freeMonoid_reverse_injective]
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv2
      change v'.toList.reverse.length ≤ w.toList.reverse.length
      rw [List.length_reverse, List.length_reverse]
      exact hmax v' hv'
    · have : r = fun i => op ((r i).unop) := rfl
      rw [this, evalPI_revPI, hid, op_zero]

namespace P51
section SanityCheck
open MonoidAlgebra in
example {R : Type*} [Ring R] (r : Fin 2 → R) :
    evalPI r (single (FreeMonoid.of 0 * FreeMonoid.of 1) (1 : ℤ)) = r 0 * r 1 := by
  simp [evalPI, MonoidAlgebra.lift_single, FreeMonoid.lift_apply]

open MonoidAlgebra in
example {R : Type*} [Ring R] (r : Fin 2 → R) :
    evalPI r (single (FreeMonoid.of 0 * FreeMonoid.of 1) (1 : ℤ)
      - single (FreeMonoid.of 1 * FreeMonoid.of 0) (1 : ℤ)) = r 0 * r 1 - r 1 * r 0 := by
  simp [evalPI, MonoidAlgebra.lift_single, FreeMonoid.lift_apply]

theorem words_ne :
    (FreeMonoid.of 1 * FreeMonoid.of 0 : FreeMonoid (Fin 2)) ≠ FreeMonoid.of 0 * FreeMonoid.of 1 :=
  fun h => absurd (congrArg (fun l => (FreeMonoid.toList l).head?) h) (by decide)

open MonoidAlgebra in
example : ((single (FreeMonoid.of 0 * FreeMonoid.of 1) (1 : ℤ)
    - single (FreeMonoid.of 1 * FreeMonoid.of 0) (1 : ℤ) : FreeIntAlgebra 2)).coeff
      (FreeMonoid.of 0 * FreeMonoid.of 1) = 1 := by
  simp [MonoidAlgebra.coeff_single, words_ne]
end SanityCheck

/-- Relabeling the letters of a word does not change its length. -/
theorem length_map {α β : Type*} (f : α → β) (x : FreeMonoid α) :
    (FreeMonoid.map f x).toList.length = x.toList.length := by
  rw [FreeMonoid.toList_map, List.length_map]

open MonoidAlgebra in
/-- The commutator polynomial `x₀x₁ - x₁x₀` is **monic** in the sense of `P51`: its support is
contained in `{x₀x₁, x₁x₀}` and both of those words have length `2`, so the coefficient-`1` word
`x₀x₁` has maximal length. -/
theorem commutator_monic :
    ∀ v ∈ ((single (FreeMonoid.of 0 * FreeMonoid.of 1) (1 : ℤ)
        - single (FreeMonoid.of 1 * FreeMonoid.of 0) (1 : ℤ) : FreeIntAlgebra 2)).coeff.support,
      v.toList.length ≤ (FreeMonoid.of 0 * FreeMonoid.of 1 : FreeMonoid (Fin 2)).toList.length := by
  intro v hv
  rw [Finsupp.mem_support_iff] at hv
  by_cases h1 : v = FreeMonoid.of 0 * FreeMonoid.of 1
  · subst h1; exact le_rfl
  by_cases h2 : v = FreeMonoid.of 1 * FreeMonoid.of 0
  · subst h2; simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  · exact absurd (by simp [Ne.symm h1, Ne.symm h2]) hv

end P51

section

universe v w

open P51

/-- The `P51.well_defined` argument, restated heterogeneously so it can be applied with
`φ := ULift.ringEquiv` or its `.symm`. `evalPI_map` is already universe-heterogeneous, so this
is a verbatim copy. -/
theorem P51.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∃ (n : ℕ) (P : FreeIntAlgebra n),
      (∃ w, P.coeff w = 1 ∧ ∀ v ∈ P.coeff.support, v.toList.length ≤ w.toList.length) ∧
      ∀ r : Fin n → R, evalPI r P = 0) :
    ∃ (n : ℕ) (P : FreeIntAlgebra n),
      (∃ w, P.coeff w = 1 ∧ ∀ v ∈ P.coeff.support, v.toList.length ≤ w.toList.length) ∧
      ∀ r : Fin n → S, evalPI r P = 0 := by
  obtain ⟨n, P, hc, hid⟩ := h
  refine ⟨n, P, hc, fun r => ?_⟩
  have := congrArg φ (hid fun i => φ.symm (r i))
  rw [evalPI_map φ, map_zero] at this
  simpa using this

/-- `P51` (PI ring) is invariant under `ULift`. -/
theorem P51.ulift_iff : RingPropertyULifts.{v, w} P51 P51 := fun {R : Type v} [Ring R] =>
  ⟨P51.transfer ULift.ringEquiv, P51.transfer ULift.ringEquiv.symm⟩

end

end DartLean
