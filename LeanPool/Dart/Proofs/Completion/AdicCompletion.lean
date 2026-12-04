/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Transport of adic completions along a ring isomorphism

Mathlib's `AdicCompletion` is functorial in the *module* argument over a fixed base ring and a
fixed ideal (`AdicCompletion.map`, `AdicCompletion.congr`), but there is no API transporting
`AdicCompletion I A` along a ring isomorphism `e : A ≃+* B` (which must simultaneously move the
ideal `I` to an ideal `J` of `B`).  That is exactly what a `RingProperty.well_defined` obligation
needs for any property phrased in terms of a completion, so it is built here once and shared by
`P119` (analytically normal), `P120` (analytically unramified), `P133` (Grothendieck) and their
consumers. (`P129`, local complete intersection, wraps mathlib PR #46236's numeric
`IsCompleteIntersectionLocalRing` directly, which needs no completion transport of its own.)

The construction is levelwise: `e` induces `A ⧸ Iⁿ ≃+* B ⧸ Jⁿ` compatibly with the transition
maps of the two inverse systems, hence an isomorphism of the limits.  This is a natural candidate
for upstreaming to Mathlib.
-/

@[expose] public section

namespace DartLean



section Congr

variable {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}

/-- For an ideal of a commutative ring, `I ^ n • ⊤ = I ^ n`.  (Mathlib's `AdicCompletion` is
stated with `I ^ n • ⊤` because it is defined for general modules; for `M = A` the two are equal
but not definitionally so.) -/
theorem pow_smul_top_eq_pow (I : Ideal A) (n : ℕ) : (I ^ n • ⊤ : Ideal A) = I ^ n := by
  ext x; simp

/-- The levelwise quotient isomorphism `A ⧸ (I ^ n • ⊤) ≃+* B ⧸ (J ^ n • ⊤)` induced by a ring
isomorphism `e : A ≃+* B` carrying `I` to `J`, in the submodule-flavoured form used by
`AdicCompletion`. -/
def quotPowSmulTopEquiv (e : A ≃+* B) (h : I.map (e : A →+* B) = J) (n : ℕ) :
    (A ⧸ (I ^ n • ⊤ : Ideal A)) ≃+* (B ⧸ (J ^ n • ⊤ : Ideal B)) :=
  Ideal.quotientEquiv _ _ e <| by
    rw [pow_smul_top_eq_pow, pow_smul_top_eq_pow, ← h, Ideal.map_pow]

theorem quotPowSmulTopEquiv_mk (e : A ≃+* B) (h : I.map (e : A →+* B) = J) (n : ℕ) (a : A) :
    quotPowSmulTopEquiv e h n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (e a) := rfl

/-- The levelwise transport commutes with the transition maps of the two inverse systems. -/
theorem transitionMap_quotPowSmulTopEquiv (e : A ≃+* B) (h : I.map (e : A →+* B) = J)
    {m n : ℕ} (hmn : m ≤ n) (x : A ⧸ (I ^ n • ⊤ : Ideal A)) :
    AdicCompletion.transitionMap J B hmn (quotPowSmulTopEquiv e h n x) =
      quotPowSmulTopEquiv e h m (AdicCompletion.transitionMap I A hmn x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Transport an adic completion along a ring isomorphism `e : A ≃+* B` carrying `I` to `J`,
levelwise via `Ideal.quotientEquiv`. -/
def adicCompletionCongr (e : A ≃+* B) (h : I.map (e : A →+* B) = J) :
    AdicCompletion I A ≃+* AdicCompletion J B where
  toFun x := ⟨fun n ↦ quotPowSmulTopEquiv e h n (x.val n), fun {m n} hmn ↦ by
    rw [transitionMap_quotPowSmulTopEquiv e h hmn, x.property hmn]⟩
  invFun y := ⟨fun n ↦ (quotPowSmulTopEquiv e h n).symm (y.val n), fun {m n} hmn ↦
    (quotPowSmulTopEquiv e h m).injective <| by
      rw [← transitionMap_quotPowSmulTopEquiv e h hmn, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply, y.property hmn]⟩
  left_inv x := Subtype.ext <| funext fun n ↦ (quotPowSmulTopEquiv e h n).symm_apply_apply _
  right_inv y := Subtype.ext <| funext fun n ↦ (quotPowSmulTopEquiv e h n).apply_symm_apply _
  map_mul' x y := Subtype.ext <| funext fun n ↦ map_mul (quotPowSmulTopEquiv e h n) _ _
  map_add' x y := Subtype.ext <| funext fun n ↦ map_add (quotPowSmulTopEquiv e h n) _ _

@[simp]
theorem adicCompletionCongr_apply_val (e : A ≃+* B) (h : I.map (e : A →+* B) = J)
    (x : AdicCompletion I A) (n : ℕ) :
    (adicCompletionCongr e h x).val n = quotPowSmulTopEquiv e h n (x.val n) :=
  rfl

/-- The transport is compatible with the canonical maps into the completions. -/
@[simp]
theorem adicCompletionCongr_of (e : A ≃+* B) (h : I.map (e : A →+* B) = J) (a : A) :
    adicCompletionCongr e h (AdicCompletion.of I A a) = AdicCompletion.of J B (e a) :=
  Subtype.ext <| funext fun _ ↦ rfl

/-- The completion of a local ring at its maximal ideal transports along a ring isomorphism. -/
def maximalAdicCompletionCongr [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) :
    AdicCompletion (IsLocalRing.maximalIdeal A) A ≃+*
      AdicCompletion (IsLocalRing.maximalIdeal B) B :=
  adicCompletionCongr e (IsLocalRing.map_ringEquiv_maximalIdeal e)

@[simp]
theorem maximalAdicCompletionCongr_of [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) (a : A) :
    maximalAdicCompletionCongr e (AdicCompletion.of _ A a) = AdicCompletion.of _ B (e a) :=
  adicCompletionCongr_of _ _ a

end Congr

end DartLean
