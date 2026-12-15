/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Order.Ring.Ordering.Extension
public import TauCeti.Algebra.Order.Ring.Ordering.Map
public import TauCeti.FieldTheory.RealClosure.Basic

/-!
# Orderings of commutative rings

* `Subsemiring.IsPreordering.exists_le_isOrdering_of_commRing`: every preordering of a commutative
  ring lies in an ordering (TauCeti proves this for fields,
  `Subsemiring.IsPreordering.exists_le_isOrdering`).
* `Subsemiring.IsPreordering.exists_isRealClosed_ringHom`, the abstract Positivstellensatz: a
  preordering `T` of a commutative ring `A` has a ring homomorphism from `A` to a real closed
  ordered field that is nonnegative on `T`.

**Proof.** A maximal preordering `P` is an ordering: if `a ∉ P` and `b ∉ P`, adjoining either
gives `-1`, `-1 = s + a t` and `-1 = s' + b t'` with `s, t, s', t' ∈ P`, so
`-1 = s + s' + s s' + (-(a b)) t t'`, which lies in `P` when `-(a b) ∈ P`. For the homomorphism, an
ordering `Q ⊇ T` has a prime support `𝔭`; the image of `Q` in `A ⧸ 𝔭` is an ordering of support
zero, the quotients `a / d²` of its elements form a preordering of the fraction field, which
TauCeti orders, and TauCeti's real closure of that ordered field receives `A`.
-/

@[expose] public section

universe u

namespace Subsemiring.IsPreordering

variable {R : Type*} [CommRing R] {P : Subsemiring R}

/-- A preordering that is maximal among preorderings is an ordering. -/
theorem isOrdering_of_maximal (hP : P.IsPreordering)
    (hmax : ∀ Q : Subsemiring R, Q.IsPreordering → P ≤ Q → Q ≤ P) : P.IsOrdering := by
  have hneg : ∀ c ∉ P, -1 ∈ hP.adjoin c := fun c hc ↦ by
    by_contra h
    exact hc (hmax _ ⟨fun hx ↦ hP.le_adjoin c (hP.mem_of_isSquare hx), h⟩ (hP.le_adjoin c)
      (hP.self_mem_adjoin c))
  refine hP.isOrdering_iff.2 fun a b hab ↦ ?_
  by_contra! h
  obtain ⟨s, hs, t, ht, e⟩ := (hP.mem_adjoin a _).1 (hneg a h.1)
  obtain ⟨s', hs', t', ht', e'⟩ := (hP.mem_adjoin b _).1 (hneg b h.2)
  refine hP.neg_one_notMem ?_
  have : (-1 : R) = s + s' + s * s' + -(a * b) * (t * t') := by
    linear_combination (1 + s') * e - (a * t) * e'
  rw [this]
  exact P.add_mem (P.add_mem (P.add_mem hs hs') (P.mul_mem hs hs'))
    (P.mul_mem hab (P.mul_mem ht ht'))

/-- Every preordering of a commutative ring lies in an ordering. -/
theorem exists_le_isOrdering_of_commRing (hP : P.IsPreordering) :
    ∃ Q : Subsemiring R, P ≤ Q ∧ Q.IsOrdering := by
  obtain ⟨Q, hPQ, hQ, hmax⟩ := zorn_le_nonempty₀ {Q : Subsemiring R | Q.IsPreordering}
    (fun c hpre hc y hy ↦ by
      have : Nonempty c := ⟨⟨y, hy⟩⟩
      exact ⟨⨆ P : c, P.val, .iSup (fun P : c ↦ hpre P.property) hc.directed,
        fun z hz ↦ le_iSup (fun P : c ↦ P.val) ⟨z, hz⟩⟩) P hP
  exact ⟨Q, hPQ, hQ.isOrdering_of_maximal fun Q' hQ' hle ↦ hmax hQ' hle⟩

end Subsemiring.IsPreordering

/-! ### A ring homomorphism into a real closed field -/

namespace Subsemiring.IsPreordering

section FractionCone

variable {D : Type*} [CommRing D] [IsDomain D] {Q : Subsemiring D} (K : Type*) [Field K]
  [Algebra D K] [IsFractionRing D K]

/-- The quotients `a / d²`, for `a` in a preordering `Q` of a domain `D` and `d ≠ 0`, in a
fraction field `K` of `D`. -/
def fractionCone (hQ : Q.IsPreordering) : Subsemiring K where
  carrier := {z | ∃ a ∈ Q, ∃ d : D, d ≠ 0 ∧ z = algebraMap D K a / algebraMap D K d ^ 2}
  zero_mem' := ⟨0, Q.zero_mem, 1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, Q.one_mem, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, d, hd, rfl⟩ ⟨a', ha', d', hd', rfl⟩
    have h₁ : algebraMap D K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective D K)).2 hd
    have h₂ : algebraMap D K d' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective D K)).2 hd'
    refine ⟨a * d' ^ 2 + a' * d ^ 2, Q.add_mem (Q.mul_mem ha (hQ.pow_two_mem d'))
      (Q.mul_mem ha' (hQ.pow_two_mem d)), d * d', mul_ne_zero hd hd', ?_⟩
    simp only [map_add, map_mul, map_pow]
    field_simp
  mul_mem' := by
    rintro _ _ ⟨a, ha, d, hd, rfl⟩ ⟨a', ha', d', hd', rfl⟩
    refine ⟨a * a', Q.mul_mem ha ha', d * d', mul_ne_zero hd hd', ?_⟩
    simp only [map_mul]
    ring

/-- The quotients `a / d²` form a preordering when `Q` has zero support. -/
theorem isPreordering_fractionCone (hQ : Q.IsPreordering)
    (hsupp : ∀ x ∈ Q, -x ∈ Q → x = 0) : (fractionCone K hQ).IsPreordering where
  mem_of_isSquare := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := D) w
    exact ⟨u * u, hQ.mul_self_mem u, v, nonZeroDivisors.ne_zero hv, by rw [map_mul]; ring⟩
  neg_one_notMem := by
    rintro ⟨a, ha, d, hd, e⟩
    have h₁ : algebraMap D K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective D K)).2 hd
    have : a = -d ^ 2 := IsFractionRing.injective D K (by
      rw [map_neg, map_pow]
      field_simp at e
      linear_combination -e)
    exact pow_ne_zero 2 hd (hsupp _ (hQ.pow_two_mem d) (by rwa [← this]))

end FractionCone

/-- **The abstract Positivstellensatz.** For a preordering `T` of a commutative ring `A`, there is
a ring homomorphism from `A` to a real closed ordered field that is nonnegative on `T`. -/
theorem exists_isRealClosed_ringHom {A : Type u} [CommRing A] {T : Subsemiring A}
    (hT : T.IsPreordering) :
    ∃ (R : Type u) (_ : Field R) (_ : LinearOrder R), IsStrictOrderedRing R ∧ IsRealClosed R ∧
      ∃ ψ : A →+* R, ∀ x ∈ T, 0 ≤ ψ x := by
  classical
  obtain ⟨Q, hTQ, hQ⟩ := hT.exists_le_isOrdering_of_commRing
  let p := Q.supportIdeal hQ.isSpanning
  have : p.IsPrime := hQ.isPrime_supportIdeal
  let π := Ideal.Quotient.mk p
  have hker : (RingHom.ker π : Set A) ⊆ Q := fun x hx ↦ by
    rw [SetLike.mem_coe, Ideal.mk_ker] at hx
    exact ((Subsemiring.mem_supportIdeal _).1 hx).1
  have hQ' := hQ.map Ideal.Quotient.mk_surjective hker
  have hsupp : ∀ x ∈ Q.map π, -x ∈ Q.map π → x = 0 := by
    intro x hx hx'
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Subsemiring.mem_map_iff_mem_of_ker_subset hker] at hx
    rw [← map_neg, Subsemiring.mem_map_iff_mem_of_ker_subset hker] at hx'
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((Subsemiring.mem_supportIdeal _).2 ⟨hx, hx'⟩)
  let K := FractionRing (A ⧸ p)
  have hC := isPreordering_fractionCone K hQ'.isPreordering hsupp
  obtain ⟨o, hso, hnn⟩ := hC.exists_linearOrder
  let := o
  obtain ⟨R, fR, oR, hR, hRc, ι, hι, -⟩ := TauCeti.RealClosure.exists_realClosure K
  let := fR
  let := oR
  refine ⟨R, fR, oR, hR, hRc, ι.comp ((algebraMap (A ⧸ p) K).comp π), fun x hx ↦ ?_⟩
  have h0 : 0 ≤ algebraMap (A ⧸ p) K (π x) :=
    hnn _ ⟨π x, Subsemiring.mem_map.2 ⟨x, hTQ hx, rfl⟩, 1, one_ne_zero, by simp⟩
  simpa using hι.monotone h0

end Subsemiring.IsPreordering
