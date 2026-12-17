/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicLaurentSyndrome
public import LeanPool.NoisyCubicShell.U1.FaceTicketNativeLow

/-! # Cubic Laurent Fill Box -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

theorem cubicAxis_add (i : CubicPrime) (p q : Site) :
    axisCoordinate i (p + q) = axisCoordinate i p + axisCoordinate i q := by cases i <;> rfl

theorem cubicAxis_neg (i : CubicPrime) (p : Site) :
    axisCoordinate i (-p) = -axisCoordinate i p := by cases i <;> rfl

theorem cubicAxis_exponent (i : CubicPrime) (a : CubicPrime →₀ ℕ) :
    axisCoordinate i (cubicExponent a) = (a i : ℤ) := by cases i <;> rfl

/-- Coordinatewise physical bounding box of a finite signed Laurent support. -/
def cubicSupportBox (A : CubicLaurent) (lo hi : Site) : Prop :=
  ∀ p ∈ A.coeff.support,
    ∀ i, axisCoordinate i lo ≤ axisCoordinate i p ∧ axisCoordinate i p ≤ axisCoordinate i hi

theorem cubicLaurentEmbed_support (P : CubicPoly) :
    (cubicLaurentEmbed P).coeff.support = P.support.image cubicExponent :=
  by
  let e : (CubicPrime →₀ ℕ) ↪ Site := ⟨cubicExponent, cubicExponent_injective⟩
  change (Finsupp.mapDomain e P.coeff).support = P.support.image cubicExponent
  rw [Finsupp.support_mapDomain_embedding]
  exact Finset.map_eq_image _ _

theorem cubicShift_support_exact (a : Site) (A : CubicLaurent) :
    (cubicShift a * A).coeff.support = A.coeff.support.image (a + ·) :=
  AddMonoidAlgebra.support_coeff_single_mul_eq_image A (fun y => by simp) (.all a)

theorem cubicLaurent_box_shift_into_polynomial (A : CubicLaurent) (lo hi : Site)
    (hA : cubicSupportBox A lo hi) :
    ∃ P : CubicPoly, cubicLaurentEmbed P = cubicShift (-lo) * A :=
  by
  let P :=
    AddMonoidAlgebra.comapDomain cubicExponent cubicExponent_injective (cubicShift (-lo) * A)
  refine ⟨P, AddMonoidAlgebra.mapDomain_comapDomain ?_ cubicExponent_injective⟩
  intro p hp
  rw [cubicShift_support_exact] at hp
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  have he (i : CubicPrime) : 0 ≤ axisCoordinate i (-lo + q) :=
    by
    rw [cubicAxis_add, cubicAxis_neg]
    linarith only [(hA q hq i).1]
  exact cubicExponent_of_nonnegative _ ⟨he .x, he .y, he .z⟩

theorem cubicLaurentEmbed_shift_degree (A : CubicLaurent) (lo hi : Site)
    (hA : cubicSupportBox A lo hi) (P : CubicPoly)
    (hP : cubicLaurentEmbed P = cubicShift (-lo) * A) (i : CubicPrime) :
    P.degreeOf i ≤ (axisCoordinate i hi - axisCoordinate i lo).toNat :=
  by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro n hn
  have hm : cubicExponent n ∈ (cubicLaurentEmbed P).coeff.support :=
    by
    rw [cubicLaurentEmbed_support]
    exact mem_image_of_mem _ hn
  rw [hP, cubicShift_support_exact] at hm
  obtain ⟨q, hq, he⟩ := mem_image.mp hm
  have h' := congrArg (axisCoordinate i) he
  rw [cubicAxis_add, cubicAxis_neg, cubicAxis_exponent] at h'
  have := (hA q hq i).2
  omega

/-- The actual unique finite filling stays in the common coordinate box of the
compatible component's two syndrome supports. This makes the native shape bound
available without enlarging a fill by any auxiliary reconstruction radius. -/
theorem cubicLaurent_filling_in_box (A B q : CubicLaurent) (lo hi : Site)
    (hbox : ∀ i, axisCoordinate i lo ≤ axisCoordinate i hi) (hA : cubicSupportBox A lo hi)
    (hB : cubicSupportBox B lo hi) (hq₁ : A = cubicLaurentF * q)
    (hq₂ : B = cubicLaurentG * q) : cubicSupportBox q lo hi := by
  classical
  have hAB : cubicLaurentG * A = cubicLaurentF * B := by rw [hq₁, hq₂]; ring
  obtain ⟨P, hP⟩ := cubicLaurent_box_shift_into_polynomial A lo hi hA
  obtain ⟨Q, hQ⟩ := cubicLaurent_box_shift_into_polynomial B lo hi hB
  have he : cubicLaurentG * (cubicShift (-lo) * A) = cubicLaurentF * (cubicShift (-lo) * B) :=
    by
    simp only [mul_left_comm cubicLaurentG (cubicShift (-lo)),
      mul_left_comm cubicLaurentF (cubicShift (-lo)), hAB]
  rw [← hP, ← hQ] at he
  simp only [cubicLaurentF, cubicLaurentG, ← map_mul] at he
  obtain ⟨v, ⟨hv₁, hv₂⟩, _⟩ :=
    cubicSyndrome_polynomial_unique_filling P Q (cubicLaurentEmbed_injective he)
  have hv : cubicLaurentEmbed v = cubicShift (-lo) * q :=
    by
    apply cubicLaurentF_mul_inj
    change cubicLaurentF * cubicLaurentEmbed v = cubicLaurentF * (cubicShift (-lo) * q)
    rw [← mul_left_comm (cubicShift (-lo)), ← hq₁, ← hP, hv₁, map_mul]
    rfl
  intro p hp i
  have hmem := mem_image_of_mem ((-lo) + ·) hp
  rw [← cubicShift_support_exact, ← hv, cubicLaurentEmbed_support] at hmem
  obtain ⟨m, hm, hmp⟩ := mem_image.mp hmem
  have hcoord := congrArg (axisCoordinate i) hmp
  rw [cubicAxis_add, cubicAxis_neg, cubicAxis_exponent] at hcoord
  have hval : (m i : ℤ) ≤ ((axisCoordinate i hi - axisCoordinate i lo).toNat : ℤ) :=
    by
    have hV : v ≠ 0 := by intro h; simp [h] at hm
    have hdeg := cubicLaurentEmbed_shift_degree A lo hi hA P hP i
    rw [hv₁, MvPolynomial.degreeOf_mul_eq cubicF_prime.ne_zero hV] at hdeg
    have hM := MvPolynomial.monomial_le_degreeOf i hm
    exact_mod_cast (hM.trans ((Nat.le_add_left _ _).trans hdeg))
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hbox i))] at hval
  omega

end
end U1.Chi
