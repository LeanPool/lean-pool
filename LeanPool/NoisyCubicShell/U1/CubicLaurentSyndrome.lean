/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSyndromePolynomial
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Support

/-! # Cubic Laurent Syndrome -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

/-- Finite Laurent configurations in globally reflected coordinates, where the two
original reflected check symbols carry positive offsets. -/
abbrev CubicLaurent :=
  AddMonoidAlgebra F₂ Site

/-- Embed ordinary finite exponents into the signed lattice. -/
def cubicExponent : (CubicPrime →₀ ℕ) →+ Site
    where
  toFun v := (v .x, v .y, v .z)
  map_zero' := by simp
  map_add' a b := by simp

theorem cubicExponent_injective : Function.Injective cubicExponent :=
  by
  intro a b h
  ext i
  cases i
  · have hx : (a .x : ℤ) = (b .x : ℤ) := congrArg (fun x : Site => x.1) h
    exact_mod_cast hx
  · have hx : (a .y : ℤ) = (b .y : ℤ) := congrArg (fun x : Site => x.2.1) h
    exact_mod_cast hx
  · have hx : (a .z : ℤ) = (b .z : ℤ) := congrArg (fun x : Site => x.2.2) h
    exact_mod_cast hx

theorem cubicExponent_of_nonnegative (p : Site) (h : 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) :
    p ∈ Set.range cubicExponent :=
  by
  let v : CubicPrime →₀ ℕ :=
    Finsupp.single .x p.1.toNat + Finsupp.single .y p.2.1.toNat +
      Finsupp.single .z p.2.2.toNat
  refine ⟨v, ?_⟩
  simp [cubicExponent, v, h.1, h.2.1, h.2.2]

/-- Exact ring embedding of ordinary polynomial coordinates into original
signed finite configurations. -/
def cubicLaurentEmbed : CubicPoly →+* CubicLaurent :=
  AddMonoidAlgebra.mapDomainRingHom F₂ cubicExponent

theorem cubicLaurentEmbed_injective : Function.Injective cubicLaurentEmbed :=
  AddMonoidAlgebra.mapDomain_injective cubicExponent_injective

/-- Integer monomial shifts are units on finite Laurent configurations. -/
def cubicShift (a : Site) : CubicLaurent :=
  AddMonoidAlgebra.single a 1

theorem cubicShift_cancel (a : Site) : cubicShift (-a) * cubicShift a = 1 := by
  simp [cubicShift, AddMonoidAlgebra.one_def]

/-- Both original Laurent check symbols, after reflecting all site coordinates. -/
def cubicLaurentF : CubicLaurent :=
  cubicLaurentEmbed cubicF
/-- The second cubic compatibility symbol in the signed-exponent Laurent algebra. -/
def cubicLaurentG : CubicLaurent :=
  cubicLaurentEmbed cubicG

theorem cubicLaurent_symbols :
    cubicLaurentF = 1 + cubicShift (1, 0, 0) + cubicShift (0, 1, 0) ∧
      cubicLaurentG = 1 + cubicShift (1, 1, 0) + cubicShift (0, 0, 1) :=
  by
  have hx : cubicLaurentEmbed (MvPolynomial.X .x) = cubicShift (1, 0, 0) := by
    simp [cubicLaurentEmbed, MvPolynomial.X, MvPolynomial.monomial, cubicExponent, cubicShift]
  have hy : cubicLaurentEmbed (MvPolynomial.X .y) = cubicShift (0, 1, 0) := by
    simp [cubicLaurentEmbed, MvPolynomial.X, MvPolynomial.monomial, cubicExponent, cubicShift]
  have hz : cubicLaurentEmbed (MvPolynomial.X .z) = cubicShift (0, 0, 1) := by
    simp [cubicLaurentEmbed, MvPolynomial.X, MvPolynomial.monomial, cubicExponent, cubicShift]
  simp only [cubicLaurentF, cubicLaurentG, cubicF, cubicG, map_add, map_mul, map_one, hx, hy,
    hz]
  simp [cubicShift]

/-- One common monomial shift sends the supports of both input components into
the ordinary polynomial octant, without losing any Laurent coefficients. -/
theorem cubicLaurent_clear_pair (A B : CubicLaurent) :
    ∃ a : Site,
      ∃ P Q : CubicPoly,
        cubicLaurentEmbed P = cubicShift a * A ∧ cubicLaurentEmbed Q = cubicShift a * B :=
  by
  classical
  let S := A.coeff.support ∪ B.coeff.support
  let a := groundClear S
  have has (T : CubicLaurent) (hT : T.coeff.support ⊆ S) :
    ↑(cubicShift a * T).coeff.support ⊆ Set.range cubicExponent :=
    by
    intro p hp
    have hIm := AddMonoidAlgebra.support_coeff_single_mul_subset T 1 a
    obtain ⟨q, hq, hpq⟩ := mem_image.mp (hIm hp)
    have hb := groundClear_nonneg S q (hT hq)
    have h : 0 ≤ (a + q).1 ∧ 0 ≤ (a + q).2.1 ∧ 0 ≤ (a + q).2.2 := by
      simpa [a, add_comm] using hb
    exact hpq ▸ cubicExponent_of_nonnegative _ h
  let P :=
    AddMonoidAlgebra.comapDomain cubicExponent cubicExponent_injective (cubicShift a * A)
  let Q :=
    AddMonoidAlgebra.comapDomain cubicExponent cubicExponent_injective (cubicShift a * B)
  refine ⟨a, P, Q, ?_, ?_⟩
  · exact
      AddMonoidAlgebra.mapDomain_comapDomain (has A subset_union_left) cubicExponent_injective
  · exact
      AddMonoidAlgebra.mapDomain_comapDomain (has B subset_union_right)
        cubicExponent_injective

theorem cubicLaurent_mul_shift_inj (a : Site) :
    Function.Injective (fun q : CubicLaurent => cubicShift a * q) :=
  by
  intro x y h
  have hh := congrArg (fun q => cubicShift (-a) * q) h
  simpa only [← mul_assoc, cubicShift_cancel, one_mul] using hh

theorem cubicLaurentF_mul_inj :
    Function.Injective (fun q : CubicLaurent => cubicLaurentF * q) :=
  by
  intro q q' h
  obtain ⟨a, P, Q, hP, hQ⟩ := cubicLaurent_clear_pair q q'
  apply cubicLaurent_mul_shift_inj a
  have he : cubicLaurentF * (cubicShift a * q) = cubicLaurentF * (cubicShift a * q') := by
    simp only [mul_left_comm cubicLaurentF (cubicShift a), h]
  rw [← hP, ← hQ] at he
  simp only [cubicLaurentF, ← map_mul] at he
  have he' : cubicF * P = cubicF * Q := cubicLaurentEmbed_injective he
  have hEq : P = Q := mul_left_cancel₀ cubicF_prime.ne_zero he'
  exact (hP.symm.trans (congrArg cubicLaurentEmbed hEq)).trans hQ

/-- Actual Laurent compatibility gives a unique finite filling. No assumptions
about the radius, size, or shape of the finite support are needed here. -/
theorem cubicLaurent_unique_filling (A B : CubicLaurent)
    (h : cubicLaurentG * A = cubicLaurentF * B) :
    ∃! q : CubicLaurent, A = cubicLaurentF * q ∧ B = cubicLaurentG * q :=
  by
  obtain ⟨a, P, Q, hP, hQ⟩ := cubicLaurent_clear_pair A B
  have he : cubicLaurentG * (cubicShift a * A) = cubicLaurentF * (cubicShift a * B) := by
    simp only [mul_left_comm cubicLaurentG (cubicShift a),
      mul_left_comm cubicLaurentF (cubicShift a), h]
  rw [← hP, ← hQ] at he
  simp only [cubicLaurentF, cubicLaurentG, ← map_mul] at he
  obtain ⟨v, ⟨hv₁, hv₂⟩, _⟩ :=
    cubicSyndrome_polynomial_unique_filling P Q (cubicLaurentEmbed_injective he)
  have hP' : cubicShift a * A = cubicLaurentF * cubicLaurentEmbed v :=
    by
    rw [← hP, hv₁, map_mul]
    rfl
  have hQ' : cubicShift a * B = cubicLaurentG * cubicLaurentEmbed v :=
    by
    rw [← hQ, hv₂, map_mul]
    rfl
  refine ⟨cubicShift (-a) * cubicLaurentEmbed v, ⟨?_, ?_⟩, ?_⟩
  · apply cubicLaurent_mul_shift_inj a
    change
      cubicShift a * A =
        cubicShift a * (cubicLaurentF * (cubicShift (-a) * cubicLaurentEmbed v))
    rw [hP']
    rw [show
        cubicShift a * (cubicLaurentF * (cubicShift (-a) * cubicLaurentEmbed v)) =
          cubicLaurentF * ((cubicShift (-a) * cubicShift a) * cubicLaurentEmbed v)
        by ring]
    rw [cubicShift_cancel, one_mul]
  · apply cubicLaurent_mul_shift_inj a
    change
      cubicShift a * B =
        cubicShift a * (cubicLaurentG * (cubicShift (-a) * cubicLaurentEmbed v))
    rw [hQ']
    rw [show
        cubicShift a * (cubicLaurentG * (cubicShift (-a) * cubicLaurentEmbed v)) =
          cubicLaurentG * ((cubicShift (-a) * cubicShift a) * cubicLaurentEmbed v)
        by ring]
    rw [cubicShift_cancel, one_mul]
  · intro q hq
    apply cubicLaurentF_mul_inj
    change cubicLaurentF * q = cubicLaurentF * (cubicShift (-a) * cubicLaurentEmbed v)
    rw [← hq.1]
    have h' := hP'
    apply cubicLaurent_mul_shift_inj a
    change
      cubicShift a * A =
        cubicShift a * (cubicLaurentF * (cubicShift (-a) * cubicLaurentEmbed v))
    rw [h']
    rw [show
        cubicShift a * (cubicLaurentF * (cubicShift (-a) * cubicLaurentEmbed v)) =
          cubicLaurentF * ((cubicShift (-a) * cubicShift a) * cubicLaurentEmbed v)
        by ring]
    rw [cubicShift_cancel, one_mul]

end
end U1.Chi
