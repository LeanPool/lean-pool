/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualDiagonalBracket
public import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# C143: actual univariate occupation polynomials and the SAME finite Recipe

All operators act on the accepted unrestricted MvPolynomial (Option V) ℂ.
The root exponent is arbitrary. Interiors may be empty or singletons; repeated
calibration weights are allowed. Constant polynomials contribute card V times
their constant, including D_0 = card V • 1. No occupation cutoff is imposed.

Only diagonal triangular inversion and the installed finite Stirling identity
are used. Final joins derive their uniform collective input from the actual
normalizer; equal actual moment data give ONE literal Recipe for the same f.
Actual factorial Pair conjugates the coefficient polynomial. Both Access
orientations follow from the accepted finite Recipe/tag theorem, without an
associative-product closure premise on the generated Lie span.

Finite selectors, sectors, shells, hopping witnesses, physical jets, primitive
syntax, optimized response bounds, and global identification remain separate.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualOccupation

open scoped BigOperators ComplexConjugate
open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualOddMoments
open AbPhLean.C143ActualCommonNormalizer
open AbPhLean.C143ActualPurePowers
open AbPhLean.C143ActualDiagonalBracket

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-! A finite sum in the existing syntax, with no new scientific constructor. -/

/-- Recipe for the sum of the first `n` terms of a family. -/
def finiteSumRecipe (S : ℕ → Recipe) : ℕ → Recipe
  | 0 => .smul 0 .one
  | n + 1 => .add (finiteSumRecipe S n) (S n)

theorem finiteSumRecipe_eval (G : SimpleGraph (Option V)) (J U : ℂ)
    (S : ℕ → Recipe) (n : ℕ) :
    Recipe.eval G J U (finiteSumRecipe S n) =
      ∑ k ∈ Finset.range n, Recipe.eval G J U (S k) := by
  induction n with
  | zero => simp [finiteSumRecipe, Recipe.eval]
  | succ n ih =>
    change Recipe.eval G J U (finiteSumRecipe S n) + Recipe.eval G J U (S n) = _
    rw [ih, Finset.sum_range_succ]

/-- Every inverse in the triangle has a strictly positive natural denominator. -/
theorem successor_square_pos (d : ℕ) : 0 < (d + 1) ^ 2 :=
  pow_pos (Nat.succ_pos d) 2

theorem successor_square_ne_zero (d : ℕ) :
    (((d + 1 : ℕ) : ℂ) ^ 2) ≠ 0 := by
  have hd : ((d + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  exact pow_ne_zero 2 hd

/-- Solve the accepted actual triangle; the k=0 constant is not discarded. -/
theorem diagonal_reconstruct (d : ℕ) :
    ((((d + 1 : ℕ) : ℂ) ^ 2)⁻¹) •
      (comm (A (V := V) (d + 1)) (APlus (d + 1)) -
        ∑ k ∈ Finset.range d, (alpha (d + 1) k : ℂ) • D k) = D d := by
  rw [collective_diagonal_bracket_succ, add_sub_cancel_left,
    inv_smul_smul₀ (successor_square_ne_zero d)]

/-- Finite triangular syntax. The bounded guard only supplies the strong-recursion proof. -/
def diagonalRecipe (n : ℕ) (U : ℝ) (R : Recipe) : ℕ → Recipe :=
  Nat.strongRec fun d previous => match d with
  | 0 => .smul (n : ℂ) .one
  | e + 1 => .smul ((((e + 2 : ℕ) : ℂ) ^ 2)⁻¹)
      (.add (commRecipe (purePowerRecipe U R (e + 1))
        (reverseRecipe (purePowerRecipe U R (e + 1))))
        (.smul (-1) (finiteSumRecipe (fun k =>
          if hk : k < e + 1 then .smul (alpha (e + 2) k : ℂ) (previous k hk)
          else .smul 0 .one) (e + 1))))

theorem diagonalRecipe_zero (n : ℕ) (U : ℝ) (R : Recipe) :
    diagonalRecipe n U R 0 = .smul (n : ℂ) .one := by
  rw [diagonalRecipe, Nat.strongRec_eq]

/-- Every lower degree is evaluated before the nonzero top coefficient is divided out. -/
theorem diagonalRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (d : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (diagonalRecipe (Fintype.card V) U R d) = D d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      rw [diagonalRecipe_zero]
      change (Fintype.card V : ℂ) • (1 : Op V) = D 0
      exact D_zero.symm
    | succ e =>
      rw [diagonalRecipe, Nat.strongRec_eq]
      change ((((e + 2 : ℕ) : ℂ) ^ 2)⁻¹) •
        (Recipe.eval G (J : ℂ) (U : ℂ)
          (commRecipe (purePowerRecipe U R (e + 1))
            (reverseRecipe (purePowerRecipe U R (e + 1)))) +
          (-1 : ℂ) • Recipe.eval G (J : ℂ) (U : ℂ)
            (finiteSumRecipe (fun k => if hk : k < e + 1 then
              .smul (alpha (e + 2) k : ℂ)
                (diagonalRecipe (Fintype.card V) U R k)
              else .smul 0 .one) (e + 1))) = D (e + 1)
      rw [eval_commRecipe, purePowerRecipe_eval G J U hU R hR,
        purePowerRecipe_reverse_eval G J U hU R hR, finiteSumRecipe_eval]
      have hlower :
          (∑ k ∈ Finset.range (e + 1), Recipe.eval G (J : ℂ) (U : ℂ)
            (if hk : k < e + 1 then .smul (alpha (e + 2) k : ℂ)
              (diagonalRecipe (Fintype.card V) U R k) else .smul 0 .one)) =
          ∑ k ∈ Finset.range (e + 1), (alpha (e + 2) k : ℂ) • D k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hke : k < e + 1 := Finset.mem_range.mp hk
        rw [dite_eq_left hke]
        change (alpha (e + 2) k : ℂ) • Recipe.eval G (J : ℂ) (U : ℂ)
          (diagonalRecipe (Fintype.card V) U R k) = _
        rw [ih k hke]
      rw [hlower]
      have hnegative :
          (-1 : ℂ) • (∑ k ∈ Finset.range (e + 1),
            (alpha (e + 2) k : ℂ) • D (V := V) k) =
          -(∑ k ∈ Finset.range (e + 1), (alpha (e + 2) k : ℂ) • D (V := V) k) := by
        module
      rw [hnegative, ← sub_eq_add_neg]
      exact diagonal_reconstruct (e + 1)

theorem diagonalRecipe_reverse_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) (d : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (diagonalRecipe (Fintype.card V) U R d)) = D d :=
  reverse_eval_of_pair G J U _ (diagonalRecipe_eval G J U hU R hR d) (pair_D d)

/-! Literal number action, then the finite scalar Stirling identity. -/

/-- Interior number operator, with creation applied after annihilation. -/
def siteNumber (i : V) : Op V := siteC i * siteA i

/-- Sum of the `d`th powers of the interior number operators. -/
def numberPower (d : ℕ) : Op V := ∑ i : V, siteNumber i ^ d

omit [Fintype V] in
theorem siteNumber_monomial (i : V) (m : Option V →₀ ℕ) (z : ℂ) :
    siteNumber i (MvPolynomial.monomial m z) =
      (m (some i) : ℂ) • MvPolynomial.monomial m z := by
  simpa only [siteDiagonal, siteNumber, pow_one, Nat.descFactorial_one] using
    siteDiagonal_monomial i 1 m z

omit [Fintype V] in
theorem siteNumber_pow_monomial (i : V) (d : ℕ) (m : Option V →₀ ℕ) (z : ℂ) :
    (siteNumber i ^ d) (MvPolynomial.monomial m z) =
      (m (some i) : ℂ) ^ d • MvPolynomial.monomial m z := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, siteNumber_monomial,
      smul_smul, ← pow_succ]

theorem numberPower_zero :
    numberPower (V := V) 0 = (Fintype.card V : ℂ) • (1 : Op V) := by
  simp [numberPower, Nat.cast_smul_eq_nsmul]

theorem numberPower_monomial (d : ℕ) (m : Option V →₀ ℕ) (z : ℂ) :
    numberPower d (MvPolynomial.monomial m z) =
      (∑ i : V, (m (some i) : ℂ) ^ d) • MvPolynomial.monomial m z := by
  simp only [numberPower, LinearMap.sum_apply, siteNumber_pow_monomial,
    Finset.sum_smul]

theorem scalar_stirling (m d : ℕ) :
    (m : ℂ) ^ d = ∑ k ∈ Finset.range (d + 1),
      (Nat.stirlingSecond d k : ℂ) * (m.descFactorial k : ℂ) := by
  exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m d

/-- The collective power is a sum of individual powers, not a power of the collective. -/
theorem numberPower_eq_diagonal (d : ℕ) :
    numberPower (V := V) d = ∑ k ∈ Finset.range (d + 1),
      (Nat.stirlingSecond d k : ℂ) • D k := by
  apply LinearMap.ext
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial m z =>
    have hs : (∑ i : V, (m (some i) : ℂ) ^ d) =
        ∑ k ∈ Finset.range (d + 1), (Nat.stirlingSecond d k : ℂ) *
          (∑ i : V, ((m (some i)).descFactorial k : ℂ)) := by
      simp_rw [scalar_stirling]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    simpa only [numberPower_monomial, LinearMap.sum_apply, LinearMap.smul_apply,
      D_monomial, smul_smul, ← Finset.sum_smul] using
      congrArg (fun t : ℂ => t • MvPolynomial.monomial m z) hs
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Express the number-power sum using the Stirling expansion in falling powers. -/
def numberPowerRecipe (n : ℕ) (U : ℝ) (R : Recipe) (d : ℕ) : Recipe :=
  finiteSumRecipe (fun k => .smul (Nat.stirlingSecond d k : ℂ)
    (diagonalRecipe n U R k)) (d + 1)

theorem numberPowerRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) (d : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (numberPowerRecipe (Fintype.card V) U R d) = numberPower d := by
  rw [numberPowerRecipe, finiteSumRecipe_eval, numberPower_eq_diagonal]
  apply Finset.sum_congr rfl
  intro k _
  change (Nat.stirlingSecond d k : ℂ) • Recipe.eval G (J : ℂ) (U : ℂ)
    (diagonalRecipe (Fintype.card V) U R k) = _
  rw [diagonalRecipe_eval G J U hU R hR]

/-! Finite univariate polynomial action and the actual factorial partner. -/

/-- Literal finite-coefficient occupation sum on the full polynomial core. -/
def occupation (f : Polynomial ℂ) : Op V :=
  ∑ i : V, ∑ d ∈ Finset.range (f.natDegree + 1), f.coeff d • siteNumber i ^ d

theorem occupation_eq_numberPower (f : Polynomial ℂ) :
    occupation (V := V) f = ∑ d ∈ Finset.range (f.natDegree + 1),
      f.coeff d • numberPower d := by
  rw [occupation, Finset.sum_comm]
  simp only [numberPower, Finset.smul_sum]

/-- The arbitrary root occupation is untouched; every interior occupation is evaluated. -/
theorem occupation_monomial (f : Polynomial ℂ) (m : Option V →₀ ℕ) (z : ℂ) :
    occupation f (MvPolynomial.monomial m z) =
      (∑ i : V, f.eval (m (some i) : ℂ)) • MvPolynomial.monomial m z := by
  simp only [occupation, LinearMap.sum_apply, LinearMap.smul_apply,
    siteNumber_pow_monomial, smul_smul, ← Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (Polynomial.eval_eq_sum_range (m (some i) : ℂ)).symm

theorem occupation_C (z : ℂ) :
    occupation (V := V) (Polynomial.C z) = z • ((Fintype.card V : ℂ) • (1 : Op V)) := by
  rw [occupation_eq_numberPower]
  simp [numberPower_zero]

theorem occupation_empty [IsEmpty V] (f : Polynomial ℂ) :
    occupation (V := V) f = 0 := by simp [occupation]

/-- Coefficientwise conjugation, without assigning an adjoint to all endomorphisms. -/
def conjugatePolynomial (f : Polynomial ℂ) : Polynomial ℂ := f.map (starRingEnd ℂ)

theorem conjugatePolynomial_coeff (f : Polynomial ℂ) (d : ℕ) :
    (conjugatePolynomial f).coeff d = conj (f.coeff d) :=
  Polynomial.coeff_map _ _

theorem conjugatePolynomial_natDegree (f : Polynomial ℂ) :
    (conjugatePolynomial f).natDegree = f.natDegree :=
  Polynomial.natDegree_map_eq_of_injective
    (show Function.Injective (starRingEnd ℂ) from star_injective) f

theorem pair_siteNumber (i : V) : Pair (siteNumber i) (siteNumber i) :=
  pair_mul (pair_create_annihilate (some i)) (pair_annihilate_create (some i))

theorem pair_occupation (f : Polynomial ℂ) :
    Pair (occupation (V := V) f) (occupation (conjugatePolynomial f)) := by
  unfold occupation
  rw [conjugatePolynomial_natDegree]
  apply pair_sum Finset.univ
  intro i _
  apply pair_sum (Finset.range (f.natDegree + 1))
  intro d _
  rw [conjugatePolynomial_coeff]
  exact pair_smul (f.coeff d) (pair_pow (pair_siteNumber i) d)

theorem conjugatePolynomial_eq_of_coeff (f : Polynomial ℂ)
    (hf : ∀ d, conj (f.coeff d) = f.coeff d) : conjugatePolynomial f = f := by
  ext d
  exact (conjugatePolynomial_coeff f d).trans (hf d)

theorem conjugatePolynomial_map_real (f : Polynomial ℝ) :
    conjugatePolynomial (f.map Complex.ofRealHom) = f.map Complex.ofRealHom := by
  apply conjugatePolynomial_eq_of_coeff
  intro d
  simp only [Polynomial.coeff_map, Complex.ofRealHom_eq_coe, Complex.conj_ofReal]

theorem conjugatePolynomial_map_rat (f : Polynomial ℚ) :
    conjugatePolynomial (f.map (Rat.castHom ℂ)) = f.map (Rat.castHom ℂ) := by
  apply conjugatePolynomial_eq_of_coeff
  intro d
  simp only [Polynomial.coeff_map, Rat.coe_castHom, map_ratCast]

theorem pair_occupation_self_of_coeff (f : Polynomial ℂ)
    (hf : ∀ d, conj (f.coeff d) = f.coeff d) :
    Pair (occupation (V := V) f) (occupation f) := by
  simpa only [conjugatePolynomial_eq_of_coeff f hf] using pair_occupation (V := V) f

theorem pair_occupation_real (f : Polynomial ℝ) :
    Pair (occupation (V := V) (f.map Complex.ofRealHom))
      (occupation (f.map Complex.ofRealHom)) := by
  simpa only [conjugatePolynomial_map_real] using
    pair_occupation (V := V) (f.map Complex.ofRealHom)

theorem pair_occupation_rat (f : Polynomial ℚ) :
    Pair (occupation (V := V) (f.map (Rat.castHom ℂ)))
      (occupation (f.map (Rat.castHom ℂ))) := by
  simpa only [conjugatePolynomial_map_rat] using
    pair_occupation (V := V) (f.map (Rat.castHom ℂ))

/-! The SAME finite coefficient transformer, followed by actual scientific joins. -/

/-- Recipe for the sum of a polynomial of the number operator over interior sites. -/
def occupationRecipe (n : ℕ) (U : ℝ) (R : Recipe) (f : Polynomial ℂ) : Recipe :=
  finiteSumRecipe (fun d => .smul (f.coeff d) (numberPowerRecipe n U R d))
    (f.natDegree + 1)

theorem occupationRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (f : Polynomial ℂ) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (occupationRecipe (Fintype.card V) U R f) = occupation f := by
  rw [occupationRecipe, finiteSumRecipe_eval, occupation_eq_numberPower]
  apply Finset.sum_congr rfl
  intro d _
  change f.coeff d • Recipe.eval G (J : ℂ) (U : ℂ)
    (numberPowerRecipe (Fintype.card V) U R d) = _
  rw [numberPowerRecipe_eval G J U hU R hR]

theorem occupationRecipe_reverse_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (f : Polynomial ℂ) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (occupationRecipe (Fintype.card V) U R f)) =
      occupation (conjugatePolynomial f) :=
  reverse_eval_of_pair G J U _ (occupationRecipe_eval G J U hU R hR f)
    (pair_occupation f)

/-- Only this auxiliary interface accepts an exhibited collective; final joins discharge it. -/
theorem occupation_paired_access_of_collective (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (f : Polynomial ℂ) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (occupationRecipe (Fintype.card V) U R f) = occupation f ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (occupationRecipe (Fintype.card V) U R f)) =
      occupation (conjugatePolynomial f) ∧
    Pair (occupation (V := V) f) (occupation (conjugatePolynomial f)) ∧
    Access G (J : ℂ) (U : ℂ) (occupation f) ∧
    Access G (J : ℂ) (U : ℂ) (occupation (conjugatePolynomial f)) := by
  have he := occupationRecipe_eval G J U hU R hR f
  have hr := occupationRecipe_reverse_eval G J U hU R hR f
  have ha := paired_recipe_accessibility G J U hJ hU
    (occupationRecipe (Fintype.card V) U R f)
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

/-- The actual accepted uniform collective theorem supplies R, with no desired premise. -/
theorem actual_uniform_occupation_paired_access (G : SimpleGraph (Option V))
    (hG : G.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (f : Polynomial ℂ) :
    let R := collectiveRecipe (Fintype.card V) J U (actualNormalizer G)
    Recipe.eval G (J : ℂ) (U : ℂ)
      (occupationRecipe (Fintype.card V) U R f) = occupation f ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (occupationRecipe (Fintype.card V) U R f)) =
      occupation (conjugatePolynomial f) ∧
    Pair (occupation (V := V) f) (occupation (conjugatePolynomial f)) ∧
    Access G (J : ℂ) (U : ℂ) (occupation f) ∧
    Access G (J : ℂ) (U : ℂ) (occupation (conjugatePolynomial f)) := by
  dsimp only
  exact occupation_paired_access_of_collective G J U hJ hU _
    (actual_uniform_collective_recipe G hG J U hJ hU).1 f

/-- Equal actual moments supply one common R; the SAME f gives the SAME literal Recipe. -/
theorem actual_equal_moments_common_occupation_recipe (G G' : SimpleGraph (Option V))
    (hG : G.Connected) (hG' : G'.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (hdata : actualMomentData G = actualMomentData G') (f : Polynomial ℂ) :
    ∃ RO : Recipe,
      RO = occupationRecipe (Fintype.card V) U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)) f ∧
      RO = occupationRecipe (Fintype.card V) U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G')) f ∧
      (Recipe.eval G (J : ℂ) (U : ℂ) RO = occupation f ∧
       Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RO) =
         occupation (conjugatePolynomial f) ∧
       Pair (occupation (V := V) f) (occupation (conjugatePolynomial f)) ∧
       Access G (J : ℂ) (U : ℂ) (occupation f) ∧
       Access G (J : ℂ) (U : ℂ) (occupation (conjugatePolynomial f))) ∧
      (Recipe.eval G' (J : ℂ) (U : ℂ) RO = occupation f ∧
       Recipe.eval G' (J : ℂ) (U : ℂ) (reverseRecipe RO) =
         occupation (conjugatePolynomial f) ∧
       Pair (occupation (V := V) f) (occupation (conjugatePolynomial f)) ∧
       Access G' (J : ℂ) (U : ℂ) (occupation f) ∧
       Access G' (J : ℂ) (U : ℂ) (occupation (conjugatePolynomial f))) := by
  obtain ⟨R, hR, hR', he, he'⟩ :=
    actual_equal_moments_common_collective_recipe G G' hG hG' J U hJ hU hdata
  exact ⟨occupationRecipe (Fintype.card V) U R f,
    congrArg (fun S => occupationRecipe (Fintype.card V) U S f) hR,
    congrArg (fun S => occupationRecipe (Fintype.card V) U S f) hR',
    occupation_paired_access_of_collective G J U hJ hU R he.1 f,
    occupation_paired_access_of_collective G' J U hJ hU R he'.1 f⟩

end AbPhLean.C143ActualOccupation
