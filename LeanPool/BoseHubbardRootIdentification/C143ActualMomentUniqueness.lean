/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualOddMoments
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.Polynomial.Roots

/-!
# C143: actual first-n moments determine the squared-weight multiset

This is the exact rational reconstruction join in DRE3 equation (15). Evaluate
installed Newton identities, induct on the elementary symmetric index, use
Vieta to equate the products of linear factors, then apply the installed roots
multiset theorem. Every occurrence of a value remains in the multiset. The
known family size n is fixed by the same finite index type, including n=0.
Only the first n positive power sums are data; p_0=n is already known.

The graph corollary takes equality of the accepted actualMomentData. It uses
the accepted final integer weights at exactly Nat (card V-1), with rational
casts before squaring. No desired symmetric-function, characteristic-polynomial,
root-multiset, normalizer or collective-access premise is supplied. No
distinctness, connectedness or coupling premise is needed for this uniqueness
join; connectedness is used only for the retained singleton value-one check.
Positive square-root recovery, interpolation, a common collective, physical
jets, d_cal, occupation selectors, shells and graph identification remain later.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualMomentUniqueness

open AbPhLean.C143ActualIntegralWeights
open AbPhLean.C143ActualOddMoments
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V]

/-- The finite family as a multiset: repeated values are never deduplicated. -/
def familyValues (f : V → ℚ) : Multiset ℚ := Finset.univ.val.map f

/-- Rational power sums; the reconstruction premise uses only 1 through n. -/
def powerSum (f : V → ℚ) (k : ℕ) : ℚ := ∑ i, f i ^ k

@[simp] theorem familyValues_card (f : V → ℚ) :
    (familyValues f).card = Fintype.card V := by
  simp [familyValues]

/-- Newton's installed filtered-antidiagonal identity, evaluated on this family. -/
theorem family_newton (f : V → ℚ) (k : ℕ) :
    (k : ℚ) * (familyValues f).esymm k =
      (-1 : ℚ) ^ (k + 1) *
        ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k),
          (-1 : ℚ) ^ a.1 * (familyValues f).esymm a.1 * powerSum f a.2 := by
  have h := congrArg (fun p : MvPolynomial V ℚ => MvPolynomial.aeval f p)
    (MvPolynomial.mul_esymm_eq_sum V ℚ k)
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
    MvPolynomial.aeval_X, familyValues, powerSum] using h

/-- Positive rational integer cancellation gives all elementary coefficients. -/
theorem family_esymm_eq_of_first_n_power_sums (f g : V → ℚ)
    (hdata : ∀ q : ℕ, 1 ≤ q → q ≤ Fintype.card V → powerSum f q = powerSum g q) :
    ∀ k : ℕ, k ≤ Fintype.card V →
      (familyValues f).esymm k = (familyValues g).esymm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn
    by_cases hk : k = 0
    · subst k
      simp only [Multiset.esymm_zero]
    have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    apply mul_left_cancel₀ hkQ
    rw [family_newton f k, family_newton g k]
    apply congrArg (fun s : ℚ => (-1 : ℚ) ^ (k + 1) * s)
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have haeq : a.1 + a.2 = k := Finset.mem_antidiagonal.mp ha'.1
    have halt : a.1 < k := ha'.2
    have ha2pos : 1 ≤ a.2 := by omega
    have ha2le : a.2 ≤ Fintype.card V := by omega
    rw [ih a.1 halt (by omega), hdata a.2 ha2pos ha2le]

/-- The actual product, retaining one linear factor for every family occurrence. -/
def familyPolynomial (f : V → ℚ) : Polynomial ℚ :=
  ((familyValues f).map (fun z => Polynomial.X - Polynomial.C z)).prod

/-- Vieta turns the derived elementary-coefficient equality into product equality. -/
theorem familyPolynomial_eq_of_first_n_power_sums (f g : V → ℚ)
    (hdata : ∀ q : ℕ, 1 ≤ q → q ≤ Fintype.card V → powerSum f q = powerSum g q) :
    familyPolynomial f = familyPolynomial g := by
  have he := family_esymm_eq_of_first_n_power_sums f g hdata
  unfold familyPolynomial
  rw [Multiset.prod_X_sub_X_eq_sum_esymm (familyValues f),
    Multiset.prod_X_sub_X_eq_sum_esymm (familyValues g)]
  simp only [familyValues_card]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ Fintype.card V := by
    have hkr := Finset.mem_range.mp hk
    omega
  rw [he k hkn]

/-- Exact uniqueness with multiplicities, from the first n power sums alone. -/
theorem familyValues_eq_of_first_n_power_sums (f g : V → ℚ)
    (hdata : ∀ q : ℕ, 1 ≤ q → q ≤ Fintype.card V → powerSum f q = powerSum g q) :
    familyValues f = familyValues g := by
  have h := congrArg Polynomial.roots
    (familyPolynomial_eq_of_first_n_power_sums f g hdata)
  simpa only [familyPolynomial, Polynomial.roots_multiset_prod_X_sub_C] using h

/-- Fin n indexing is precisely p_1,...,p_n, including the empty data function. -/
theorem familyValues_eq_of_fin_moments (f g : V → ℚ)
    (hdata : ∀ k : Fin (Fintype.card V),
      powerSum f (k.val + 1) = powerSum g (k.val + 1)) :
    familyValues f = familyValues g := by
  apply familyValues_eq_of_first_n_power_sums f g
  intro q hq hqn
  let k : Fin (Fintype.card V) := ⟨q - 1, by omega⟩
  have hk : k.val + 1 = q := by
    dsimp only [k]
    omega
  simpa only [hk] using hdata k

/-- Squared rational casts of the accepted actual final weights, with multiplicity. -/
def actualSquaredWeights (G : SimpleGraph (Option V)) : Multiset ℚ :=
  familyValues (fun i => (weightsZ G (Fintype.card V - 1) i : ℚ) ^ 2)

@[simp] theorem actualSquaredWeights_card (G : SimpleGraph (Option V)) :
    (actualSquaredWeights G).card = Fintype.card V :=
  familyValues_card _

/-- DRE3 (15) for the accepted actual data, with no desired reconstruction premise. -/
theorem actual_squared_weights_multiset_eq
    (G G' : SimpleGraph (Option V))
    (hdata : actualMomentData G = actualMomentData G') :
    actualSquaredWeights G = actualSquaredWeights G' := by
  change familyValues (fun i => (weightsZ G (Fintype.card V - 1) i : ℚ) ^ 2) =
    familyValues (fun i => (weightsZ G' (Fintype.card V - 1) i : ℚ) ^ 2)
  apply familyValues_eq_of_fin_moments
  intro k
  simpa only [powerSum, actualMomentData] using congrFun hdata k

/-- Known n=0 retains the empty multiset without requiring a positive n. -/
theorem actual_empty_squared_weights (G : SimpleGraph (Option V))
    (hcard : Fintype.card V = 0) : actualSquaredWeights G = 0 := by
  apply Multiset.card_eq_zero.mp
  rw [actualSquaredWeights_card, hcard]

/-- The accepted connected singleton has exactly the single squared weight one. -/
theorem actual_singleton_squared_weights (G : SimpleGraph (Option V))
    (hG : G.Connected) (hcard : Fintype.card V = 1) :
    actualSquaredWeights G = {1} := by
  have hw := (actual_singleton_data G hG hcard).1
  simp only [actualSquaredWeights, familyValues, hw, Int.cast_one, one_pow,
    Multiset.map_const']
  change Multiset.replicate (Fintype.card V) (1 : ℚ) = {1}
  simpa only [hcard] using (Multiset.replicate_one (1 : ℚ))

end AbPhLean.C143ActualMomentUniqueness
