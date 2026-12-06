/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualUniformCubic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# C143: actual positive pure-power collectives and the SAME finite Recipe

The representation remains MvPolynomial (Option V) ℂ, with arbitrary occupation
of the root `none`. The monomial formulas use natural truncated subtraction and
the descending factorial, including the zero coefficient when too many actual
derivatives are taken. The collective A_r below is the SUM of site powers, not
the power of their sum. Its cubic commutator follows by induction from the
accepted actual site identity. The positive recursion starts at r=k+1, so every
inverse used to reach the next degree has a nonzero natural index.

The finite syntax depends only on U, a finite input R and k. Final scientific
joins obtain R from the actual accepted collective/common-normalizer theorem.
They assume no desired cubic, pure-power, Pair or Access conclusion. Both Access
orientations use accepted structural Recipe tags and the actual factorial Pair;
there is no associative-product closure assumption on the generated Lie span.

Empty/singleton interiors and repeated calibration weights remain allowed.
Diagonal normal ordering, occupation polynomials, selectors, shells, physical
jets, primitive syntax, optimized bounds and global identification are later
dependencies. This packet stops at the positive pure-power interface.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualPurePowers

open scoped BigOperators
open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualOddMoments
open AbPhLean.C143ActualCommonNormalizer
open AbPhLean.C143ActualUniformCubic

universe u
variable {V : Type u} [Fintype V]

/-! The concrete monomial calculus retains every Option V variable. -/

omit [Fintype V] in
theorem lower_exponent_succ (i : Option V) (m : Option V →₀ ℕ) (r : ℕ) :
    (m - Finsupp.single i r) - Finsupp.single i 1 =
      m - Finsupp.single i (r + 1) := by
  classical
  ext j
  by_cases h : j = i
  · subst j
    simp [Finsupp.tsub_apply, Nat.sub_sub]
  · simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h]

omit [Fintype V] in
theorem raise_exponent_succ (i : Option V) (m : Option V →₀ ℕ) (r : ℕ) :
    (m + Finsupp.single i r) + Finsupp.single i 1 =
      m + Finsupp.single i (r + 1) := by
  classical
  ext j
  by_cases h : j = i
  · subst j
    simp [Nat.add_assoc]
  · simp [Finsupp.single_eq_of_ne h]

omit [Fintype V] in
/-- Actual iterated differentiation, valid even when the exponent truncates. -/
theorem annihilate_pow_monomial (i : Option V) (r : ℕ)
    (m : Option V →₀ ℕ) (z : ℂ) :
    (annihilate i ^ r) (MvPolynomial.monomial m z) =
      MvPolynomial.monomial (m - Finsupp.single i r)
        (z * ((m i).descFactorial r : ℂ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, annihilate_monomial,
      lower_exponent_succ]
    congr 1
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
      Nat.descFactorial_succ, Nat.cast_mul]
    ring

omit [Fintype V] in
/-- The boundary coefficient vanishes, irrespective of the truncated exponent. -/
theorem annihilate_pow_monomial_eq_zero (i : Option V) (r : ℕ)
    (m : Option V →₀ ℕ) (z : ℂ) (h : m i < r) :
    (annihilate i ^ r) (MvPolynomial.monomial m z) = 0 := by
  rw [annihilate_pow_monomial, Nat.descFactorial_of_lt h]
  simp

omit [Fintype V] in
/-- Actual iterated multiplication by the chosen variable. -/
theorem create_pow_monomial (i : Option V) (r : ℕ)
    (m : Option V →₀ ℕ) (z : ℂ) :
    (create i ^ r) (MvPolynomial.monomial m z) =
      MvPolynomial.monomial (m + Finsupp.single i r) z := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, create_monomial,
      raise_exponent_succ]

omit [Fintype V] in
theorem siteA_pow_monomial (i : V) (r : ℕ) (m : Option V →₀ ℕ) (z : ℂ) :
    (siteA i ^ r) (MvPolynomial.monomial m z) =
      MvPolynomial.monomial (m - Finsupp.single (some i) r)
        (z * ((m (some i)).descFactorial r : ℂ)) :=
  annihilate_pow_monomial (some i) r m z

omit [Fintype V] in
theorem siteC_pow_monomial (i : V) (r : ℕ) (m : Option V →₀ ℕ) (z : ℂ) :
    (siteC i ^ r) (MvPolynomial.monomial m z) =
      MvPolynomial.monomial (m + Finsupp.single (some i) r) z :=
  create_pow_monomial (some i) r m z

omit [Fintype V] in
/-- These interior actions do not change the arbitrary root exponent. -/
theorem interior_power_root_exponent (i : V) (r : ℕ) (m : Option V →₀ ℕ) :
    (m - Finsupp.single (some i) r) none = m none ∧
    (m + Finsupp.single (some i) r) none = m none := by
  simp [Finsupp.tsub_apply]

/-! Only the concrete one-index pure-power family is introduced. -/

/-- Unweighted sum of the `r`th powers of interior annihilation operators. -/
def A (r : ℕ) : Op V := ∑ i : V, siteA i ^ r
/-- Unweighted sum of the `r`th powers of interior creation operators. -/
def APlus (r : ℕ) : Op V := ∑ i : V, siteC i ^ r

theorem A_one : A (V := V) 1 = bWeight (fun _ : V => 1) := by
  simp [A, bWeight, weighted]

theorem APlus_one : APlus (V := V) 1 = bWeightPlus (fun _ : V => 1) := by
  simp [APlus, bWeightPlus, weighted]

attribute [local instance] Classical.propDecidable

omit [Fintype V] in
/-- The accepted actual [a_i,c_j a_j²] identity extends to every site power. -/
theorem site_power_cubic (i j : V) (r : ℕ) :
    comm (siteA i ^ r) (siteD j) =
      if i = j then (r : ℂ) • siteA i ^ (r + 1) else 0 := by
  classical
  induction r with
  | zero => simp [AbPhLean.C143ActualRootAlgebra.comm]
  | succ r ih =>
    rw [pow_succ, comm_mul_left, site_a_cubic, ih]
    by_cases h : i = j
    · subst j
      simp only [ite_true, smul_mul_assoc, ← pow_succ, ← pow_add]
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
    · simp [h]

/-- Actual [Σ a_i^r, Σ c_i a_i²] = r Σ a_i^(r+1), with no graph premise. -/
theorem pure_power_cubic (r : ℕ) :
    comm (A (V := V) r) (cWeight (fun _ : V => 1)) =
      (r : ℂ) • A (r + 1) := by
  have h := weighted_comm_diagonal (fun _ : V => 1) (fun _ : V => 1)
    (fun i => siteA i ^ r) siteD (fun i => (r : ℂ) • siteA i ^ (r + 1))
    (fun i j => site_power_cubic i j r)
  simpa [A, cWeight, weighted, Finset.smul_sum] using h

theorem pair_pure_power (r : ℕ) : Pair (A (V := V) r) (APlus r) := by
  apply pair_sum Finset.univ
  intro i _
  exact pair_pow (pair_annihilate_create (some i)) r

/-! Finite graph-independent syntax for the positive index r=k+1. -/

/-- Build successive annihilation-power sums by commutators with the uniform cubic. -/
def purePowerRecipe (U : ℝ) (R : Recipe) : ℕ → Recipe
  | 0 => R
  | k + 1 => .smul (((k + 1 : ℕ) : ℂ)⁻¹)
      (commRecipe (purePowerRecipe U R k) (uniformCubicRecipe U R))

theorem purePowerRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (k : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ) (purePowerRecipe U R k) = A (k + 1) := by
  induction k with
  | zero =>
    change Recipe.eval G (J : ℂ) (U : ℂ) R = A (V := V) 1
    rw [A_one]
    exact hR
  | succ k ih =>
    change (((k + 1 : ℕ) : ℂ)⁻¹) •
      Recipe.eval G (J : ℂ) (U : ℂ)
        (commRecipe (purePowerRecipe U R k) (uniformCubicRecipe U R)) = _
    rw [eval_commRecipe, ih, uniformCubicRecipe_eval G J U hU R hR,
      pure_power_cubic, smul_smul]
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero k)
    rw [inv_mul_cancel₀ hk, one_smul]

theorem purePowerRecipe_reverse_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (k : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (purePowerRecipe U R k)) =
      APlus (k + 1) :=
  reverse_eval_of_pair G J U (purePowerRecipe U R k)
    (purePowerRecipe_eval G J U hU R hR k) (pair_pure_power (k + 1))

/-- An auxiliary collective premise is discharged in each final scientific join. -/
theorem pure_power_paired_access_of_collective (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (k : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ) (purePowerRecipe U R k) = A (k + 1) ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (purePowerRecipe U R k)) =
      APlus (k + 1) ∧
    Pair (A (V := V) (k + 1)) (APlus (k + 1)) ∧
    Access G (J : ℂ) (U : ℂ) (A (k + 1)) ∧
    Access G (J : ℂ) (U : ℂ) (APlus (k + 1)) := by
  have he := purePowerRecipe_eval G J U hU R hR k
  have hr := purePowerRecipe_reverse_eval G J U hU R hR k
  have ha := paired_recipe_accessibility G J U hJ hU (purePowerRecipe U R k)
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

/-- The actual normalizer supplies R; no desired pure-power/access premise. -/
theorem actual_uniform_pure_power_paired_access (G : SimpleGraph (Option V))
    (hG : G.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) (k : ℕ) :
    let R := collectiveRecipe (Fintype.card V) J U (actualNormalizer G)
    Recipe.eval G (J : ℂ) (U : ℂ) (purePowerRecipe U R k) = A (k + 1) ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (purePowerRecipe U R k)) =
      APlus (k + 1) ∧
    Pair (A (V := V) (k + 1)) (APlus (k + 1)) ∧
    Access G (J : ℂ) (U : ℂ) (A (k + 1)) ∧
    Access G (J : ℂ) (U : ℂ) (APlus (k + 1)) := by
  dsimp only
  exact pure_power_paired_access_of_collective G J U hJ hU _
    (actual_uniform_collective_recipe G hG J U hJ hU).1 k

/-- Equal actual moments yield the SAME literal finite term in BOTH full graphs. -/
theorem actual_equal_moments_common_pure_power_recipe (G G' : SimpleGraph (Option V))
    (hG : G.Connected) (hG' : G'.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (hdata : actualMomentData G = actualMomentData G') (k : ℕ) :
    ∃ RP : Recipe,
      RP = purePowerRecipe U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)) k ∧
      RP = purePowerRecipe U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G')) k ∧
      (Recipe.eval G (J : ℂ) (U : ℂ) RP = A (k + 1) ∧
       Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RP) = APlus (k + 1) ∧
       Pair (A (V := V) (k + 1)) (APlus (k + 1)) ∧
       Access G (J : ℂ) (U : ℂ) (A (k + 1)) ∧
       Access G (J : ℂ) (U : ℂ) (APlus (k + 1))) ∧
      (Recipe.eval G' (J : ℂ) (U : ℂ) RP = A (k + 1) ∧
       Recipe.eval G' (J : ℂ) (U : ℂ) (reverseRecipe RP) = APlus (k + 1) ∧
       Pair (A (V := V) (k + 1)) (APlus (k + 1)) ∧
       Access G' (J : ℂ) (U : ℂ) (A (k + 1)) ∧
       Access G' (J : ℂ) (U : ℂ) (APlus (k + 1))) := by
  obtain ⟨R, hR, hR', he, he'⟩ :=
    actual_equal_moments_common_collective_recipe G G' hG hG' J U hJ hU hdata
  exact ⟨purePowerRecipe U R k,
    congrArg (fun S => purePowerRecipe U S k) hR,
    congrArg (fun S => purePowerRecipe U S k) hR',
    pure_power_paired_access_of_collective G J U hJ hU R he.1 k,
    pure_power_paired_access_of_collective G' J U hJ hU R he'.1 k⟩

end AbPhLean.C143ActualPurePowers
