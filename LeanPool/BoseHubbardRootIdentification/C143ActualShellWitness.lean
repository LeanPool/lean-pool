/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualRestrictedShell
public import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# C143: actual shell witness, root spectator, factorial norm and SAME Recipe

On the unrestricted polynomial model, C is the uniform SUM of creations and
W=P*C^M. Its powers are not the accepted SUM of individual creation powers.
The coefficient theorem uses every Option V variable with root weight zero;
0^0=1 retains the vacuum. Root monomial multiplication removes its exponent
before the multinomial is evaluated. W's exact expansion sums ALL assignments.
The factorial form of an unnormalized root input has the mandatory r! factor.

The actual connected-graph join derives the collective from observed moments.
The SAME join exhibits one literal Recipe for both graphs; no desired access,
normalizer agreement, W action, norm or collective is a scientific premise.
Repeated calibration weights and n=0,1 are retained. Pair is the accepted
polynomial-core relation, not a star on arbitrary endomorphisms.

Hopping/Kerr monomial actions, filtered edges, no collision, Gram/leakage,
target counting, physical jets, primitive syntax and global claims are later.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualShellWitness

open scoped BigOperators ComplexConjugate
open AbPhLean.C143ActualRootAlgebra AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualOddMoments AbPhLean.C143ActualCommonNormalizer
open AbPhLean.C143ActualFiniteSelectors AbPhLean.C143ActualRestrictedShell

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Product of the factorials of the prescribed occupation labels. -/
def labelFactorial (n : ℕ) : ℕ := ∏ i : Fin n, (3 * i.val).factorial

/-- Multinomial coefficient for assigning the shell's occupation labels. -/
def shellCoefficient (n : ℕ) : ℕ :=
  Nat.multinomial Finset.univ (fun i : Fin n => 3 * i.val)

/-- Division-free normalizer, including the empty shell. -/
def witnessNorm (n : ℕ) : ℕ :=
  n.factorial * shellCoefficient n * (shellMass n).factorial

theorem labelFactorial_pos (n : ℕ) : 0 < labelFactorial n := by
  exact Finset.prod_pos fun i _ => Nat.factorial_pos (3 * i.val)

theorem shellCoefficient_pos (n : ℕ) : 0 < shellCoefficient n :=
  Nat.multinomial_pos _ _

theorem coefficient_factorial (n : ℕ) :
    labelFactorial n * shellCoefficient n = (shellMass n).factorial := by
  simpa only [labelFactorial, shellCoefficient, shellMass] using
    (Nat.multinomial_spec Finset.univ (fun i : Fin n => 3 * i.val))

theorem witnessNorm_pos (n : ℕ) : 0 < witnessNorm n := by
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos n) (shellCoefficient_pos n))
    (Nat.factorial_pos (shellMass n))

/-- Field division, with its denominator proved nonzero; no natural-cast shortcut. -/
theorem witnessNorm_eq_source (n : ℕ) :
    (witnessNorm n : ℂ) =
      (n.factorial : ℂ) * ((shellMass n).factorial : ℂ) ^ 2 /
        (labelFactorial n : ℂ) := by
  have hD : (labelFactorial n : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (labelFactorial_pos n))
  have hDA : (labelFactorial n : ℂ) * (shellCoefficient n : ℂ) =
      ((shellMass n).factorial : ℂ) := by
    exact_mod_cast coefficient_factorial n
  apply (eq_div_iff hD).mpr
  simp only [witnessNorm, Nat.cast_mul]
  calc
    ((n.factorial : ℂ) * shellCoefficient n * (shellMass n).factorial) *
        labelFactorial n =
      (n.factorial : ℂ) * (shellMass n).factorial *
        ((labelFactorial n : ℂ) * shellCoefficient n) := by ring
    _ = (n.factorial : ℂ) * ((shellMass n).factorial : ℂ) ^ 2 := by
      rw [hDA]
      ring

theorem constants_zero :
    shellMass 0 = 0 ∧ labelFactorial 0 = 1 ∧
      shellCoefficient 0 = 1 ∧ witnessNorm 0 = 1 := by
  simp [shellMass, labelFactorial, shellCoefficient, Nat.multinomial, witnessNorm]

theorem constants_one :
    shellMass 1 = 0 ∧ labelFactorial 1 = 1 ∧
      shellCoefficient 1 = 1 ∧ witnessNorm 1 = 1 := by
  simp [shellMass, labelFactorial, shellCoefficient, Nat.multinomial, witnessNorm]

/-- Sum of the interior creation variables. -/
def creatorPolynomial : Poly V := ∑ v : V, MvPolynomial.X (some v)

private lemma uniformCreator_apply (p : Poly V) :
    bWeightPlus (fun _ : V => 1) p = creatorPolynomial * p := by
  simp only [bWeightPlus, weighted, Complex.ofReal_one, one_smul,
    LinearMap.sum_apply, siteC, create_apply, creatorPolynomial, Finset.sum_mul]

/-- The power of the uniform sum, on EVERY unrestricted polynomial. -/
theorem uniformCreator_pow_apply (k : ℕ) (p : Poly V) :
    (bWeightPlus (fun _ : V => 1) ^ k) p = creatorPolynomial ^ k * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, uniformCreator_apply, pow_succ']
    exact (mul_assoc _ _ _).symm

private def creatorWeight (o : Option V) : ℂ := o.elim 0 (fun _ => 1)

private lemma fullTotal (m : Option V →₀ ℕ) :
    m.sum (fun _ t => t) = m none + interiorTotal m := by
  rw [Finsupp.sum_fintype m _ (fun _ => rfl), Fintype.sum_option]
  rfl

omit [Fintype V] in
private lemma creatorWeight_product (m : Option V →₀ ℕ) :
    m.prod (fun o t => creatorWeight o ^ t) = (0 : ℂ) ^ m none := by
  change m.prod (fun o t => creatorWeight o ^ t) = creatorWeight (none : Option V) ^ m none
  refine Finsupp.prod_eq_single (f := m) (none : Option V) (fun o _ ho => ?_) (fun _ => pow_zero _)
  cases o with
  | none => exact (ho rfl).elim
  | some _ => simp [creatorWeight]

/-- General k, ALL Option V coefficients: zero root weight retains 0^0=1. -/
theorem creatorPolynomial_pow_coeff (k : ℕ) (m : Option V →₀ ℕ) :
    (creatorPolynomial ^ k : Poly V).coeff m =
      if m none = 0 ∧ interiorTotal m = k then (m.multinomial : ℂ) else 0 := by
  have hpoly : (∑ o : Option V, creatorWeight o • MvPolynomial.X o : Poly V) =
      creatorPolynomial := by
    simp [Fintype.sum_option, creatorWeight, creatorPolynomial]
  have h := MvPolynomial.coeff_linearCombination_X_pow_of_fintype
    (R := ℂ) (creatorWeight (V := V)) m k
  rw [hpoly, fullTotal, creatorWeight_product] at h
  by_cases hr : m none = 0
  · simpa [hr] using h
  · simpa [hr, zero_pow hr] using h

omit [Fintype V] in
private lemma shift_none (m : Option V →₀ ℕ) (r : ℕ) :
    (m - Finsupp.single none r : Option V →₀ ℕ) none = m none - r := by
  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]

omit [Fintype V] in
private lemma shift_some (m : Option V →₀ ℕ) (r : ℕ) (v : V) :
    (m - Finsupp.single none r : Option V →₀ ℕ) (some v) = m (some v) := by
  simp [Finsupp.tsub_apply]

private lemma shift_total (m : Option V →₀ ℕ) (r : ℕ) :
    interiorTotal (m - Finsupp.single none r : Option V →₀ ℕ) = interiorTotal m := by
  simp only [interiorTotal, shift_some (V := V) m r]

/-- This coefficient is computed AFTER removing the spectator root occupation. -/
private lemma rootCreator_coeff (k r : ℕ) (z : ℂ) (m : Option V →₀ ℕ) :
    ((creatorPolynomial : Poly V) ^ k *
      MvPolynomial.monomial (Finsupp.single none r) z).coeff m =
      if m none = r ∧ interiorTotal m = k then
        ((m - Finsupp.single none r : Option V →₀ ℕ).multinomial : ℂ) * z else 0 := by
  rw [MvPolynomial.coeff_mul_monomial']
  by_cases hle : Finsupp.single none r ≤ m
  · rw [ite_eq_left hle, creatorPolynomial_pow_coeff,
      shift_none (V := V) m r, shift_total (V := V) m r]
    have hrle : r ≤ m none := Finsupp.single_le_iff.mp hle
    have hz : m none - r = 0 ↔ m none = r := by omega
    simp only [hz]
    split_ifs <;> simp
  · rw [ite_eq_right hle]
    have hr : m none ≠ r := by
      intro hr
      exact hle (Finsupp.single_le_iff.mpr (by omega))
    simp [hr]

private lemma rootCreator_bound (k r : ℕ) (z : ℂ) :
    ∀ m ∈ (((creatorPolynomial : Poly V) ^ k) *
      MvPolynomial.monomial (Finsupp.single none r) z).support,
      interiorTotal m ≤ k := by
  intro m hm
  have hne := MvPolynomial.mem_support_iff.mp hm
  by_cases h : m none = r ∧ interiorTotal m = k
  · exact le_of_eq h.2
  · rw [rootCreator_coeff, ite_eq_right h] at hne
    exact False.elim (hne rfl)

private lemma interior_factorial_of_shell (m : Option V →₀ ℕ) (hm : Shell m) :
    (∏ v : V, (m (some v)).factorial) = labelFactorial (Fintype.card V) := by
  obtain ⟨e, he⟩ := hm
  exact Fintype.prod_equiv e (fun v => (m (some v)).factorial)
    (fun i => (3 * i.val).factorial) (fun v => congrArg Nat.factorial (he v))

private lemma shifted_multinomial (m : Option V →₀ ℕ) (r : ℕ)
    (hr : m none = r) (hm : Shell m) :
    (m - Finsupp.single none r : Option V →₀ ℕ).multinomial =
      shellCoefficient (Fintype.card V) := by
  have hsum : (m - Finsupp.single none r : Option V →₀ ℕ).sum (fun _ t => t) =
      shellMass (Fintype.card V) := by
    rw [fullTotal, shift_none (V := V) m r, hr, Nat.sub_self, zero_add, shift_total (V := V) m r,
      shell_interiorTotal hm]
  have hprod : (m - Finsupp.single none r : Option V →₀ ℕ).prod (fun _ t => t.factorial) =
      labelFactorial (Fintype.card V) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => Nat.factorial_zero), Fintype.prod_option]
    simp only [shift_none (V := V) m r, hr, Nat.sub_self, Nat.factorial_zero, one_mul,
      shift_some (V := V) m r]
    exact interior_factorial_of_shell m hm
  rw [Finsupp.multinomial]
  change ((m - Finsupp.single none r : Option V →₀ ℕ).sum (fun _ t => t)).factorial /
    (m - Finsupp.single none r : Option V →₀ ℕ).prod (fun _ t => t.factorial) = _
  rw [hsum, hprod]
  simp only [shellCoefficient, Nat.multinomial, shellMass, labelFactorial]

/-- Uniform creation to the shell mass followed by the shell projection. -/
def witnessOp : Op V :=
  shellOp * bWeightPlus (fun _ : V => 1) ^ shellMass (Fintype.card V)

/-- Factorial-pairing reverse of the shell witness operator. -/
def witnessReverse : Op V :=
  bWeight (fun _ : V => 1) ^ shellMass (Fintype.card V) * shellOp

theorem witness_root_coeff (r : ℕ) (z : ℂ) (m : Option V →₀ ℕ) :
    (witnessOp (V := V) (MvPolynomial.monomial (Finsupp.single none r) z)).coeff m =
      if m none = r ∧ Shell m then z * (shellCoefficient (Fintype.card V) : ℂ) else 0 := by
  rw [witnessOp, mul_apply_eq_comp, uniformCreator_pow_apply,
    shellOp_coeff _ (rootCreator_bound _ r z) m]
  by_cases hs : Shell m
  · rw [ite_eq_left hs, rootCreator_coeff]
    have ht := shell_interiorTotal hs
    by_cases hr : m none = r
    · rw [ite_eq_left ⟨hr, ht⟩, shifted_multinomial m r hr hs, ite_eq_left ⟨hr, hs⟩]
      exact mul_comm _ _
    · simp [hr]
  · simp [hs]

/-- Actual DRE2 Eq11 / DRE3 Eq21, over ALL n! assignments at each fixed root. -/
theorem witness_root_expansion (r : ℕ) (z : ℂ) :
    witnessOp (V := V) (MvPolynomial.monomial (Finsupp.single none r) z) =
      ∑ e : V ≃ Fin (Fintype.card V),
        MvPolynomial.monomial (assignment r e) (z * (shellCoefficient (Fintype.card V) : ℂ)) := by
  apply MvPolynomial.ext
  intro m
  rw [witness_root_coeff, MvPolynomial.coeff_sum]
  by_cases hm : m none = r ∧ Shell m
  · obtain ⟨e, he⟩ := (shell_iff_assignment m r).mp hm
    subst m
    rw [ite_eq_left ⟨assignment_none r e, assignment_shell r e⟩]
    symm
    rw [Finset.sum_eq_single e]
    · simp
    · intro f _ hfe
      have hfm : assignment r e ≠ assignment r f :=
        fun h => hfe (assignment_injective r h.symm)
      simp [MvPolynomial.coeff_monomial, hfm]
    · simp
  · rw [ite_eq_right hm]
    symm
    apply Finset.sum_eq_zero
    intro e _
    have he : m ≠ assignment r e :=
      fun he => hm ((shell_iff_assignment m r).mpr ⟨e, he.symm⟩)
    simp [MvPolynomial.coeff_monomial, he]

theorem assignment_weight (r : ℕ) (e : V ≃ Fin (Fintype.card V)) :
    weight (assignment r e) = r.factorial * labelFactorial (Fintype.card V) := by
  rw [weight, Fintype.prod_option, assignment_none,
    interior_factorial_of_shell _ (assignment_shell r e)]

private lemma form_sum_left {ι : Type*} (s : Finset ι) (p : ι → Poly V) (q : Poly V) :
    form (∑ i ∈ s, p i) q = ∑ i ∈ s, form (p i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, form_add_left, ih]

/-- Spectator root r is UNNORMALIZED, hence the r! factor is mandatory. -/
theorem witness_root_form (r : ℕ) (z : ℂ) :
    form (witnessOp (V := V) (MvPolynomial.monomial (Finsupp.single none r) z))
      (witnessOp (V := V) (MvPolynomial.monomial (Finsupp.single none r) z)) =
      conj z * z * ((r.factorial * witnessNorm (Fintype.card V) : ℕ) : ℂ) := by
  let q : Poly V := witnessOp (V := V) (MvPolynomial.monomial (Finsupp.single none r) z)
  have hexp : q = ∑ e : V ≃ Fin (Fintype.card V),
      MvPolynomial.monomial (assignment r e) (z * (shellCoefficient (Fintype.card V) : ℂ)) :=
    witness_root_expansion (V := V) r z
  change form q q = _
  calc
    form q q = form (∑ e : V ≃ Fin (Fintype.card V),
        MvPolynomial.monomial (assignment r e) (z * (shellCoefficient (Fintype.card V) : ℂ))) q :=
      congrArg (fun p => form p q) hexp
    _ = ∑ e : V ≃ Fin (Fintype.card V),
        form (MvPolynomial.monomial (assignment r e)
          (z * (shellCoefficient (Fintype.card V) : ℂ))) q := form_sum_left _ _ _
    _ = ∑ _e : V ≃ Fin (Fintype.card V),
        conj z * z * ((r.factorial : ℂ) * (shellCoefficient (Fintype.card V) : ℂ) ^ 2 *
          (labelFactorial (Fintype.card V) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [form_monomial_left]
      change conj (z * (shellCoefficient (Fintype.card V) : ℂ)) *
        (witnessOp (V := V) (MvPolynomial.monomial (Finsupp.single none r) z)).coeff
          (assignment r e) * (weight (assignment r e) : ℂ) = _
      rw [witness_root_coeff, ite_eq_left ⟨assignment_none r e, assignment_shell r e⟩,
        assignment_weight]
      simp only [map_mul, Complex.conj_natCast, Nat.cast_mul]
      ring
    _ = conj z * z * ((r.factorial * witnessNorm (Fintype.card V) : ℕ) : ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv (Fintype.equivFin V)]
      simp only [nsmul_eq_mul, witnessNorm, Nat.cast_mul]
      have hDA : (labelFactorial (Fintype.card V) : ℂ) *
          (shellCoefficient (Fintype.card V) : ℂ) =
          ((shellMass (Fintype.card V)).factorial : ℂ) := by
        exact_mod_cast coefficient_factorial (Fintype.card V)
      rw [← hDA]
      ring

theorem pair_witness : Pair (witnessOp (V := V)) witnessReverse := by
  exact pair_mul (pair_shellOp (V := V))
    (pair_pow (pair_symm (pair_bWeight (fun _ : V => 1))) (shellMass (Fintype.card V)))

theorem witness_vacuum_norm :
    vacuum (witnessReverse * (witnessOp (V := V))) = (witnessNorm (Fintype.card V) : ℂ) := by
  rw [vacuum_pair (pair_witness (V := V))]
  simpa using witness_root_form (V := V) 0 1

theorem witness_vacuum_positive :
    (vacuum (witnessReverse * (witnessOp (V := V)))).im = 0 ∧
      0 < (vacuum (witnessReverse * (witnessOp (V := V)))).re := by
  constructor
  · rw [witness_vacuum_norm]
    simp
  · rw [witness_vacuum_norm]
    exact_mod_cast witnessNorm_pos (Fintype.card V)

theorem witness_empty (hcard : Fintype.card V = 0) :
    witnessOp (V := V) = 1 ∧ witnessReverse (V := V) = 1 := by
  have hM : shellMass (Fintype.card V) = 0 := by rw [hcard]; exact constants_zero.1
  simp only [witnessOp, witnessReverse, hM, pow_zero, mul_one,
    shellOp_empty hcard, and_self]

theorem witness_singleton (hcard : Fintype.card V = 1) :
    witnessOp (V := V) = 1 ∧ witnessReverse (V := V) = 1 := by
  have hM : shellMass (Fintype.card V) = 0 := by rw [hcard]; exact constants_one.1
  simp only [witnessOp, witnessReverse, hM, pow_zero, mul_one,
    shellOp_singleton hcard, and_self]

/-- Finite multiplication syntax; this is not the pure-site-power Recipe. -/
def powerRecipe (R : Recipe) : ℕ → Recipe
  | 0 => .one
  | k + 1 => .mul (powerRecipe R k) R

theorem powerRecipe_eval (G : SimpleGraph (Option V)) (J U : ℂ) (R : Recipe) (k : ℕ) :
    Recipe.eval G J U (powerRecipe R k) = Recipe.eval G J U R ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [powerRecipe, Recipe.eval, ih, pow_succ]

/-- Recipe for the shell witness from a common collective recipe. -/
def witnessRecipe (n : ℕ) (U : ℝ) (R : Recipe) : Recipe :=
  .mul (shellRecipe n U R) (powerRecipe (reverseRecipe R) (shellMass n))

private lemma witness_eval_of_collective (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (witnessRecipe (Fintype.card V) U R) = witnessOp := by
  have hs := partialRecipe_eval G J U hU R hR
    (shellMass (Fintype.card V)) (Fintype.card V)
  change Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R) = shellOp at hs
  change Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R) *
    Recipe.eval G (J : ℂ) (U : ℂ)
      (powerRecipe (reverseRecipe R) (shellMass (Fintype.card V))) = _
  rw [hs, powerRecipe_eval, reverse_collective_eval G J U R (fun _ : V => 1) hR]
  rfl

private lemma witness_paired_access_of_collective (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (witnessRecipe (Fintype.card V) U R) = witnessOp ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (witnessRecipe (Fintype.card V) U R)) =
      witnessReverse ∧
    Pair (witnessOp (V := V)) witnessReverse ∧
    Access G (J : ℂ) (U : ℂ) witnessOp ∧ Access G (J : ℂ) (U : ℂ) witnessReverse := by
  have he := witness_eval_of_collective G J U hU R hR
  have hr := reverse_eval_of_pair G J U _ he (pair_witness (V := V))
  have ha := paired_recipe_accessibility G J U hJ hU (witnessRecipe (Fintype.card V) U R)
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

/-- Actual connected-graph collective and both W orientations are derived. -/
theorem actual_uniform_witness_paired_access (G : SimpleGraph (Option V))
    (hG : G.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) :
    let R := collectiveRecipe (Fintype.card V) J U (actualNormalizer G)
    Recipe.eval G (J : ℂ) (U : ℂ) (witnessRecipe (Fintype.card V) U R) = witnessOp ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (witnessRecipe (Fintype.card V) U R)) =
      witnessReverse ∧
    Pair (witnessOp (V := V)) witnessReverse ∧
    Access G (J : ℂ) (U : ℂ) witnessOp ∧ Access G (J : ℂ) (U : ℂ) witnessReverse := by
  dsimp only
  exact witness_paired_access_of_collective G J U hJ hU _
    (actual_uniform_collective_recipe G hG J U hJ hU).1

/-- ONE literal W Recipe, including reversed evaluation and BOTH Access facts in BOTH graphs. -/
theorem actual_equal_moments_common_witness_recipe (G G' : SimpleGraph (Option V))
    (hG : G.Connected) (hG' : G'.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (hdata : actualMomentData G = actualMomentData G') :
    ∃ RW : Recipe,
      RW = witnessRecipe (Fintype.card V) U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)) ∧
      RW = witnessRecipe (Fintype.card V) U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G')) ∧
      (Recipe.eval G (J : ℂ) (U : ℂ) RW = witnessOp ∧
       Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RW) = witnessReverse ∧
       Pair (witnessOp (V := V)) witnessReverse ∧
       Access G (J : ℂ) (U : ℂ) witnessOp ∧ Access G (J : ℂ) (U : ℂ) witnessReverse) ∧
      (Recipe.eval G' (J : ℂ) (U : ℂ) RW = witnessOp ∧
       Recipe.eval G' (J : ℂ) (U : ℂ) (reverseRecipe RW) = witnessReverse ∧
       Pair (witnessOp (V := V)) witnessReverse ∧
       Access G' (J : ℂ) (U : ℂ) witnessOp ∧ Access G' (J : ℂ) (U : ℂ) witnessReverse) := by
  obtain ⟨R, hR, hR', he, he'⟩ :=
    actual_equal_moments_common_collective_recipe G G' hG hG' J U hJ hU hdata
  exact ⟨witnessRecipe (Fintype.card V) U R,
    congrArg (witnessRecipe (Fintype.card V) U) hR,
    congrArg (witnessRecipe (Fintype.card V) U) hR',
    witness_paired_access_of_collective G J U hJ hU R he.1,
    witness_paired_access_of_collective G' J U hJ hU R he'.1⟩

end AbPhLean.C143ActualShellWitness
