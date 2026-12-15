/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualOccupation
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# C143: actual finite rational selectors and the SAME finite Recipe

The rational polynomial is the actual Lagrange basis at 0,...,L. Its values,
degree and complex coefficient conjugation are derived. Its accepted occupation
operator counts sites having occupation q on the interior <=L sum. The full
Option V monomial retains its arbitrary root exponent and arbitrary coefficient.
The collective is a multiplicity operator, not a Boolean projector.

Factorial self Pair is global on the polynomial core. Reversal and both Access
orientations use the existing actual Recipe/tag theorems. Final scientific
joins derive their collective from actual connected-full-graph calibration;
equal actualMomentData derive ONE literal selectorRecipe for both graphs.
Repeated calibration weights and empty/singleton interiors remain allowed.

This first packet contains no shell/product P, W, hopping, physical jets,
primitive-root syntax, optimized bounds or global identification theorem.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualFiniteSelectors

open scoped BigOperators
open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualOddMoments
open AbPhLean.C143ActualCommonNormalizer
open AbPhLean.C143ActualOccupation

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-! Actual rational interpolation; no desired node-value premise. -/

/-- Rational Lagrange basis polynomial at node `q` on the grid from `0` through `L`. -/
def ell (L q : ℕ) : Polynomial ℚ :=
  Lagrange.basis (Finset.range (L + 1)) (fun t : ℕ => (t : ℚ)) q

theorem natNode_injOn (L : ℕ) :
    Set.InjOn (fun t : ℕ => (t : ℚ)) (Finset.range (L + 1)) := by
  intro i _ j _ hij
  change (i : ℚ) = (j : ℚ) at hij
  exact_mod_cast hij

/-- DRE2's product, with scalar division written as multiplication by C of the inverse. -/
theorem ell_eq_source_product (L q : ℕ) :
    ell L q = ∏ t ∈ (Finset.range (L + 1)).erase q,
      (Polynomial.X - Polynomial.C (t : ℚ)) *
        Polynomial.C (((q : ℚ) - (t : ℚ))⁻¹) := by
  simp only [ell, Lagrange.basis, Lagrange.basisDivisor]
  apply Finset.prod_congr rfl
  intro t _
  exact mul_comm _ _

theorem ell_denominator_ne_zero (L q t : ℕ)
    (ht : t ∈ (Finset.range (L + 1)).erase q) :
    (q : ℚ) - (t : ℚ) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have hqt : q = t := by exact_mod_cast he
  exact (Finset.mem_erase.mp ht).1 hqt.symm

theorem ell_eval_source_product (L q : ℕ) (x : ℚ) :
    (ell L q).eval x = ∏ t ∈ (Finset.range (L + 1)).erase q,
      (x - (t : ℚ)) / ((q : ℚ) - (t : ℚ)) := by
  rw [ell_eq_source_product]
  simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv]

theorem ell_node (L q k : ℕ) (hq : q ≤ L) (hk : k ≤ L) :
    (ell L q).eval (k : ℚ) = if k = q then 1 else 0 := by
  change (Lagrange.basis (Finset.range (L + 1))
    (fun t : ℕ => (t : ℚ)) q).eval (k : ℚ) = _
  by_cases h : k = q
  · subst k
    rw [ite_eq_left rfl]
    exact Lagrange.eval_basis_self (natNode_injOn L)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
  · rw [ite_eq_right h]
    exact Lagrange.eval_basis_of_ne (Ne.symm h)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem ell_natDegree (L q : ℕ) (hq : q ≤ L) : (ell L q).natDegree = L := by
  simpa only [ell, Finset.card_range, Nat.add_sub_cancel] using
    Lagrange.natDegree_basis (natNode_injOn L)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))

theorem ell_zero : ell 0 0 = 1 := by
  change Lagrange.basis (Finset.range 1) (fun t : ℕ => (t : ℚ)) 0 = 1
  rw [Finset.range_one, Lagrange.basis_singleton]

/-- Complex coefficient lift of the rational occupation selector `ell`. -/
def ellC (L q : ℕ) : Polynomial ℂ := (ell L q).map (Rat.castHom ℂ)

theorem ellC_node (L q k : ℕ) (hq : q ≤ L) (hk : k ≤ L) :
    (ellC L q).eval (k : ℂ) = if k = q then 1 else 0 := by
  calc
    _ = (Rat.castHom ℂ) ((ell L q).eval (k : ℚ)) := by
      simpa only [ellC, map_natCast] using
        (Polynomial.eval_map_apply (f := Rat.castHom ℂ) (p := ell L q) (k : ℚ))
    _ = if k = q then 1 else 0 := by
      rw [ell_node L q k hq hk]
      split_ifs <;> simp

theorem ellC_conjugate (L q : ℕ) : conjugatePolynomial (ellC L q) = ellC L q :=
  conjugatePolynomial_map_rat (ell L q)

theorem ellC_zero : ellC 0 0 = 1 := by simp [ellC, ell_zero]

/-! Actual collective multiplicity, with no bound on m none. -/

/-- Sum of `ellC L q` evaluated on the occupation operators at the interior sites. -/
def collectiveSelector (L q : ℕ) : Op V := occupation (ellC L q)

/-- Number of interior sites whose occupation is exactly `q`. -/
def multiplicity (m : Option V →₀ ℕ) (q : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : V => m (some v) = q)).card

/-- Total occupation of all interior sites of the monomial exponent `m`. -/
def interiorTotal (m : Option V →₀ ℕ) : ℕ := ∑ v : V, m (some v)

theorem multiplicity_cast (m : Option V →₀ ℕ) (q : ℕ) :
    (multiplicity m q : ℂ) = ∑ v : V, if m (some v) = q then (1 : ℂ) else 0 := by
  unfold multiplicity
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp

theorem collectiveSelector_monomial (L q : ℕ) (hq : q ≤ L)
    (m : Option V →₀ ℕ) (z : ℂ) (hm : ∀ v : V, m (some v) ≤ L) :
    collectiveSelector L q (MvPolynomial.monomial m z) =
      (multiplicity m q : ℂ) • MvPolynomial.monomial m z := by
  rw [collectiveSelector, occupation_monomial, multiplicity_cast]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  exact ellC_node L q (m (some v)) hq (hm v)

theorem occupation_le_interiorTotal (m : Option V →₀ ℕ) (v : V) :
    m (some v) ≤ interiorTotal m := by
  change m (some v) ≤ ∑ i : V, m (some i)
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (m (some i))) (Finset.mem_univ v)

theorem collectiveSelector_monomial_of_total (L q : ℕ) (hq : q ≤ L)
    (m : Option V →₀ ℕ) (z : ℂ) (hm : interiorTotal m ≤ L) :
    collectiveSelector L q (MvPolynomial.monomial m z) =
      (multiplicity m q : ℂ) • MvPolynomial.monomial m z :=
  collectiveSelector_monomial L q hq m z
    (fun v => le_trans (occupation_le_interiorTotal m v) hm)

theorem multiplicity_empty [IsEmpty V] (m : Option V →₀ ℕ) (q : ℕ) :
    multiplicity m q = 0 := by simp [multiplicity]

theorem collectiveSelector_empty [IsEmpty V] (L q : ℕ) :
    collectiveSelector (V := V) L q = 0 := occupation_empty (ellC L q)

/-- L=0 gives the global constant multiplicity card V, even above the cutoff. -/
theorem collectiveSelector_zero :
    collectiveSelector (V := V) 0 0 = (Fintype.card V : ℂ) • (1 : Op V) := by
  rw [collectiveSelector, ellC_zero]
  simpa using (occupation_C (V := V) (1 : ℂ))

theorem collectiveSelector_zero_singleton (hcard : Fintype.card V = 1) :
    collectiveSelector (V := V) 0 0 = 1 := by
  rw [collectiveSelector_zero, hcard]
  simp

/-- Rational coefficients give the actual factorial Pair on the entire core. -/
theorem pair_collectiveSelector (L q : ℕ) :
    Pair (collectiveSelector (V := V) L q) (collectiveSelector L q) :=
  pair_occupation_rat (ell L q)

/-! One symbolic existing-syntax transformer, without expanded Recipe trees. -/

/-- Finite occupation recipe for the collective selector at node `q`. -/
def selectorRecipe (n : ℕ) (U : ℝ) (R : Recipe) (L q : ℕ) : Recipe :=
  occupationRecipe n U R (ellC L q)

theorem selectorRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) (L q : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (selectorRecipe (Fintype.card V) U R L q) = collectiveSelector L q :=
  occupationRecipe_eval G J U hU R hR (ellC L q)

theorem selectorRecipe_reverse_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) (L q : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (selectorRecipe (Fintype.card V) U R L q)) = collectiveSelector L q :=
  reverse_eval_of_pair G J U _ (selectorRecipe_eval G J U hU R hR L q)
    (pair_collectiveSelector L q)

/-- Only this auxiliary interface accepts an exhibited actual collective. -/
theorem selector_paired_access_of_collective (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) (L q : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (selectorRecipe (Fintype.card V) U R L q) = collectiveSelector L q ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (selectorRecipe (Fintype.card V) U R L q)) = collectiveSelector L q ∧
    Pair (collectiveSelector (V := V) L q) (collectiveSelector L q) ∧
    Access G (J : ℂ) (U : ℂ) (collectiveSelector L q) ∧
    Access G (J : ℂ) (U : ℂ) (collectiveSelector L q) := by
  have he := selectorRecipe_eval G J U hU R hR L q
  have hr := selectorRecipe_reverse_eval G J U hU R hR L q
  have ha := paired_recipe_accessibility G J U hJ hU
    (selectorRecipe (Fintype.card V) U R L q)
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

/-- Actual full-graph calibration discharges the auxiliary collective premise. -/
theorem actual_uniform_selector_paired_access (G : SimpleGraph (Option V))
    (hG : G.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) (L q : ℕ) :
    let R := collectiveRecipe (Fintype.card V) J U (actualNormalizer G)
    Recipe.eval G (J : ℂ) (U : ℂ)
      (selectorRecipe (Fintype.card V) U R L q) = collectiveSelector L q ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (selectorRecipe (Fintype.card V) U R L q)) = collectiveSelector L q ∧
    Pair (collectiveSelector (V := V) L q) (collectiveSelector L q) ∧
    Access G (J : ℂ) (U : ℂ) (collectiveSelector L q) ∧
    Access G (J : ℂ) (U : ℂ) (collectiveSelector L q) := by
  dsimp only
  exact selector_paired_access_of_collective G J U hJ hU _
    (actual_uniform_collective_recipe G hG J U hJ hU).1 L q

/-- Equal actual data give ONE literal selector term, both evaluations and both orientations. -/
theorem actual_equal_moments_common_selector_recipe (G G' : SimpleGraph (Option V))
    (hG : G.Connected) (hG' : G'.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (hdata : actualMomentData G = actualMomentData G') (L q : ℕ) :
    ∃ RS : Recipe,
      RS = selectorRecipe (Fintype.card V) U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)) L q ∧
      RS = selectorRecipe (Fintype.card V) U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G')) L q ∧
      (Recipe.eval G (J : ℂ) (U : ℂ) RS = collectiveSelector L q ∧
       Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RS) = collectiveSelector L q ∧
       Pair (collectiveSelector (V := V) L q) (collectiveSelector L q) ∧
       Access G (J : ℂ) (U : ℂ) (collectiveSelector L q) ∧
       Access G (J : ℂ) (U : ℂ) (collectiveSelector L q)) ∧
      (Recipe.eval G' (J : ℂ) (U : ℂ) RS = collectiveSelector L q ∧
       Recipe.eval G' (J : ℂ) (U : ℂ) (reverseRecipe RS) = collectiveSelector L q ∧
       Pair (collectiveSelector (V := V) L q) (collectiveSelector L q) ∧
       Access G' (J : ℂ) (U : ℂ) (collectiveSelector L q) ∧
       Access G' (J : ℂ) (U : ℂ) (collectiveSelector L q)) := by
  obtain ⟨R, hR, hR', he, he'⟩ :=
    actual_equal_moments_common_collective_recipe G G' hG hG' J U hJ hU hdata
  exact ⟨selectorRecipe (Fintype.card V) U R L q,
    congrArg (fun S => selectorRecipe (Fintype.card V) U S L q) hR,
    congrArg (fun S => selectorRecipe (Fintype.card V) U S L q) hR',
    selector_paired_access_of_collective G J U hJ hU R he.1 L q,
    selector_paired_access_of_collective G' J U hJ hU R he'.1 L q⟩

end AbPhLean.C143ActualFiniteSelectors
