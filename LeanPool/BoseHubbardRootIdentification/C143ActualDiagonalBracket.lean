/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualPurePowers
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# C143: division-free scalar Vandermonde and the actual diagonal bracket

All operators are the accepted actual endomorphisms of unrestricted
MvPolynomial (Option V) ℂ. Root occupation is arbitrary. Finite V may be empty
or a singleton. There are no weight-distinctness, occupation-cutoff, vacuum,
graph, coupling or assumed normal-ordering hypotheses.

Only the diagonal one-index identity is developed. Triangular Recipes,
Stirling occupation access, selectors, shells and physical jets are later
dependencies. In particular this file does not implement a general two-index
normal-order or Weyl framework.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualDiagonalBracket

open scoped BigOperators
open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualPurePowers

universe u
variable {V : Type u}

attribute [local instance] Classical.propDecidable

/-- Natural, division-free coefficients of the diagonal commutator. -/
def alpha (r k : ℕ) : ℕ := r.choose k * r.descFactorial (r - k)

theorem alpha_self (r : ℕ) : alpha r r = 1 := by
  simp [alpha]

/-- Factorial Vandermonde, with no natural-number division or subtraction of sums. -/
theorem descFactorial_vandermonde (m r : ℕ) :
    (m + r).descFactorial r =
      ∑ k ∈ Finset.range (r + 1), alpha r k * m.descFactorial k := by
  calc
    (m + r).descFactorial r = r.factorial * (m + r).choose r :=
      Nat.descFactorial_eq_factorial_mul_choose _ _
    _ = r.factorial *
        ∑ k ∈ Finset.range (r + 1), m.choose k * r.choose (r - k) := by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ = ∑ k ∈ Finset.range (r + 1), alpha r k * m.descFactorial k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hfac : k.factorial * r.descFactorial (r - k) = r.factorial := by
        simpa only [Nat.sub_sub_self hkr] using
          (Nat.factorial_mul_descFactorial (Nat.sub_le r k))
      unfold alpha
      rw [Nat.choose_symm hkr, Nat.descFactorial_eq_factorial_mul_choose m k,
        ← hfac]
      ring

/-- Cancellation of the k=r term takes place only after casting into ℂ. -/
theorem scalar_diagonal_bracket (m r : ℕ) :
    ((m + r).descFactorial r : ℂ) - (m.descFactorial r : ℂ) =
      ∑ k ∈ Finset.range r, (alpha r k : ℂ) * (m.descFactorial k : ℂ) := by
  have h := descFactorial_vandermonde m r
  rw [Finset.sum_range_succ, alpha_self, one_mul] at h
  have hc : ((m + r).descFactorial r : ℂ) =
      (∑ k ∈ Finset.range r, (alpha r k : ℂ) * (m.descFactorial k : ℂ)) +
        (m.descFactorial r : ℂ) := by
    exact_mod_cast h
  exact sub_eq_iff_eq_add.mpr hc

/-- The last retained coefficient is nonzero at every positive degree. -/
theorem alpha_top (r : ℕ) (hr : 0 < r) : alpha r (r - 1) = r ^ 2 := by
  have hsub : r - (r - 1) = 1 := by omega
  unfold alpha
  rw [Nat.choose_symm (by omega : 1 ≤ r), hsub, Nat.choose_one_right,
    Nat.descFactorial_one, pow_two]

theorem alpha_top_complex (r : ℕ) (hr : 0 < r) :
    (alpha r (r - 1) : ℂ) = (r : ℂ) ^ 2 := by
  exact_mod_cast alpha_top r hr

/-! The monomial calculation includes the exact truncated-subtraction boundary. -/

theorem lower_raise_exponent_cancel (i : Option V) (m : Option V →₀ ℕ)
    (k : ℕ) (hk : k ≤ m i) :
    (m - Finsupp.single i k) + Finsupp.single i k = m := by
  classical
  ext j
  by_cases hji : j = i
  · subst j
    simpa only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      using Nat.sub_add_cancel hk
  · simp [Finsupp.single_eq_of_ne hji]

/-- Literal normally ordered site power; this introduces no operator identity premise. -/
def siteDiagonal (i : V) (k : ℕ) : Op V := siteC i ^ k * siteA i ^ k

/-- The falling-factorial coefficient vanishes when differentiation truncates. -/
theorem siteDiagonal_monomial_coeff (i : V) (k : ℕ)
    (m : Option V →₀ ℕ) (z : ℂ) :
    siteDiagonal i k (MvPolynomial.monomial m z) =
      MvPolynomial.monomial m (z * ((m (some i)).descFactorial k : ℂ)) := by
  rw [siteDiagonal, mul_apply_eq_comp, siteA_pow_monomial, siteC_pow_monomial]
  by_cases hk : k ≤ m (some i)
  · rw [lower_raise_exponent_cancel (some i) m k hk]
  · simp only [Nat.descFactorial_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero,
      mul_zero, map_zero]

theorem siteDiagonal_monomial (i : V) (k : ℕ)
    (m : Option V →₀ ℕ) (z : ℂ) :
    siteDiagonal i k (MvPolynomial.monomial m z) =
      ((m (some i)).descFactorial k : ℂ) • MvPolynomial.monomial m z := by
  rw [siteDiagonal_monomial_coeff, MvPolynomial.smul_monomial, smul_eq_mul]
  congr 1
  ring

/-- In the opposite order, creation raises the exponent before differentiation. -/
theorem site_raised_power_monomial (i : V) (r : ℕ)
    (m : Option V →₀ ℕ) (z : ℂ) :
    (siteA i ^ r * siteC i ^ r) (MvPolynomial.monomial m z) =
      MvPolynomial.monomial m (z * ((m (some i) + r).descFactorial r : ℂ)) := by
  rw [mul_apply_eq_comp, siteC_pow_monomial, siteA_pow_monomial]
  simp only [add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same]

/-- This action is on every monomial, including arbitrary root occupation. -/
theorem site_power_bracket_monomial (i : V) (r : ℕ)
    (m : Option V →₀ ℕ) (z : ℂ) :
    comm (siteA i ^ r) (siteC i ^ r) (MvPolynomial.monomial m z) =
      (((m (some i) + r).descFactorial r : ℂ) -
        ((m (some i)).descFactorial r : ℂ)) • MvPolynomial.monomial m z := by
  change (siteA i ^ r * siteC i ^ r) (MvPolynomial.monomial m z) -
    siteDiagonal i r (MvPolynomial.monomial m z) = _
  rw [site_raised_power_monomial, siteDiagonal_monomial_coeff,
    ← map_sub, MvPolynomial.smul_monomial, smul_eq_mul]
  congr 1
  ring

/-- Actual diagonal site bracket, obtained by monomial extensionality. -/
theorem site_diagonal_bracket (i : V) (r : ℕ) :
    comm (siteA i ^ r) (siteC i ^ r) =
      ∑ k ∈ Finset.range r, (alpha r k : ℂ) • siteDiagonal i k := by
  apply LinearMap.ext
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial m z =>
    rw [site_power_bracket_monomial, scalar_diagonal_bracket]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, siteDiagonal_monomial,
      smul_smul]
    rw [Finset.sum_smul]
  | add p q hp hq =>
    simp only [map_add, hp, hq]

/-- The only offsite fact needed is the accepted actual CCR and power commutation. -/
theorem offsite_power_bracket (i j : V) (hij : i ≠ j) (r : ℕ) :
    comm (siteA i ^ r) (siteC j ^ r) = 0 := by
  have hbase : Commute (siteA i) (siteC j) := by
    change siteA i * siteC j = siteC j * siteA i
    have hc : comm (siteA i) (siteC j) = 0 := by rw [site_ac, ite_eq_right hij]
    exact sub_eq_zero.mp hc
  change siteA i ^ r * siteC j ^ r - siteC j ^ r * siteA i ^ r = 0
  exact sub_eq_zero.mpr (hbase.pow_pow r r).eq

theorem site_power_bracket (i j : V) (r : ℕ) :
    comm (siteA i ^ r) (siteC j ^ r) =
      if i = j then ∑ k ∈ Finset.range r, (alpha r k : ℂ) • siteDiagonal i k
      else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simpa only [ite_true] using site_diagonal_bracket i r
  · rw [ite_eq_right hij]
    exact offsite_power_bracket i j hij r

/-! One-index collective diagonals, retaining the finite-interior constant. -/

variable [Fintype V]

/-- Sum of the order-`k` normally ordered powers over all interior sites. -/
def D (k : ℕ) : Op V := ∑ i : V, siteDiagonal i k

theorem D_zero : D (V := V) 0 = (Fintype.card V : ℂ) • (1 : Op V) := by
  simp [D, siteDiagonal, Nat.cast_smul_eq_nsmul]

theorem D_monomial (k : ℕ) (m : Option V →₀ ℕ) (z : ℂ) :
    D k (MvPolynomial.monomial m z) =
      (∑ i : V, ((m (some i)).descFactorial k : ℂ)) • MvPolynomial.monomial m z := by
  simp only [D, LinearMap.sum_apply, siteDiagonal_monomial, Finset.sum_smul]

theorem pair_siteDiagonal (i : V) (k : ℕ) :
    Pair (siteDiagonal i k) (siteDiagonal i k) :=
  pair_mul (pair_pow (pair_create_annihilate (some i)) k)
    (pair_pow (pair_annihilate_create (some i)) k)

theorem pair_D (k : ℕ) : Pair (D (V := V) k) (D k) := by
  apply pair_sum Finset.univ
  intro i _
  exact pair_siteDiagonal i k

/-- Actual [A_r,APlus_r], for r=0 as well as every positive r. -/
theorem collective_diagonal_bracket (r : ℕ) :
    comm (A (V := V) r) (APlus r) =
      ∑ k ∈ Finset.range r, (alpha r k : ℂ) • D k := by
  have h := weighted_comm_diagonal (fun _ : V => 1) (fun _ : V => 1)
    (fun i => siteA i ^ r) (fun i => siteC i ^ r)
    (fun i => ∑ k ∈ Finset.range r, (alpha r k : ℂ) • siteDiagonal i k)
    (fun i j => site_power_bracket i j r)
  calc
    comm (A (V := V) r) (APlus r) =
        ∑ i : V, ∑ k ∈ Finset.range r, (alpha r k : ℂ) • siteDiagonal i k := by
      simpa only [A, APlus, weighted, mul_one, Complex.ofReal_one, one_smul] using h
    _ = ∑ k ∈ Finset.range r, ∑ i : V,
        (alpha r k : ℂ) • siteDiagonal i k := by rw [Finset.sum_comm]
    _ = ∑ k ∈ Finset.range r, (alpha r k : ℂ) • D k := by
      simp only [D, Finset.smul_sum]

theorem collective_diagonal_bracket_zero :
    comm (A (V := V) 0) (APlus 0) = 0 := by
  simpa only [Finset.range_zero, Finset.sum_empty] using
    collective_diagonal_bracket (V := V) 0

/-- Positive form displays the top term needed by the later triangular recursion. -/
theorem collective_diagonal_bracket_succ (d : ℕ) :
    comm (A (V := V) (d + 1)) (APlus (d + 1)) =
      (∑ k ∈ Finset.range d, (alpha (d + 1) k : ℂ) • D k) +
        (((d + 1 : ℕ) : ℂ) ^ 2) • D d := by
  rw [collective_diagonal_bracket, Finset.sum_range_succ]
  have ht : (alpha (d + 1) d : ℂ) = ((d + 1 : ℕ) : ℂ) ^ 2 := by
    simpa only [Nat.add_sub_cancel] using alpha_top_complex (d + 1) (by omega)
  rw [ht]

end AbPhLean.C143ActualDiagonalBracket
