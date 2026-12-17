/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ValuationResidueSpan
public import LeanPool.NoisyCubicShell.U1.ShellConverse
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Cubic Prime Valuations -/

@[expose] public section

namespace U1.Chi
open Polynomial IsDedekindDomain
noncomputable section

/-- Univariate polynomials over the field with two elements. -/
abbrev BinaryPoly :=
  Polynomial (ZMod 2)

/-- Label variable prime on each of the three cubic coordinate axes. -/
inductive CubicPrime
  | x
  | y
  | z
  deriving DecidableEq

/-- Native irreducible polynomials generating the three valuations of the shell count. -/
def primePoly : CubicPrime → BinaryPoly
  | .x => Polynomial.X
  | .y => Polynomial.X + 1
  | .z => Polynomial.X ^ 2 + Polynomial.X + 1

theorem primePoly_z_degree : (primePoly .z).natDegree = 2 :=
  by
  unfold primePoly
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp

theorem primePoly_monic (i : CubicPrime) : (primePoly i).Monic := by
  cases i with
  | x => exact monic_X
  | y => simpa [primePoly] using monic_X_add_C (1 : ZMod 2)
  | z =>
    unfold Monic leadingCoeff
    rw [primePoly_z_degree]
    have h1 : (1 : BinaryPoly).coeff 2 = 0 :=
      by
      rw [← Polynomial.C_1, coeff_C]
      norm_num
    change ((Polynomial.X : BinaryPoly) ^ 2 + Polynomial.X + 1).coeff 2 = 1
    rw [coeff_add, coeff_add, coeff_X_pow_self, coeff_X, h1]
    norm_num

theorem primePoly_z_no_root (c : ZMod 2) : ¬(primePoly .z).IsRoot c := by
  simp only [primePoly, IsRoot.def, eval_add, eval_pow, eval_X, eval_one]
  fin_cases c <;> decide

theorem primePoly_irreducible (i : CubicPrime) : Irreducible (primePoly i) := by
  cases i with
  | x => exact irreducible_X
  | y =>
    apply irreducible_of_degree_eq_one
    change ((Polynomial.X : BinaryPoly) + Polynomial.C 1).degree = 1
    exact degree_X_add_C 1
  |
    z =>
    have hp1 : primePoly .z ≠ 1 := by
      intro h
      have he := congrArg natDegree h
      simp [primePoly_z_degree] at he
    rw [(primePoly_monic .z).irreducible_iff_lt_natDegree_lt hp1]
    intro q hq hdeg
    have hq' : q.natDegree = 1 :=
      by
      rw [primePoly_z_degree, Finset.mem_Ioc] at hdeg
      omega
    rw [hq.eq_X_add_C hq', ← sub_neg_eq_add, ← C_neg, dvd_iff_isRoot]
    exact primePoly_z_no_root _

theorem primePoly_injective : Function.Injective primePoly :=
  by
  have hx : (primePoly .x).natDegree = 1 := natDegree_X
  have hy : (primePoly .y).natDegree = 1 :=
    by
    change ((Polynomial.X : BinaryPoly) + Polynomial.C 1).natDegree = 1
    exact natDegree_X_add_C 1
  have hz := primePoly_z_degree
  have hxy : primePoly .x ≠ primePoly .y := by
    intro h
    have he := congrArg (fun p : BinaryPoly => p.coeff 0) h
    change
      (Polynomial.X : BinaryPoly).coeff 0 =
        (Polynomial.X + Polynomial.C (1 : ZMod 2)).coeff 0 at he
    simp [coeff_X] at he
  have hxz : primePoly .x ≠ primePoly .z := by
    intro h
    have he := congrArg natDegree h
    rw [hx, hz] at he
    omega
  have hyz : primePoly .y ≠ primePoly .z := by
    intro h
    have he := congrArg natDegree h
    rw [hy, hz] at he
    omega
  intro i j h
  cases i <;> cases j <;>
    first
    | rfl
    | exact (hxy h).elim
    | exact (hxy h.symm).elim
    | exact (hxz h).elim
    | exact (hxz h.symm).elim
    | exact (hyz h).elim
    | exact (hyz h.symm).elim

/-- Height-one prime corresponding to each of the actual label variables. -/
def shellPrimePlace (i : CubicPrime) : HeightOneSpectrum BinaryPoly
    where
  asIdeal := Ideal.span {primePoly i}
  isPrime :=
    (Ideal.span_singleton_prime (primePoly_irreducible i).ne_zero).mpr
      (primePoly_irreducible i).prime
  ne_bot := by simpa using (primePoly_irreducible i).ne_zero

/-- Native discrete prime valuation of F₂(t). -/
def shellValuation (i : CubicPrime) : Valuation RF (WithZero (Multiplicative ℤ)) :=
  (shellPrimePlace i).valuation RF

/-- Rational-function copy of the chosen label variable. -/
def primeLabel (i : CubicPrime) : RF :=
  algebraMap BinaryPoly RF (primePoly i)

theorem primeLabel_ne_zero (i : CubicPrime) : primeLabel i ≠ 0 :=
  RatFunc.algebraMap_ne_zero (primePoly_irreducible i).ne_zero

theorem primeLabel_log_val (i j : CubicPrime) :
    valLog (shellValuation i) (primeLabel j) = if i = j then -1 else 0 := by
  classical
  unfold valLog shellValuation primeLabel
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  by_cases he : i = j
  · subst j
    rw [HeightOneSpectrum.intValuation_singleton _ (primePoly_irreducible i).ne_zero rfl,
      WithZero.log_exp, ite_eq_left rfl]
  · have hnd : ¬primePoly i ∣ primePoly j := by
      intro e
      have hh :=
        (normalize_eq_normalize_iff_associated).mpr
          (((primePoly_irreducible i).dvd_irreducible_iff_associated
                (primePoly_irreducible j)).mp
            e)
      rw [(primePoly_monic i).normalize_eq_self, (primePoly_monic j).normalize_eq_self] at hh
      exact he (primePoly_injective hh)
    have hmem : primePoly j ∉ (shellPrimePlace i).asIdeal := by
      simpa [shellPrimePlace, Ideal.mem_span_singleton] using hnd
    rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hmem, WithZero.log_one, ite_eq_right he]

theorem valLog_zpow (v : Valuation RF (WithZero (Multiplicative ℤ))) (x : RF) (n : ℤ) :
    valLog v (x ^ n) = n * valLog v x :=
  by
  unfold valLog
  rw [map_zpow₀, WithZero.log_zpow, zsmul_eq_mul]
  rfl

theorem siteM_primeLabels (p : Site) :
    siteM p = (primeLabel .x) ^ p.1 * (primeLabel .y) ^ p.2.1 * (primeLabel .z) ^ p.2.2 := by
  simp [siteM, primeLabel, primePoly, RatFunc.algebraMap_X]

/-- Exact signed prime exponents of the actual shell label. Negative coordinates are allowed.
-/
theorem shell_label_log_valuation (i : CubicPrime) (p : Site) :
    valLog (shellValuation i) (siteM p) =
      -(match i with
        | .x => p.1
        | .y => p.2.1
        | .z => p.2.2) :=
  by
  rw [siteM_primeLabels]
  have h (j : CubicPrime) (a : ℤ) : primeLabel j ^ a ≠ 0 :=
    zpow_ne_zero _ (primeLabel_ne_zero j)
  rw [valLog_mul _ (mul_ne_zero (h .x _) (h .y _)) (h .z _), valLog_mul _ (h .x _) (h .y _)]
  simp_rw [valLog_zpow, primeLabel_log_val]
  cases i <;> simp

theorem siteM_nonzero (p : Site) : siteM p ≠ 0 :=
  by
  rw [siteM_primeLabels]
  exact
    mul_ne_zero
      (mul_ne_zero (zpow_ne_zero _ (primeLabel_ne_zero .x))
        (zpow_ne_zero _ (primeLabel_ne_zero .y)))
      (zpow_ne_zero _ (primeLabel_ne_zero .z))

/-- Distinct physical sites are never equal labels. In particular zero-sum relations
of sizes one and two are absent, without any restriction on radius. -/
theorem siteM_injective : Function.Injective siteM :=
  by
  intro p q h
  have hx := congrArg (valLog (shellValuation .x)) h
  have hy := congrArg (valLog (shellValuation .y)) h
  have hz := congrArg (valLog (shellValuation .z)) h
  simp only [shell_label_log_valuation, neg_inj] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

/-- The lowest two zero-label coefficients really vanish on the distinct physical shell. -/
theorem shell_zero_order_one_two (r : ℕ) :
    relationCount (cubeLabel r) 0 1 = 0 ∧ relationCount (cubeLabel r) 0 2 = 0 := by
  classical
  have vInj : Function.Injective (cubeLabel r) := fun _ _ h => Subtype.ext (siteM_injective h)
  constructor
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S h
    obtain ⟨hs, hS⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
    exact siteM_nonzero a.val (by simpa only [Finset.sum_singleton, cubeLabel] using hS)
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S h
    obtain ⟨hs, hS⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hs
    simp only [Finset.sum_insert (Finset.notMem_singleton.mpr hne),
      Finset.sum_singleton] at hS
    have hb : (cubeLabel r) b + (cubeLabel r) b = 0 :=
      by
      have ht : (2 : RF) = 0 := CharP.cast_eq_zero RF 2
      rw [← two_mul, ht, zero_mul]
    exact hne (vInj (add_right_cancel (hS.trans hb.symm)))

end
end U1.Chi
