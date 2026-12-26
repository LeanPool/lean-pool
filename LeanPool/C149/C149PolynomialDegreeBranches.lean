/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! Finite coefficient conditions for every specialization degree, including
the identically-zero specialization. The explicit truncation has a global
symbolic degree bound and agrees with the original polynomial on its branch. -/

@[expose] public section

noncomputable section
open Polynomial Finset

namespace C149.PolynomialDegreeBranches

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Retain all terms through degree `d`, including the term of degree `d`. -/
def trunc (p : R[X]) (d : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (d + 1), monomial i (p.coeff i)

@[simp] theorem coeff_trunc (p : R[X]) (d i : ℕ) :
    (trunc p d).coeff i = if i ≤ d then p.coeff i else 0 := by
  classical
  simp only [trunc, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  by_cases hi : i ≤ d
  · rw [ite_eq_left hi]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp only [ite_eq_right (Ne.symm hji)]
    · simp [hi]
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [ite_eq_right_iff]
    intro hji
    subst j
    exact (hi (by simpa using (Finset.mem_range.mp hj))).elim

theorem natDegree_trunc_le (p : R[X]) (d : ℕ) :
    (trunc p d).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [coeff_trunc, not_le_of_gt hi]

@[simp] theorem map_trunc (f : R →+* S) (p : R[X]) (d : ℕ) :
    (trunc p d).map f = trunc (p.map f) d := by
  ext i
  simp only [coeff_map, coeff_trunc]
  split_ifs <;> simp

theorem trunc_eq_self (p : R[X]) (d : ℕ) (hp : p.natDegree ≤ d) :
    trunc p d = p := by
  ext i
  by_cases hi : i ≤ d
  · simp [coeff_trunc, hi]
  · simp [coeff_trunc, hi, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]

theorem map_trunc_eq_map (f : R →+* S) (p : R[X]) (d : ℕ)
    (hp : (p.map f).natDegree ≤ d) :
    (trunc p d).map f = p.map f := by
  rw [map_trunc]
  exact trunc_eq_self (p.map f) d hp

/-- This condition inspects finitely many original coefficients only. -/
def ZeroBranch (f : R →+* S) (p : R[X]) : Prop :=
  ∀ i ∈ Finset.range (p.natDegree + 1), f (p.coeff i) = 0

/-- The selected leading coefficient is nonzero, and each higher original
coefficient vanishes. The upper bound is the original symbolic degree. -/
def DegreeBranch (f : R →+* S) (p : R[X]) (d : ℕ) : Prop :=
  f (p.coeff d) ≠ 0 ∧
    ∀ i ∈ Finset.range (p.natDegree + 1), d < i → f (p.coeff i) = 0

theorem zeroBranch_iff (f : R →+* S) (p : R[X]) :
    ZeroBranch f p ↔ p.map f = 0 := by
  constructor
  · intro h
    ext i
    by_cases hi : i ≤ p.natDegree
    · simpa only [coeff_map, coeff_zero] using h i (by simp [hi])
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
  · intro h i hi
    simpa only [coeff_map, coeff_zero] using congrArg (fun q : S[X] => q.coeff i) h

theorem degreeBranch_iff (f : R →+* S) (p : R[X]) (d : ℕ) :
    DegreeBranch f p d ↔ (p.map f).natDegree = d ∧ p.map f ≠ 0 := by
  constructor
  · rintro ⟨hlead, hhigh⟩
    have hbound : (p.map f).natDegree ≤ d := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      by_cases hglobal : i ≤ p.natDegree
      · simpa only [coeff_map] using hhigh i (by simp [hglobal]) hi
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
    have hcoeff : (p.map f).coeff d ≠ 0 := by simpa only [coeff_map] using hlead
    refine ⟨natDegree_eq_of_le_of_coeff_ne_zero hbound hcoeff, ?_⟩
    intro hz
    simp [hz] at hcoeff
  · rintro ⟨hdegree, hnonzero⟩
    constructor
    · have hlead : (p.map f).coeff d ≠ 0 := by
        rw [← hdegree, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hnonzero
      simpa only [coeff_map] using hlead
    · intro i hi hd
      have hz : (p.map f).coeff i = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      simpa only [coeff_map] using hz

/-- The finite branch family covers all specializations. The zero branch is
separate from degree zero, so constants and the zero polynomial are distinct. -/
theorem finite_degree_cases (f : R →+* S) (p : R[X]) :
    ZeroBranch f p ∨
      ∃ d ∈ Finset.range (p.natDegree + 1), DegreeBranch f p d := by
  by_cases hz : p.map f = 0
  · exact Or.inl ((zeroBranch_iff f p).mpr hz)
  · refine Or.inr ⟨(p.map f).natDegree, ?_, ?_⟩
    · simpa only [Finset.mem_range, Nat.lt_succ_iff] using
        (natDegree_map_le : (p.map f).natDegree ≤ p.natDegree)
    · exact (degreeBranch_iff f p _).mpr ⟨rfl, hz⟩

theorem map_trunc_eq_map_of_branch (f : R →+* S) (p : R[X]) (d : ℕ)
    (h : DegreeBranch f p d) :
    (trunc p d).map f = p.map f := by
  apply map_trunc_eq_map
  exact ((degreeBranch_iff f p d).mp h).1.le

/-- The finite coefficient-sign information selects the same zero branch at
two real specializations. -/
theorem zeroBranch_congr (f g : R →+* ℝ) (p : R[X])
    (hs : ∀ i ∈ Finset.range (p.natDegree + 1),
      SignType.sign (f (p.coeff i)) = SignType.sign (g (p.coeff i))) :
    ZeroBranch f p ↔ ZeroBranch g p := by
  have hz (i : ℕ) (hi : i ∈ Finset.range (p.natDegree + 1)) :
      f (p.coeff i) = 0 ↔ g (p.coeff i) = 0 := by
    rw [← sign_eq_zero_iff, hs i hi, sign_eq_zero_iff]
  exact ⟨fun h i hi => (hz i hi).mp (h i hi),
    fun h i hi => (hz i hi).mpr (h i hi)⟩

/-- The same finite sign tests also select every nonzero degree branch. -/
theorem degreeBranch_congr (f g : R →+* ℝ) (p : R[X]) (d : ℕ)
    (hd : d ∈ Finset.range (p.natDegree + 1))
    (hs : ∀ i ∈ Finset.range (p.natDegree + 1),
      SignType.sign (f (p.coeff i)) = SignType.sign (g (p.coeff i))) :
    DegreeBranch f p d ↔ DegreeBranch g p d := by
  have hz (i : ℕ) (hi : i ∈ Finset.range (p.natDegree + 1)) :
      f (p.coeff i) = 0 ↔ g (p.coeff i) = 0 := by
    rw [← sign_eq_zero_iff, hs i hi, sign_eq_zero_iff]
  constructor
  · rintro ⟨hne, hhigh⟩
    exact ⟨fun h => hne ((hz d hd).mpr h),
      fun i hi hdi => (hz i hi).mp (hhigh i hi hdi)⟩
  · rintro ⟨hne, hhigh⟩
    exact ⟨fun h => hne ((hz d hd).mp h),
      fun i hi hdi => (hz i hi).mpr (hhigh i hi hdi)⟩


end C149.PolynomialDegreeBranches
