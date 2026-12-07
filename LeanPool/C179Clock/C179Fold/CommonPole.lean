/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! DRE8 §4. Uniform common pole, extracted directly in the polynomial UFD:
no evaluation of rational functions and no individual choice of poles. -/

@[expose] public section

namespace A62U5.Verify

/-- Cross products with one base presentation, when its fraction is not in
the domain, force a *single* prime common to every denominator. -/
theorem common_pole_ufd {A ι : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] (N D : ι → A) (i : ι) (hD : D i ≠ 0)
    (hnd : ¬ D i ∣ N i)
    (hc : ∀ k, N i * D k = N k * D i) :
    ∃ p : A, Prime p ∧ ∀ k, p ∣ D k := by
  obtain ⟨u,v,c,hr,hu,hv⟩ := UniqueFactorizationMonoid.exists_reduced_factors' (N i) (D i) hD
  have hc0 : c ≠ 0 := fun h => hD (by rw [← hv,h,zero_mul])
  have hv0 : v ≠ 0 := fun h => hD (by rw [← hv,h,mul_zero])
  have hnu : ¬ IsUnit v := by
    intro huv
    apply hnd
    rw [←hv,←hu]
    exact mul_dvd_mul_left c huv.dvd
  obtain ⟨p,hp,hpv⟩ := WfDvdMonoid.exists_irreducible_factor hnu hv0
  refine ⟨p,hp.prime,fun k => hpv.trans ?_⟩
  have hcross := hc k
  rw [←hu,←hv] at hcross
  have hred : u * D k = N k * v := by
    apply mul_left_cancel₀ hc0
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hcross
  exact hr.symm.dvd_of_dvd_mul_left (hred ▸ dvd_mul_left v (N k))

/-- If equal-degree nonzero multivariate polynomials are not scalar multiples,
the base quotient is not a polynomial, not merely nonconstant on sample points. -/
theorem no_polynomial_quotient {F σ : Type*} [Field F]
    {n d : MvPolynomial σ F} (hn : n ≠ 0) (hd : d ≠ 0)
    (hdeg : n.totalDegree = d.totalDegree)
    (hnc : ∀ a : F, n ≠ d * MvPolynomial.C a) : ¬ d ∣ n := by
  rintro ⟨q,hq⟩
  have hz : q ≠ 0 := fun h => hn (by rw [hq,h,mul_zero])
  rw [hq, MvPolynomial.totalDegree_mul_of_isDomain hd hz] at hdeg
  have hq0 : q.totalDegree = 0 := by omega
  exact hnc _ (hq.trans (congrArg (d*·) (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq0)))

/-- Equal-degree boundary differences: prime common to the full sliding family.
Only the base denominator must be nonzero for this step. -/
theorem common_pole_of_equal_degree {F σ ι : Type*} [Field F]
    [UniqueFactorizationMonoid (MvPolynomial σ F)]
    (N D : ι → MvPolynomial σ F) (i : ι)
    (hn : N i ≠ 0) (hd : D i ≠ 0)
    (hdeg : (N i).totalDegree = (D i).totalDegree)
    (hnc : ∀ a : F, N i ≠ D i * MvPolynomial.C a)
    (cross : ∀ k, N i * D k = N k * D i) :
    ∃ p : MvPolynomial σ F, Prime p ∧ ∀ k, p ∣ D k :=
  common_pole_ufd N D i hd (no_polynomial_quotient hn hd hdeg hnc) cross



end A62U5.Verify
