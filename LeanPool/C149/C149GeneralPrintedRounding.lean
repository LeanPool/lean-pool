/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralPrintedAllocation

/-!
Adjacent-grid reduction and the uniform finite-block rounding estimate.
-/

@[expose] public section


noncomputable section
open Filter Asymptotics
open scoped Topology
namespace C149.GeneralQubitScalar.Params
open C149.GeneralAllocationScalar C149.GeneralAllocationAdjacent C149.GeneralAllocationTaylor
open C149.GeneralAllocationQuantization C149IntegerRounding
variable (P : C149.GeneralQubitScalar.Params)

/-- Exact finite-N reduction. An infeasible/zero floor index retains the
source product fallback; the ceiling candidate is genuinely feasible. -/
theorem allocationValue_adjacent {ya : ℝ} (h : P.PrintedAnchor ya)
    {N : ℕ} (hN : 0 < N) (xi : ℝ)
    (hxc : P.contactInput h.spectrum h.noise h.exponents < xi) (hxb : xi < P.beta) :
    allocationValue P.H P.a P.beta N xi=max (P.a*xi)
      (max (candidateValue P.H P.a P.beta N xi
        (Nat.floor ((N:ℝ)*theta P.beta (P.contactInput h.spectrum h.noise h.exponents) xi)))
       (candidateValue P.H P.a P.beta N xi
        (Nat.ceil ((N:ℝ)*theta P.beta (P.contactInput h.spectrum h.noise h.exponents) xi)))) := by
  rw [allocationValue,ite_eq_left hxb.le]
  have hs := P.actual_fractionShape h.spectrum h.noise h.exponents
  exact finiteAllocation_adjacent_of_shape P.H P.a P.beta _
    (P.contactInput_pos h.spectrum h.noise h.exponents).le hN xi hxc hxb
    (hs.before xi hxc hxb) (hs.after xi hxc hxb)

lemma actual_rounding_coefficient_pos (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (xi : ℝ) (hxb : xi < P.beta) :
    0<coefficient P.H P.beta (P.contactInput hqp hc hab) xi :=
  coefficient_pos P.H P.beta (P.contactInput hqp hc hab) xi
    (P.contactInput_lt_beta hqp hc hab) hxb (P.deriv2_H_contact_neg hqp hc hab)

/-- Uniform cubic remainder on each compact interval inside the contact
chord. Q is exactly -H''(contact)*(beta-contact)^2/(2 theta), and distanceZ
is the true distance to integers. This concerns the already taken fixed-N
noise limit; N tends to infinity only afterward. -/
theorem allocationValue_uniform_rounding {ya : ℝ} (h : P.PrintedAnchor ya)
    (L U : ℝ) (hL : P.contactInput h.spectrum h.noise h.exponents < L) (hU : U < P.beta) :
    ∃ C≥0, ∀ᶠ N:ℕ in atTop, ∀ xi∈Set.Icc L U,
      |contactLine P.H P.a P.beta (P.contactInput h.spectrum h.noise h.exponents) xi-
        allocationValue P.H P.a P.beta N xi-
        coefficient P.H P.beta (P.contactInput h.spectrum h.noise h.exponents) xi*
          distanceZ ((N:ℝ)*theta P.beta (P.contactInput h.spectrum h.noise h.exponents) xi)^2/
            (N:ℝ)^2|≤C/(N:ℝ)^3 := by
  have hs := P.actual_fractionShape h.spectrum h.noise h.exponents
  have hd : deriv P.H (P.contactInput h.spectrum h.noise h.exponents)<P.a := by
    rw [P.deriv_H_contact h.spectrum h.noise h.exponents]
    exact (P.contactSlope_bounds h.spectrum h.noise h.exponents).2
  obtain ⟨C,hC,hbound⟩ := uniform_quantization_bound P.H P.a P.beta _ L U
    (P.contactInput_pos h.spectrum h.noise h.exponents)
    (P.contactInput_lt_beta h.spectrum h.noise h.exponents) hL hU
    (P.contDiffAt_H_contact 3 h.spectrum h.noise h.exponents)
    (P.contact_tangent h.spectrum h.noise h.exponents) hd
    (P.deriv2_H_contact_neg h.spectrum h.noise h.exponents) hs
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with N hN xi hxi
  rw [allocationValue, ite_eq_left (hxi.2.trans hU.le)]
  exact hN xi hxi

/-- Actual integer floor/ceiling fractions, uniformly feasible on compact
chord intervals for sufficiently large N. -/
theorem allocationValue_eventually_adjacent_fractions {ya : ℝ} (h : P.PrintedAnchor ya)
    (L U : ℝ) (hL : P.contactInput h.spectrum h.noise h.exponents < L) (hU : U < P.beta) :
    ∀ᶠ N:ℕ in atTop, ∀ xi∈Set.Icc L U,
      allocationValue P.H P.a P.beta N xi=max (P.a*xi)
        (max (fractionValue P.H P.a P.beta xi
          ((⌊(N:ℝ)*theta P.beta (P.contactInput h.spectrum h.noise h.exponents) xi⌋:ℝ)/(N:ℝ)))
         (fractionValue P.H P.a P.beta xi
          ((⌈(N:ℝ)*theta P.beta (P.contactInput h.spectrum h.noise h.exponents)
            xi⌉:ℝ)/(N:ℝ)))) := by
  have he := eventually_adjacent_fractions_uniform P.H P.a P.beta _ L U
    (P.contactInput_pos h.spectrum h.noise h.exponents)
    (P.contactInput_lt_beta h.spectrum h.noise h.exponents) hL hU
    (P.actual_fractionShape h.spectrum h.noise h.exponents)
  filter_upwards [he] with N hN xi hxi
  rw [allocationValue, ite_eq_left (hxi.2.trans hU.le)]
  exact hN xi hxi

/-- Fixed-input form of the same true integer-distance expansion. -/
theorem allocationValue_rounding_isBigO {ya : ℝ} (h : P.PrintedAnchor ya)
    (xi : ℝ) (hxc : P.contactInput h.spectrum h.noise h.exponents < xi) (hxb : xi < P.beta) :
    (fun N:ℕ => contactLine P.H P.a P.beta (P.contactInput h.spectrum h.noise h.exponents) xi-
      allocationValue P.H P.a P.beta N xi-
      coefficient P.H P.beta (P.contactInput h.spectrum h.noise h.exponents) xi*
        distanceZ ((N:ℝ)*theta P.beta (P.contactInput h.spectrum h.noise h.exponents) xi)^2/
          (N:ℝ)^2) =O[atTop] (fun N:ℕ => (1:ℝ)/(N:ℝ)^3) := by
  obtain ⟨C,hC,hb⟩ := P.allocationValue_uniform_rounding h xi xi hxc hxb
  apply Asymptotics.isBigO_iff.2
  refine ⟨C,?_⟩
  filter_upwards [hb] with N hN
  simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(1:ℝ)/(N:ℝ)^3),mul_one_div]
    using hN xi ⟨le_rfl,le_rfl⟩


end C149.GeneralQubitScalar.Params
