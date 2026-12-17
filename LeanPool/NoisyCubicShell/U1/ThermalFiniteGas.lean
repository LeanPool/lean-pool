/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceFiniteMass
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Thermal Finite Gas -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Charge from all occupied thermal objects, counting multiple covers separately. -/
def gasCharge {Γ : Type*} [Fintype Γ] (a : Γ → ℝ) (occ : Γ → Bool) : ℝ :=
  ∑ γ, if occ γ then a γ else 0

/-- Probability mass that all prescribed thermal objects are present. -/
def jointOccupation {Q Γ : Type*} [Fintype Q] (μ : Q → ℝ) (occ : Q → Γ → Bool)
    (S : Finset Γ) : ℝ :=
  finiteEventMass μ (fun q => ∀ γ ∈ S, occ q γ = true)

theorem occupation_product_ite {Γ : Type*} (occ : Γ → Bool) (a : Γ → ℝ) (S : Finset Γ) :
    (∏ γ ∈ S, if occ γ then a γ else 0) =
      if (∀ γ ∈ S, occ γ = true) then (∏ γ ∈ S, a γ) else 0 :=
  by
  classical
    induction S using Finset.induction_on with
  | empty => simp
  | @insert γ S hS ih =>
    rw [prod_insert hS, ih, prod_insert hS]
    by_cases h : occ γ = true <;> by_cases hg : ∀ i ∈ S, occ i = true <;> simp [h, hg]

private theorem exp_gasCharge {Γ : Type*} [Fintype Γ] (a : Γ → ℝ) (lam : ℝ) (occ : Γ → Bool) :
    Real.exp (lam * gasCharge a occ) =
      ∏ γ, (1 + (if occ γ then Real.exp (lam * a γ) - 1 else 0)) :=
  by
  rw [gasCharge, mul_sum, Real.exp_sum]
  apply prod_congr rfl
  intro γ _
  cases h : occ γ <;> simp

/-- Finite moment expansion from the thermal-object deletion inequality.
No independence of objects or of site faults is assumed. -/
theorem gas_moment_bound {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    (μ : Q → ℝ) (occ : Q → Γ → Bool) (act a : Γ → ℝ) (lam : ℝ)
    (ha : ∀ γ, 0 ≤ a γ) (hlam : 0 ≤ lam) (hact : ∀ γ, 0 ≤ act γ)
    (hDelete : ∀ S : Finset Γ, jointOccupation μ occ S ≤ ∏ γ ∈ S, act γ) :
    (∑ q, μ q * Real.exp (lam*gasCharge a (occ q))) ≤
      Real.exp (∑ γ, act γ*(Real.exp (lam*a γ)-1)) := by
  classical
  let b := fun γ => Real.exp (lam*a γ)-1
  have hb (γ : Γ) : 0 ≤ b γ := by
    unfold b
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hlam (ha γ)))
  have H : (∑ q, μ q * Real.exp (lam*gasCharge a (occ q))) =
      ∑ S : Finset Γ, (∏ γ ∈ S,b γ)*jointOccupation μ occ S := by
    simp_rw [exp_gasCharge,prod_one_add,powerset_univ,mul_sum,occupation_product_ite]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    unfold jointOccupation finiteEventMass
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    by_cases hh : ∀ γ ∈ S, occ q γ=true <;> simp [hh,b,mul_comm]
  rw [H]
  calc
    _ ≤ ∑ S : Finset Γ, (∏ γ ∈ S,b γ)*(∏ γ ∈ S,act γ) :=
      sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hDelete S)
        (prod_nonneg fun γ _ => hb γ)
    _ = ∏ γ, (1+act γ*b γ) := by
      simp only [prod_one_add,powerset_univ,prod_mul_distrib,mul_comm]
    _ ≤ ∏ γ, Real.exp (act γ*b γ) := prod_le_prod₀
      (fun γ _ => by have := mul_nonneg (hact γ) (hb γ); positivity)
      (fun γ _ => by linarith [Real.add_one_le_exp (act γ*b γ)])
    _ = _ := (Real.exp_sum _ _).symm

theorem finite_charge_tail {Q : Type*} [Fintype Q] (μ : Q → ℝ) (hμ : ∀ q, 0 ≤ μ q)
    (charge : Q → ℝ) (lam t : ℝ) (hlam : 0 ≤ lam) :
    finiteEventMass μ (fun q => t ≤ charge q) ≤
      Real.exp (-lam * t) * ∑ q, μ q * Real.exp (lam * charge q) :=
  by
  classical
  unfold finiteEventMass
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  by_cases h : t ≤ charge q
  · rw [ite_eq_left h]
    have hc : 1 ≤ Real.exp (-lam * t + lam * charge q) :=
      Real.one_le_exp_iff.mpr (by nlinarith [mul_le_mul_of_nonneg_left h hlam])
    have hm := mul_le_mul_of_nonneg_left hc (hμ q)
    rw [Real.exp_add, mul_one] at hm
    convert hm using 1
    ring
  · rw [ite_eq_right h]
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hμ q) (Real.exp_nonneg _))

theorem exp_sub_one_le_linear (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x :=
  by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

/-- Planar dense-fault tail for one finite thermal gas. The hypotheses record the exact
deletion, fill-intersection and rooted activity bounds which must come from the selected
Gibbs construction. This is the probabilistic step, not that construction. -/
theorem planar_fault_tail {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    (μ : Q → ℝ) (hμ : ∀ q, 0 ≤ μ q) (occ : Q → Γ → Bool)
    (act a mass : Γ → ℝ) (C B w : ℝ) (hw : 0 < w) (hB : 0 ≤ B) (_hC : 0 ≤ C)
    (ha : ∀ γ, 0 ≤ a γ) (hact : ∀ γ, 0 ≤ act γ)
    (hcap : ∀ γ, a γ ≤ C * mass γ * Real.sqrt w)
    (hDelete : ∀ S : Finset Γ, jointOccupation μ occ S ≤ ∏ γ ∈ S, act γ)
    (hRoot : ∑ γ, act γ*a γ*Real.exp (8*C*B*mass γ) ≤ w/8) :
    finiteEventMass μ (fun q => w/4 ≤ gasCharge a (occ q)) ≤ Real.exp (-B*Real.sqrt w) := by
  classical
  let lam := 8*B/Real.sqrt w
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hlam : 0 ≤ lam := by unfold lam; positivity
  have hΛ : lam*Real.sqrt w=8*B := by unfold lam; field_simp
  have hb γ : lam*a γ ≤ 8*C*B*mass γ := by
    have h := mul_le_mul_of_nonneg_left (hcap γ) hlam
    rw [show lam*(C * mass γ * Real.sqrt w) = (lam*Real.sqrt w)*(C*mass γ) by ring,hΛ] at h
    linarith only [h,show 8*B*(C*mass γ)=8*C*B*mass γ by ring]
  have hsum : ∑ γ, act γ*(Real.exp (lam*a γ)-1) ≤ lam*(w/8) := by
    calc
      _ ≤ ∑ γ, lam*(act γ*a γ*Real.exp (8*C*B*mass γ)) := by
        apply sum_le_sum
        intro γ _
        calc
          _ ≤ act γ*(lam*a γ*Real.exp (lam*a γ)) :=
            mul_le_mul_of_nonneg_left (exp_sub_one_le_linear _) (hact γ)
          _ = (lam*act γ*a γ)*Real.exp (lam*a γ) := by ring
          _ ≤ (lam*act γ*a γ)*Real.exp (8*C*B*mass γ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hb γ))
              (mul_nonneg (mul_nonneg hlam (hact γ)) (ha γ))
          _ = _ := by ring
      _ = lam*∑ γ, act γ*a γ*Real.exp (8*C*B*mass γ) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hRoot hlam
  calc
    _ ≤ Real.exp (-lam*(w/4)) * ∑ q, μ q*Real.exp (lam*gasCharge a (occ q)) :=
      finite_charge_tail μ hμ _ lam (w/4) hlam
    _ ≤ Real.exp (-lam*(w/4))*Real.exp (lam*(w/8)) :=
      mul_le_mul_of_nonneg_left ((gas_moment_bound μ occ act a lam ha hlam hact hDelete).trans
        (Real.exp_le_exp.mpr hsum)) (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      have hh := Real.sq_sqrt hw.le
      nlinarith [show w=(Real.sqrt w)^2 from hh.symm,
        show lam*(Real.sqrt w)^2=8*B*Real.sqrt w by rw [pow_two,← mul_assoc,hΛ]]

end
end U1.OpenFace
