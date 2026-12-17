/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalSimpleBridge
public import LeanPool.NoisyCubicShell.U1.ThermalContestMixture

/-! # Thermal Two Copy Deletion -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Finite union estimate for any events covered by a supplied finite witnessing family. -/
theorem finiteEventMass_cover_sum {Q I : Type*} [Fintype Q] (μ : Q → ℝ) (hμ : ∀ q, 0 ≤ μ q)
    (E : Q → Prop) (S : Finset I) (A : I → Q → Prop) (h : ∀ q, E q → ∃ i ∈ S, A i q) :
    finiteEventMass μ E ≤ ∑ i ∈ S, finiteEventMass μ (A i) := by
  classical
  unfold finiteEventMass
  rw [sum_comm]
  apply sum_le_sum
  intro q _
  by_cases he : E q
  · rw [ite_eq_left he]
    obtain ⟨i, hi, ha⟩ := h q he
    have hs :=
      single_le_sum (f := fun j => if A j q then μ q else 0)
        (fun j _ => by split <;> simp [hμ q]) hi
    rwa [ite_eq_left ha] at hs
  · rw [ite_eq_right he]
    exact sum_nonneg fun i _ => by split <;> simp [hμ q]

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Independent copies factor the probability of simultaneous specified occupation. -/
theorem double_gas_occupation_factor (μ : Finset Γ → ℝ) (S T : Finset Γ) :
    finiteEventMass (doubleMass μ) (fun p => S ⊆ p.1 ∧ T ⊆ p.2) =
      jointOccupation μ gasOcc S * jointOccupation μ gasOcc T :=
  by
  classical
  have he (R U : Finset Γ) : (∀ γ ∈ R, gasOcc U γ = true) ↔ R ⊆ U := by
    simp [gasOcc, Finset.subset_iff]
  simp only [jointOccupation, finiteEventMass, doubleMass, he]
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  by_cases p' : S ⊆ p <;> by_cases q' : T ⊆ q <;> simp [p', q']

omit [Fintype Γ] [DecidableEq Γ] in
theorem pairAllowed_hereditary (C : Γ → Γ → Prop) (U V : Finset Γ) (h : V ⊆ U)
    (hU : pairAllowed C U) : pairAllowed C V := fun x hx y hy hxy => hU x (h hx) y (h hy) hxy

/-- Exact two-copy version of the contour deletion bound: charging two choices of
color per distinct simple-path vertex yields the product of doubled activities. -/
theorem gas_union_occupation (C : Γ → Γ → Prop) (act : Γ → ℝ) (ha : ∀ γ, 0 ≤ act γ)
    (S : Finset Γ) :
    finiteEventMass (doubleMass (gasMass (pairAllowed C) act)) (fun p => S ⊆ p.1 ∪ p.2) ≤
      ∏ γ ∈ S, (2 * act γ) :=
  by
  classical
  let μ := gasMass (pairAllowed C) act
  have hμ := gasMass_nonneg _ (pairAllowed_empty C) act ha
  have hdouble (p : Finset Γ × Finset Γ) : 0 ≤ doubleMass μ p := mul_nonneg (hμ _) (hμ _)
  have hcov (p : Finset Γ × Finset Γ) (h : S ⊆ p.1 ∪ p.2) :
    ∃ T ∈ S.powerset, T ⊆ p.1 ∧ S \ T ⊆ p.2 :=
    by
    let T := S ∩ p.1
    refine ⟨T, mem_powerset.mpr inter_subset_left, inter_subset_right, ?_⟩
    intro x hx
    have hx₁ := (mem_sdiff.mp hx).1
    have hx₂ := (mem_sdiff.mp hx).2
    exact (mem_union.mp (h hx₁)).resolve_left (fun hp => hx₂ (mem_inter.mpr ⟨hx₁, hp⟩))
  refine
    (finiteEventMass_cover_sum _ hdouble _ S.powerset (fun T p => T ⊆ p.1 ∧ S \ T ⊆ p.2)
          hcov).trans
      ?_
  calc
    _ ≤ ∑ _T ∈ S.powerset, ∏ γ ∈ S, act γ :=
      by
      apply sum_le_sum
      intro T hT
      rw [double_gas_occupation_factor]
      have hS' := gas_delete _ (pairAllowed_empty C) (pairAllowed_hereditary C) act ha (S \ T)
      have hT' := gas_delete _ (pairAllowed_empty C) (pairAllowed_hereditary C) act ha T
      have h₁ :=
        mul_le_mul hT' hS' (finiteEventMass_nonneg μ hμ _) (prod_nonneg fun _ _ => ha _)
      exact h₁.trans_eq (by rw [mul_comm, prod_sdiff (mem_powerset.mp hT)])
    _ = _ := by simp [sum_const, nsmul_eq_mul, card_powerset, prod_mul_distrib, prod_const]

/-- A genuinely simple occupied path pays at most u^path_mass times 2^length; for
positive integer masses this is no more than (2u)^path_mass. -/
theorem simple_path_gas_mass (C : Γ → Γ → Prop) (m : Γ → ℕ) (hm : ∀ γ, 0 < m γ) (u : ℝ)
    (hu : 0 ≤ u) (xs : List Γ) (_hxs : xs.Nodup) :
    finiteEventMass (doubleMass (gasMass (pairAllowed C) (fun γ => u ^ m γ)))
        (fun p => xs.toFinset ⊆ p.1 ∪ p.2) ≤
      (2 * u) ^ (∑ γ ∈ xs.toFinset, m γ) :=
  by
  refine
    (gas_union_occupation C (fun γ => u ^ m γ) (fun _ => pow_nonneg hu _) xs.toFinset).trans
      ?_
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro γ hγ
  rw [mul_pow]
  exact
    mul_le_mul_of_nonneg_right
      (by
        simpa only [pow_one] using
          pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 1 ≤ m γ from hm γ))
      (pow_nonneg hu _)

end
end U1.OpenFace
