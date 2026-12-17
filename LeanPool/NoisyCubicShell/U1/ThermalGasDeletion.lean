/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalFiniteGas

/-! # Thermal Gas Deletion -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Unnormalized finite hard-core gas weight, zero for a forbidden configuration. -/
def gasWeight (Allowed : Finset Γ → Prop) (activity : Γ → ℝ) (U : Finset Γ) : ℝ := by
  classical exact if Allowed U then ∏ γ ∈ U, activity γ else 0

/-- Finite partition function of the compatible-component gas. -/
def gasPartition (Allowed : Finset Γ → Prop) (activity : Γ → ℝ) : ℝ :=
  ∑ U : Finset Γ, gasWeight Allowed activity U

/-- Normalized law of a finite collection of mutually compatible occupied components. -/
def gasMass (Allowed : Finset Γ → Prop) (activity : Γ → ℝ) (U : Finset Γ) : ℝ :=
  gasWeight Allowed activity U / gasPartition Allowed activity

/-- The occupancy bit of a prescribed component in a finite gas configuration. -/
def gasOcc (U : Finset Γ) (γ : Γ) : Bool :=
  decide (γ ∈ U)

omit [Fintype Γ] [DecidableEq Γ] in
theorem gasWeight_nonneg (Allowed : Finset Γ → Prop) (act : Γ → ℝ) (ha : ∀ γ, 0 ≤ act γ)
    (U : Finset Γ) : 0 ≤ gasWeight Allowed act U := by
  classical
  unfold gasWeight
  split
  · exact prod_nonneg fun i _ => ha i
  · exact le_rfl

omit [DecidableEq Γ] in
theorem gasPartition_pos (Allowed : Finset Γ → Prop) (h₀ : Allowed ∅) (act : Γ → ℝ)
    (ha : ∀ γ, 0 ≤ act γ) : 0 < gasPartition Allowed act := by
  classical
  have h : gasWeight Allowed act ∅ ≤ gasPartition Allowed act :=
    single_le_sum (fun U _ => gasWeight_nonneg Allowed act ha U) (mem_univ ∅)
  have he : gasWeight Allowed act ∅ = 1 := by simp [gasWeight, h₀]
  rw [he] at h
  linarith

omit [DecidableEq Γ] in
theorem gasMass_nonneg (Allowed : Finset Γ → Prop) (h₀ : Allowed ∅) (act : Γ → ℝ)
    (ha : ∀ γ, 0 ≤ act γ) (U : Finset Γ) : 0 ≤ gasMass Allowed act U :=
  div_nonneg (gasWeight_nonneg Allowed act ha U) (gasPartition_pos Allowed h₀ act ha).le

omit [DecidableEq Γ] in
theorem gasMass_total (Allowed : Finset Γ → Prop) (h₀ : Allowed ∅) (act : Γ → ℝ)
    (ha : ∀ γ, 0 ≤ act γ) : ∑ U : Finset Γ, gasMass Allowed act U = 1 :=
  by
  unfold gasMass
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  change gasPartition Allowed act * _ = 1
  exact mul_inv_cancel₀ (gasPartition_pos Allowed h₀ act ha).ne'

/-- Removing any prescribed occupied objects decreases the gas weight by no more than
their activity product. On allowed configurations the equality is exact. -/
theorem gasMass_remove_le (Allowed : Finset Γ → Prop) (h₀ : Allowed ∅)
    (hher : ∀ U V : Finset Γ, V ⊆ U → Allowed U → Allowed V) (act : Γ → ℝ)
    (ha : ∀ γ, 0 ≤ act γ) (S U : Finset Γ) (hSU : S ⊆ U) :
    gasMass Allowed act U ≤ (∏ γ ∈ S, act γ) * gasMass Allowed act (U \ S) := by
  classical
  by_cases h : Allowed U
  · have hh := hher U (U \ S) (sdiff_subset) h
    have hp : (∏ γ ∈ S, act γ) * (∏ γ ∈ U \ S, act γ) = ∏ γ ∈ U, act γ := by
      rw [mul_comm, prod_sdiff hSU]
    simp only [gasMass, gasWeight, h, hh, ite_true, ← mul_div_assoc, hp]
    exact le_rfl
  · simp only [gasMass, gasWeight, h, ite_false, zero_div]
    exact mul_nonneg (prod_nonneg fun i _ => ha i) (gasMass_nonneg Allowed h₀ act ha (U \ S))

/-- Exact deletion inequality for the finite hard-core gas: prescribing any finite
collection costs at most the product of its activities, including the incompatible case. -/
theorem gas_delete (Allowed : Finset Γ → Prop) (h₀ : Allowed ∅)
    (hher : ∀ U V : Finset Γ, V ⊆ U → Allowed U → Allowed V)
    (act : Γ → ℝ) (ha : ∀ γ, 0 ≤ act γ) (S : Finset Γ) :
    jointOccupation (gasMass Allowed act) gasOcc S ≤ ∏ γ ∈ S, act γ := by
  classical
  let P := (univ : Finset (Finset Γ)).filter (fun U => S ⊆ U)
  let f : Finset Γ → Finset Γ := fun U => U \ S
  have hinj : Set.InjOn f ↑P := by
    intro U hU V hV h
    have hu := (mem_filter.mp hU).2
    have hv := (mem_filter.mp hV).2
    change U \ S=V \ S at h
    rw [← sdiff_union_of_subset hu, h, sdiff_union_of_subset hv]
  have he : jointOccupation (gasMass Allowed act) gasOcc S =
      ∑ U ∈ P, gasMass Allowed act U := by
    simp only [jointOccupation, finiteEventMass,gasOcc,decide_eq_true_eq]
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext W
    simp [P,Finset.subset_iff]
  rw [he]
  calc
    _ ≤ ∑ U ∈ P, (∏ γ ∈ S,act γ)*gasMass Allowed act (f U) :=
      sum_le_sum fun U hU => gasMass_remove_le Allowed h₀ hher act ha S U (mem_filter.mp hU).2
    _ = (∏ γ ∈ S,act γ)*∑ U ∈ P.image f, gasMass Allowed act U := by
      rw [mul_sum,sum_image hinj]
    _ ≤ (∏ γ ∈ S,act γ)*∑ U : Finset Γ, gasMass Allowed act U :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun U _ _ => gasMass_nonneg Allowed h₀ act ha U))
        (prod_nonneg fun i _ => ha i)
    _ = _ := by rw [gasMass_total Allowed h₀ act ha,mul_one]

end
end U1.OpenFace
