/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Mixed.Growth

/-! Literal Gibbs probabilities, including ties, and the true disjoint
empty/long decomposition of their common Boltzmann normalization. -/

@[expose] public section

namespace C183Phase
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
/-- The normalized finite Gibbs mass of the configurations satisfying `P`. -/
def nativeGibbsProbability (β J t : ℝ) (a : Mark L) (P : Mark L → Prop) : ℝ :=
  (∑ s : Mark L,if P s then Real.exp (nativeExponent β J t a s) else 0)/
    (∑ s : Mark L,Real.exp (nativeExponent β J t a s))

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
/-- The total finite mass in the cold normalization, summed over all configurations. -/
def nativeColdTotal (β J t : ℝ) (a : Mark L) : ℝ :=
  ∑ s : Mark L,coldWeight β J t a s

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
/-- The unnormalized cold mass of configurations with zero magnetization. -/
def nativeTieMass (β J t : ℝ) (a : Mark L) : ℝ :=
  ∑ s : Mark L,if magnet s=0 then coldWeight β J t a s else 0

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
/-- The combined unnormalized cold mass of the two empty sectors. -/
def nativeEmptyTotal (β J t : ℝ) (a : Mark L) {R : ℕ} (r : R ≤ L) : ℝ :=
  emptyMass β J t a r true+emptyMass β J t a r false

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem actual_gibbs_probability_cold_ratio (β J t : ℝ) (a : Mark L) (P : Mark L → Prop) :
    nativeGibbsProbability β J t a P=
      (∑ s : Mark L,if P s then coldWeight β J t a s else 0)/nativeColdTotal β J t a := by
  let K := Real.exp (groundExponent β J L)
  have k0 : K≠0 := (Real.exp_pos _).ne'
  have gain (s : Mark L) : Real.exp (nativeExponent β J t a s)=K*coldWeight β J t a s := by
    unfold coldWeight K
    rw [←Real.exp_add]
    congr 1
    ring
  unfold nativeGibbsProbability nativeColdTotal
  simp_rw [gain,←mul_sum]
  have num : (∑ s : Mark L,if P s then K*coldWeight β J t a s else 0)=
      K*(∑ s : Mark L,if P s then coldWeight β J t a s else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    split <;> simp_all
  rw [num]
  exact mul_div_mul_left _ _ k0

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem native_phase_roles (s : Mark L) {R : ℕ} (r : R ≤ L) (b : Bool) :
    (emptyOf r s b ∧ ¬emptyOf r s (!b) ∧ ¬hasLong R s) ∨
    (emptyOf r s (!b) ∧ ¬emptyOf r s b ∧ ¬hasLong R s) ∨
    (hasLong R s ∧ ¬emptyOf r s b ∧ ¬emptyOf r s (!b)) := by
  by_cases h : shortOnly R s
  · have n : ¬hasLong R s := fun f=>f h
    have ne : ∀ d : Bool,emptyOf r s d→background s r h=d := by
      rintro d ⟨h',z⟩
      exact z
    have mex {d e : Bool} (hd : background s r h=d) (de : d≠e) : ¬emptyOf r s e :=
      fun wrong=>de (hd.symm.trans (ne _ wrong))
    cases b <;> cases hb : background s r h <;>
      simp only [Bool.not_true,Bool.not_false] <;>
      first
      | exact Or.inl ⟨⟨h,hb⟩,mex hb (by decide),n⟩
      | exact Or.inr (Or.inl ⟨⟨h,hb⟩,mex hb (by decide),n⟩)
  · exact Or.inr (Or.inr ⟨h,fun e=>h e.choose,fun e=>h e.choose⟩)

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem signed_native_magnet_opposite (s : Mark L) (b : Bool) :
    spin (!b)*magnet s=-(spin b*magnet s) := by
  cases b <;> simp [spin]

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem actual_cold_total_is_two_empty_plus_long (β J t : ℝ) (a : Mark L)
    {R : ℕ} (r : R ≤ L) :
    nativeColdTotal β J t a=nativeEmptyTotal β J t a r+longMass β J t a R := by
  unfold nativeColdTotal nativeEmptyTotal emptyMass longMass
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rcases native_phase_roles s r true with h|h|h <;> simp_all

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem strict_and_tie_exhaust_actual_partition (β J t : ℝ) (a : Mark L) :
    strictMass β J t a true+strictMass β J t a false+nativeTieMass β J t a=
      nativeColdTotal β J t a := by
  unfold strictMass nativeTieMass nativeColdTotal
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rcases lt_trichotomy (magnet s) 0 with a|a|a
  · have neg : ¬0<magnet s := not_lt_of_ge a.le
    have neq : magnet s≠0 := a.ne
    simp [spin,neg,neq,a]
  · simp [spin,a]
  · have neg : ¬magnet s<0 := not_lt_of_ge a.le
    have neq : magnet s≠0 := a.ne'
    simp [spin,a,neg,neq]

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem strict_mass_between_actual_empty_errors (β J t : ℝ) (a : Mark L)
    {R : ℕ} (r : R ≤ L) (b : Bool) :
    emptyMass β J t a r b-wrongEmptyMass β J t a r b≤strictMass β J t a b ∧
    strictMass β J t a b≤
      emptyMass β J t a r b+wrongEmptyMass β J t a r (!b)+longMass β J t a R := by
  constructor
  · unfold emptyMass wrongEmptyMass strictMass
    rw [←sum_sub_distrib]
    apply sum_le_sum
    intro s _
    by_cases e : emptyOf r s b
    · by_cases p : 0<spin b*magnet s
      · simp [e,p,not_le_of_gt p]
      · simp [e,p,le_of_not_gt p]
    · by_cases p : 0<spin b*magnet s
      · simpa [e,p] using (weight_positive β J t a s).le
      · simp [e,p]
  · unfold emptyMass wrongEmptyMass strictMass longMass
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro s _
    by_cases p : 0<spin b*magnet s
    · have opp : spin (!b)*magnet s≤0 := by rw [signed_native_magnet_opposite]; linarith
      rcases native_phase_roles s r b with h|h|h <;> simp_all
    · rw [ite_eq_right p]
      exact add_nonneg
        (add_nonneg (by split <;> first | exact (weight_positive β J t a s).le | norm_num)
          (by split <;> first | exact (weight_positive β J t a s).le | norm_num))
        (by split <;> first | exact (weight_positive β J t a s).le | norm_num)

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem actual_tie_mass_bounded_by_wrong_empties_and_long (β J t : ℝ) (a : Mark L)
    {R : ℕ} (r : R ≤ L) :
    nativeTieMass β J t a≤wrongEmptyMass β J t a r true+
      wrongEmptyMass β J t a r false+longMass β J t a R := by
  unfold nativeTieMass wrongEmptyMass longMass
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro s _
  by_cases p : magnet s=0
  · rcases native_phase_roles s r true with h|h|h <;> simp_all
  · rw [ite_eq_right p]
    exact add_nonneg
      (add_nonneg (by split <;> first | exact (weight_positive β J t a s).le | norm_num)
        (by split <;> first | exact (weight_positive β J t a s).le | norm_num))
      (by split <;> first | exact (weight_positive β J t a s).le | norm_num)

end
end C183Phase
