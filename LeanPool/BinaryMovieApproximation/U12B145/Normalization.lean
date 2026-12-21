/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B145.Attainment
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! Normalize an arbitrary finite stationary rate array on its actual support.
Add a private, symmetric two-state coordinate to each supported state; it
preserves the observed generator and produces strictly positive exits. -/

@[expose] public section
namespace U12B145
open Finset Matrix MeasureTheory A62U12.Ideal A62U12.Flow
open scoped Matrix.Norms.Operator ENNReal NNReal
noncomputable section


/-- Finite jump-rate matrix with zero diagonal and a normalized stationary distribution. -/
structure StationaryRates (X : Type*) [Fintype X] where
  /-- Stationary probability weights, which may vanish off the support. -/
  π : X→ℝ
  /-- Nonnegative jump rates between hidden states with a zero diagonal. -/
  rate : X→X→ℝ
  weight_nonneg : ∀ x,0≤π x
  total : ∑ x,π x=1
  nonneg : ∀ x y,0≤rate x y
  diagonal : ∀ x,rate x x=0
  stationary : ∀ i,∑ j,π i*rate i j=∑ j,π j*rate j i

variable {X : Type*} [Fintype X] [DecidableEq X] (C : StationaryRates X)

/-- States with strictly positive stationary weight. -/
abbrev Support := {i : X // 0<C.π i}
/-- Two labeled copies of each state of positive stationary weight. -/
abbrev Lifted := Support C×Bool
/-- Project from a duplicated support state back to the original state. -/
def forget (i : Lifted C) : X := i.1.val
/-- Every positive transition between supported states has a positive reverse transition. -/
def supportedReciprocal : Prop :=
  ∀ i j : Support C,0<C.rate i j → 0<C.rate j i

omit [DecidableEq X] in
theorem weight_outside {j : X} (nj : ¬0<C.π j) : C.π j=0 :=
  le_antisymm (not_lt.mp nj) (C.weight_nonneg j)

omit [DecidableEq X] in
theorem rate_closed (i : Support C) {j : X} (nj : ¬0<C.π j) : C.rate i j=0 := by
  have q := C.stationary j
  rw [weight_outside C nj] at q
  simp only [zero_mul,Finset.sum_const_zero] at q
  have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun k=>C.π k*C.rate k j)
    (fun k _=>mul_nonneg (C.weight_nonneg k) (C.nonneg k j)) (Finset.mem_univ i.val)
  rw [←q] at le
  exact le_antisymm (le_of_not_gt (fun r=>not_lt_of_ge le (mul_pos i.property r))) (C.nonneg ..)

omit [DecidableEq X] in
theorem sum_support (g : X → ℝ) (zero : ∀ i,¬0<C.π i → g i = 0) :
    (∑ i : Support C,g i) = ∑ i,g i := by
  rw [←Finset.sum_subtype (Finset.univ.filter (fun i=>0<C.π i)) (by simp) g]
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro i _ hi
  exact zero i (fun e=>hi (mem_filter.mpr ⟨Finset.mem_univ _,e⟩))

/-- Use the original rates within each copy and unit rates between corresponding duplicate
states. -/
def liftRate (i j : Lifted C) : ℝ :=
  if i.2=j.2 then C.rate i.1 j.1 else if i.1=j.1 then 1 else 0

theorem liftRate_pair (i : Lifted C) (j : Support C) :
    (∑ b : Bool,liftRate C i (j,b))=C.rate i.1 j+(if i.1=j then 1 else 0) := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [liftRate,add_comm]

theorem liftRate_into (j : Lifted C) (i : Support C) :
    (∑ b : Bool,liftRate C (i,b) j)=C.rate i j.1+(if i=j.1 then 1 else 0) := by
  rcases j with ⟨j,b⟩
  cases b <;> simp [liftRate,add_comm]

theorem liftRate_sum (i : Lifted C) : (∑ j,liftRate C i j)= (∑ j,C.rate i.1 j)+1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [liftRate_pair,Finset.sum_add_distrib]
  simp only [mem_univ,ite_true,Finset.sum_ite_eq]
  rw [sum_support C _ (fun _ h=>rate_closed C i.1 h)]

/-- Rival on the duplicate support with stationary mass split equally between the two copies. -/
def liftRival (recip : supportedReciprocal C) : Rival (Lifted C) where
  π i := C.π i.1/2
  rate := liftRate C
  positive i := div_pos i.1.property (by norm_num)
  norm := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have e (i : Support C) : C.π i / 2 + C.π i / 2=C.π i := by ring
    simp_rw [e]
    rw [sum_support C _ (fun _ h=>weight_outside C h),C.total]
  nonneg i j := by unfold liftRate; split_ifs <;> first | exact C.nonneg .. | norm_num
  loop i := by simp [liftRate,C.diagonal]
  live i := by rw [liftRate_sum];positivity [Finset.sum_nonneg (fun j
      (_ : j∈Finset.univ)=>C.nonneg i.1 j)]
  reciprocal i j p := by
    by_cases same : i.2=j.2
    · have h : 0<C.rate i.1 j.1 := by simpa [liftRate,same] using p
      simpa [liftRate,same.symm] using recip i.1 j.1 h
    · by_cases s : i.1=j.1
      · simp [liftRate,Ne.symm same,s.symm]
      · simp [liftRate,same,s] at p
  stationary i := by
    rw [←Finset.mul_sum,liftRate_sum,Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum,liftRate_into,mul_add,Finset.sum_add_distrib]
    have e : (∑ j : Support C,C.π j/2*(if j=i.1 then 1 else 0))=C.π i.1/2 := by simp [mul_ite]
    rw [e]
    have r : (∑ j : Support C,C.π j/2*C.rate j i.1)=(∑ j : X,C.π j*C.rate j i.1)/2 := by
      simp_rw [div_mul_eq_mul_div,←Finset.sum_div]
      rw [sum_support C (fun j=>C.π j*C.rate j i.1)
        (fun j hx=>by rw [weight_outside C hx,zero_mul])]
    rw [r,←C.stationary,←Finset.mul_sum]
    ring

/-- Jump generator with the outgoing rate subtracted on the diagonal. -/
def rawGenerator : Mat X :=
  fun i j=>C.rate i j-(if i=j then ∑ y,C.rate i y else 0)

/-- Stationary entropy-production sum over directed raw-rate fluxes and their reversed fluxes. -/
def rawDissipation : ℝ :=
  ∑ i,∑ j,(C.π i*C.rate i j)*Real.log ((C.π i*C.rate i j)/(C.π j*C.rate j i))

theorem lift_entropy (recip : supportedReciprocal C) :
    dissipation (liftRival C recip)=rawDissipation C := by
  unfold dissipation rawDissipation
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Separate the genuine state-to-state currents and the symmetric flip.
  have term (i j : Support C) (b d : Bool) :
      flux (liftRival C recip) (i,b) (j,d) *
        Real.log (flux (liftRival C recip) (i,b) (j,d)/flux (liftRival C recip) (j,d) (i,b)) =
      if b=d then (C.π i*C.rate i j)*Real.log ((C.π i*C.rate i j)/(C.π j*C.rate j i))/2 else 0 := by
    by_cases same : b=d
    · simp only [flux,liftRival,liftRate,same,ite_true]
      simp_rw [div_mul_eq_mul_div]
      have R (x y : ℝ) : (x/2)/(y/2)=x/y := by
        by_cases hy : y=0 <;> field_simp
      rw [R]
    · by_cases s : i=j
      · subst j
        simp [flux,liftRival,liftRate,same,Ne.symm same]
      · simp [flux,liftRival,liftRate,same,Ne.symm same,s,Ne.symm s]
  simp_rw [term,Fintype.sum_bool]
  simp only [Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,zero_add,add_zero]
  let E (i j : X) := (C.π i*C.rate i j)*Real.log ((C.π i*C.rate i j)/(C.π j*C.rate j i))
  change (∑ i : Support C,((∑ j : Support C,E i j/2)+(∑ j : Support C,E i j/2)))=(∑ i,∑ j,E i j)
  have re (i : Support C) : (∑ j : Support C,E i j/2)+(∑ j :
    Support C,E i j/2)=∑ j : Support C,E i j := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  simp_rw [re]
  rw [sum_support C (fun i=>∑ j : Support C,E i j) (fun i h=>by simp [E,weight_outside C h])]
  apply Finset.sum_congr rfl
  intro i _
  by_cases p : 0<C.π i
  · exact sum_support C (E i) (fun j h=>by simp [E,rate_closed C ⟨i,p⟩ h])
  · simp [E,weight_outside C p]

end
end U12B145
