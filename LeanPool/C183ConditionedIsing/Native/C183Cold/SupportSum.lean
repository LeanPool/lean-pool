/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Cold.LocalAtoms

/-! The low-minority portion of each strict partition is an exact
unordered-support sum, including the uniform spin and all disconnected pairs. -/

@[expose] public section

namespace C183Cold
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183X C183Dipole in
/-- Identify spin words with the sites that differ from a fixed background sign. -/
def spinSupportEquiv (side : Bool) : Finset (Point L) ≃ Mark L where
  toFun := thermalSupport side
  invFun := fun s=>colorSites s (!side)
  left_inv := recover_support side
  right_inv := recover_thermal side

open Classical Finset C183X C183Dipole in
theorem thermal_support_magnet (side : Bool) (P : Finset (Point L)) :
    spin side*magnet (thermalSupport side P)=(L:ℝ)^2-2*(P.card:ℝ) := by
  unfold magnet
  simp only [mul_sum]
  rw [←Fintype.sum_prod_type (fun z : Point L=>spin side*spin (thermalSupport side P z.1 z.2))]
  simp_rw [support_spin_exact,←mul_assoc,←pow_two,spin_square,one_mul]
  simp only [sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,
    ZMod.card,Nat.cast_mul,mul_one,support_card_exact,pow_two]

open Classical Finset C183X C183Dipole in
theorem small_support_strict (L3 : 3 ≤ L) (side : Bool) (P : Finset (Point L)) (n : P.card ≤ 2) :
    0<spin side*magnet (thermalSupport side P) := by
  have r : (3:ℝ)≤(L:ℝ) := by exact_mod_cast L3
  have p : (P.card:ℝ)≤2 := by exact_mod_cast n
  rw [thermal_support_magnet]
  nlinarith

open Classical Finset C183X C183Dipole in
theorem actual_two_minor_support_sum (L3 : 3 ≤ L) (β J t : ℝ) (a : Mark L) (side : Bool) :
    twoMinorMass β J t a side=∑ P : Finset (Point L),
      if P.card≤2 then coldWeight β J t a (thermalSupport side P) else 0 := by
  let e := spinSupportEquiv (L:=L) side
  unfold twoMinorMass
  rw [←Equiv.sum_comp e (fun s=>if 0<spin side*magnet s ∧ (colorSites s (!side)).card≤2 then
    coldWeight β J t a s else 0)]
  apply sum_congr rfl
  intro P _
  change (if 0<spin side*magnet (thermalSupport side P) ∧
    (colorSites (thermalSupport side P) (!side)).card≤2 then
    coldWeight β J t a (thermalSupport side P) else 0)=_
  rw [recover_support]
  by_cases n : P.card≤2
  · simp only [n,small_support_strict L3 side P n,and_self,ite_true]
  · simp only [n,and_false,ite_false]

open Classical Finset C183X C183Dipole in
/-- Total weight contrast between the two backgrounds over supports of size at most two. -/
def smallContrast (β J t : ℝ) (a : Mark L) :=
  ∑ P : Finset (Point L), if P.card≤2 then supportContrast β J t a P else 0

open Classical Finset C183X C183Dipole in
theorem minor_mass_contrast (L3 : 3 ≤ L) (β J t : ℝ) (a : Mark L) :
    twoMinorMass β J t a true-twoMinorMass β J t a false=smallContrast β J t a := by
  unfold smallContrast
  rw [actual_two_minor_support_sum L3,actual_two_minor_support_sum L3,←sum_sub_distrib]
  apply sum_congr rfl
  intro P _
  by_cases h : P.card≤2 <;> simp [h,supportContrast]

end
end C183Cold
