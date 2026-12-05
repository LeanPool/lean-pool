/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Cold.QuantumRemainder

/-! Exact actual spin weights on the support of flipped thermal sites.
Both periodic forward-cut counts are recovered from internal bonds. -/

@[expose] public section

namespace C183Cold
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183X C183Dipole in
/-- The word with the background sign flipped precisely on `P`. -/
def thermalSupport (sign : Bool) (P : Finset (Point L)) : Mark L :=
  fun x y=>if (x,y)∈P then !sign else sign

open Classical Finset C183X C183Dipole in
/-- The real-valued indicator that a site belongs to the support. -/
def supportBit (P : Finset (Point L)) (z : Point L) : ℝ := if z∈P then 1 else 0

open Classical Finset C183X C183Dipole in
/-- Number of bonds of displacement `e` with both endpoints in the support. -/
def insideBonds (P : Finset (Point L)) (e : Point L) : ℝ :=
  ∑ z∈P,supportBit P (z+e)

open Classical Finset C183X C183Dipole in
theorem recover_support (sign : Bool) (P : Finset (Point L)) :
    colorSites (thermalSupport sign P) (!sign)=P := by
  ext z
  rw [color_site_iff]
  change (if z∈P then !sign else sign)= !sign ↔ z∈P
  by_cases e : z∈P <;> cases sign <;> simp [e]

open Classical Finset C183X C183Dipole in
theorem recover_thermal (sign : Bool) (s : Mark L) :
    thermalSupport sign (colorSites s (!sign))=s := by
  funext x y
  simp only [thermalSupport,color_site_iff]
  cases sign <;> cases s x y <;> simp

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem support_spin_exact (sign : Bool) (P : Finset (Point L)) (z : Point L) :
    spin (thermalSupport sign P z.1 z.2)=spin sign*(1-2*supportBit P z) := by
  have e : (z.1,z.2)=z := Prod.eta _
  by_cases h : z∈P <;> cases sign <;> norm_num [thermalSupport,supportBit,spin,e,h]

open Classical Finset C183X C183Dipole in
theorem support_card_exact (P : Finset (Point L)) :
    (∑ z,supportBit P z)=(P.card:ℝ) := by
  unfold supportBit
  rw [←Finset.sum_filter]
  have e : Finset.univ.filter (fun z=>z∈P)=P := by ext z; simp
  rw [e]
  simp

open Classical Finset C183X C183Dipole in
theorem support_internal_exact (P : Finset (Point L)) (e : Point L) :
    (∑ z,supportBit P z*supportBit P (z+e))=insideBonds P e := by
  have e : (Finset.univ.filter (fun z=>z∈P))=P := by ext z; simp
  unfold insideBonds
  conv_rhs => rw [←e,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : z∈P <;> simp [supportBit,h]

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem support_joint_jump (sign : Bool) (P : Finset (Point L)) (u v : Point L) :
    jump (thermalSupport sign P u.1 u.2) (thermalSupport sign P v.1 v.2)=
      supportBit P u+supportBit P v-2*supportBit P u*supportBit P v := by
  have eu : (u.1,u.2)=u := Prod.eta _
  have ev : (v.1,v.2)=v := Prod.eta _
  by_cases h : u∈P <;> by_cases k : v∈P <;> cases sign <;>
    norm_num [jump,thermalSupport,supportBit,eu,ev,h,k]

open Classical Finset C183X C183Dipole in
theorem support_directional (sign : Bool) (P : Finset (Point L)) (e : Point L) :
    (∑ z,jump (thermalSupport sign P z.1 z.2) (thermalSupport sign P (z+e).1 (z+e).2))=
      2*(P.card:ℝ)-2*insideBonds P e := by
  simp_rw [support_joint_jump]
  have sh : (∑ z,supportBit P (z+e))=∑ z,supportBit P z :=
    Equiv.sum_comp (Equiv.addRight e) (supportBit P)
  simp only [sum_sub_distrib,sum_add_distrib,mul_assoc,←mul_sum]
  rw [sh,support_card_exact,support_internal_exact]
  ring

open Classical Finset C183X C183Dipole in
theorem support_cut_x (sign : Bool) (P : Finset (Point L)) :
    cutX (thermalSupport sign P) = 2*(P.card:ℝ)-2*insideBonds P (1,0) := by
  rw [← support_directional sign P ((1,0):Point L),Fintype.sum_prod_type]
  simp [cutX]

open Classical Finset C183X C183Dipole in
theorem support_cut_y (sign : Bool) (P : Finset (Point L)) :
    cutY (thermalSupport sign P) = 2*(P.card:ℝ)-2*insideBonds P (0,1) := by
  rw [← support_directional sign P ((0,1):Point L),Fintype.sum_prod_type]
  simp [cutY]

open Classical Finset C183X C183Dipole in
theorem complete_field_zero (t : ℝ) (a : Mark L) :
    (∑ z : Point L,physicalField t a z.1 z.2)=0 := by
  rw [Fintype.sum_prod_type,sum_comm]
  unfold physicalField
  apply sum_eq_zero
  intro y _
  simp only [←mul_sum]
  have h := horizontal_telescopes a y
  unfold grad at h
  rw [h,mul_zero]

open Classical Finset C183X C183Dipole in
theorem all_field_support_exact (t : ℝ) (a : Mark L) (P : Finset (Point L)) :
    (∑ z,physicalField t a z.1 z.2*supportBit P z)=∑ z∈P,physicalField t a z.1 z.2 := by
  have e : (Finset.univ.filter (fun z=>z∈P))=P := by ext z; simp
  conv_rhs => rw [←e,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : z∈P <;> simp [supportBit,h]

open Classical Finset C183X C183Dipole in
theorem support_interaction (t : ℝ) (a : Mark L) (sign : Bool) (P : Finset (Point L)) :
    interaction t a (thermalSupport sign P)=
      -2*spin sign*(∑ p∈P,physicalField t a p.1 p.2) := by
  unfold interaction
  rw [←Fintype.sum_prod_type (fun z : Point L=>
    physicalField t a z.1 z.2*spin (thermalSupport sign P z.1 z.2))]
  simp_rw [support_spin_exact]
  calc
    _ = spin sign*(∑ z : Point L,physicalField t a z.1 z.2)-
        2*spin sign*(∑ z : Point L,physicalField t a z.1 z.2*supportBit P z) := by
      simp only [mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      ring
    _ = _ := by rw [complete_field_zero,all_field_support_exact,mul_zero,zero_sub]; ring

open Classical Finset C183X C183Dipole in
theorem exact_support_weight (β J t : ℝ) (a : Mark L) (sign : Bool) (P : Finset (Point L)) :
    coldWeight β J t a (thermalSupport sign P)=Real.exp
      (-2*β*J*(4*(P.card:ℝ)-2*(insideBonds P (1,0)+insideBonds P (0,1)))-
        2*β*spin sign*(∑ z∈P,physicalField t a z.1 z.2)) := by
  unfold coldWeight groundExponent nativeExponent
  rw [exchange_periodic_cuts,totalCut,support_cut_x,support_cut_y,support_interaction]
  congr 1
  ring

end
end C183Cold
