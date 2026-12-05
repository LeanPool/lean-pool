/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Cold.ThermalSupport

/-! These one- and two-site terms are ratios of the actual thermal Gibbs
weights to their constant background, not assigned polymer activities. -/

@[expose] public section

namespace C183Cold
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183X C183Dipole in
/-- The unit step in the first torus coordinate. -/
abbrev east : Point L := (1,0)
open Classical Finset C183X C183Dipole in
/-- The unit step in the second torus coordinate. -/
abbrev north : Point L := (0,1)

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem step_one_nonzero (L3 : 3 ≤ L) : (1:ZMod L)≠0 := by
  intro h
  have e : (1:ZMod L).val=1 := ZMod.val_one'' (by omega)
  rw [h,ZMod.val_zero] at e
  omega

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem step_two_nonzero (L3 : 3 ≤ L) : (1:ZMod L)+1≠0 := by
  intro h
  have e : ((2:ℕ):ZMod L).val=2 := ZMod.val_natCast_of_lt (by omega)
  rw [Nat.cast_ofNat,←one_add_one_eq_two,h,ZMod.val_zero] at e
  omega

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem axis_steps_distinct (L3 : 3 ≤ L) :
    (east:Point L)≠0 ∧ (north:Point L)≠0 ∧
    (east:Point L)+east≠0 ∧ (north:Point L)+north≠0 ∧
    (east:Point L)≠north ∧ (east:Point L)≠ -north := by
  have e := step_one_nonzero (L:=L) L3
  have d := step_two_nonzero (L:=L) L3
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h; exact e (congrArg Prod.fst h)
  · intro h; exact e (congrArg Prod.snd h)
  · intro h; exact d (congrArg Prod.fst h)
  · intro h; exact d (congrArg Prod.snd h)
  · intro h; exact e (congrArg Prod.fst h)
  · intro h
    have f := congrArg Prod.fst h
    exact e (by simpa using f)

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem inside_singleton (u e : Point L) (e0 : e ≠ 0) :
    insideBonds {u} e=0 := by
  have eq : u+e≠u := fun h=>e0 (add_left_cancel (h.trans (add_zero u).symm))
  simp [insideBonds,supportBit,eq]

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem inside_unordered_pair (u v e : Point L) (ne : u ≠ v) (e0 : e ≠ 0) :
    insideBonds {u,v} e=(if u+e=v then 1 else 0)+(if v+e=u then 1 else 0) := by
  have eq1 : u+e≠u := fun h=>e0 (add_left_cancel (h.trans (add_zero u).symm))
  have eq2 : v+e≠v := fun h=>e0 (add_left_cancel (h.trans (add_zero v).symm))
  unfold insideBonds supportBit
  rw [sum_insert (by simpa using ne),sum_singleton]
  simp only [mem_insert,mem_singleton,eq1,eq2,false_or,or_false]

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem inside_along (u e : Point L) (e0 : e ≠ 0) (e2 : e + e ≠ 0) :
    insideBonds {u,u+e} e=1 := by
  have d : u≠u+e := fun h=>e0 (add_left_cancel (h.symm.trans (add_zero u).symm))
  rw [inside_unordered_pair _ _ _ d e0]
  have r : u+e+e≠u := by
    intro eq
    apply e2
    exact add_left_cancel ((add_assoc u e e).symm.trans (eq.trans (add_zero u).symm))
  simp [r]

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem inside_across (u d e : Point L) (d0 : d ≠ 0) (e0 : e ≠ 0)
    (dn : e ≠ d) (dp : e ≠ -d) :
    insideBonds {u,u+d} e=0 := by
  have uv : u≠u+d := fun h=>d0 (add_left_cancel (h.symm.trans (add_zero u).symm))
  rw [inside_unordered_pair _ _ _ uv e0]
  have aa : u+e≠u+d := fun h=>dn (add_left_cancel h)
  have bb : u+d+e≠u := by
    intro h
    apply dp
    have eq : d+e=0 :=
      add_left_cancel ((add_assoc u d e).symm.trans (h.trans (add_zero u).symm))
    exact eq_neg_of_add_eq_zero_right (add_comm e d ▸ eq)
  simp [aa,bb]

open Classical Finset C183X C183Dipole in
/-- Cold weight on the true background minus that on the false one for the same support. -/
def supportContrast (β J t : ℝ) (a : Mark L) (P : Finset (Point L)) :=
  coldWeight β J t a (thermalSupport true P)-coldWeight β J t a (thermalSupport false P)

open Classical Finset C183X C183Dipole in
theorem support_contrast_exact (β J t : ℝ) (a : Mark L) (P : Finset (Point L)) :
    supportContrast β J t a P =
      -2*Real.exp (-2*β*J*(4*(P.card:ℝ)-2*(insideBonds P east+insideBonds P north)))*
        Real.sinh (2*β*(∑ p∈P,physicalField t a p.1 p.2)) := by
  let A := -2*β*J*(4*(P.card:ℝ)-2*(insideBonds P east+insideBonds P north))
  let B := 2*β*(∑ p∈P,physicalField t a p.1 p.2)
  unfold supportContrast
  rw [exact_support_weight,exact_support_weight]
  have e : spin true=1 ∧ spin false=(-1:ℝ) := ⟨rfl,rfl⟩
  rw [e.1,e.2]
  change Real.exp (A-2*β*1*(∑ p∈P,physicalField t a p.1 p.2))-
    Real.exp (A-2*β*(-1)*(∑ p∈P,physicalField t a p.1 p.2))=_
  rw [show A-2*β*1*(∑ p∈P,physicalField t a p.1 p.2)=A+(-B) by dsimp [B]; ring,
      show A-2*β*(-1)*(∑ p∈P,physicalField t a p.1 p.2)=A+B by dsimp [B]; ring]
  change Real.exp (A+(-B))-Real.exp (A+B)= -2*Real.exp A*Real.sinh B
  rw [Real.exp_add,Real.exp_add,Real.sinh_eq]
  ring

open Classical Finset C183X C183Dipole in
theorem singleton_true_contrast (L3 : 3 ≤ L) (β J t : ℝ) (a : Mark L) (u : Point L) :
    supportContrast β J t a {u}=
      -2*Real.exp (-8*β*J)*Real.sinh (2*β*physicalField t a u.1 u.2) := by
  have h := axis_steps_distinct L3
  rw [support_contrast_exact,inside_singleton u east h.1,inside_singleton u north h.2.1,
    card_singleton,sum_singleton]
  congr 2
  congr 1
  norm_num; ring

open Classical Finset C183X C183Dipole in
theorem vertical_true_contrast (L3 : 3 ≤ L) (β J t : ℝ) (a : Mark L) (u : Point L) :
    supportContrast β J t a {u,u+north}=verticalDifference β J t a u.1 u.2 := by
  have h := axis_steps_distinct L3
  have uv : u≠u+north := fun e=>h.2.1 (add_left_cancel (e.symm.trans (add_zero u).symm))
  rw [support_contrast_exact,inside_along u north h.2.1 h.2.2.2.1,
    inside_across u north east h.2.1 h.1 h.2.2.2.2.1 h.2.2.2.2.2,
    card_insert_of_notMem (by simpa using uv),card_singleton,
    sum_insert (by simpa using uv),sum_singleton]
  unfold verticalDifference
  simp only [Prod.fst_add,Prod.snd_add,add_zero]
  congr 2
  congr 1
  ring

open Classical Finset C183X C183Dipole in
theorem true_vertical_activity_sum (L3 : 3 ≤ L) (β J t : ℝ) (a : Mark L) :
    (∑ u : Point L,supportContrast β J t a {u,u+north})=quantum β J t*verticalCurrent a := by
  simp_rw [vertical_true_contrast L3 β J t a]
  rw [Fintype.sum_prod_type]
  exact exact_domino_quantum β J t a

open Classical Finset C183X C183Dipole in
theorem binary_sinh_linear (v : ℝ) (a b : Bool) :
    Real.sinh (v*(spin a-spin b))=Real.sinh (2*v)*(spin a-spin b)/2 := by
  cases a <;> cases b <;> norm_num [spin,mul_comm v (2:ℝ)]
  ring

open Classical Finset C183X C183Dipole in
theorem true_single_activity_cancels (L3 : 3 ≤ L) (β J t : ℝ) (a : Mark L) :
    (∑ u : Point L,supportContrast β J t a {u})=0 := by
  simp_rw [singleton_true_contrast L3]
  have H (u : Point L) : Real.sinh (2*β*physicalField t a u.1 u.2)=
      (Real.sinh (4*β*t)/2)*grad a u.1 u.2 := by
    unfold physicalField grad
    rw [show 2*β*(t*(spin (a u.1 u.2)-spin (a (u.1-1) u.2)))=
      (2*β*t)*(spin (a u.1 u.2)-spin (a (u.1-1) u.2)) by ring,
      binary_sinh_linear,show 2*(2*β*t)=4*β*t by ring]
    ring
  simp_rw [H,mul_assoc,←mul_sum]
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [horizontal_telescopes,sum_const_zero,mul_zero]

open Classical Finset C183X C183Dipole in
theorem horizontal_true_contrast (L3 : 3 ≤ L) (β J t : ℝ) (a : Mark L) (u : Point L) :
    supportContrast β J t a {u,u+east}=
      -2*Real.exp (-12*β*J)*
        Real.sinh (2*β*t*(spin (a (u.1+1) u.2)-spin (a (u.1-1) u.2))) := by
  have h := axis_steps_distinct L3
  have uv : u≠u+east := fun e=>h.1 (add_left_cancel (e.symm.trans (add_zero u).symm))
  have hne : (north:Point L)≠ -east := by
    intro e
    apply h.2.2.2.2.2
    rw [e,neg_neg]
  rw [support_contrast_exact,inside_along _ _ h.1 h.2.2.1,
    inside_across u east north h.1 h.2.1 h.2.2.2.2.1.symm hne,
    card_insert_of_notMem (by simpa using uv),card_singleton,
    sum_insert (by simpa using uv),sum_singleton]
  have q : physicalField t a u.1 u.2+physicalField t a (u.1+1) u.2=
      t*(spin (a (u.1+1) u.2)-spin (a (u.1-1) u.2)) := by
    unfold physicalField
    rw [add_sub_cancel_right]
    ring
  simp only [Prod.fst_add,Prod.snd_add,add_zero]
  rw [q]
  have g : -2*β*J*(4*(↑(1+1:ℕ):ℝ)-2*1)= -12*β*J := by norm_num; ring
  rw [g]
  simp only [mul_assoc]

open Classical Finset C183X C183Dipole in
theorem true_horizontal_activity_cancels (L3 : 3 ≤ L) (β J t : ℝ) (a : Mark L) :
    (∑ u : Point L,supportContrast β J t a {u,u+east})=0 := by
  simp_rw [horizontal_true_contrast L3,binary_sinh_linear,div_eq_mul_inv]
  have H (u : Point L) :
      -2*Real.exp (-12*β*J)*
        (Real.sinh (2*(2*β*t))*(spin (a (u.1+1) u.2)-spin (a (u.1-1) u.2)) * 2⁻¹) =
      (-2*Real.exp (-12*β*J)*Real.sinh (2*(2*β*t))*2⁻¹)*
        (spin (a (u.1+1) u.2)-spin (a (u.1-1) u.2)) := by ring
  simp_rw [H,←mul_sum]
  rw [Fintype.sum_prod_type,sum_comm]
  have E (y : ZMod L) : (∑ x,(spin (a (x+1) y)-spin (a (x-1) y)))=0 := by
    rw [sum_sub_distrib,torus_shift_sum (fun x=>spin (a x y)) 1]
    have e := torus_shift_sum (fun x=>spin (a x y)) (-1)
    simp only [sub_eq_add_neg,e,add_neg_cancel]
  simp only [E,sum_const_zero,mul_zero]

end
end C183Cold
