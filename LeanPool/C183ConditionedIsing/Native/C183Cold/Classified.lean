/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Cold.SupportSum

/-! Exact finite distinction between the singleton, horizontal, vertical,
and disconnected two-spin supports in the actual strict thermal sum. -/

@[expose] public section

namespace C183Cold
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183X C183Dipole in
/-- The family of singleton supports on the torus. -/
def singles (L : ℕ) [NeZero L] : Finset (Finset (Point L)) :=
  Finset.univ.image (fun p : Point L=>({p}:Finset (Point L)))
open Classical Finset C183X C183Dipole in
/-- All translates of the support consisting of the origin and the displacement `e`. -/
def dominoes (e : Point L) : Finset (Finset (Point L)) :=
  Finset.univ.image (fun p : Point L=>({p,p+e}:Finset (Point L)))

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem pair_label_unique (e : Point L) (_e0 : e ≠ 0) (e2 : e + e ≠ 0) :
    Function.Injective (fun p : Point L=>({p,p+e}:Finset (Point L))) := by
  intro u v h
  change ({u,u+e}:Finset (Point L))={v,v+e} at h
  have uv : u∈({v,v+e}:Finset (Point L)) := by rw [←h]; simp
  simp only [mem_insert,mem_singleton] at uv
  rcases uv with q|q
  · exact q
  · have w : u+e∈({v,v+e}:Finset (Point L)) := by rw [←h]; simp
    simp only [mem_insert,mem_singleton] at w
    rcases w with we|we
    · exfalso
      apply e2
      rw [q,add_assoc] at we
      exact add_left_cancel (we.trans (add_zero _).symm)
    · exact add_right_cancel we

open Classical Finset C183X C183Dipole in
theorem member_domino_card (e : Point L) (e0 : e ≠ 0) {P : Finset (Point L)}
    (h : P ∈ dominoes e) : P.card=2 := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  have d : u≠u+e := fun q=>e0 (add_left_cancel (q.symm.trans (add_zero u).symm))
  rw [card_insert_of_notMem (by simpa using d),card_singleton]

open Classical Finset C183X C183Dipole in
theorem singles_domino_disjoint (e : Point L) (e0 : e ≠ 0) :
    Disjoint (singles L) (dominoes e) := by
  apply Finset.disjoint_left.mpr
  intro P hq hr
  have w := member_domino_card e e0 hr
  unfold singles at hq
  obtain ⟨u,_,rfl⟩ := mem_image.mp hq
  simp at w

open Classical Finset C183X C183Dipole in
theorem orthogonal_domino_disjoint (L3 : 3 ≤ L) :
    Disjoint (dominoes (east:Point L)) (dominoes north) := by
  apply Finset.disjoint_left.mpr
  intro P hx hy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,e⟩ := mem_image.mp hy
  have h := axis_steps_distinct L3
  have ng : (north:Point L)≠ -east := by
    intro b; apply h.2.2.2.2.2; rw [b,neg_neg]
  have z := inside_across u east north h.1 h.2.1 h.2.2.2.2.1.symm ng
  have o := inside_along v north h.2.1 h.2.2.2.1
  rw [e,z] at o
  norm_num at o

open Classical Finset C183X C183Dipole in
/-- The family of singleton supports and horizontal and vertical dominoes. -/
def elementaryShapes (L : ℕ) [NeZero L] : Finset (Finset (Point L)) :=
  (singles L ∪ dominoes east) ∪ dominoes north

open Classical Finset C183X C183Dipole in
theorem small_atom_sum (L3 : 3 ≤ L) (β J t : ℝ) (a : Mark L) :
    (∑ P∈elementaryShapes L, (if P.card≤2 then supportContrast β J t a P else 0))=
      quantum β J t*verticalCurrent a := by
  have h := axis_steps_distinct L3
  unfold elementaryShapes
  rw [sum_union (Finset.disjoint_union_left.mpr
        ⟨singles_domino_disjoint north h.2.1,orthogonal_domino_disjoint L3⟩),
    sum_union (singles_domino_disjoint east h.1)]
  unfold singles dominoes
  rw [sum_image (fun x _ y _ e=>Finset.singleton_injective e),
    sum_image (fun x _ y _ e=>pair_label_unique east h.1 h.2.2.1 e),
    sum_image (fun x _ y _ e=>pair_label_unique north h.2.1 h.2.2.2.1 e)]
  have k (e : Point L) (u : Point L) : ({u,u+e}:Finset (Point L)).card≤2 :=
    by simpa only [Finset.card_singleton] using (Finset.card_insert_le u ({u+e}:Finset (Point L)))
  simp only [card_singleton,show (1:ℕ)≤2 by decide,k east,k north,ite_true,
    true_single_activity_cancels L3,true_horizontal_activity_cancels
      L3,true_vertical_activity_sum L3,
    add_zero,zero_add]

open Classical Finset C183X C183Dipole in
theorem unlisted_pair_no_bond {P : Finset (Point L)} (P2 : P.card = 2) (L3 : 3 ≤ L)
    (h : P ∉ elementaryShapes L) :
    insideBonds P east=0 ∧ insideBonds P north=0 := by
  obtain ⟨u,v,uv,rfl⟩ := Finset.card_eq_two.mp P2
  have H := axis_steps_distinct L3
  have for_e (e : Point L) (ez : e≠0) (no : ({u,v}:Finset (Point L))∉dominoes e) :
      insideBonds {u,v} e=0 := by
    have x : u+e≠v := by
      intro eq
      exact no (mem_image.mpr ⟨u,mem_univ _,by rw [eq]⟩)
    have y : v+e≠u := by
      intro eq
      exact no (mem_image.mpr ⟨v,mem_univ _,by rw [eq,Finset.pair_comm]⟩)
    rw [inside_unordered_pair _ _ _ uv ez,ite_eq_right x,ite_eq_right y,add_zero]
  refine ⟨for_e east H.1 ?_,for_e north H.2.1 ?_⟩
  · intro he
    exact h (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr he))))
  · intro he
    exact h (mem_union.mpr (Or.inr he))

open Classical Finset C183X C183Dipole in
theorem null_support_contrast (β J t : ℝ) (a : Mark L) :
    supportContrast β J t a ∅=0 := by
  simp [support_contrast_exact]

open Classical Finset C183X C183Dipole in
theorem unlisted_weight_bound {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t)
    {P : Finset (Point L)} (P2 : P.card = 2) (L3 : 3 ≤ L) (h : P ∉ elementaryShapes L)
    (a : Mark L) (side : Bool) :
    coldWeight β J t a (thermalSupport side P)≤Real.exp (-β*(16*J-8*t)) := by
  have n := unlisted_pair_no_bond P2 L3 h
  have g : cutEnergy J t (thermalSupport side P)=16*J-8*t := by
    rw [cutEnergy,support_cut_x,support_cut_y,n.1,n.2,P2]
    norm_num; ring
  rw [←g]
  exact native_weight_bound β0 t0 a _

open Classical Finset C183X C183Dipole in
theorem small_contrast_remainder {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t)
    (L3 : 3 ≤ L) (a : Mark L) :
    |smallContrast β J t a-quantum β J t*verticalCurrent a|≤
      (2:ℝ)^(L*L)*Real.exp (-β*(16*J-8*t)) := by
  let f : Finset (Point L)→ℝ :=
    fun P=>if P.card≤2 then supportContrast β J t a P else 0
  have F : (∑ P∈elementaryShapes L,f P)=quantum β J t*verticalCurrent a :=
    small_atom_sum L3 β J t a
  have decomp := sum_sdiff (f:=f) (Finset.subset_univ (elementaryShapes L))
  rw [F] at decomp
  have e : smallContrast β J t a-quantum β J t*verticalCurrent a=
      ∑ P∈ (Finset.univ \ elementaryShapes L), f P := by
    change (∑ P,f P)-quantum β J t*verticalCurrent a=_
    linarith only [decomp]
  rw [e]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have term (P : Finset (Point L)) (h : P∈ (Finset.univ \ elementaryShapes L)) :
      |f P|≤Real.exp (-β*(16*J-8*t)) := by
    have no := (mem_sdiff.mp h).2
    by_cases q : P.card≤2
    · change |if P.card≤2 then supportContrast β J t a P else 0|≤_
      rw [ite_eq_left q]
      rcases (show P.card=0 ∨ P.card=1 ∨ P.card=2 by omega) with z|o|j
      · rw [Finset.card_eq_zero.mp z,null_support_contrast,abs_zero]
        exact (Real.exp_pos _).le
      · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp o
        exact False.elim (no (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_image.mpr
          ⟨p,mem_univ _,rfl⟩))))))
      · have p := unlisted_weight_bound (J:=J) β0 t0 j L3 no a true
        have n := unlisted_weight_bound (J:=J) β0 t0 j L3 no a false
        have hp := (weight_positive β J t a (thermalSupport true P)).le
        have hn := (weight_positive β J t a (thermalSupport false P)).le
        unfold supportContrast
        rw [abs_le]
        exact ⟨by linarith,by linarith⟩
    · have z : f P=0 := ite_eq_right q
      rw [z,abs_zero]
      exact (Real.exp_pos _).le
  calc
    _ ≤ ∑ _ ∈ Finset.univ \ elementaryShapes L,Real.exp (-β*(16*J-8*t)) :=
      sum_le_sum term
    _ ≤ ∑ _ : Finset (Point L),Real.exp (-β*(16*J-8*t)) :=
      sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>(Real.exp_pos _).le)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_congr (spinSupportEquiv true),mark_count,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end
end C183Cold
