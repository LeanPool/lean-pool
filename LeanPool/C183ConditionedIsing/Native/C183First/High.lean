/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183First.Coefficient

/-! One-mark oscillation for the actual perimeter-at-least-eight
one-occurrence term, rooted at the changed primal bond. -/

@[expose] public section

namespace C183First
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Compat C183Color in
open C183Dipole C183X C183Screened C183LogLaw C183Gradient C183Reach C183Local C183Exp in
/-- The canonical short pocket grids of perimeter `p` whose cut contains bond `(false, i)`. -/
def changedBondContourShell {R : ℕ} (r : R ≤ L) (i : Point L) (p : ℕ) :
    Finset {u : Grid L // canonicalShort r u} :=
  univ.filter (fun u=>(false,i)∈gridCuts u.val ∧ (gridCuts u.val).card=p)

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Compat C183Color in
open C183Dipole C183X C183Screened C183LogLaw C183Gradient C183Reach C183Local C183Exp in
theorem true_fixed_mark_contour_shell_count {R : ℕ} (r : R ≤ L) (i : Point L) (p : ℕ) :
    (changedBondContourShell r i p).card≤64^p := by
  let g (u : {x : Grid L // canonicalShort r x}) := gridCuts u.val
  have inj : Function.Injective g := fun u v eu=>Subtype.ext
    (canonical_short_of_support_equality u.property v.property eu)
  have sub : (changedBondContourShell r i p).image g⊆bondRootedSupports (false,i) p := by
    intro E he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨hit,per⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr
      ⟨mem_univ _,hit,per,((canonical_iff_intrinsic_compact_contour r _).mp u.property).2.1⟩
  rw [←card_image_of_injective _ inj]
  exact (card_le_card sub).trans
    ((bond_rooted_support_count (false,i) p).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Compat C183Color in
open C183Dipole C183X C183Screened C183LogLaw C183Gradient C183Reach C183Local C183Exp in
theorem actual_large_pocket_term_oscillation {β J t : ℝ} (b0 : 0 ≤ β) (t0 : 0 ≤ t)
    {R : ℕ} (r : R ≤ L) (u : {z : Grid L // canonicalShort r z}) (a a' : Mark L) (i : Point L)
    (agree : ∀ x : Point L,x≠i→a x.1 x.2=a' x.1 x.2) :
    |actualOneOccurrenceTerm β J t a u.val-actualOneOccurrenceTerm β J t a' u.val|≤
      if (false,i)∈gridCuts u.val then
        4*Real.exp (-β*((8*J-4*t)+2*(J-t)*((gridCuts u.val).card-4:ℝ))) else 0 := by
  have eq (v : Mark L) : actualOneOccurrenceTerm β J t v u.val=
      -2*nativeOneActivity β J t v (fun _ _=>false) u.val true := by
    have zero : anchorRead u.val (bits (fun _ _=>false))=(0:F₂) := rfl
    simp [actualOneOccurrenceTerm,nativeOneActivity,pocketOdd,zero,flip_sign_zero]
    ring
  simp only [eq,←mul_sub,abs_mul,show |(-2:ℝ)|=2 by norm_num]
  have h :=
    native_weight_single_mark_reserve (J:=J) b0 t0 a a' (fun _ _=>false) u.property true i agree
  by_cases hit : (false,i)∈gridCuts u.val
  · simp only [hit,ite_true] at h ⊢
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)
  · simp only [hit,ite_false] at h ⊢
    simpa using mul_le_mul_of_nonneg_left h (show (0:ℝ)≤2 by norm_num)

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Compat C183Color in
open C183Dipole C183X C183Screened C183LogLaw C183Gradient C183Reach C183Local C183Exp in
/-- The activation energy for the perimeter-at-least-eight first-order bound. -/
def nativeHighActivation (J t : ℝ) : ℝ := 16*J-12*t

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Compat C183Color in
open C183Dipole C183X C183Screened C183LogLaw C183Gradient C183Reach C183Local C183Exp in
/-- The bound for the change in the higher-perimeter first-order term under a single mark change. -/
def nativeHighOneMarkScale (β J t : ℝ) : ℝ :=
  8*64^8*Real.exp (-β*nativeHighActivation J t)

open Classical Finset Filter Topology C183Cold C183Walls C183Skeleton C183Compat C183Color in
open C183Dipole C183X C183Screened C183LogLaw C183Gradient C183Reach C183Local C183Exp in
theorem actual_large_one_occurrence_one_mark {β J t : ℝ} (b0 : 0 ≤ β) (t0 : 0 ≤ t)
    (small : 64 * Real.exp (-β * (2 * (J - t))) ≤ 1 / 2) {R : ℕ} (r : R ≤ L)
    (a a' : Mark L) (i : Point L) (agree : ∀ x : Point L,x≠i→a x.1 x.2=a' x.1 x.2) :
    |actualHighOneOccurrence β J t a r-actualHighOneOccurrence β J t a' r|≤
      nativeHighOneMarkScale β J t := by
  let A := {u : Grid L // canonicalShort r u}
  let F : Finset A := univ.filter (fun u=>8≤(gridCuts u.val).card ∧ (false,i)∈gridCuts u.val)
  let f (u : A) := |actualOneOccurrenceTerm β J t a u.val-actualOneOccurrenceTerm β J t a' u.val|
  have hsum : |actualHighOneOccurrence β J t a r-actualHighOneOccurrence β J t a' r|≤
      ∑ u∈F,f u := by
    unfold actualHighOneOccurrence
    unfold F
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sum_filter]
    apply sum_le_sum
    intro u _
    by_cases p : 8≤(gridCuts u.val).card
    · by_cases hit : (false,i)∈gridCuts u.val
      · simp [p,hit,f]
      · have z := actual_large_pocket_term_oscillation (J:=J) b0 t0 r u a a' i agree
        simpa [p,hit] using z
    · simp [p]
  let g (q : ℕ) := ∑ u∈F.filter (fun u=>(gridCuts u.val).card=q),f u
  have fibre : (∑ u∈F,f u)=∑ q∈range R,g q := by
    symm
    exact sum_fiberwise_of_maps_to
      (fun u _=>
        mem_range.mpr ((canonical_iff_intrinsic_compact_contour r u.val).mp u.property).2.2.1) f
  have vz : (∑ q∈range 8,g q)=0 := by
    apply sum_eq_zero
    intro q hq
    unfold g
    rw [show F.filter (fun u=>(gridCuts u.val).card=q)=∅ by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have p := (mem_filter.mp (mem_filter.mp hu).1).2.1
      have c := (mem_filter.mp hu).2
      have k := mem_range.mp hq
      omega,sum_empty]
  have C0 : 0≤(4:ℝ)*64^8*Real.exp (-β*nativeHighActivation J t) := by positivity
  let C := (4:ℝ)*64^8*Real.exp (-β*nativeHighActivation J t)
  let ρ := (64:ℝ)*Real.exp (-β*(2*(J-t)))
  have gb (k : ℕ) : g (8+k)≤C*ρ^k := by
    let E := F.filter (fun u=>(gridCuts u.val).card=8+k)
    let w : ℝ := 4*Real.exp (-β*((8*J-4*t)+2*(J-t)*((↑(8+k):ℝ)-4)))
    have sc : E⊆changedBondContourShell r i (8+k) := by
      intro u hu
      exact mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hu).1).2.2,(mem_filter.mp hu).2⟩
    have cr : (E.card:ℝ)≤(64:ℝ)^(8+k) := by
      exact_mod_cast (card_le_card sc).trans (true_fixed_mark_contour_shell_count r i (8+k))
    change (∑ u∈E,f u)≤_
    calc
      _≤∑ _u∈E,w := by
        apply sum_le_sum
        intro u hu
        have both := (mem_filter.mp (sc hu)).2
        have z := actual_large_pocket_term_oscillation (J:=J) b0 t0 r u a a' i agree
        rw [ite_eq_left both.1,both.2] at z
        simpa only [f,w] using z
      _=(E.card:ℝ)*w := by simp [nsmul_eq_mul]
      _≤(64:ℝ)^(8+k)*w := mul_le_mul_of_nonneg_right cr (by unfold w; positivity)
      _=C*ρ^k := by
        unfold w C ρ nativeHighActivation
        have ex : -β*((8*J-4*t)+2*(J-t)*((↑(8+k):ℝ)-4))=
            -β*(16*J-12*t)+(k:ℝ)*(-β*(2*(J-t))) := by push_cast; ring
        rw [ex,Real.exp_add,Real.exp_natCast_mul,pow_add,mul_pow]
        ring
  apply hsum.trans
  rw [fibre]
  by_cases cut : 8≤R
  · have eq : R=8+(R-8) := by omega
    conv_lhs => rw [eq]
    rw [sum_range_add,vz,zero_add]
    calc
      _≤∑ k∈range (R-8),C*ρ^k := sum_le_sum (fun k _=>gb k)
      _=C*(∑ k∈range (R-8),ρ^k) := by rw [mul_sum]
      _≤C*2 := mul_le_mul_of_nonneg_left (bounded_geometric_row (by positivity) small _) C0
      _=_ := by unfold C nativeHighOneMarkScale; ring
  · have empty : F=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hp := (mem_filter.mp hu).2.1
      have hR := ((canonical_iff_intrinsic_compact_contour r u.val).mp u.property).2.2.1
      omega
    rw [←fibre,empty,sum_empty]
    unfold nativeHighOneMarkScale
    positivity

end
end C183First
