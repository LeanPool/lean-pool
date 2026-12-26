/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183BiasThermal.Remainder
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The literal high single occurrence, grouped by its pre-existing
native physical anchor. One perimeter reserve is paid to reach the
updated physical bond, retaining the high energy gap. -/

@[expose] public section

noncomputable section
open Finset Filter Topology unitInterval
namespace C183RareStrict
variable {L : ℕ} [NeZero L]

open scoped Classical in
open C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole C183Walls C183Skeleton in
open C183Local C183Reach C183Rooted C183Exp C183First C183LogLaw C183Phase C183Compat in
/-- The sum of one-occurrence terms anchored at `x` whose perimeter is at least eight. -/
def highSite (β J t : ℝ) (a : Mark L) {R : ℕ} (r : R ≤ L) (x : Point L) : ℝ :=
  ∑ u : {z : Grid L // canonicalShort r z},
    if 8≤(gridCuts u.val).card ∧ physicalAnchor u.val=x then
      actualOneOccurrenceTerm β J t a u.val else 0

open scoped Classical in
open C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole C183Walls C183Skeleton in
open C183Local C183Reach C183Rooted C183Exp C183First C183LogLaw C183Phase C183Compat in
theorem high_site_sum (β J t : ℝ) (a : Mark L) {R : ℕ} (r : R ≤ L) :
    (∑ x : Point L,highSite β J t a r x)=actualHighOneOccurrence β J t a r := by
  unfold highSite actualHighOneOccurrence
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  by_cases h : 8≤(gridCuts u.val).card
  · simp only [h,true_and,ite_true]
    simp [eq_comm]
  · simp [h]

open scoped Classical in
open C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole C183Walls C183Skeleton in
open C183Local C183Reach C183Rooted C183Exp C183First C183LogLaw C183Phase C183Compat in
/-- The amplitude in the spatial bound for the effect of one mark update on `highSite`. -/
def highSiteScale (β J t : ℝ) : ℝ :=
  8*64^8*Real.exp 9*Real.exp (-β*nativeHighActivation J t)

open scoped Classical in
open C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole C183Walls C183Skeleton in
open C183Local C183Reach C183Rooted C183Exp C183First C183LogLaw C183Phase C183Compat in
private theorem high_site_one_mark_far {β J t : ℝ} (t0 : 0 ≤ t)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L)
    (a a' : Mark L) (x i : Point L) (D : ℕ)
    (agree : ∀ y : Point L,y≠i→a y.1 y.2=a' y.1 y.2)
    (far : D=0 ∨ ¬squareShift (14*D) x i) :
    |highSite β J t a r x-highSite β J t a' r x|≤
      (8*64^8*Real.exp 8)*Real.exp (-β*nativeHighActivation J t)*Real.exp (-(D:ℝ)) := by
  let A := {u : Grid L // canonicalShort r u}
  let F : Finset A := univ.filter (fun u=>8≤(gridCuts u.val).card ∧
    physicalAnchor u.val=x ∧ (false,i)∈gridCuts u.val)
  let f (u : A) := |actualOneOccurrenceTerm β J t a u.val-actualOneOccurrenceTerm β J t a' u.val|
  have hsum : |highSite β J t a r x-highSite β J t a' r x|≤∑ u∈F,f u := by
    unfold highSite F
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sum_filter]
    apply sum_le_sum
    intro u _
    by_cases p : 8≤(gridCuts u.val).card ∧ physicalAnchor u.val=x
    · by_cases hit : (false,i)∈gridCuts u.val
      · simp [p.1,p.2,hit,f]
      · have z := actual_large_pocket_term_oscillation (J:=J) H.1 t0 r u a a' i agree
        simp only [p.1,p.2,and_true,true_and,ite_true,hit,ite_false] at z ⊢
        exact z
    · have eq : ¬(8≤(gridCuts u.val).card ∧ physicalAnchor u.val=x ∧ (false,i)∈gridCuts u.val) :=
        fun q=>p ⟨q.1,q.2.1⟩
      simp [p,eq]
  let g (q : ℕ) := ∑ u∈F.filter (fun u=>(gridCuts u.val).card=q),f u
  have fibre : (∑ u∈F,f u)=∑ q∈range R,g q := by
    symm
    exact sum_fiberwise_of_maps_to
      (fun u _=>mem_range.mpr
        ((canonical_iff_intrinsic_compact_contour r u.val).mp u.property).2.2.1) f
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
  let C := (4:ℝ)*64^8*Real.exp 8*Real.exp (-β*nativeHighActivation J t)*Real.exp (-(D:ℝ))
  let ρ := (64:ℝ)*Real.exp (1-β*(2*(J-t)))
  have C0 : 0≤C := by unfold C; positivity
  have sm : ρ≤1/2 := (scalar_native_row_small_of_le (by norm_num : (1:ℝ)≤5) H).2.1
  have gb (k : ℕ) : g (8+k)≤C*ρ^k := by
    let E := F.filter (fun u=>(gridCuts u.val).card=8+k)
    let w : ℝ := 4*Real.exp (-β*((8*J-4*t)+2*(J-t)*((↑(8+k):ℝ)-4)))*Real.exp ((8+k:ℕ):ℝ)*
      Real.exp (-(D:ℝ))
    have sc : E⊆changedBondContourShell r i (8+k) := by
      intro u hu
      exact mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hu).1).2.2.2,(mem_filter.mp hu).2⟩
    have cr : (E.card:ℝ)≤(64:ℝ)^(8+k) := by
      exact_mod_cast (card_le_card sc).trans (true_fixed_mark_contour_shell_count r i (8+k))
    change (∑ u∈E,f u)≤_
    calc
      _≤∑ _u∈E,w := by
        apply sum_le_sum
        intro u hu
        have q := (mem_filter.mp (mem_filter.mp hu).1).2
        have hp := (mem_filter.mp hu).2
        have eta := actual_large_pocket_term_oscillation (J:=J) H.1 t0 r u a a' i agree
        rw [ite_eq_left q.2.2,hp] at eta
        have hD : D≤8+k := by
          rcases far with e|e
          · omega
          · have reach := native_support_anchor_reach u.property q.2.2
            rw [q.2.1,hp] at reach
            by_contra! neq
            exact e (square_shift_mono (by omega) reach)
        have hs : 1≤Real.exp ((8+k:ℕ):ℝ)*Real.exp (-(D:ℝ)) := by
          have cast : (D:ℝ)≤((8+k:ℕ):ℝ) := by exact_mod_cast hD
          rw [←Real.exp_add,←Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith)
        apply eta.trans
        unfold w
        simpa only [←mul_assoc] using (le_mul_of_one_le_right
          (show 0≤4*Real.exp (-β*((8*J-4*t)+2*(J-t)*((↑(8+k):ℝ)-4))) by positivity) hs)
      _=(E.card:ℝ)*w := by simp [nsmul_eq_mul]
      _≤(64:ℝ)^(8+k)*w := mul_le_mul_of_nonneg_right cr (by unfold w; positivity)
      _=C*ρ^k := by
        unfold w C ρ nativeHighActivation
        have ex : -β*((8*J-4*t)+2*(J-t)*((↑(8+k):ℝ)-4)) =
            -β*(16*J-12*t)+(k:ℝ)*(-β*(2*(J-t))) := by push_cast; ring
        have joined : Real.exp ((k:ℝ)*(-β*(2*(J-t))))*Real.exp (k:ℝ)=
            Real.exp (1-β*(2*(J-t)))^k := by
          rw [←Real.exp_add,←Real.exp_natCast_mul]
          congr 1
          ring
        rw [ex,Real.exp_add,show (((8+k:ℕ):ℝ))=8+(k:ℝ) by push_cast; rfl,Real.exp_add,
          pow_add,mul_pow]
        calc
          _=4*64^8*Real.exp 8*Real.exp (-β*(16*J-12*t))*Real.exp (-(D:ℝ))*64^k*
              (Real.exp ((k:ℝ)*(-β*(2*(J-t))))*Real.exp (k:ℝ)) := by ring
          _=_ := by rw [joined]; ring
  apply hsum.trans
  rw [fibre]
  by_cases cut : 8≤R
  · have eq : R=8+(R-8) := by omega
    conv_lhs => rw [eq]
    rw [sum_range_add,vz,zero_add]
    calc
      _≤∑ k∈range (R-8),C*ρ^k := sum_le_sum (fun k _=>gb k)
      _=C*(∑ k∈range (R-8),ρ^k) := by rw [mul_sum]
      _≤C*2 := mul_le_mul_of_nonneg_left (bounded_geometric_row (by unfold ρ; positivity) sm _) C0
      _=_ := by unfold C; ring
  · have empty : F=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hp := (mem_filter.mp hu).2.1
      have hR := ((canonical_iff_intrinsic_compact_contour r u.val).mp u.property).2.2.1
      omega
    rw [←fibre,empty,sum_empty]
    positivity

open scoped Classical in
open C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole C183Walls C183Skeleton in
open C183Local C183Reach C183Rooted C183Exp C183First C183LogLaw C183Phase C183Compat in
/-- Locality of the actual high-single remainder at the existing physical
anchor with the same high activation (not just bounded differences). -/
theorem actual_high_site_folded_influence {β J t : ℝ} (t0 : 0 ≤ t)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L)
    (a : Site L → Bool) (i x : Site L) :
    |highSite β J t (curryMarks (Function.update a i true)) r x-
      highSite β J t (curryMarks (Function.update a i false)) r x|≤
      torusEnvelope (highSiteScale β J t) (1/28) (x-i) := by
  let A := curryMarks (Function.update a i true)
  let B := curryMarks (Function.update a i false)
  have agree (y : Point L) (h : y≠i) : A y.1 y.2=B y.1 y.2 := by
    simp [A,B,curryMarks,Function.update_of_ne h]
  obtain ⟨D,far,d⟩ := distance_exponential_from_reach x i
  apply (high_site_one_mark_far t0 H r A B x i D agree far).trans
  apply le_trans _ (native_spatial_exponential_bounded_by_folded_product
    (show 0≤highSiteScale β J t by unfold highSiteScale; positivity) x i)
  calc
    _≤(8*64^8*Real.exp 8*Real.exp (-β*nativeHighActivation J t))*
      (Real.exp 1*Real.exp (-(nativeSquareDistance x i:ℝ)/14)) :=
      mul_le_mul_of_nonneg_left d (by positivity)
    _=_ := by unfold highSiteScale; rw [show (9:ℝ)=8+1 by norm_num,Real.exp_add]; ring

open scoped Classical in
open C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole C183Walls C183Skeleton in
open C183Local C183Reach C183Rooted C183Exp C183First C183LogLaw C183Phase C183Compat in
/-- The local contribution of the high-perimeter and multiple-occurrence terms. -/
def exactLocalRemainder (β J t : ℝ) {R : ℕ} (r : R ≤ L) (a : Site L → Bool) (x : Site L) : ℝ :=
  highSite β J t (curryMarks a) r x+nativeMultiField β J t r a x

open scoped Classical in
open C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole C183Walls C183Skeleton in
open C183Local C183Reach C183Rooted C183Exp C183First C183LogLaw C183Phase C183Compat in
/-- The combined mark-update amplitude for the two contributions to the local remainder. -/
def exactLocalScale (β J t : ℝ) : ℝ := highSiteScale β J t+nativeMultiAmplitude β J t

open scoped Classical in
open C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole C183Walls C183Skeleton in
open C183Local C183Reach C183Rooted C183Exp C183First C183LogLaw C183Phase C183Compat in
theorem actual_empty_remainder_local_sum {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (R6 : 6 < R) (a : Site L → Bool) :
    emptyRemainder β J t r a=∑ x,exactLocalRemainder β J t r a x := by
  have hm := exact_actual_empty_log_remainder_first_occurrence t0 L4 H r poly a
  rw [exact_original_first_occurrence_decomposition r R6 (by omega)] at hm
  unfold emptyRemainder exactLocalRemainder
  rw [sum_add_distrib,high_site_sum,←hm]
  ring

open scoped Classical in
open C183BiasThermal C183Gradient C183Screened C183Cold C183Dipole C183Walls C183Skeleton in
open C183Local C183Reach C183Rooted C183Exp C183First C183LogLaw C183Phase C183Compat in
theorem actual_remainder_folded_influence {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a : Site L → Bool) (i x : Site L) :
    |exactLocalRemainder β J t r (Function.update a i true) x-
      exactLocalRemainder β J t r (Function.update a i false) x|≤
      torusEnvelope (exactLocalScale β J t) (1/28) (x-i) := by
  let F (a : Site L→Bool) := highSite β J t (curryMarks a) r x
  let G (a : Site L→Bool) := nativeMultiField β J t r a x
  let u := Function.update a i true
  let v := Function.update a i false
  change |(F u+G u)-(F v+G v)|≤_
  rw [show (F u+G u)-(F v+G v)=(F u-F v)+(G u-G v) by ring]
  exact ((abs_add_le _ _).trans (add_le_add (actual_high_site_folded_influence t0 H r a i x)
    (actual_multi_field_folded_influence t0 L4 H r poly a i x))).trans_eq (by
      unfold torusEnvelope exactLocalScale
      ring)

end C183RareStrict
