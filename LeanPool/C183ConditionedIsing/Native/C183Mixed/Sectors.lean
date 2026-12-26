/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Mixed.Area

/-! Actual nonempty long-background aggregation, relative to the two
true empty masses. The counting partition includes no short contour. -/

@[expose] public section

namespace C183Mixed
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
/-- The native backgrounds with only long walls and at least one cut bond. -/
def nonemptyNativeLongBackgrounds (R : ℕ) (L : ℕ) [NeZero L] : Finset (Mark L) :=
  univ.filter (fun B=>longOnly R B ∧ (cutBonds B).Nonempty)

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem actual_long_mass_groups_native_backgrounds (β J t : ℝ) (a : Mark L)
    {R : ℕ} (r : R ≤ L) :
    longMass β J t a R=
      ∑ B∈nonemptyNativeLongBackgrounds R L,nativeSkeletonMass β J t a B r := by
  unfold longMass nativeSkeletonMass
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  let B := longBackground s r
  have parity : hasLong R s↔B∈nonemptyNativeLongBackgrounds R L := by
    have bLong : longOnly R B := long_background_has_no_short s r
    unfold hasLong nonemptyNativeLongBackgrounds
    simp only [mem_filter,mem_univ,true_and,bLong]
    rw [long_background_cuts,←no_long_cuts_iff]
    rw [←not_nonempty_iff_eq_empty,not_not]
  change (if hasLong R s then coldWeight β J t a s else 0)=
    ∑ x∈nonemptyNativeLongBackgrounds R L,if B=x then coldWeight β J t a s else 0
  rw [sum_ite_eq]
  by_cases hh : hasLong R s
  · simp [hh,parity.mp hh]
  · have noB : B∉nonemptyNativeLongBackgrounds R L := fun hx=>hh (parity.mpr hx)
    simp [hh,noB]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
/-- The possible walls with at least `R` bonds. -/
def possibleLongWalls (R : ℕ) (L : ℕ) [NeZero L] : Finset (Finset (Bond L)) :=
  (possibleWalls L).filter (fun E=>R≤E.card)

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem native_nonempty_long_codes_sum (L4 : 4 ≤ L) (R : ℕ) (k : ℝ) :
    (∑ s∈nonemptyNativeLongBackgrounds R L,Real.exp (-k*((cutBonds s).card:ℝ)))≤
      2*(Real.exp (∑ E∈possibleLongWalls R L,Real.exp (-k*(E.card:ℝ)))-1) := by
  let F := nonemptyNativeLongBackgrounds R L
  let U := possibleLongWalls R L
  let w (E : Finset (Bond L)) := Real.exp (-k*(E.card:ℝ))
  let g (z : Bool×Finset (Finset (Bond L))) := ∏ E∈z.2,w E
  have sub : F.image wallCode⊆(univ : Finset Bool)×ˢU.powerset.erase ∅ := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    have ass : longOnly R s ∧ (cutBonds s).Nonempty := (mem_filter.mp hs).2
    have a : wallFamily s⊆U := by
      intro E he
      obtain ⟨c,_,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨actual_wall_in_universe L4 s c,ass.1 c⟩
    have ne : wallFamily s≠∅ := by
      intro eq
      have eq' := family_union s
      rw [eq,biUnion_empty] at eq'
      exact ass.2.ne_empty eq'.symm
    exact mem_product.mpr ⟨mem_univ _,mem_erase.mpr ⟨ne,mem_powerset.mpr a⟩⟩
  have refactor (s : Mark L) : Real.exp (-k*((cutBonds s).card:ℝ))=g (wallCode s) := by
    have n : (∑ E∈wallFamily s,(E.card:ℝ))=((cutBonds s).card:ℝ) := by
      exact_mod_cast family_card_add s
    change _=∏ E∈wallFamily s,Real.exp (-k*(E.card:ℝ))
    rw [←Real.exp_sum,←mul_sum,n]
  have all :
      (∑ E∈U.powerset,∏ e∈E,w e)=∏ e∈U,(1+w e) := by
    symm
    simpa only [add_comm,prod_const_one,mul_one] using
      Finset.prod_add w (fun _=>(1:ℝ)) U
  have erase :
      (∑ E∈U.powerset.erase ∅,∏ e∈E,w e)=
        (∏ e∈U,(1+w e))-1 := by
    apply eq_sub_of_add_eq
    rw [←all]
    simpa only [prod_empty] using
      (U.powerset.sum_erase_add (fun E=>∏ e∈E,w e) (mem_powerset.mpr (empty_subset U)))
  change (∑ s∈F,Real.exp (-k*((cutBonds s).card:ℝ)))≤2*(Real.exp (∑ E∈U,w E)-1)
  calc
    _=∑ z∈F.image wallCode,g z := by
      rw [sum_image (wall_code_inj.injOn)]
      exact sum_congr rfl (fun s _=>refactor s)
    _≤∑ z∈(univ : Finset Bool)×ˢU.powerset.erase ∅,g z :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>prod_nonneg (fun _ _=>(Real.exp_pos _).le))
    _=2*((∏ e∈U,(1+w e))-1) := by
      rw [sum_product]
      change (∑ _ : Bool, ∑ E∈U.powerset.erase ∅,∏ e∈E,w e)=_
      rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,erase]
    _≤_ := by
      apply mul_le_mul_of_nonneg_left (sub_le_sub_right _ 1) (by norm_num)
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun e _=>by unfold w; positivity) (fun _ _=>by
        rw [add_comm]; exact Real.add_one_le_exp _)

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem geometric_from_real_cutoff {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (R N : ℕ) :
    (∑ p∈Icc R N,q^p)≤q^R/(1-q) := by
  have gg := summable_geometric_of_lt_one q0 q1
  have inj : Set.InjOn (fun p : ℕ=>p-R) (↑(Icc R N) : Set ℕ) := by
    intro a ha b hb eq
    have aa : R≤a := (mem_Icc.mp (show a∈Icc R N from ha)).1
    have bb : R≤b := (mem_Icc.mp (show b∈Icc R N from hb)).1
    change a-R=b-R at eq
    omega
  have geom : (∑ p∈Icc R N,q^(p-R))≤(1-q)⁻¹ := by
    rw [←sum_image inj,←tsum_geometric_of_lt_one q0 q1]
    exact gg.sum_le_tsum _ (fun _ _=>pow_nonneg q0 _)
  calc
    _=q^R*(∑ p∈Icc R N,q^(p-R)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [←pow_add,show R+(p-R)=p by have := (mem_Icc.mp hp).1; omega]
    _≤_ := (mul_le_mul_of_nonneg_left geom (pow_nonneg q0 _)).trans_eq (by rw [div_eq_mul_inv])

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem genuine_long_contour_activity_sum {k : ℝ} (R : ℕ)
    (q1 : (64 : ℝ) * Real.exp (-k) < 1) :
    (∑ E∈possibleLongWalls R L,Real.exp (-k*(E.card:ℝ)))≤
      (2*(L:ℝ)^2)*((64*Real.exp (-k))^R/(1-64*Real.exp (-k))) := by
  let q := 64*Real.exp (-k)
  let f (E : Finset (Bond L)) := Real.exp (-k*(E.card:ℝ))
  let N := 2*(L*L)
  let A := possibleLongWalls R L
  let P := Icc R N
  have q0 : 0≤q := by unfold q; positivity
  have cb : Fintype.card (Bond L)=N := by
    simp [N,Bond,Fintype.card_prod,Fintype.card_bool,ZMod.card]
  have fit : ∀ e∈A,e.card∈P := by
    intro e he
    refine mem_Icc.mpr ⟨(mem_filter.mp he).2,?_⟩
    rw [←cb]
    exact card_le_univ _
  have fib : (∑ p∈P,∑ E∈A with E.card=p,f E)=∑ E∈A,f E :=
    sum_fiberwise_of_maps_to (g:=fun E : Finset (Bond L)=>E.card) fit f
  have band (p : ℕ) : (∑ E∈A with E.card=p,f E)≤(N:ℝ)*q^p := by
    have count : ((A.filter (fun E=>E.card=p)).card:ℕ)≤N*64^p := by
      have sub : A.filter (fun E=>E.card=p)⊆(possibleWalls L).filter (fun E=>E.card=p) := by
        intro E he
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
      exact (card_le_card sub).trans (possible_by_size p)
    calc
      _=(((A.filter (fun E=>E.card=p)).card:ℕ):ℝ)*Real.exp (-k*(p:ℝ)) := by
        rw [←nsmul_eq_mul,←sum_const]
        exact sum_congr rfl (fun E h=>by unfold f; rw [(mem_filter.mp h).2])
      _≤((N:ℝ)*64^p)*Real.exp (-k*(p:ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast count) (Real.exp_nonneg _)
      _=_ := by
        rw [show -k*(p:ℝ)=(p:ℝ)*(-k) by ring,Real.exp_natCast_mul]
        unfold q
        rw [mul_pow,mul_assoc]
  change (∑ E∈A,f E)≤(2*(L:ℝ)^2)*(q^R/(1-q))
  rw [←fib]
  apply (sum_le_sum (fun p _=>band p)).trans
  rw [←mul_sum,show (N:ℝ)=2*(L:ℝ)^2 by norm_cast; ring]
  exact mul_le_mul_of_nonneg_left (geometric_from_real_cutoff q0 q1 R N) (by positivity)

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
/-- The per-bond decay rate after subtracting the pressure correction from the bare wall cost. -/
def screenedLongRate (β J t : ℝ) (L : ℕ) : ℝ :=
  2*β*(J-t)-nativeScreenedBoundaryCoefficient β J t L

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
/-- The factor per wall bond after including the wall-count bound and screened decay rate. -/
def screenedWallFactor (β J t : ℝ) (L : ℕ) : ℝ :=
  64*Real.exp (-screenedLongRate β J t L)

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem actual_screened_nonempty_backgrounds_ratio {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a : Site L → Bool) (good : homogeneousCutScreenGood β J t r a)
    (qh : screenedWallFactor β J t L < 1) :
    longMass β J t (curryMarks a) R /
      (emptyMass β J t (curryMarks a) r true+emptyMass β J t (curryMarks a) r false)≤
      2*(Real.exp ((2*(L:ℝ)^2)*((screenedWallFactor β J t L)^R/
        (1-screenedWallFactor β J t L)))-1) := by
  let A := curryMarks a
  let den := emptyMass β J t A r true+emptyMass β J t A r false
  let F := nonemptyNativeLongBackgrounds R L
  let k := screenedLongRate β J t L
  let q := screenedWallFactor β J t L
  have hp := empty_has_ground (β:=β) (J:=J) t0 A r true
  have hm := empty_has_ground (β:=β) (J:=J) t0 A r false
  have d0 : 0<den := by unfold den; linarith
  change longMass β J t A R/den≤2*(Real.exp ((2*(L:ℝ)^2)*(q^R/(1-q)))-1)
  apply (div_le_iff₀ d0).mpr
  rw [actual_long_mass_groups_native_backgrounds β J t A r]
  have each (B : Mark L) (hB : B∈F) :
      nativeSkeletonMass β J t A B r≤Real.exp (-k*((cutBonds B).card:ℝ))*den := by
    let s : Site L→Bool := fun p=>B p.1 p.2
    exact actual_screened_native_skeleton_mass_relative_bound t0 L4 H r poly a s
      (mem_filter.mp hB).2.1 good
  calc
    _≤∑ B∈F,Real.exp (-k*((cutBonds B).card:ℝ))*den :=
      sum_le_sum each
    _=(∑ B∈F,Real.exp (-k*((cutBonds B).card:ℝ)))*den := by rw [sum_mul]
    _≤_ := by
      apply mul_le_mul_of_nonneg_right _ d0.le
      apply (native_nonempty_long_codes_sum L4 R k).trans
      apply mul_le_mul_of_nonneg_left (sub_le_sub_right _ 1) (by norm_num)
      exact Real.exp_le_exp.mpr (genuine_long_contour_activity_sum R qh)

end
end C183Mixed
