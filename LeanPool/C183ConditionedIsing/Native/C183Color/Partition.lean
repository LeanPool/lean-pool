/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Color.Activity

/-! Exact positive periodic mixed short partition of the original finite
spin model; the two colors are summed inside each actual family before
the long charge is estimated. No signed comparison swaps or artificial
boundary/cut identifications enter. -/

@[expose] public section

namespace C183Color
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- Cut bonds remaining after the long-wall cuts are removed. -/
def shortCuts (s : Mark L) (R : ℕ) : Finset (Bond L) := cutBonds s \ longCuts s R

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem shortCuts_as_wall_union (s : Mark L) (R : ℕ) :
    shortCuts s R=(univ : Finset (Short s R)).biUnion (fun c=>wallBonds s c.val) := by
  ext e
  rw [shortCuts,mem_sdiff,mem_cut,mem_biUnion]
  constructor
  · rintro ⟨hn,notlong⟩
    let c := wallOf s ⟨e,hn⟩
    have shr : (wallBonds s c).card<R := by
      by_contra! lb
      exact notlong (mem_filter.mpr ⟨mem_univ _,hn,lb⟩)
    exact ⟨⟨c,shr⟩,mem_univ _,(mem_wall _ _ _).mpr ⟨hn,rfl⟩⟩
  · rintro ⟨c,_,hc⟩
    obtain ⟨hn,hw⟩ := (mem_wall _ _ _).mp hc
    refine ⟨hn,?_⟩
    intro lg
    obtain ⟨hh,l⟩ := (mem_filter.mp lg).2
    have e' : wallOf s ⟨e,hh⟩=c.val := hw
    exact (not_le_of_gt c.property) (e' ▸ l)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem short_wall_pair_disjoint (s : Mark L) {R : ℕ}
    {c d : Short s R} (ne : c ≠ d) :
    Disjoint (wallBonds s c.val) (wallBonds s d.val) := by
  apply Finset.disjoint_left.mpr
  intro e ec ed
  obtain ⟨cn,q⟩ := (mem_wall _ _ _).mp ec
  obtain ⟨dn,t⟩ := (mem_wall _ _ _).mp ed
  exact ne (Subtype.ext (q.symm.trans t))

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem short_piece_energy_sum (β J t : ℝ) (a s : Mark L) (R : ℕ) :
    pieceEnergy β J t a s (shortCuts s R)=
      ∑ c : Short s R,pieceEnergy β J t a s (wallBonds s c.val) := by
  have p : (↑(univ : Finset (Short s R)) : Set (Short s R)).PairwiseDisjoint
    (fun c=>wallBonds s c.val) := by
    intro c _ d _ ne
    exact short_wall_pair_disjoint s ne
  unfold pieceEnergy
  rw [shortCuts_as_wall_union,card_biUnion p,sum_biUnion p,Nat.cast_sum,
    sum_add_distrib,←mul_sum,←mul_sum]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- A short wall weight for the chosen parity, including the surrounding sign in the odd case. -/
def colorValue (β J t : ℝ) (a s B : Mark L) {R : ℕ} (r : R ≤ L)
    (c : Short s R) (odd : Bool) : ℝ :=
  if odd then oddActivity β J t a s B r c*surroundingSign s r c
  else evenActivity β J t a s r c

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- Sum over parity assignments of the product of the corresponding short wall weights. -/
def colorPoly (β J t : ℝ) (a s B : Mark L) {R : ℕ} (r : R ≤ L) : ℝ :=
  ∑ sig : Short s R→Bool,∏ c : Short s R,colorValue β J t a s B r c (sig c)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem color_sum_is_actual_short_boltzmann (β J t : ℝ) (a s : Mark L)
    {R : ℕ} (r : R ≤ L) :
    colorPoly β J t a s (longBackground s r) r=
      Real.exp (pieceEnergy β J t a s (shortCuts s R)) := by
  unfold colorPoly
  rw [←Fintype.prod_sum,short_piece_energy_sum,Real.exp_sum]
  apply prod_congr rfl
  intro c _
  rw [actual_two_color_wall β J t a s r c,Fintype.sum_bool]
  simp [colorValue, add_comm]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The short partition sum over spin configurations with the specified long background. -/
def nativeMixedShortΞ (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R ≤ L) : ℝ :=
  ∑ s : Mark L,if longBackground s r=B then colorPoly β J t a s B r else 0

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The sum of cold weights over configurations with the specified long background. -/
def nativeSkeletonMass (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R ≤ L) : ℝ :=
  ∑ s : Mark L,if longBackground s r=B then coldWeight β J t a s else 0

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The real logarithm of the mixed short partition sum. -/
def shortPressure (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R ≤ L) : ℝ :=
  Real.log (nativeMixedShortΞ β J t a B r)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem positive_unsplit_mixed_partition (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) :
    nativeMixedShortΞ β J t a B r=
      ∑ s : Mark L,if longBackground s r=B then
        Real.exp (pieceEnergy β J t a s (shortCuts s R)) else 0 := by
  unfold nativeMixedShortΞ
  apply sum_congr rfl
  intro s _
  split_ifs with h
  · exact h ▸ color_sum_is_actual_short_boltzmann β J t a s r
  · rfl

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem mixed_partition_positive (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R ≤ L)
    (inhabited : ∃ s, longBackground s r = B) :
    0<nativeMixedShortΞ β J t a B r := by
  rw [positive_unsplit_mixed_partition]
  obtain ⟨s,hs⟩ := inhabited
  exact (Real.exp_pos _).trans_le (by
    have lower := single_le_sum (f:=fun s : Mark L=>if longBackground s r=B then
        Real.exp (pieceEnergy β J t a s (shortCuts s R)) else 0)
      (fun _ _=>by split <;> positivity) (mem_univ s)
    simpa only [hs,ite_true] using lower)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem true_mixed_skeleton_bound {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t)
    (a B : Mark L) {R : ℕ} (r : R ≤ L) :
    nativeSkeletonMass β J t a B r≤
      Real.exp (-2*β*(J-t)*((cutBonds B).card:ℝ))*nativeMixedShortΞ β J t a B r := by
  rw [positive_unsplit_mixed_partition]
  unfold nativeSkeletonMass
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  by_cases e : longBackground s r=B
  · rw [ite_eq_left e,ite_eq_left e,cold_piece_division β J t a s R]
    change _ ≤ Real.exp (-2*β*(J-t)*((cutBonds B).card:ℝ))*
      Real.exp (pieceEnergy β J t a s (cutBonds s \ longCuts s R))
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [←e,long_background_cuts]
    exact Real.exp_le_exp.mpr (piece_energy_upper β0 t0 a s (longCuts s R))
  · simp [e]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem no_long_cuts_iff (s : Mark L) (R : ℕ) : longCuts s R=∅ ↔ shortOnly R s := by
  constructor
  · intro h c
    by_contra! fail
    have ec := root_mem s c
    obtain ⟨hn,eq⟩ := (mem_wall _ _ _).mp ec
    have hm : rootBond s c∈longCuts s R :=
      mem_filter.mpr ⟨mem_univ _,hn,by rw [eq]; exact fail⟩
    simp [h] at hm
  · intro cl
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    obtain ⟨n,lb⟩ := (mem_filter.mp h).2
    exact (not_le_of_gt (cl (wallOf s ⟨e,n⟩))) lb

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem constant_cut_set_empty (b : Bool) :
    cutBonds (fun (_ _ : ZMod L)=>b)=∅ := by
  ext e
  simp [mem_cut,flux,vertical,horizontal,bits]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem homogeneous_label_natively_exact (s : Mark L) {R : ℕ} (r : R ≤ L) (b : Bool) :
    longBackground s r=(fun _ _=>b) ↔ emptyOf r s b := by
  constructor
  · intro h
    have e := long_background_cuts s r
    rw [h,constant_cut_set_empty] at e
    have cl := (no_long_cuts_iff s R).mp e.symm
    refine ⟨cl,?_⟩
    have ff : shortFilling s r=filled s r cl := by
      unfold shortFilling filled
      simp_rw [dite_eq_left (cl _)]
    have z := congrFun (congrFun h 0) 0
    change decode (bits s 0 0-shortFilling s r 0 0)=b at z
    simpa only [background,ff] using z
  · rintro ⟨cl,cb⟩
    have ff : shortFilling s r=filled s r cl := by
      unfold shortFilling filled
      simp_rw [dite_eq_left (cl _)]
    funext x y
    change decode (bits s x y-shortFilling s r x y)=b
    rw [ff,spin_reconstruct s r cl,add_sub_cancel_right,cb]
    exact (bval_inj ((bval_decode _).trans rfl))

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem literal_empty_background_agreement (β J t : ℝ) (a : Mark L)
    {R : ℕ} (r : R ≤ L) (b : Bool) :
    nativeMixedShortΞ β J t a (fun _ _=>b) r=emptyMass β J t a r b := by
  rw [positive_unsplit_mixed_partition]
  unfold emptyMass
  apply sum_congr rfl
  intro s _
  by_cases h : emptyOf r s b
  · have eq := (homogeneous_label_natively_exact s r b).mpr h
    rw [ite_eq_left eq,ite_eq_left h,shortCuts,cold_piece_division β J t a s R]
    simp [(no_long_cuts_iff s R).mpr h.1,pieceEnergy]
  · have nope : longBackground s r≠(fun _ _=>b) :=
      fun e=>h ((homogeneous_label_natively_exact s r b).mp e)
    simp [h,nope]

end
end C183Color
