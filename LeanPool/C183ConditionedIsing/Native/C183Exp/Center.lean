/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Exp.Anchor

/-! Exact sitewise complement symmetry of the actual native anchored
log pressure; physical pocket anchors are unchanged by the mark flip.
This is not a quantitative local oscillation estimate. -/

@[expose] public section

namespace C183Exp
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
/-- Identify atoms over a background with atoms over its spin complement using the same wall cuts.
-/
def complementaryAtomEquiv (B : Mark L) {R : ℕ} (r : R ≤ L) : Atom B r≃Atom (invert B) r where
  toFun x := ⟨x.val,x.property.1,by rw [inverted_same_cuts]; exact x.property.2⟩
  invFun x := ⟨x.val,x.property.1,by
    exact Eq.mp
      (congrArg (fun E=>separated (gridCuts x.val.1) E) (inverted_same_cuts B)) x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
theorem pocket_theta_complement_odd (β t : ℝ) (a : Mark L) (u : Grid L) :
    pocketTheta β t (invert a) u= -pocketTheta β t a u := by
  have q (e : Bond L) : bondRead (invert a) (gridSpin u) e= -bondRead a (gridSpin u) e := by
    cases h : e.1 <;> simp [bondRead,h,invert_spin,neg_mul]
  unfold pocketTheta
  simp_rw [q,sum_neg_distrib]
  ring

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
theorem native_color_exact_double_complement (β J t : ℝ) (a B : Mark L) (u : Grid L) (b : Bool) :
    nativeOneActivity β J t (invert a) (invert B) u b=nativeOneActivity β J t a B u b := by
  have h : anchorRead u (bits (invert B))=anchorRead u (bits B)+1 := by
    unfold anchorRead
    rw [inverted_bits]
    rfl
  have s : flipSign (anchorRead u (bits (invert B)))= -flipSign (anchorRead u (bits B)) := by
    rw [h,flip_sign_add]
    have v : flipSign (1:F₂)= -1 := by simp [flipSign,paritySign_one]
    rw [v]
    ring
  cases b
  · simp [nativeOneActivity,pocketEven,pocket_theta_complement_odd,Real.cosh_neg]
  · simp [nativeOneActivity,pocketOdd,pocket_theta_complement_odd,Real.sinh_neg,s]

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
theorem complemented_atom_same_activity (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (x : Atom B r) :
    atomWeight β J t (invert a) (complementaryAtomEquiv B r x)=atomWeight β J t a x :=
  native_color_exact_double_complement β J t a B x.val.1 x.val.2

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
theorem complemented_connected_sum_unchanged (B : Mark L) {R : ℕ} (r : R ≤ L)
    {n : ℕ} (xs : AtomSequence B r n) :
    nativeConnectedSigned (fun i=>complementaryAtomEquiv B r (xs i))=nativeConnectedSigned xs := rfl

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
theorem exact_root_charge_double_complement (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R ≤ L)
    (root : Atom B r) (m : ℕ) :
    signedRootCharge β J t (invert a) (complementaryAtomEquiv B r root) m=
      signedRootCharge β J t a root m := by
  let S := nonrootIndices m
  let e := complementaryAtomEquiv B r
  let E : (↥S→Atom B r)≃(↥S→Atom (invert B) r) := Equiv.arrowCongr (Equiv.refl _) e
  have h (ys : ↥S→Atom B r) (i : Fin (m+1)) :
      extendLabels S (e root) (E ys) i=e (extendLabels S root ys i) := by
    unfold extendLabels
    by_cases h : i∈S <;> simp [h,E]
  unfold signedRootCharge
  rw [complemented_atom_same_activity]
  congr 2
  rw [←E.sum_comp]
  apply sum_congr rfl
  intro ys _
  change nativeConnectedSigned (extendLabels S (e root) (E ys))*
    (∏ i∈S,atomWeight β J t (invert a) (extendLabels S (e root) (E ys) i))=
    nativeConnectedSigned
      (extendLabels S root ys)*(∏ i∈S,atomWeight β J t a (extendLabels S root ys i))
  have he := funext (h ys)
  rw [he,show nativeConnectedSigned (fun i=>e (extendLabels S root ys i))=
      nativeConnectedSigned (extendLabels S root ys) from
        complemented_connected_sum_unchanged B r _]
  congr 1
  apply prod_congr rfl
  intro i _
  exact complemented_atom_same_activity β J t a B r _

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
theorem native_anchor_charge_double_complement (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (x : Point L) (m : ℕ) :
    anchorCharge β J t (invert a) (invert B) r x m=anchorCharge β J t a B r x m := by
  let e := complementaryAtomEquiv B r
  unfold anchorCharge
  rw [sum_filter,sum_filter]
  rw [←e.sum_comp (fun root=>if physicalAnchor root.val.1=x then
    signedRootCharge β J t (invert a) root m else 0)]
  apply sum_congr rfl
  intro root _
  have eq : physicalAnchor (e root).val.1=physicalAnchor root.val.1 := rfl
  rw [eq]
  split
  · exact exact_root_charge_double_complement β J t a B r root m
  · rfl

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
theorem native_anchored_pressure_double_complement (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (x : Point L) :
    nativeAnchoredPressure β J t (invert a) (invert B) r x=
      nativeAnchoredPressure β J t a B r x := by
  unfold nativeAnchoredPressure
  apply tsum_congr
  exact native_anchor_charge_double_complement β J t a B r x

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
/-- The anchored pressure of the all-positive background minus that of the all-negative
background. -/
def localHomogeneousDifference (β J t : ℝ) (a : Mark L) {R : ℕ} (r : R ≤ L)
    (x : Point L) : ℝ :=
  nativeAnchoredPressure β J t a (fun _ _=>true) r x-
    nativeAnchoredPressure β J t a (fun _ _=>false) r x

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
theorem exact_sitewise_homogeneous_odd (β J t : ℝ) (a : Mark L)
    {R : ℕ} (r : R ≤ L) (x : Point L) :
    localHomogeneousDifference β J t (invert a) r x= -localHomogeneousDifference β J t a r x := by
  unfold localHomogeneousDifference
  have tf : invert (fun (_ _ : ZMod L)=>false)=(fun _ _=>true) := rfl
  have ft : invert (fun (_ _ : ZMod L)=>true)=(fun _ _=>false) := rfl
  rw [←tf,native_anchored_pressure_double_complement β J t a (fun _ _=>false) r,
    ←ft,native_anchored_pressure_double_complement β J t a (fun _ _=>true) r]
  abel

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
theorem exact_native_sitewise_pressure_centering (β J t : ℝ) {R : ℕ} (r : R ≤ L)
    (x : Point L) (law : Mark L → ℝ) (sym : ∀ a, law (invert a) = law a) :
    (∑ a : Mark L,law a*localHomogeneousDifference β J t a r x)=0 := by
  let e : Mark L≃Mark L := (rowAction_involution (fun _=>false)).toPerm invert
  have q := e.sum_comp (fun a=>law a*localHomogeneousDifference β J t a r x)
  change (∑ a : Mark L,law (invert a)*localHomogeneousDifference β J t (invert a) r x)=_ at q
  simp_rw [sym,exact_sitewise_homogeneous_odd,mul_neg,sum_neg_distrib] at q
  linarith

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
theorem constant_spin_long_background {R : ℕ} (b : Bool) :
    longOnly R (fun (_ _ : ZMod L)=>b) := by
  intro c
  obtain ⟨e,he⟩ := wall_nonempty _ c
  have eq := ((mem_wall _ _ _).mp he).1
  cases h : e.1 <;> simp [flux,h,bits,horizontal,vertical] at eq

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Reach C183Coeff C183Rooted in
theorem eventual_native_homogeneous_log_is_sum_centered_sites {J t : ℝ}
    (t0 : 0 ≤ t) (gap : t < J) (L4 : 4 ≤ L) :
    ∀ᶠ β : ℝ in atTop, ∀ (R : ℕ) (r : R≤L), R≤⌈β^2⌉₊→∀ a : Mark L,
      (∑ x : Point L,localHomogeneousDifference β J t a r x)=
        nativeHomogeneousPressureDifference β J t a r := by
  filter_upwards [eventual_real_log_exact_physical_anchor_balance t0 gap L4] with β h
  intro R r poly a
  have p := (h R r poly a (fun _ _=>true) (constant_spin_long_background true)).2
  have q := (h R r poly a (fun _ _=>false) (constant_spin_long_background false)).2
  unfold localHomogeneousDifference nativeHomogeneousPressureDifference
  rw [sum_sub_distrib,p,q]

end
end C183Exp
