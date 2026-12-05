/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183LogLaw.Clusters

/-! Exact zero/nonzero degree separation and its physical fair disorder
law. The error is controlled on the volume-square-root scale. -/

@[expose] public section

namespace C183LogLaw
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff C183Walls in
/-- The sitewise difference between the positive and negative homogeneous multi-occurrence
pressures. -/
def nativeMultiField (β J t : ℝ) {R : ℕ} (r : R ≤ L) (a : Site L → Bool) (x : Site L) : ℝ :=
  nativeMultiAnchor β J t (curryMarks a) (fun _ _=>true) r x-
    nativeMultiAnchor β J t (curryMarks a) (fun _ _=>false) r x

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff C183Walls in
/-- The total difference between homogeneous pressures at cluster order one. -/
def nativeFirstOccurrenceContrast (β J t : ℝ) {R : ℕ} (r : R ≤ L) (a : Site L → Bool) : ℝ :=
  ∑ x : Site L, (anchorCharge β J t (curryMarks a) (fun _ _=>true) r x 0-
    anchorCharge β J t (curryMarks a) (fun _ _=>false) r x 0)

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff C183Walls in
theorem exact_actual_empty_log_remainder_first_occurrence {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a : Site L → Bool) :
    actualEmptyLogOdds β J t (curryMarks a) r-nativeFirstOccurrenceContrast β J t r a=
      ∑ x : Site L,nativeMultiField β J t r a x := by
  rw [actual_empty_log_is_physical_field_sum t0 L4 H r poly]
  unfold nativeFirstOccurrenceContrast
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  unfold nativePressureField localHomogeneousDifference nativeMultiField
  rw [exact_native_anchor_degree_split t0 L4 H r poly _ (fun _ _=>true),
    exact_native_anchor_degree_split t0 L4 H r poly _ (fun _ _=>false)]
  ring

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff C183Walls in
theorem exact_multi_field_fair_odd (β J t : ℝ) {R : ℕ} (r : R ≤ L)
    (a : Site L → Bool) (x : Site L) :
    nativeMultiField β J t r (fun i=> !(a i)) x= -nativeMultiField β J t r a x := by
  have hf (b : Bool) :
      nativeMultiAnchor β J t (curryMarks (fun i=> !(a i))) (fun _ _=>b) r x=
        nativeMultiAnchor β J t (curryMarks a) (fun _ _=> !b) r x := by
    have eq : curryMarks (fun i=> !(a i))=invert (curryMarks a) := rfl
    have eqb : (fun (_ _ : ZMod L)=>b)=invert (fun _ _=> !b) := by cases b <;> rfl
    unfold nativeMultiAnchor
    conv_lhs => rw [eq,eqb]
    apply tsum_congr
    intro m
    exact native_anchor_charge_double_complement β J t (curryMarks a) (fun _ _=> !b) r x (m+1)
  unfold nativeMultiField
  rw [hf true,hf false]
  simp only [Bool.not_true, Bool.not_false]
  abel

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff C183Walls in
theorem actual_multi_field_folded_influence {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a : Site L → Bool) (i x : Site L) :
    |nativeMultiField β J t r (Function.update a i true) x-
      nativeMultiField β J t r (Function.update a i false) x|≤
      torusEnvelope (nativeMultiAmplitude β J t) (1/28) (x-i) := by
  let A := curryMarks (Function.update a i true)
  let B := curryMarks (Function.update a i false)
  let f (u : Mark L) (b : Bool) := nativeMultiAnchor β J t u (fun _ _=>b) r x
  have AG (v : Point L) (ne : v≠i) : A v.1 v.2=B v.1 v.2 := by
    simp [A,B,curryMarks,Function.update_of_ne ne]
  obtain ⟨D,hD,d⟩ := distance_exponential_from_reach x i
  have θ := (native_multi_ratio_at_most_half H).1
  have bound (b : Bool) : |f A b-f B b|≤
      (4*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t))*Real.exp
        (-(D:ℝ))*nativeMultiRatio β J t :=
    (actual_multi_anchor_one_mark_oscillation t0 L4 H r poly A B (fun _ _=>b) x i D AG hD).2
  change |(f A true-f A false)-(f B true-f B false)|≤_
  rw [show (f A true-f A false)-(f B true-f B false)=
    (f A true-f B true)-(f A false-f B false) by ring]
  apply ((abs_sub _ _).trans (add_le_add (bound true) (bound false))).trans
  apply le_trans _ (native_spatial_exponential_bounded_by_folded_product
    (mul_nonneg (positive_screened_amplitude β J t).le θ :
      0≤nativeMultiAmplitude β J t) x i)
  unfold screenedAmplitude
  calc
    _=(8*Real.exp 1*nativeSiteConstant 1*Real.exp (-β*(8*J-4*t))*nativeMultiRatio β J t)*
        Real.exp (-(D:ℝ)) := by ring
    _≤(8*Real.exp 1*nativeSiteConstant 1*Real.exp (-β*(8*J-4*t))*nativeMultiRatio β J t)*
        (Real.exp 1*Real.exp (-(nativeSquareDistance x i:ℝ)/14)) := by
      apply mul_le_mul_of_nonneg_left d
      unfold nativeSiteConstant
      positivity
    _=_ := by ring

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff C183Walls in
theorem actual_fair_multi_remainder_tail {β J t z : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (z0 : 0 ≤ z) :
    gridEvent (fun _ : Site L=>fairMark) (fun a=>z≤
      |actualEmptyLogOdds β J t (curryMarks a) r-nativeFirstOccurrenceContrast β J t r a|)≤
      2*Real.exp (-2*z^2/(nativeEmptyFluctuationScale β J t L*nativeMultiRatio β J t)^2) := by
  let F (a : Site L→Bool) := ∑ x : Site L,nativeMultiField β J t r a x
  let C := foldedEnvelopeMass β J t*nativeMultiRatio β J t
  have θp : 0<nativeMultiRatio β J t := by unfold nativeMultiRatio quantitativeNativeRow; positivity
  have cp : 0<nativeEmptyFluctuationScale β J t L*nativeMultiRatio β J t :=
    mul_pos (native_empty_fluctuation_scale_pos β J t) θp
  have b (i : Site L) (a : Site L→Bool) :
      |F (Function.update a i true)-F (Function.update a i false)|≤C := by
    unfold F
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun x _=>actual_multi_field_folded_influence t0 L4 H r poly a i x)).trans
    rw [translated_sum]
    have p : 0≤nativeMultiAmplitude β J t := mul_nonneg (positive_screened_amplitude β J t).le θp.le
    exact (torus_envelope_uniform_mass p (by norm_num : (0:ℝ)<1/28)).trans_eq
      (by unfold nativeMultiAmplitude C foldedEnvelopeMass; ring)
  have hf : gridExpectation (fun _=>fairMark) F=0 := by
    apply fair_grid_odd_mean
    intro a
    simp only [F,exact_multi_field_fair_odd,sum_neg_distrib]
  have h := grid_binary_tail (fun _=>fairMark) F (fun _=>C) z0 (sq_pos_of_pos cp) (by
    rw [sum_const,nsmul_eq_mul]
    change (Fintype.card (Site L):ℝ)*_≤_
    rw [grid_card,Nat.cast_pow]
    unfold C nativeEmptyFluctuationScale
    exact le_of_eq (by ring)) b
  rw [hf] at h
  simpa only [exact_actual_empty_log_remainder_first_occurrence t0 L4 H r poly,sub_zero] using h

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff C183Walls in
theorem actual_multi_scale_exact_temperature (β J t : ℝ) (L : ℕ) :
    nativeEmptyFluctuationScale β J t L*nativeMultiRatio β J t=
      (8*Real.exp 1*Real.exp 1*nativeSiteConstant 1*(2/(1-Real.exp (-(1/28:ℝ))))^2*
         Real.exp 1*16*64^4*Real.exp 4)*
      ((L:ℝ)*(16*(⌈β^2⌉₊:ℝ)+1)^2*Real.exp (-β*(2*(8*J-4*t)))) := by
  unfold nativeEmptyFluctuationScale foldedEnvelopeMass screenedAmplitude
    nativeMultiRatio quantitativeNativeRow
  rw [show -β*(2*(8*J-4*t)) = -β*(8*J-4*t)+(-β*(8*J-4*t)) by ring,
    Real.exp_add, Real.exp_add (-β*(8*J-4*t))]
  have ec : Real.exp (-16)*Real.exp 20=Real.exp 4 := by rw [←Real.exp_add]; norm_num
  rw [←ec]
  ring

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff C183Walls in
private theorem one_label_native_graph_mass {B : Mark L} {R : ℕ} {r : R ≤ L}
    (xs : AtomSequence B r 1) : nativeConnectedSigned xs=1 := by
  let E : WholeConnected 1 := ⟨∅,empty_subset _,fun i j=>by
    rw [Subsingleton.elim j i]
    exact Relation.EqvGen.refl i⟩
  have empty (G : WholeConnected 1) : G.val=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    have m := mem_filter.mp (G.property.1 h)
    have z : e.1=e.2 := Subsingleton.elim _ _
    exact (not_lt_of_ge z.ge) m.2
  let : Unique (WholeConnected 1) := ⟨⟨E⟩,fun G=>Subtype.ext (empty G)⟩
  unfold nativeConnectedSigned
  rw [Fintype.sum_unique]
  rw [empty]
  exact prod_empty

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff C183Walls in
private theorem physical_one_label_root_is_atom (β J t : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} (v : Atom B r) :
    signedRootCharge β J t a v 0=atomWeight β J t a v := by
  rw [signed_root_charge_literal_full_product]
  simp only [one_label_native_graph_mass,one_mul,Nat.zero_add,Nat.factorial_one,Nat.cast_one,
    div_one]
  have h (ys : ↥(nonrootIndices 0)→Atom B r) :
      extendLabels (nonrootIndices 0) v ys 0=v := by simp [extendLabels,nonrootIndices]
  have : IsEmpty ↥(nonrootIndices 0) := ⟨fun i=>by
    have e := i.property
    have hh : i.val=0 := by
      apply Fin.ext
      have hh := i.val.isLt
      omega
    exact (nonroot_index_iff 0 i.val).mp e hh⟩
  rw [Fintype.sum_unique]
  change (∏ j : Fin 1,atomWeight β J t a (extendLabels (nonrootIndices 0) v default j))=_
  rw [Fin.prod_univ_one,h]

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff C183Walls in
/-- Identify an atom over a homogeneous background with a canonical short grid and a Boolean
color. -/
def homogeneousAtomSplit (b : Bool) {R : ℕ} (r : R ≤ L) :
    Atom (fun _ _=>b) r ≃ {u : Grid L // canonicalShort r u} × Bool where
  toFun x := (⟨x.val.1,x.property.1⟩,x.val.2)
  invFun x := ⟨(x.1.val,x.2),x.1.property,by
    rw [homogeneous_native_cut_set_empty]
    intro e he f hf
    exact (notMem_empty f hf).elim⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff C183Walls in
theorem exact_one_occurrence_is_original_physical_flux (β J t : ℝ)
    {R : ℕ} (r : R ≤ L) (a : Site L → Bool) :
    nativeFirstOccurrenceContrast β J t r a =
      ∑ u : {u : Grid L // canonicalShort r u},
        -2*Real.exp (-2*β*J*((gridCuts u.val).card:ℝ))*
          Real.sinh (pocketTheta β t (curryMarks a) u.val) := by
  have h (b : Bool) : (∑ x : Site L,anchorCharge β J t (curryMarks a) (fun _ _=>b) r x 0)=
      ∑ u : {u : Grid L // canonicalShort r u},∑ c : Bool,
        nativeOneActivity β J t (curryMarks a) (fun _ _=>b) u.val c := by
    rw [anchor_charge_sum_is_native_coefficient,full_connected_coefficient_exact_anchor_shares]
    simp_rw [physical_one_label_root_is_atom]
    rw [←(homogeneousAtomSplit b r).symm.sum_comp (fun x=>atomWeight β J t (curryMarks a) x),
      Fintype.sum_prod_type]
    rfl
  unfold nativeFirstOccurrenceContrast
  rw [sum_sub_distrib,h true,h false,←sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  have zero : anchorRead u.val (bits (fun _ _=>false))=(0:F₂) := rfl
  have one : anchorRead u.val (bits (fun _ _=>true))=(1:F₂) := rfl
  have f1 : flipSign (1:F₂) = -1 := by simp [flipSign,paritySign_one]
  simp [nativeOneActivity,pocketOdd,zero,one,flip_sign_zero,f1]
  ring

end
end C183LogLaw
