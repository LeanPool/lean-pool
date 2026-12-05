/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183LogLaw.Full

/-! The contribution with at least two actual occurrences, not merely
two distinct shapes. Retain the true row gain in the all-length series. -/

@[expose] public section

namespace C183LogLaw
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff in
/-- The explicit inverse-temperature-dependent factor in the native attachment-row bound. -/
def quantitativeNativeRow (β J t : ℝ) : ℝ :=
  8*(16*(⌈β^2⌉₊:ℝ)+1)^2*64^4*Real.exp (-β*(8*J-4*t)+20)

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff in
/-- The factor used to bound the contribution of clusters with at least two occurrences. -/
def nativeMultiRatio (β J t : ℝ) : ℝ :=
  Real.exp 1*(2*Real.exp (-16)*quantitativeNativeRow β J t)

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff in
theorem joint_actual_occurrence_row_with_temperature {β J t : ℝ} (t0 : 0 ≤ t)
    (L4 : 4 ≤ L) (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L)
    (poly : R ≤ ⌈β ^ 2⌉₊) (a a' B : Mark L) (x : Atom B r) :
    (∑ y : Atom B r,attachment signedAtomFactor (nativeDoubleTilt β J t 1 a a') x y)≤
      2*Real.exp (-16)*quantitativeNativeRow β J t := by
  have single (c : Mark L) :
      (∑ y : Atom B r,attachment signedAtomFactor (nativeTiltedAbsAtom β J t 1 c) x y)≤
        Real.exp (-16)*quantitativeNativeRow β J t := by
    have pair (y : Atom B r) :
        attachment signedAtomFactor (nativeTiltedAbsAtom β J t 1 c) x y≤
          Real.exp (-16)*attachment signedAtomFactor (nativeTiltedAbsAtom β J t 5 c) x y := by
      have h1 := attachment_more_slack_small β J t 1 c L4 x y
      have h3 := attachment_more_slack_small β J t 3 c L4 x y
      norm_num only [show (1:ℝ)+2=3 by norm_num] at h1
      norm_num only [show (3:ℝ)+2=5 by norm_num] at h3
      exact (h1.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _))).trans_eq
        (by rw [←mul_assoc,←Real.exp_add]; norm_num)
    calc
      _≤∑ y : Atom B r,Real.exp (-16)*attachment signedAtomFactor
        (nativeTiltedAbsAtom β J t 5 c) x y :=
        sum_le_sum (fun y _=>pair y)
      _=Real.exp
        (-16)*(∑ y : Atom B r,attachment signedAtomFactor (nativeTiltedAbsAtom β J t 5 c) x y) :=
        (mul_sum _ _ _).symm
      _≤Real.exp (-16)*weightedPartnerRow (β:=β) (J:=J) (t:=t) r c B 5 x.val.1 x.val.2 :=
        mul_le_mul_of_nonneg_left (actual_atom_attachment_row_le_native_shell_row β J t 5 c B r x)
          (Real.exp_nonneg _)
      _≤_ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        unfold quantitativeNativeRow
        simpa only [show (5:ℝ)*4=20 by norm_num] using
          native_weighted_polynomial_cutoff_row H.1 t0 L4 r poly c B 5 x.property.1 x.val.2 H.2.1
  simp only [attachment,nativeDoubleTilt,mul_add,sum_add_distrib]
  exact (add_le_add (single a) (single a')).trans_eq (by ring)

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff in
theorem native_multi_ratio_at_most_half {β J t : ℝ} (H : scalarNativeRowSmall β J t 5) :
    0≤nativeMultiRatio β J t ∧ nativeMultiRatio β J t≤1/2 := by
  unfold nativeMultiRatio
  have k : quantitativeNativeRow β J t≤4 := by
    simpa only [quantitativeNativeRow,show (5:ℝ)*4=20 by norm_num] using H.2.2
  have e : 2*Real.exp (-16)≤Real.exp (-8) := by
    have ep : (2:ℝ)≤Real.exp 8 := by linarith [Real.add_one_le_exp (8:ℝ)]
    calc
      _≤Real.exp 8*Real.exp (-16) := mul_le_mul_of_nonneg_right ep (Real.exp_nonneg _)
      _=_ := by rw [←Real.exp_add]; norm_num
  refine ⟨by unfold quantitativeNativeRow; positivity,?_⟩
  apply le_trans _ anchored_geometric_ratio_at_most_half
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact (mul_le_mul_of_nonneg_left k (by positivity)).trans
    ((mul_le_mul_of_nonneg_right e (by norm_num)).trans_eq (mul_comm _ _))

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff in
/-- The anchored pressure from cluster orders at least two. -/
def nativeMultiAnchor (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R ≤ L) (x : Point L) : ℝ :=
  ∑' m : ℕ,anchorCharge β J t a B r x (m+1)

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff in
/-- The screened amplitude scaled by the bound for clusters with at least two occurrences. -/
def nativeMultiAmplitude (β J t : ℝ) : ℝ :=
  screenedAmplitude β J t*nativeMultiRatio β J t

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff in
theorem exact_native_anchor_degree_split {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a B : Mark L) (x : Point L) :
    nativeAnchoredPressure β J t a B r x =
      anchorCharge β J t a B r x 0+nativeMultiAnchor β J t a B r x := by
  have S : Summable (anchorCharge β J t a B r x) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using (actual_anchored_absolute_mass t0 L4 H r poly a B x).1
  exact S.tsum_eq_zero_add

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach C183Rooted in
open C183Coeff in
theorem actual_multi_anchor_one_mark_oscillation {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (a a' B : Mark L) (x i : Point L) (D : ℕ)
    (agree : ∀ y : Point L,y≠i→a y.1 y.2=a' y.1 y.2)
    (far : D=0 ∨ ¬squareShift (14*D) x i) :
    (∑' m,|anchorCharge β J t a B r x (m+1)-anchorCharge β J t a' B r x (m+1)|)≤
      (4*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t))*Real.exp
        (-(D:ℝ))*nativeMultiRatio β J t ∧
    |nativeMultiAnchor β J t a B r x-nativeMultiAnchor β J t a' B r x|≤
      (4*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t))*Real.exp
        (-(D:ℝ))*nativeMultiRatio β J t := by
  have hs := scalar_native_row_small_of_le (by norm_num : (1:ℝ)≤5) H
  have mass (b : Mark L) := native_site_activity_mass hs.1 t0 L4 r b B x hs.2.1
  let Q := rootsAt B r x
  let θ := nativeMultiRatio β J t
  have θb : 0≤θ ∧ θ≤1/2 := native_multi_ratio_at_most_half H
  let V := nativeDoubleTilt (B:=B) (r:=r) β J t 1 a a'
  have tree (v : Atom B r) (m : ℕ) :
      rootedAbsoluteCoefficient signedAtomFactor V v (m+1)≤Real.exp 1*θ*(1/2:ℝ)^m := by
    have f := rooted_factorial_tree_row_bound signedAtomFactor V signed_atom_factor_symm
      signed_atom_optional_bound (double_tilt_nonnegative β J t 1 a a')
      (by unfold quantitativeNativeRow; positivity : 0≤2*Real.exp (-16)*quantitativeNativeRow β J t)
      (joint_actual_occurrence_row_with_temperature t0 L4 H r poly a a' B) v (m+1)
    change _≤Real.exp 1*θ^(m+1) at f
    rw [pow_succ'] at f
    exact f.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ θb.1 θb.2 m)
      (mul_nonneg (Real.exp_nonneg _) θb.1)).trans_eq' (by ring))
  let c := Real.exp (-(D:ℝ))
  let M := 2*nativeSiteConstant 1*Real.exp (-β*(8*J-4*t))*c*Real.exp 1*θ
  have M0 : 0≤M := by exact mul_nonneg (by unfold c nativeSiteConstant; positivity) θb.1
  let g (m : ℕ) := anchorCharge β J t a B r x (m+1)-anchorCharge β J t a' B r x (m+1)
  have b (m : ℕ) : |g m|≤M*(1/2:ℝ)^m := by
    have qfar (v : Atom B r) (hv : v∈Q) : D=0 ∨ ¬squareShift (14*D) (physicalAnchor v.val.1) i := by
      have e : physicalAnchor v.val.1=x := (mem_filter.mp hv).2
      rwa [e]
    unfold g anchorCharge
    change |(∑ v∈Q,signedRootCharge β J t a v (m+1))-(∑ v∈Q,signedRootCharge β J t a' v (m+1))|≤_
    rw [←sum_sub_distrib]
    calc
      _≤∑ v∈Q,|signedRootCharge β J t a v (m+1)-signedRootCharge β J t a' v (m+1)| :=
        abs_sum_le_sum_abs _ _
      _≤∑ v∈Q,c*nativeDoubleTilt β J t 1 a a' v *
          rootedAbsoluteCoefficient signedAtomFactor (nativeDoubleTilt β J t 1 a a') v (m+1) :=
        sum_le_sum
          (fun v hv=>exact_factorial_native_root_oscillation H.1 t0 L4 a a' v (m+1) i D agree
            (qfar v hv))
      _≤∑ v∈Q,c*nativeDoubleTilt β J t 1 a a' v*(Real.exp 1*θ*(1/2:ℝ)^m) := by
        apply sum_le_sum
        intro v _
        exact mul_le_mul_of_nonneg_left
          (tree v m)
          (mul_nonneg (Real.exp_nonneg _) (double_tilt_nonnegative β J t 1 a a' v))
      _=(c*(∑ v∈Q,nativeDoubleTilt β J t 1 a a' v))*(Real.exp 1*θ*(1/2:ℝ)^m) := by
        rw [mul_sum,sum_mul]
      _≤(c*(2*nativeSiteConstant 1*Real.exp (-β*(8*J-4*t))))*(Real.exp 1*θ*(1/2:ℝ)^m) := by
        apply mul_le_mul_of_nonneg_right _
          (mul_nonneg (mul_nonneg (Real.exp_nonneg _) θb.1) (by positivity))
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        unfold nativeDoubleTilt
        rw [sum_add_distrib]
        have h := add_le_add (mass a) (mass a')
        exact h.trans_eq (by ring)
      _=_ := by unfold M; ring
  have h := absolute_site_series_of_geometric g M0 b
  have e : 2*M=(4*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t))*Real.exp
    (-(D:ℝ))*nativeMultiRatio β J t := by
    unfold M c θ
    ring
  have sa : Summable (fun m=>anchorCharge β J t a B r x (m+1)) := by
    apply (summable_nat_add_iff 1).mpr
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using (actual_anchored_absolute_mass t0 L4 H r poly a B x).1
  have sa' : Summable (fun m=>anchorCharge β J t a' B r x (m+1)) := by
    apply (summable_nat_add_iff 1).mpr
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using (actual_anchored_absolute_mass t0 L4 H r poly a' B x).1
  have eq : (∑' m,g m)=nativeMultiAnchor β J t a B r x-nativeMultiAnchor β J t a' B r x :=
    sa.tsum_sub sa'
  exact ⟨h.2.1.trans_eq e,(eq ▸ h.2.2).trans_eq e⟩

end
end C183LogLaw
