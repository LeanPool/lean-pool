/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Local.Oscillation

/-! Checked quantitative native log-coordinate and one-mark spatial
oscillation bounds, uniform in the original polynomial perimeter cutoff. -/

@[expose] public section

namespace C183Local
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
theorem absolute_site_series_of_geometric (f : ℕ → ℝ) {M : ℝ} (_M0 : 0 ≤ M)
    (h : ∀ n, |f n| ≤ M * (1 / 2 : ℝ) ^ n) :
    Summable (fun n=>|f n|) ∧ (∑' n,|f n|)≤2*M ∧ |∑' n,f n|≤2*M := by
  have p := summable_geometric_of_lt_one (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)<1 by norm_num)
  have v := Summable.of_nonneg_of_le (fun n=>abs_nonneg (f n)) h (p.mul_left M)
  have b := v.tsum_le_tsum h (p.mul_left M)
  rw [p.tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at b
  have h1 : (∑' n,|f n|)≤2*M := b.trans_eq (by ring)
  have hn : Summable (fun n=>‖f n‖) := by simpa only [Real.norm_eq_abs] using v
  have h2 : |∑' n,f n|≤∑' n,|f n| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
  exact ⟨v,h1,h2.trans h1⟩

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
theorem actual_anchored_absolute_mass {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (a B : Mark L) (x : Point L) :
    Summable (fun m=>|anchorCharge β J t a B r x m|) ∧
    (∑' m,|anchorCharge β J t a B r x m|)≤
      (2*Real.exp 1*nativeSiteConstant 0)*Real.exp (-β*(8*J-4*t)) ∧
    |nativeAnchoredPressure β J t a B r x|≤
      (2*Real.exp 1*nativeSiteConstant 0)*Real.exp (-β*(8*J-4*t)) := by
  have h0 := scalar_native_row_small_of_le (by norm_num : (0:ℝ)≤5) H
  have h2 := scalar_native_row_small_of_le (by norm_num : (0:ℝ)+2≤5) H
  have mass := native_site_activity_mass h0.1 t0 L4 r a B x h0.2.1
  have size (v : Atom B r) (m : ℕ) :
      nativeAnchoredAbsolute β J t 0 a v m≤Real.exp 1*(1/2:ℝ)^m :=
    actual_native_rooted_coefficient_decay (nativeTiltedAbsAtom β J t 0 a)
      (fun _=>by unfold nativeTiltedAbsAtom; positivity)
      (actual_native_row_at_scalar_smallness t0 L4 h2 r poly a B) v m
  let M := Real.exp 1*nativeSiteConstant 0*Real.exp (-β*(8*J-4*t))
  have hm : 0≤M := by unfold M nativeSiteConstant; positivity
  have b (m : ℕ) : |anchorCharge β J t a B r x m|≤M*(1/2:ℝ)^m := by
    let F := rootsAt B r x
    change |∑ v∈F,signedRootCharge β J t a v m|≤_
    calc
      _≤∑ v∈F,|signedRootCharge β J t a v m| := abs_sum_le_sum_abs _ _
      _≤∑ v∈F,|atomWeight β J t a v| *nativeAnchoredAbsolute β J t 0 a v m :=
        sum_le_sum (fun v _=>signed_root_charge_controlled_by_absolute_anchor β J t a v m)
      _≤∑ v∈F,nativeTiltedAbsAtom β J t 0 a v * (Real.exp 1*(1/2:ℝ)^m) := by
        apply sum_le_sum
        intro v _
        simpa [nativeTiltedAbsAtom] using mul_le_mul_of_nonneg_left
          (size v m) (abs_nonneg (atomWeight β J t a v))
      _=(∑ v∈F,nativeTiltedAbsAtom β J t 0 a v)*(Real.exp 1*(1/2:ℝ)^m) := by rw [sum_mul]
      _≤(nativeSiteConstant 0*Real.exp (-β*(8*J-4*t)))*(Real.exp 1*(1/2:ℝ)^m) :=
        mul_le_mul_of_nonneg_right mass (by positivity)
      _=_ := by unfold M; ring
  have h := absolute_site_series_of_geometric _ hm b
  have e : 2*M=(2*Real.exp 1*nativeSiteConstant 0)*Real.exp (-β*(8*J-4*t)) := by unfold M; ring
  simpa only [nativeAnchoredPressure,e] using h

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
theorem actual_site_one_mark_exponential_oscillation {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (a a' B : Mark L) (x i : Point L) (D : ℕ)
    (agree : ∀ y : Point L,y≠i→a y.1 y.2=a' y.1 y.2)
    (far : D=0 ∨ ¬squareShift (14*D) x i) :
    (∑' m,|anchorCharge β J t a B r x m-anchorCharge β J t a' B r x m|)≤
      (4*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t))*Real.exp (-(D:ℝ)) ∧
    |nativeAnchoredPressure β J t a B r x-nativeAnchoredPressure β J t a' B r x|≤
      (4*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t))*Real.exp (-(D:ℝ)) := by
  have hs := scalar_native_row_small_of_le (by norm_num : (1:ℝ)≤5) H
  have ht : scalarNativeRowSmall β J t (1+2+2) := by norm_num; exact H
  have mass (b : Mark L) := native_site_activity_mass hs.1 t0 L4 r b B x hs.2.1
  let Q := rootsAt B r x
  let c := Real.exp (-(D:ℝ))
  let M := 2*nativeSiteConstant 1*Real.exp (-β*(8*J-4*t))*c*Real.exp 1
  have M0 : 0≤M := by unfold M c nativeSiteConstant; positivity
  let g (m : ℕ) := anchorCharge β J t a B r x m-anchorCharge β J t a' B r x m
  have b (m : ℕ) : |g m|≤M*(1/2:ℝ)^m := by
    have qfar (v : Atom B r) (hv : v∈Q) : D=0 ∨ ¬squareShift (14*D) (physicalAnchor v.val.1) i := by
      have e : physicalAnchor v.val.1=x := (mem_filter.mp hv).2
      rwa [e]
    unfold g anchorCharge
    change |(∑ v∈Q,signedRootCharge β J t a v m)-(∑ v∈Q,signedRootCharge β J t a' v m)|≤_
    rw [←sum_sub_distrib]
    calc
      _≤∑ v∈Q,|signedRootCharge β J t a v m-signedRootCharge β J t a' v m| := abs_sum_le_sum_abs _ _
      _≤∑ v∈Q,c*nativeDoubleTilt β J t 1 a a' v *
          rootedAbsoluteCoefficient signedAtomFactor (nativeDoubleTilt β J t 1 a a') v m :=
        sum_le_sum
          (fun v hv=>exact_factorial_native_root_oscillation H.1 t0 L4 a a' v m i D agree
            (qfar v hv))
      _≤∑ v∈Q,c*nativeDoubleTilt β J t 1 a a' v*(Real.exp 1*(1/2:ℝ)^m) := by
        apply sum_le_sum
        intro v _
        exact mul_le_mul_of_nonneg_left
          (actual_native_rooted_coefficient_decay (nativeDoubleTilt β J t 1 a a')
            (double_tilt_nonnegative β J t 1 a a')
            (joint_actual_native_row_at_smallness t0 L4 ht r poly a a' B) v m)
          (mul_nonneg (Real.exp_nonneg _) (double_tilt_nonnegative β J t 1 a a' v))
      _=(c*(∑ v∈Q,nativeDoubleTilt β J t 1 a a' v))*(Real.exp 1*(1/2:ℝ)^m) := by
        rw [mul_sum,sum_mul]
      _≤(c*(2*nativeSiteConstant 1*Real.exp (-β*(8*J-4*t))))*(Real.exp 1*(1/2:ℝ)^m) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        unfold nativeDoubleTilt
        rw [sum_add_distrib]
        have h := add_le_add (mass a) (mass a')
        exact h.trans_eq (by ring)
      _=_ := by unfold M; ring
  have h := absolute_site_series_of_geometric g M0 b
  have e : 2*M=(4*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t))*Real.exp (-(D:ℝ)) := by
    unfold M c
    ring
  have sa : Summable (anchorCharge β J t a B r x) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using (actual_anchored_absolute_mass t0 L4 H r poly a B x).1
  have sa' : Summable (anchorCharge β J t a' B r x) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using (actual_anchored_absolute_mass t0 L4 H r poly a' B x).1
  have eq : (∑' m,g m)=nativeAnchoredPressure β J t a B r x-nativeAnchoredPressure β J t a' B r x :=
    sa.tsum_sub sa'
  exact ⟨h.2.1.trans_eq e,(eq ▸ h.2.2).trans_eq e⟩

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp C183Skeleton in
theorem actual_real_log_anchor_balance_at_scalar_smallness {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (a B : Mark L) (long : longOnly R B) :
    (∑ x : Point L,nativeAnchoredPressure β J t a B r x)=shortPressure β J t a B r := by
  let Z := nativeSequenceCoefficient β J t a B r
  let C := nativeFullConnectedCoefficient β J t a B r
  let K := Fintype.card (C183Walls.Grid L)+1
  let M := (∑ x : Atom B r,|atomWeight β J t a x|)*Real.exp 1
  have pos : 0≤M := by unfold M; positivity
  have h2 := scalar_native_row_small_of_le (by norm_num : (0:ℝ)+2≤5) H
  have size (v : Atom B r) (m : ℕ) :
      nativeAnchoredAbsolute β J t 0 a v m≤Real.exp 1*(1/2:ℝ)^m :=
    actual_native_rooted_coefficient_decay (nativeTiltedAbsAtom β J t 0 a)
      (fun _=>by unfold nativeTiltedAbsAtom; positivity)
      (actual_native_row_at_scalar_smallness t0 L4 h2 r poly a B) v m
  have bd (n : ℕ) : |((n+1:ℕ):ℝ)*C (n+1)|≤M*(1/2:ℝ)^n := by
    unfold C
    rw [native_connected_derivative_factorial,abs_div,
      abs_of_nonneg (show (0:ℝ)≤(Nat.factorial n:ℝ) by positivity)]
    calc
      _≤∑ x : Atom B r,|atomWeight β J t a x| *nativeAnchoredAbsolute β J t 0 a x n :=
        actual_connected_coefficient_anchored_majorization β J t a B r n
      _≤∑ x : Atom B r,|atomWeight β J t a x| *(Real.exp 1*(1/2:ℝ)^n) :=
        sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (size x n) (abs_nonneg _))
      _=_ := by unfold M; rw [←sum_mul]; ring
  have cz : C 0=0 := by simp [C,nativeFullConnectedCoefficient,standardConnectedMass]
  have cs : Summable C := by
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_norm
    simp only [Real.norm_eq_abs]
    apply (absolute_site_series_of_geometric (fun n=>C (n+1)) pos _).1
    intro n
    apply le_trans _ (bd n)
    rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤((n+1:ℕ):ℝ) by positivity)]
    exact le_mul_of_one_le_left (abs_nonneg _)
      (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))
  have cut (n : ℕ) (hn : K≤n) : Z n=0 :=
    native_Z_coefficient_finite_support β J t a B r (by unfold K at hn; omega)
  have recEq (n : ℕ) :
       ((n+1:ℕ):ℝ)*Z (n+1)=∑ k∈range (n+1),(((k+1:ℕ):ℝ)*C (k+1))*Z (n-k) := by
    unfold Z C
    simp_rw [native_connected_derivative_factorial]
    exact native_exact_formal_derivative_coefficient β J t a B r n
  have ex := true_real_exponential_from_checked_coefficients Z C
    (native_empty_occurrence_coefficient β J t a B r) cz cut recEq M pos bd
  have native : nativeMixedShortΞ β J t a B r=evalPower Z 1 := by
    rw [original_partition_as_unrestricted_factorial_labels β J t a B r long]
    unfold evalPower
    simp only [one_pow,mul_one]
    symm
    exact tsum_eq_sum (s:=range K)
      (fun n hn=>cut n (Nat.le_of_not_gt (fun hh=>hn (mem_range.mpr hh))))
  have lg : shortPressure β J t a B r=∑' n,C n := by
    unfold shortPressure
    rw [native,ex,Real.log_exp]
    simp [evalPower]
  have sv (x : Point L) : Summable (anchorCharge β J t a B r x) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using (actual_anchored_absolute_mass t0 L4 H r poly a B x).1
  unfold nativeAnchoredPressure
  rw [lg,cs.tsum_eq_zero_add,cz,zero_add,←Summable.tsum_finsetSum (fun x _=>sv x)]
  apply tsum_congr
  intro m
  exact anchor_charge_sum_is_native_coefficient β J t a B r m

end
end C183Local
