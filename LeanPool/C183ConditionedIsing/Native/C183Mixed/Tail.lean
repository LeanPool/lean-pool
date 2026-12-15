/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Algebra.BigOperators.Field
public import LeanPool.C183ConditionedIsing.Native.C183Mixed.Partition

/-! Absolute, native omitted-perimeter tail at a physical root site.
The tilt is paid by the whole tuple, including its distinguished root. -/

@[expose] public section

namespace C183Mixed
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
theorem tilted_tuple_absolute_full_perimeter (β J t : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} {n : ℕ} (xs : AtomSequence B r n) :
    |nativeConnectedSigned xs| * (∏ j,nativeTiltedAbsAtom β J t 1 a (xs j))=
      Real.exp (totalTuplePerimeter xs:ℝ)*|connectedTupleWeight β J t a xs| := by
  unfold connectedTupleWeight nativeTiltedAbsAtom totalTuplePerimeter
  rw [abs_mul,Finset.abs_prod]
  simp only [one_mul,prod_mul_distrib,Real.exp_sum,Nat.cast_sum]
  ring

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
theorem native_tail_term_pays_perimeter (β J t : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} {n : ℕ} (xs : AtomSequence B r n) (D : ℕ) :
    |if D<totalTuplePerimeter xs then connectedTupleWeight β J t a xs else 0|≤
      Real.exp (-(D:ℝ))*(|nativeConnectedSigned xs| *
        (∏ j,nativeTiltedAbsAtom β J t 1 a (xs j))) := by
  rw [tilted_tuple_absolute_full_perimeter]
  by_cases h : D<totalTuplePerimeter xs
  · rw [ite_eq_left h,←mul_assoc,←Real.exp_add]
    have L : (D:ℝ)≤totalTuplePerimeter xs := by exact_mod_cast h.le
    have e : 1≤Real.exp (-(D:ℝ)+(totalTuplePerimeter xs:ℝ)) := by
      rw [←Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right e (abs_nonneg _)
  · rw [ite_eq_right h,abs_zero]
    positivity

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
theorem actual_signed_tail_dominated_by_tilted_rooted_sum (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (x : Point L) (D m : ℕ) :
    |nativeTailAnchorCharge β J t a B r x D m|≤
      Real.exp (-(D:ℝ))*(∑ v∈rootsAt B r x,nativeTiltedAbsAtom β J t 1 a v*
        rootedAbsoluteCoefficient signedAtomFactor (nativeTiltedAbsAtom β J t 1 a) v m) := by
  let S := nonrootIndices m
  let Q := rootsAt B r x
  let C := Real.exp (-(D:ℝ))
  let V := nativeTiltedAbsAtom (B:=B) (r:=r) β J t 1 a
  let F (v : Atom B r) (ys : ↥S→Atom B r) :=
    let xs := extendLabels S v ys
    if D<totalTuplePerimeter xs then connectedTupleWeight β J t a xs else 0
  let G (v : Atom B r) (ys : ↥S→Atom B r) :=
    let xs := extendLabels S v ys
    |nativeConnectedSigned xs| * (∏ j∈S,V (xs j))
  have h (v : Atom B r) (ys : ↥S→Atom B r) : |F v ys|≤(C*V v)*G v ys := by
    let xs := extendLabels S v ys
    have zer : xs 0=v := by simp [xs,S,extendLabels,nonrootIndices]
    have prod : (∏ j,V (xs j))=V v*(∏ j∈S,V (xs j)) := by
      rw [←mul_prod_erase univ (fun j=>V (xs j)) (mem_univ (0:Fin (m+1))),zer]
      rfl
    have major := native_tail_term_pays_perimeter β J t a xs D
    change |F v ys|≤C*(|nativeConnectedSigned xs| * (∏ j,V (xs j))) at major
    rw [prod] at major
    exact major.trans_eq (by unfold G; ring)
  have aggregate :
      |∑ v∈Q,∑ ys,F v ys|≤∑ v∈Q,∑ ys,(C*V v)*G v ys := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro v _
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun ys _=>h v ys))
  have ordinal : (Nat.factorial m:ℝ)≤Nat.factorial (m+1) := by
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_pos m)
  rw [native_tail_groups_exact_roots,abs_div,abs_of_nonneg
    (show (0:ℝ)≤(Nat.factorial (m+1):ℝ) by positivity)]
  change |∑ v∈Q,∑ ys,F v ys|/(Nat.factorial (m+1):ℝ)≤_
  calc
    _≤|∑ v∈Q,∑ ys,F v ys|/(Nat.factorial m:ℝ) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ordinal
    _≤(∑ v∈Q,∑ ys,(C*V v)*G v ys)/(Nat.factorial m:ℝ) :=
      div_le_div_of_nonneg_right aggregate (by positivity)
    _=(∑ v∈Q,(C*V v)*(∑ ys,G v ys))/(Nat.factorial m:ℝ) := by
      congr 1
      apply sum_congr rfl
      intro v _
      rw [mul_sum]
    _=C*(∑ v∈Q,V v*((∑ ys,G v ys)/(Nat.factorial m:ℝ))) := by
      rw [sum_div,mul_sum]
      apply sum_congr rfl
      intro v _
      ring
    _=_ := by rfl

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
/-- The local Boltzmann factor for activation energy `8 * J - 4 * t`. -/
def nativeLocalActivation (β J t : ℝ) : ℝ := Real.exp (-β*(8*J-4*t))

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
/-- The constant in the bound on the absolute perimeter-tail charge at one site. -/
def tailSiteConstant : ℝ := 2*Real.exp 1*nativeSiteConstant 1

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
theorem actual_native_site_tail_sum {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5)
    {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) (a B : Mark L) (x : Point L) (D : ℕ) :
    Summable (fun m=>|nativeTailAnchorCharge β J t a B r x D m|) ∧
    (∑' m,|nativeTailAnchorCharge β J t a B r x D m|)≤
      tailSiteConstant*nativeLocalActivation β J t*Real.exp (-(D:ℝ)) ∧
    |∑' m,nativeTailAnchorCharge β J t a B r x D m|≤
      tailSiteConstant*nativeLocalActivation β J t*Real.exp (-(D:ℝ)) := by
  have h1 := scalar_native_row_small_of_le (by norm_num : (1:ℝ)≤5) H
  have h3 := scalar_native_row_small_of_le (by norm_num : (1:ℝ)+2≤5) H
  have mass := native_site_activity_mass h1.1 t0 L4 r a B x h1.2.1
  let S := rootsAt B r x
  let C := Real.exp (-(D:ℝ))
  let V := nativeTiltedAbsAtom (B:=B) (r:=r) β J t 1 a
  let M := Real.exp 1*nativeSiteConstant 1*nativeLocalActivation β J t*C
  have M0 : 0≤M := by unfold M C nativeSiteConstant nativeLocalActivation; positivity
  have decay (v : Atom B r) (m : ℕ) :
      rootedAbsoluteCoefficient signedAtomFactor V v m≤Real.exp 1*(1/2:ℝ)^m :=
    actual_native_rooted_coefficient_decay V
      (fun _=>by unfold V nativeTiltedAbsAtom; positivity)
      (actual_native_row_at_scalar_smallness t0 L4 h3 r poly a B) v m
  have b (m : ℕ) : |nativeTailAnchorCharge β J t a B r x D m|≤M*(1/2:ℝ)^m := by
    calc
      _≤C*(∑ v∈S,V v*rootedAbsoluteCoefficient signedAtomFactor V v m) :=
        actual_signed_tail_dominated_by_tilted_rooted_sum β J t a B r x D m
      _≤C*(∑ v∈S,V v*(Real.exp 1*(1/2:ℝ)^m)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact sum_le_sum (fun v _=>mul_le_mul_of_nonneg_left (decay v m)
          (by unfold V nativeTiltedAbsAtom; positivity))
      _=C*((∑ v∈S,V v)*(Real.exp 1*(1/2:ℝ)^m)) := by rw [sum_mul]
      _≤C*((nativeSiteConstant 1*nativeLocalActivation β J t)*(Real.exp 1*(1/2:ℝ)^m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mass (by positivity))
          (Real.exp_nonneg _)
      _=_ := by unfold M; ring
  have a := absolute_site_series_of_geometric _ M0 b
  have e : 2*M=tailSiteConstant*nativeLocalActivation β J t*Real.exp (-(D:ℝ)) := by
    unfold M C tailSiteConstant
    ring
  simpa only [e] using a

end
end C183Mixed
