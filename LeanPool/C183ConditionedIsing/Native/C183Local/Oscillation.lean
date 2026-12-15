/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Local.Telescope

/-! Genuine one-mark rooted pressure comparison. The mark is read only on
the native horizontal cuts, and a nonzero native graph reaching it pays
the tilted perimeter. The exact factorial cancels the occurrence count. -/

@[expose] public section

namespace C183Local
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem no_native_cut_same_atom_weight {β J t : ℝ} (hβ : 0 ≤ β) (t0 : 0 ≤ t)
    (a a' : Mark L) {B : Mark L} {R : ℕ} {r : R ≤ L} (v : Atom B r) (i : Point L)
    (agree : ∀ x : Point L,x≠i→a x.1 x.2=a' x.1 x.2)
    (no : (false,i)∉gridCuts v.val.1) :
    atomWeight β J t a v=atomWeight β J t a' v := by
  have q := native_weight_single_mark_reserve (J:=J) hβ t0 a a' B v.property.1 v.val.2 i agree
  rw [ite_eq_right no] at q
  have q' : |atomWeight β J t a v-atomWeight β J t a' v|≤0 := q
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm q' (abs_nonneg _)))

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem joint_product_pays_total_perimeter (β J t : ℝ) (a a' : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} {n : ℕ} (xs : AtomSequence B r n) :
    (∏ j,nativeDoubleTilt β J t 1 a a' (xs j))=
      Real.exp (∑ j,(atomPerimeter (xs j):ℝ))*(∏ j,nativeDoubleTilt β J t 0 a a' (xs j)) := by
  have e (j : Fin n) : nativeDoubleTilt β J t 1 a a' (xs j)=
      Real.exp (atomPerimeter (xs j):ℝ)*nativeDoubleTilt β J t 0 a a' (xs j) := by
    simp [nativeDoubleTilt,nativeTiltedAbsAtom,mul_add]
  simp_rw [e,prod_mul_distrib,Real.exp_sum]

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem native_graph_product_oscillation {β J t : ℝ} (hβ : 0 ≤ β) (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (a a' : Mark L) {B : Mark L} {R : ℕ} {r : R ≤ L} (m : ℕ)
    (xs : AtomSequence B r (m + 1)) (i : Point L) (D : ℕ)
    (agree : ∀ x : Point L,x≠i→a x.1 x.2=a' x.1 x.2)
    (far : D=0 ∨ ¬squareShift (14*D) (physicalAnchor (xs 0).val.1) i) :
    |nativeConnectedSigned xs*((∏ j,atomWeight β J t a (xs j))-
      (∏ j,atomWeight β J t a' (xs j)))|≤Real.exp (-(D:ℝ))*((m+1:ℕ):ℝ)*
      (|nativeConnectedSigned xs| *(∏ j,nativeDoubleTilt β J t 1 a a' (xs j))) := by
  have nn : (0:ℝ)≤Real.exp (-(D:ℝ))*((m+1:ℕ):ℝ)*
      (|nativeConnectedSigned xs| *(∏ j,nativeDoubleTilt β J t 1 a a' (xs j))) := by
    exact mul_nonneg (by positivity)
      (mul_nonneg (abs_nonneg _) (prod_nonneg (fun _ _=>double_tilt_nonnegative β J t 1 a a' _)))
  by_cases hz : nativeConnectedSigned xs=0
  · simp [hz]
  by_cases hit : ∃ j : Fin (m+1),(false,i)∈gridCuts (xs j).val.1
  · obtain ⟨j,hj⟩ := hit
    have reach := nonzero_path_reaches_actual_pocket_region L4 xs hz 0 j
      (Or.inl ⟨(false,i),hj,rfl⟩)
    have Dle : D≤∑ j,atomPerimeter (xs j) := by
      rcases far with rfl|far
      · exact Nat.zero_le _
      by_contra! no
      apply far
      exact square_shift_mono (by omega) reach
    have hsum : (D:ℝ)≤∑ j,(atomPerimeter (xs j):ℝ) := by exact_mod_cast Dle
    have ht : 1≤Real.exp (-(D:ℝ))*Real.exp (∑ j,(atomPerimeter (xs j):ℝ)) := by
      rw [←Real.exp_add,←Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have tbl := finite_occurrence_product_telescope (univ : Finset (Fin (m+1)))
      (fun j=>atomWeight β J t a (xs j)) (fun j=>atomWeight β J t a' (xs j))
    have tb : |(∏ j,atomWeight β J t a (xs j))-(∏ j,atomWeight β J t a' (xs j))|≤
        ((m+1:ℕ):ℝ)*(∏ j,nativeDoubleTilt β J t 0 a a' (xs j)) := by
      simpa [nativeDoubleTilt,nativeTiltedAbsAtom] using tbl
    let W := ∏ j,nativeDoubleTilt β J t 0 a a' (xs j)
    have w0 : 0≤W := prod_nonneg (fun _ _=>double_tilt_nonnegative β J t 0 a a' _)
    rw [abs_mul]
    calc
      _≤|nativeConnectedSigned xs| *(((m+1:ℕ):ℝ)*W) :=
        mul_le_mul_of_nonneg_left tb (abs_nonneg _)
      _=1*(|nativeConnectedSigned xs| *(((m+1:ℕ):ℝ)*W)) := by ring
      _≤(Real.exp (-(D:ℝ))*Real.exp (∑ j,(atomPerimeter (xs j):ℝ)))*
          (|nativeConnectedSigned xs| *(((m+1:ℕ):ℝ)*W)) :=
        mul_le_mul_of_nonneg_right ht (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) w0))
      _=_ := by rw [joint_product_pays_total_perimeter]; unfold W; ring
  · have eq : (∏ j,atomWeight β J t a (xs j))=(∏ j,atomWeight β J t a' (xs j)) := by
      apply prod_congr rfl
      intro j _
      exact no_native_cut_same_atom_weight hβ t0 a a' (xs j) i agree (fun h=>hit ⟨j,h⟩)
    simpa only [eq,sub_self,mul_zero,abs_zero] using nn

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem signed_root_charge_literal_full_product (β J t : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} (root : Atom B r) (m : ℕ) :
    signedRootCharge β J t a root m=
      (∑ ys : ↥(nonrootIndices m)→Atom B r,
        let xs := extendLabels (nonrootIndices m) root ys
        nativeConnectedSigned xs*∏ j,atomWeight β J t a (xs j))/(Nat.factorial (m+1):ℝ) := by
  unfold signedRootCharge
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro ys _
  let xs := extendLabels (nonrootIndices m) root ys
  have z : xs 0=root := by simp [xs,extendLabels,nonrootIndices]
  change atomWeight β J t a root*(nativeConnectedSigned xs*
      ∏ i∈nonrootIndices m,atomWeight β J t a (xs i))=
    nativeConnectedSigned xs* ∏ i,atomWeight β J t a (xs i)
  rw [←mul_prod_erase univ (fun j=>atomWeight β J t a (xs j)) (mem_univ (0:Fin (m+1))),z]
  unfold nonrootIndices
  ring

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem exact_factorial_native_root_oscillation {β J t : ℝ} (hβ : 0 ≤ β) (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (a a' : Mark L) {B : Mark L} {R : ℕ} {r : R ≤ L} (root : Atom B r) (m : ℕ) (i : Point L) (D : ℕ)
    (agree : ∀ x : Point L,x≠i→a x.1 x.2=a' x.1 x.2)
    (far : D=0 ∨ ¬squareShift (14*D) (physicalAnchor root.val.1) i) :
    |signedRootCharge β J t a root m-signedRootCharge β J t a' root m|≤
      Real.exp (-(D:ℝ))*nativeDoubleTilt β J t 1 a a' root *
        rootedAbsoluteCoefficient signedAtomFactor (nativeDoubleTilt β J t 1 a a') root m := by
  let S := nonrootIndices m
  let V := nativeDoubleTilt (B:=B) (r:=r) β J t 1 a a'
  let H (ys : ↥S→Atom B r) :=
    let xs := extendLabels S root ys
    |nativeConnectedSigned xs| *(∏ j∈S,V (xs j))
  let M := Real.exp (-(D:ℝ))
  let C := M*((m+1:ℕ):ℝ)*V root
  have row (ys : ↥S→Atom B r) :
      let xs := extendLabels S root ys
      |nativeConnectedSigned xs*(∏ j,atomWeight β J t a (xs j))-
        nativeConnectedSigned xs*(∏ j,atomWeight β J t a' (xs j))|≤C*H ys := by
    let xs := extendLabels S root ys
    have z : xs 0=root := by simp [xs,S,extendLabels,nonrootIndices]
    have w : (∏ j,V (xs j))=V root*(∏ j∈S,V (xs j)) := by
      rw [←mul_prod_erase univ (fun j=>V (xs j)) (mem_univ (0:Fin (m+1))),z]
      rfl
    change |nativeConnectedSigned xs*(∏ j,atomWeight β J t a (xs j))-
      nativeConnectedSigned xs*(∏ j,atomWeight β J t a' (xs j))|≤C*H ys
    rw [←mul_sub]
    have q := native_graph_product_oscillation (J:=J) hβ t0 L4 a a' m xs i D agree (by rwa [z])
    change _≤M*((m+1:ℕ):ℝ)*(|nativeConnectedSigned xs| *(∏ j,V (xs j))) at q
    rw [w] at q
    exact q.trans_eq (by unfold C H; ring)
  rw [signed_root_charge_literal_full_product,signed_root_charge_literal_full_product,
    ←sub_div,←sum_sub_distrib,
    abs_div,abs_of_nonneg (show (0:ℝ)≤(Nat.factorial (m+1):ℝ) by positivity)]
  apply le_trans (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun ys _=>row ys))) (by positivity))
  change (∑ ys,C*H ys)/(Nat.factorial (m+1):ℝ)≤M*V root * ((∑ ys,H ys)/(Nat.factorial m:ℝ))
  rw [←mul_sum,Nat.factorial_succ,Nat.cast_mul]
  unfold C
  have hm : ((m+1:ℕ):ℝ)≠0 := by positivity
  have hf : (Nat.factorial m:ℝ)≠0 := by positivity
  apply le_of_eq
  field_simp

end
end C183Local
