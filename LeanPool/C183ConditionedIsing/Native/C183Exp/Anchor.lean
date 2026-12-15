/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Algebra.BigOperators.Field
public import LeanPool.C183ConditionedIsing.Native.C183Exp.Analytic

/-! Exact native physical anchor balance after the actual real log has
been identified. Every term is assigned through the already-checked
mark-independent compact contour anchor and rooted size normalization. -/

@[expose] public section

namespace C183Exp
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Dipole C183Cold C183Coeff C183Color C183Compat in
open C183Rooted in
/-- Factorial-normalized signed weight of all clusters with one fixed root and `m` other atoms. -/
def signedRootCharge (β J t : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} (root : Atom B r) (m : ℕ) : ℝ :=
  (atomWeight β J t a root*
    ∑ ys : ↥(nonrootIndices m)→Atom B r,
      let xs := extendLabels (nonrootIndices m) root ys
      nativeConnectedSigned xs*∏ i∈nonrootIndices m,atomWeight β J t a
        (xs i))/(Nat.factorial (m+1):ℝ)

open Classical Finset Filter Topology C183Dipole C183Cold C183Coeff C183Color C183Compat in
open C183Rooted in
theorem signed_root_charge_controlled_by_absolute_anchor (β J t : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} (root : Atom B r) (m : ℕ) :
    |signedRootCharge β J t a root m|≤
      |atomWeight β J t a root| *nativeAnchoredAbsolute β J t 0 a root m := by
  let coeff (ys : ↥(nonrootIndices m)→Atom B r) :=
    let xs := extendLabels (nonrootIndices m) root ys
    nativeConnectedSigned xs*∏ i∈nonrootIndices m,atomWeight β J t a (xs i)
  let absCoeff (ys : ↥(nonrootIndices m)→Atom B r) :=
    let xs := extendLabels (nonrootIndices m) root ys
    |nativeConnectedSigned xs| * ∏ i∈nonrootIndices m,nativeTiltedAbsAtom β J t 0 a (xs i)
  have cmp : |∑ ys,coeff ys|≤∑ ys,absCoeff ys := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro ys _
    unfold coeff absCoeff
    dsimp only
    rw [abs_mul,Finset.abs_prod]
    simp [nativeTiltedAbsAtom]
  have facts : (Nat.factorial m:ℝ)≤Nat.factorial (m+1) := by
    rw [Nat.factorial_succ,Nat.cast_mul]
    calc
      _=1*(Nat.factorial m:ℝ) := by ring
      _≤_ :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)) (by positivity)
  change |(atomWeight β J t a root*(∑ ys,coeff ys))/(Nat.factorial (m+1):ℝ)|≤_
  rw [abs_div,abs_of_nonneg (show (0:ℝ)≤(Nat.factorial (m+1):ℝ) by positivity),abs_mul]
  calc
    _≤(|atomWeight β J t a root| * |∑ ys,coeff ys|)/(Nat.factorial m:ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity) facts
    _≤(|atomWeight β J t a root| *(∑ ys,absCoeff ys))/(Nat.factorial m:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cmp (abs_nonneg _)) (by positivity)
    _=_ := by rw [mul_div_assoc]; rfl

open Classical Finset Filter Topology C183Dipole C183Cold C183Coeff C183Color C183Compat in
open C183Rooted in
theorem full_connected_coefficient_exact_anchor_shares (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (m : ℕ) :
    nativeFullConnectedCoefficient β J t a B r (m+1)=
      ∑ root : Atom B r,signedRootCharge β J t a root m := by
  unfold nativeFullConnectedCoefficient signedRootCharge
  rw [actual_connected_mass_splits_distinguished_atom,sum_div]

open Classical Finset Filter Topology C183Dipole C183Cold C183Coeff C183Color C183Compat in
open C183Rooted in
/-- The order-`m + 1` cluster charge summed over roots with physical anchor `x`. -/
def anchorCharge (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R ≤ L)
    (x : Point L) (m : ℕ) : ℝ :=
  ∑ root∈(univ : Finset (Atom B r)).filter (fun root=>physicalAnchor root.val.1=x),
    signedRootCharge β J t a root m

open Classical Finset Filter Topology C183Dipole C183Cold C183Coeff C183Color C183Compat in
open C183Rooted in
/-- The full anchored pressure contribution, summed over all cluster orders at `x`. -/
def nativeAnchoredPressure (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R ≤ L)
    (x : Point L) : ℝ :=
  ∑' m,anchorCharge β J t a B r x m

open Classical Finset Filter Topology C183Dipole C183Cold C183Coeff C183Color C183Compat in
open C183Rooted in
theorem anchor_charge_sum_is_native_coefficient (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (m : ℕ) :
    (∑ x : Point L,anchorCharge β J t a B r x m)=
      nativeFullConnectedCoefficient β J t a B r (m+1) := by
  rw [full_connected_coefficient_exact_anchor_shares]
  unfold anchorCharge
  exact sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _

open Classical Finset Filter Topology C183Dipole C183Cold C183Coeff C183Color C183Compat in
open C183Rooted in
theorem eventual_real_log_exact_physical_anchor_balance {J t : ℝ} (t0 : 0 ≤ t)
    (gap : t < J) (L4 : 4 ≤ L) :
    ∀ᶠ β : ℝ in atTop, ∀ (R : ℕ) (r : R≤L),R≤⌈β^2⌉₊→∀ a B : Mark L,longOnly R B →
      (∀ x : Point L,Summable (fun m=>|anchorCharge β J t a B r x m|)) ∧
      (∑ x : Point L,nativeAnchoredPressure β J t a B r x)=shortPressure β J t a B r := by
  filter_upwards [native_true_partition_exponential_and_log t0 gap L4,
    eventually_native_anchored_size_coefficient t0 gap 0 L4,
    eventual_native_connected_absolute_coefficient_sum t0 gap L4] with β log size full
  intro R r poly a B long
  let M := (∑ x : Atom B r,|atomWeight β J t a x|)*Real.exp 1
  have bound (x : Point L) (m : ℕ) : |anchorCharge β J t a B r x m|≤M*(1/2:ℝ)^m := by
    let Q := (univ : Finset (Atom B r)).filter (fun root=>physicalAnchor root.val.1=x)
    unfold anchorCharge
    calc
      _≤∑ root∈Q,|signedRootCharge β J t a root m| := abs_sum_le_sum_abs _ _
      _≤∑ root∈Q,|atomWeight β J t a root| *nativeAnchoredAbsolute β J t 0 a root m :=
        sum_le_sum (fun root _=>signed_root_charge_controlled_by_absolute_anchor β J t a root m)
      _≤∑ root∈Q,|atomWeight β J t a root| *(Real.exp 1*(1/2:ℝ)^m) :=
        sum_le_sum (fun root _=>mul_le_mul_of_nonneg_left (size R r poly a B root m) (abs_nonneg _))
      _≤∑ root : Atom B r,|atomWeight β J t a root| *(Real.exp 1*(1/2:ℝ)^m) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by positivity)
      _=_ := by unfold M; rw [←sum_mul]; ring
  have geo := (summable_geometric_of_lt_one (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)<1 by norm_num)).mul_left M
  have summable (x : Point L) : Summable (fun m=>|anchorCharge β J t a B r x m|) :=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (bound x) geo
  refine ⟨summable,?_⟩
  have conv : Summable (nativeFullConnectedCoefficient β J t a B r) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using full R r poly a B
  have z : nativeFullConnectedCoefficient β J t a B r 0=0 := by
    simp [nativeFullConnectedCoefficient,standardConnectedMass]
  unfold nativeAnchoredPressure
  rw [(log R r poly a B long).2,conv.tsum_eq_zero_add,z,zero_add]
  have summableSigned (x : Point L) : Summable (fun m=>anchorCharge β J t a B r x m) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using summable x
  rw [←Summable.tsum_finsetSum (fun x _=>summableSigned x)]
  apply tsum_congr
  intro m
  exact anchor_charge_sum_is_native_coefficient β J t a B r m

end
end C183Exp
