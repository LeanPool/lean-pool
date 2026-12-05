/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Local.Mass

/-! Shared conditional-row domination and a finite product telescope with
the exact number of occurrence positions. No latent law is substituted. -/

@[expose] public section

namespace C183Local
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem finite_occurrence_product_telescope {A : Type*}
    (S : Finset A) (f g : A → ℝ) :
    |(∏ j∈S,f j)-(∏ j∈S,g j)|≤
      (S.card:ℝ)*(∏ j∈S,(|f j| + |g j|)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    let P := ∏ j∈S,f j
    let Q := ∏ j∈S,g j
    let W := ∏ j∈S,(|f j| + |g j|)
    let v := |f i| + |g i|
    have W0 : 0≤W := prod_nonneg (fun _ _=>add_nonneg (abs_nonneg _) (abs_nonneg _))
    have v0 : 0≤v := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have Pbound : |P|≤W := by
      unfold P W
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _)
        (fun _ _=>le_add_of_nonneg_right (abs_nonneg _))
    rw [prod_insert hi,prod_insert hi,prod_insert hi,card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one]
    change |f i*P-g i*Q|≤((S.card:ℝ)+1)*(v*W)
    calc
      _=|(f i-g i)*P+g i*(P-Q)| := by congr 1; ring
      _≤|(f i-g i)*P| + |g i*(P-Q)| := abs_add_le _ _
      _=|f i-g i| *|P| + |g i| *|P-Q| := by rw [abs_mul,abs_mul]
      _≤v*W+v*((S.card:ℝ)*W) := add_le_add
        (mul_le_mul (abs_sub _ _) Pbound (abs_nonneg _) v0)
        (mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) ih (abs_nonneg _) v0)
      _=_ := by ring

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
/-- The sum of the tilted absolute atom weights in two mark environments. -/
def nativeDoubleTilt (β J t ζ : ℝ) (a a' : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} (v : Atom B r) : ℝ :=
  nativeTiltedAbsAtom β J t ζ a v+nativeTiltedAbsAtom β J t ζ a' v

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem double_tilt_nonnegative (β J t ζ : ℝ) (a a' : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} (v : Atom B r) :
    0≤nativeDoubleTilt β J t ζ a a' v := by
  unfold nativeDoubleTilt nativeTiltedAbsAtom
  positivity

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
/-- Scalar conditions sufficient for the native row bounds at the given tilt. -/
def scalarNativeRowSmall (β J t ζ : ℝ) : Prop :=
  0≤β ∧ 64*Real.exp (ζ-β*(2*(J-t)))≤1/2 ∧
    8*(16*(⌈β^2⌉₊:ℝ)+1)^2*64^4*Real.exp (-β*(8*J-4*t)+ζ*4)≤4

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem scalar_native_row_small_of_le {β J t ζ ζ' : ℝ} (h : ζ ≤ ζ')
    (H : scalarNativeRowSmall β J t ζ') :
    scalarNativeRowSmall β J t ζ := by
  refine ⟨H.1,?_,?_⟩
  · apply le_trans _ H.2.1
    gcongr
  · apply le_trans _ H.2.2
    gcongr

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem actual_native_row_at_scalar_smallness {β J t ζ : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (h : scalarNativeRowSmall β J t (ζ + 2)) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a B : Mark L) (x : Atom B r) :
    (∑ y : Atom B r,attachment signedAtomFactor (nativeTiltedAbsAtom β J t ζ a) x y)≤
      4*Real.exp (-8) := by
  have row := native_weighted_polynomial_cutoff_row h.1 t0 L4 r poly a B (ζ+2)
    x.property.1 x.val.2 h.2.1
  calc
    _≤∑ y : Atom B r,Real.exp (-8)*
        attachment signedAtomFactor (nativeTiltedAbsAtom β J t (ζ+2) a) x y :=
      sum_le_sum (fun y _=>attachment_more_slack_small β J t ζ a L4 x y)
    _=Real.exp (-8)*(∑ y : Atom B r,
        attachment signedAtomFactor (nativeTiltedAbsAtom β J t (ζ+2) a) x y) := by rw [mul_sum]
    _≤Real.exp (-8)*weightedPartnerRow (β:=β) (J:=J) (t:=t) r a B (ζ+2)
        x.val.1 x.val.2 := mul_le_mul_of_nonneg_left
      (actual_atom_attachment_row_le_native_shell_row β J t (ζ+2) a B r x) (Real.exp_nonneg _)
    _≤Real.exp (-8)*4 := mul_le_mul_of_nonneg_left (row.trans h.2.2) (Real.exp_nonneg _)
    _=_ := mul_comm _ _

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem joint_actual_native_row_at_smallness {β J t ζ : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (h : scalarNativeRowSmall β J t (ζ + 2 + 2)) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a a' B : Mark L) (x : Atom B r) :
    (∑ y : Atom B r,attachment signedAtomFactor (nativeDoubleTilt β J t ζ a a') x y)≤
      4*Real.exp (-8) := by
  have small (c : Mark L) :
      (∑ y : Atom B r,attachment signedAtomFactor (nativeTiltedAbsAtom β J t ζ c) x y)≤
        Real.exp (-8)*(4*Real.exp (-8)) := by
    calc
      _≤∑ y : Atom B r,Real.exp (-8)*attachment signedAtomFactor
        (nativeTiltedAbsAtom β J t (ζ+2) c) x y :=
        sum_le_sum (fun y _=>attachment_more_slack_small β J t ζ c L4 x y)
      _=Real.exp (-8)*(∑ y : Atom B r,attachment signedAtomFactor
        (nativeTiltedAbsAtom β J t (ζ+2) c) x y) := by rw [mul_sum]
      _≤_ := mul_le_mul_of_nonneg_left (actual_native_row_at_scalar_smallness t0 L4 h r poly c B x)
        (Real.exp_nonneg _)
  have h4 : (2:ℝ)≤Real.exp 8 := by linarith [Real.add_one_le_exp (8:ℝ)]
  have hd : (2:ℝ)*Real.exp (-8)≤1 := by
    rw [Real.exp_neg,←div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr h4
  simp only [attachment,nativeDoubleTilt,mul_add,sum_add_distrib]
  calc
    _≤Real.exp (-8)*(4*Real.exp (-8))+Real.exp (-8)*(4*Real.exp (-8)) :=
      add_le_add (small a) (small a')
    _=(2*Real.exp (-8))*(4*Real.exp (-8)) := by ring
    _≤1*(4*Real.exp (-8)) := mul_le_mul_of_nonneg_right hd (by positivity)
    _=_ := one_mul _

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem actual_native_rooted_coefficient_decay {B : Mark L} {R : ℕ} {r : R ≤ L}
    (V : Atom B r → ℝ) (V0 : ∀ v, 0 ≤ V v)
    (row : ∀ x, (∑ y : Atom B r, attachment signedAtomFactor V x y) ≤ 4 * Real.exp (-8))
    (v : Atom B r) (m : ℕ) :
    rootedAbsoluteCoefficient signedAtomFactor V v m≤Real.exp 1*(1/2:ℝ)^m := by
  have b := rooted_factorial_tree_row_bound signedAtomFactor V
    signed_atom_factor_symm signed_atom_optional_bound V0
    (by positivity : (0:ℝ)≤4*Real.exp (-8)) row v m
  exact b.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) anchored_geometric_ratio_at_most_half _)
    (Real.exp_nonneg _))

end
end C183Local
