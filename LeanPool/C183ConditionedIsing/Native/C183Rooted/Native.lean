/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Rooted.TreeBound

/-! Low-temperature absolute anchored series on the literal native colored
atoms. The cutoff row is made strictly uniform using the already checked
perimeter reserve, and factorized terms decay geometrically in label size. -/

@[expose] public section

namespace C183Rooted
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
/-- The pair factor of two atoms with its constant term subtracted. -/
def signedAtomFactor {B : Mark L} {R : ℕ} {r : R ≤ L} (x y : Atom B r) : ℝ :=
  atomPair x y-1

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
/-- The number of cut bonds of the grid associated with an atom. -/
def atomPerimeter {B : Mark L} {R : ℕ} {r : R ≤ L} (x : Atom B r) : ℕ :=
  (gridCuts x.val.1).card

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
/-- The magnitude of an atom's activity multiplied by an exponential perimeter weight. -/
def nativeTiltedAbsAtom (β J t ζ : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} (x : Atom B r) : ℝ :=
  Real.exp (ζ*(atomPerimeter x:ℝ))*|atomWeight β J t a x|

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem signed_atom_factor_symm {B : Mark L} {R : ℕ} {r : R ≤ L} (x y : Atom B r) :
    signedAtomFactor x y=signedAtomFactor y x := by
  unfold signedAtomFactor atomPair
  rw [physical_pair_factor_symmetric]

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem signed_atom_optional_bound {B : Mark L} {R : ℕ} {r : R ≤ L} (x y : Atom B r) :
    |1+signedAtomFactor x y|≤1 := by
  rcases physical_pair_mayer_values x.val.1 y.val.1 x.val.2 y.val.2 with h|h|h <;>
    change |1+(physicalPairFactor x.val.1 y.val.1 x.val.2 y.val.2-1)|≤(1:ℝ) <;> norm_num [h]

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem actual_atom_attachment_row_le_native_shell_row (β J t ζ : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (x : Atom B r) :
    (∑ y : Atom B r,attachment signedAtomFactor (nativeTiltedAbsAtom β J t ζ a) x y)≤
      weightedPartnerRow (β:=β) (J:=J) (t:=t) r a B ζ x.val.1 x.val.2 := by
  let W := attachment signedAtomFactor (nativeTiltedAbsAtom β J t ζ a) x
  let live := (univ : Finset (Atom B r)).filter (fun y=>atomPair x y≠1)
  have eq : (∑ y : Atom B r,W y)=∑ y∈live,W y := by
    unfold live
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases h : atomPair x y=1
    · simp [h,W,attachment,signedAtomFactor]
    · simp [h]
  have fib := sum_fiberwise_of_maps_to (s:=live) (t:=range R) (g:=atomPerimeter)
    (fun y _=>mem_range.mpr
      (((canonical_iff_intrinsic_compact_contour r y.val.1).mp y.property.1).2.2.1)) W
  rw [eq,←fib]
  unfold weightedPartnerRow
  apply sum_le_sum
  intro q _
  let Q := live.filter (fun y=>atomPerimeter y=q)
  have sub : Q.image Subtype.val⊆coloredPartners r x.val.1 x.val.2 q := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨l,per⟩ := mem_filter.mp hv
    have near := (mem_filter.mp l).2
    exact mem_filter.mpr ⟨mem_univ _,v.property.1,per,near⟩
  let fn := weightedPartner (β:=β) (J:=J) (t:=t) a B ζ x.val.1 x.val.2
  have reindex : (∑ y∈Q,W y)=∑ y∈Q.image Subtype.val,fn y := by
    rw [sum_image (Subtype.val_injective.injOn)]
    rfl
  calc
    _=∑ y∈Q.image Subtype.val,fn y := reindex
    _≤_ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by unfold fn weightedPartner; positivity)

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem attachment_more_slack_small (β J t ζ : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} (L4 : 4 ≤ L) (x y : Atom B r) :
    attachment signedAtomFactor (nativeTiltedAbsAtom β J t ζ a) x y≤
      Real.exp (-8)*attachment signedAtomFactor (nativeTiltedAbsAtom β J t (ζ+2) a) x y := by
  have card : (4:ℝ)≤atomPerimeter y := by
    exact_mod_cast (canonical_native_perimeter L4 y.property.1).1
  have exp : Real.exp (ζ*(atomPerimeter y:ℝ))≤
      Real.exp (-8)*Real.exp ((ζ+2)*(atomPerimeter y:ℝ)) := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [card])
  have co := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right exp (abs_nonneg (atomWeight β J t a y)))
    (abs_nonneg (signedAtomFactor x y))
  unfold attachment nativeTiltedAbsAtom
  exact co.trans_eq (by ring)

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem uniform_actual_atom_row_exp_small {J t : ℝ} (t0 : 0 ≤ t) (gap : t < J)
    (ζ : ℝ) (L4 : 4 ≤ L) :
    ∀ᶠ β : ℝ in atTop, ∀ (R : ℕ) (r : R≤L),R≤⌈β^2⌉₊→
      ∀ (a B : Mark L) (x : Atom B r),
        (∑ y : Atom B r,attachment signedAtomFactor (nativeTiltedAbsAtom β J t ζ a) x y)≤
          4*Real.exp (-8) := by
  filter_upwards [scalar_polynomial_reserve_is_eventually_small t0 gap (ζ+2)] with β h
  intro R r poly a B x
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

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem anchored_geometric_ratio_at_most_half : Real.exp 1*(4*Real.exp (-8))≤(1/2:ℝ) := by
  have e : Real.exp 1*Real.exp (-8)=Real.exp (-7) := by rw [←Real.exp_add]; norm_num
  have h : (8:ℝ)≤Real.exp 7 := by
    have b := Real.add_one_le_exp (7:ℝ)
    linarith
  have d : (4:ℝ)/Real.exp 7≤4/8 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
  calc
    _=4*(Real.exp 1*Real.exp (-8)) := by ring
    _=4/Real.exp 7 := by rw [e,Real.exp_neg,div_eq_mul_inv]
    _≤(1/2:ℝ) := d.trans_eq (by norm_num)

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
/-- The perimeter-tilted absolute connected coefficient with the root atom held fixed. -/
def nativeAnchoredAbsolute (β J t ζ : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} (root : Atom B r) (m : ℕ) : ℝ :=
  rootedAbsoluteCoefficient signedAtomFactor (nativeTiltedAbsAtom β J t ζ a) root m

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem nativeAnchored_nonnegative (β J t ζ : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} (root : Atom B r) (m : ℕ) :
    0≤nativeAnchoredAbsolute β J t ζ a root m :=
  rooted_absolute_coefficient_nonneg _ _ (fun _=>by unfold nativeTiltedAbsAtom; positivity) _ _

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem eventually_native_anchored_size_coefficient {J t : ℝ} (t0 : 0 ≤ t) (gap : t < J)
    (ζ : ℝ) (L4 : 4 ≤ L) :
    ∀ᶠ β : ℝ in atTop, ∀ (R : ℕ) (r : R≤L),R≤⌈β^2⌉₊→
      ∀ (a B : Mark L) (root : Atom B r) (m : ℕ),
        nativeAnchoredAbsolute β J t ζ a root m≤Real.exp 1*(1/2:ℝ)^m := by
  filter_upwards [uniform_actual_atom_row_exp_small t0 gap ζ L4] with β h
  intro R r poly a B root m
  have hn : 0≤(4:ℝ)*Real.exp (-8) := by positivity
  have co := rooted_factorial_tree_row_bound signedAtomFactor (nativeTiltedAbsAtom β J t ζ a)
    signed_atom_factor_symm signed_atom_optional_bound
    (fun _=>by unfold nativeTiltedAbsAtom; positivity)
    hn (h R r poly a B) root m
  exact co.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) anchored_geometric_ratio_at_most_half _) (Real.exp_nonneg _))

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem half_geometric_anchored_tsum {z : ℕ → ℝ} (zn : ∀ m, 0 ≤ z m)
    (bound : ∀ m, z m ≤ Real.exp 1 * (1 / 2 : ℝ) ^ m) :
    Summable z ∧ ∀ N : ℕ,(∑' m : ℕ,z (N+m))≤2*Real.exp 1*(1/2:ℝ)^N := by
  have hs := summable_geometric_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num)
  refine ⟨Summable.of_nonneg_of_le zn bound (hs.mul_left _),?_⟩
  intro N
  let c := Real.exp 1*(1/2:ℝ)^N
  have sm := hs.mul_left c
  have cb (m : ℕ) : z (N+m)≤c*(1/2:ℝ)^m := (bound _).trans_eq (by unfold c; rw [pow_add]; ring)
  have zm := Summable.of_nonneg_of_le (fun m=>zn (N+m)) cb sm
  calc
    _≤∑' m : ℕ,c*(1/2:ℝ)^m := zm.tsum_le_tsum cb sm
    _=c*∑' m : ℕ,(1/2:ℝ)^m := by rw [hs.tsum_mul_left]
    _=_ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; unfold c; ring

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem eventual_native_absolute_anchored_series {J t : ℝ} (t0 : 0 ≤ t) (gap : t < J)
    (ζ : ℝ) (L4 : 4 ≤ L) :
    ∀ᶠ β : ℝ in atTop, ∀ (R : ℕ) (r : R≤L),R≤⌈β^2⌉₊→
      ∀ (a B : Mark L) (root : Atom B r),
        Summable (nativeAnchoredAbsolute β J t ζ a root) ∧
        ∀ N : ℕ,(∑' m : ℕ,nativeAnchoredAbsolute β J t ζ a root (N+m))≤
          2*Real.exp 1*(1/2:ℝ)^N := by
  filter_upwards [eventually_native_anchored_size_coefficient t0 gap ζ L4] with β h
  intro R r poly a B root
  exact half_geometric_anchored_tsum (nativeAnchored_nonnegative β J t ζ a root)
    (h R r poly a B root)

end
end C183Rooted
