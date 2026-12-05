/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Mixed.Geometry

/-! The actual full mixed log compared to the two true homogeneous logs.
One fair native screening event suffices for every admissible skeleton. -/

@[expose] public section

namespace C183Mixed
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Color C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened in
open C183Gradient in
/-- The area-weighted average of the two homogeneous short pressures for the phase pattern `s`. -/
def nativeAreaInterpolation (β J t : ℝ) {R : ℕ} (r : R ≤ L)
    (a s : Site L → Bool) : ℝ :=
  phaseAreaFraction s*shortPressure β J t (curryMarks a) (fun _ _=>true) r+
    (1-phaseAreaFraction s)*shortPressure β J t (curryMarks a) (fun _ _=>false) r

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Color C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened in
open C183Gradient in
/-- The short pressure of the mixed phase pattern minus the area-weighted homogeneous average. -/
def nativeMixedPhaseDelta (β J t : ℝ) {R : ℕ} (r : R ≤ L)
    (a s : Site L → Bool) : ℝ :=
  shortPressure β J t (curryMarks a) (curryMarks s) r-nativeAreaInterpolation β J t r a s

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Color C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened in
open C183Gradient in
/-- The mixed-boundary pressure coefficient plus the homogeneous cut-screen threshold. -/
def nativeScreenedBoundaryCoefficient (β J t : ℝ) (L : ℕ) : ℝ :=
  nativeBoundaryBulk β J t+originalPrimitiveThreshold β J t L

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Color C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened in
open C183Gradient in
/-- The cut-screen condition bounding every homogeneous pressure discrepancy by its cut size times
the threshold. -/
def homogeneousCutScreenGood (β J t : ℝ) {R : ℕ} (r : R ≤ L) (a : Site L → Bool) : Prop :=
  ∀ s : Site L→Bool, |nativeHomogeneousPressureDelta β J t r a s|≤
    originalPrimitiveThreshold β J t L*((cutBonds (curryMarks s)).card:ℝ)

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Color C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened in
open C183Gradient in
theorem actual_mixed_areas_controlled_on_same_cut_screen {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a s : Site L → Bool) (long : longOnly R (curryMarks s))
      (good : homogeneousCutScreenGood β J t r a) :
    |nativeMixedPhaseDelta β J t r a s|≤
      nativeScreenedBoundaryCoefficient β J t L*((cutBonds (curryMarks s)).card:ℝ) := by
  let B := curryMarks s
  let U := shortPressure β J t (curryMarks a) B r-selectedHomogeneousPressure β J t r a s
  have mixed : |U|≤nativeBoundaryBulk β J t*((cutBonds B).card:ℝ) :=
    actual_global_mixed_pressure_physical_boundary t0 L4 H r poly (curryMarks a) B long
  have eq : nativeMixedPhaseDelta β J t r a s=U+nativeHomogeneousPressureDelta β J t r a s := by
    unfold nativeMixedPhaseDelta nativeAreaInterpolation U B nativeHomogeneousPressureDelta
    ring
  rw [eq]
  exact ((abs_add_le _ _).trans (add_le_add mixed (good s))).trans_eq (by
    unfold nativeScreenedBoundaryCoefficient B
    ring)

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Color C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened in
open C183Gradient in
theorem actual_fair_mixed_area_exception {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊) :
    gridEvent (fun _ : Site L=>fairMark) (fun a=>∃ s : Site L→Bool,longOnly R (curryMarks s) ∧
      nativeScreenedBoundaryCoefficient β J t L*((cutBonds (curryMarks s)).card:ℝ)<
        |nativeMixedPhaseDelta β J t r a s|)≤4/(L:ℝ)^3 := by
  refine (included_grid_events ?_).trans
    (actual_fair_native_simultaneous_cut_exception t0 L4 H r poly)
  intro a ha
  obtain ⟨s,long,fail⟩ := ha
  by_contra! no
  exact (not_lt_of_ge (actual_mixed_areas_controlled_on_same_cut_screen t0 L4 H r poly a s long no))
    fail

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Color C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened in
open C183Gradient in
theorem uniform_original_fair_mixed_area_law {J t : ℝ} (t0 : 0 ≤ t) (gap : t < J) :
    ∀ᶠ β : ℝ in atTop,∀ (L : ℕ) [NeZero L],4≤L →
      ∀ (R : ℕ) (r : R≤L),R≤⌈β^2⌉₊→
      gridEvent (fun _ : Site L=>fairMark) (fun a=>∃ s : Site L→Bool,longOnly R (curryMarks s) ∧
        nativeScreenedBoundaryCoefficient β J t L*((cutBonds (curryMarks s)).card:ℝ)<
          |nativeMixedPhaseDelta β J t r a s|)≤4/(L:ℝ)^3 := by
  filter_upwards [scalar_polynomial_reserve_is_eventually_small t0 gap 5] with β H
  intro L inst L4 R r poly
  exact actual_fair_mixed_area_exception t0 L4 H r poly

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Color C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened in
open C183Gradient in
theorem physical_phase_fraction_in_unit_interval (s : Site L → Bool) :
    0≤phaseAreaFraction s ∧ phaseAreaFraction s≤1 := by
  have hm : 0<(L:ℝ)^2 := by
    have hz : (L:ℝ)≠0 := by exact_mod_cast NeZero.ne L
    exact sq_pos_of_ne_zero hz
  have pos (x : Site L) : 0≤sideBit s x := by unfold sideBit; split <;> norm_num
  have upper (x : Site L) : sideBit s x≤1 := by unfold sideBit; split <;> norm_num
  unfold phaseAreaFraction
  refine ⟨div_nonneg (sum_nonneg fun x _=>pos x) hm.le,(div_le_one hm).mpr ?_⟩
  calc
    _≤∑ _x : Site L,(1:ℝ) := sum_le_sum fun x _=>upper x
    _=_ := by simp [nsmul_eq_mul,pow_two]

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Color C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened in
open C183Gradient in
theorem native_area_interpolation_below_two_empty_log {β J t : ℝ} (t0 : 0 ≤ t)
    {R : ℕ} (r : R ≤ L) (a s : Site L → Bool) :
    nativeAreaInterpolation β J t r a s≤
      Real.log (emptyMass β J t (curryMarks a) r true+emptyMass β J t (curryMarks a) r false) := by
  let c := phaseAreaFraction s
  let P := emptyMass β J t (curryMarks a) r true
  let M := emptyMass β J t (curryMarks a) r false
  have p : 1≤P := empty_has_ground t0 _ r true
  have m : 1≤M := empty_has_ground t0 _ r false
  have hp : Real.log P≤Real.log (P+M) := Real.log_le_log (by linarith) (by linarith)
  have hm : Real.log M≤Real.log (P+M) := Real.log_le_log (by linarith) (by linarith)
  have c0 : 0≤c := (physical_phase_fraction_in_unit_interval s).1
  have c1 : c≤1 := (physical_phase_fraction_in_unit_interval s).2
  unfold nativeAreaInterpolation shortPressure
  rw [literal_empty_background_agreement,literal_empty_background_agreement]
  change c*Real.log P+(1-c)*Real.log M≤Real.log (P+M)
  calc
    _≤c*Real.log (P+M)+(1-c)*Real.log (P+M) :=
      add_le_add (mul_le_mul_of_nonneg_left hp c0)
        (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr c1))
    _=_ := by ring

open Classical Finset Filter Topology unitInterval C183Dipole C183Cold C183Reach C183Local in
open C183Color C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened in
open C183Gradient in
theorem actual_screened_native_skeleton_mass_relative_bound {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (a s : Site L → Bool) (long : longOnly R (curryMarks s))
      (good : homogeneousCutScreenGood β J t r a) :
    nativeSkeletonMass β J t (curryMarks a) (curryMarks s) r≤
      Real.exp (-(2*β*(J-t)-nativeScreenedBoundaryCoefficient β J t L)*
        ((cutBonds (curryMarks s)).card:ℝ))*
        (emptyMass β J t (curryMarks a) r true+emptyMass β J t (curryMarks a) r false) := by
  let A := curryMarks a
  let B := curryMarks s
  let c := ((cutBonds B).card:ℝ)
  let U := emptyMass β J t A r true+emptyMass β J t A r false
  let ε := nativeScreenedBoundaryCoefficient β J t L
  have hp := empty_has_ground (β:=β) (J:=J) t0 A r true
  have hm := empty_has_ground (β:=β) (J:=J) t0 A r false
  have u0 : 0<U := by unfold U; linarith
  have sc := actual_mixed_areas_controlled_on_same_cut_screen t0 L4 H r poly a s long good
  have area := native_area_interpolation_below_two_empty_log t0 (β:=β) (J:=J) r a s
  have up : shortPressure β J t A B r≤ε*c+Real.log U := by
    change |shortPressure β J t A B r-nativeAreaInterpolation β J t r a s|≤ε*c at sc
    have au := (le_abs_self _).trans sc
    change nativeAreaInterpolation β J t r a s≤Real.log U at area
    linarith
  have xi : nativeMixedShortΞ β J t A B r≤Real.exp (shortPressure β J t A B r) := by
    by_cases h : 0<nativeMixedShortΞ β J t A B r
    · unfold shortPressure
      rw [Real.exp_log h]
    · exact (le_of_not_gt h).trans (Real.exp_nonneg _)
  have weight : nativeMixedShortΞ β J t A B r≤Real.exp (ε*c)*U := by
    apply xi.trans
    apply (Real.exp_le_exp.mpr up).trans_eq
    rw [Real.exp_add,Real.exp_log u0]
  apply (true_mixed_skeleton_bound H.1 t0 A B r).trans
  change Real.exp (-2*β*(J-t)*c)*nativeMixedShortΞ β J t A B r≤Real.exp (-(2*β*(J-t)-ε)*c)*U
  calc
    _≤Real.exp (-2*β*(J-t)*c)*(Real.exp (ε*c)*U) :=
      mul_le_mul_of_nonneg_left weight (Real.exp_nonneg _)
    _=_ := by rw [←mul_assoc,←Real.exp_add]; congr 2; ring

end
end C183Mixed
