/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183BiasLong.Pressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive actual nonempty long-wall mass, compared to the sum of the
two actual physical empty sectors, under the same common biased law. -/

@[expose] public section

noncomputable section
open Finset Filter Topology unitInterval
namespace C183BiasLong
variable {L : ℕ} [NeZero L]

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp in
private theorem mass_of_long_background {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t)
    {R : ℕ} (r : R ≤ L) (a s : Site L → Bool)
    (good : |nativeMixedPhaseDelta β J t r a s| ≤
      nativeScreenedBoundaryCoefficient β J t L * ((cutBonds (curryMarks s)).card : ℝ)) :
    nativeSkeletonMass β J t (curryMarks a) (curryMarks s) r≤
      Real.exp (-(screenedLongRate β J t L)*((cutBonds (curryMarks s)).card:ℝ))*
      (emptyMass β J t (curryMarks a) r true+emptyMass β J t (curryMarks a) r false) := by
  let A := curryMarks a
  let B := curryMarks s
  let d := ((cutBonds B).card:ℝ)
  let U := emptyMass β J t A r true+emptyMass β J t A r false
  let ε := nativeScreenedBoundaryCoefficient β J t L
  have U0 : 0<U := by
    have hp := empty_has_ground (β:=β) (J:=J) t0 A r true
    have hm := empty_has_ground (β:=β) (J:=J) t0 A r false
    change 0<emptyMass β J t A r true+emptyMass β J t A r false
    linarith
  have Hup : shortPressure β J t A B r≤ε*d+Real.log U := by
    have h := (le_abs_self _).trans good
    change shortPressure β J t A B r-nativeAreaInterpolation β J t r a s≤ε*d at h
    have he := native_area_interpolation_below_two_empty_log t0 (β:=β) (J:=J) r a s
    change nativeAreaInterpolation β J t r a s≤Real.log U at he
    linarith
  have e : nativeMixedShortΞ β J t A B r≤Real.exp (shortPressure β J t A B r) := by
    by_cases h : 0<nativeMixedShortΞ β J t A B r
    · unfold shortPressure
      rw [Real.exp_log h]
    · exact (le_of_not_gt h).trans (Real.exp_nonneg _)
  have Ξ : nativeMixedShortΞ β J t A B r≤Real.exp (ε*d)*U := by
    apply (e.trans (Real.exp_le_exp.mpr Hup)).trans_eq
    rw [Real.exp_add,Real.exp_log U0]
  apply (true_mixed_skeleton_bound β0 t0 A B r).trans
  change Real.exp (-2*β*(J-t)*d)*nativeMixedShortΞ β J t A B r≤
    Real.exp (-(2*β*(J-t)-ε)*d)*U
  calc
    _≤Real.exp (-2*β*(J-t)*d)*(Real.exp (ε*d)*U) :=
      mul_le_mul_of_nonneg_left Ξ (Real.exp_nonneg _)
    _=_ := by rw [←mul_assoc,←Real.exp_add]; congr 2; ring

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp in
/-- Same finite torus, Gibbs weights, long-cut cutoff, and empty-sector
denominator as the original cold lineage. The conclusion is uniform in
the common Bernoulli parameter, not a fair-complement argument. -/
theorem actual_common_bias_long_wall_mass {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (qh : screenedWallFactor β J t L < 1) (p : I) :
    gridEvent (fun _=>p) (fun a=>screenedLongMassMajorant β J t L R <
      longMass β J t (curryMarks a) R /
        (emptyMass β J t (curryMarks a) r true+emptyMass β J t (curryMarks a) r false))≤
          4/(L:ℝ)^3 := by
  refine (included_grid_events ?_).trans (actual_common_bias_mixed_area_exception t0 L4 H r poly p)
  intro a fail
  by_contra! good
  let A := curryMarks a
  let U := emptyMass β J t A r true+emptyMass β J t A r false
  let F := nonemptyNativeLongBackgrounds R L
  let k := screenedLongRate β J t L
  let q := screenedWallFactor β J t L
  have hp := empty_has_ground (β:=β) (J:=J) t0 A r true
  have hm := empty_has_ground (β:=β) (J:=J) t0 A r false
  have U0 : 0<U := by dsimp [U]; linarith
  apply (not_lt_of_ge ?_) fail
  change longMass β J t A R/U≤2*(Real.exp ((2*(L:ℝ)^2)*(q^R/(1-q)))-1)
  apply (div_le_iff₀ U0).mpr
  rw [actual_long_mass_groups_native_backgrounds β J t A r]
  have ind (B : Mark L) (hB : B∈F) :
      nativeSkeletonMass β J t A B r≤Real.exp (-k*((cutBonds B).card:ℝ))*U := by
    let s : Site L→Bool := fun x=>B x.1 x.2
    exact mass_of_long_background H.1 t0 r a s (good s (mem_filter.mp hB).2.1)
  calc
    _≤∑ B∈F,Real.exp (-k*((cutBonds B).card:ℝ))*U := sum_le_sum ind
    _=(∑ B∈F,Real.exp (-k*((cutBonds B).card:ℝ)))*U := by rw [sum_mul]
    _≤_ := by
      apply mul_le_mul_of_nonneg_right _ U0.le
      apply (native_nonempty_long_codes_sum L4 R k).trans
      apply mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr _) 1) (by norm_num)
      exact genuine_long_contour_activity_sum R qh

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp in
private theorem cold_cubic_majorant {J t K : ℝ} (t0 : 0 ≤ t) (gap : t < J) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 1 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β) :
    ∀ᶠ β : ℝ in atTop,
      screenedWallFactor β J t (Lβ β)<1 ∧
      screenedLongMassMajorant β J t (Lβ β) ⌈β^2⌉₊≤
        2*(Real.exp (4*Real.exp (-((J-t)/2)*β^3))-1) := by
  let g := J-t
  have gp : 0<g := sub_pos.mpr gap
  let A := max (Real.log 64+1) (max (Real.log 2) (4*K))
  have small := (actual_screened_boundary_coefficient_tends_to_zero t0 gap Lβ volume).eventually
    (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [volume,small,eventually_ge_atTop (A/g),eventually_ge_atTop (1:ℝ)] with β v ε av b
  have ag : A≤β*g := (div_le_iff₀ gp).mp av
  have a1 : Real.log 64+1≤β*g := (le_max_left _ _).trans ag
  have a2 : Real.log 2≤β*g := ((le_max_left _ _).trans (le_max_right _ _)).trans ag
  have a3 : 4*K≤β*g := ((le_max_right _ _).trans (le_max_right _ _)).trans ag
  let L := Lβ β
  let R : ℕ := ⌈β^2⌉₊
  let q := screenedWallFactor β J t L
  have q0 : 0≤q := by unfold q screenedWallFactor; positivity
  have qq : q≤Real.exp (-β*g) := by
    unfold q screenedWallFactor screenedLongRate
    rw [←Real.exp_log (show (0:ℝ)<64 by norm_num),←Real.exp_add,Real.exp_le_exp]
    change nativeScreenedBoundaryCoefficient β J t (Lβ β)∈Set.Iio 1 at ε
    change Real.log 64+ -(2*β*g-nativeScreenedBoundaryCoefficient β J t (Lβ β))≤-β*g
    linarith [Set.mem_Iio.mp ε]
  have half : q≤(1/2:ℝ) := qq.trans (calc
    _≤Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _=1/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num)
  refine ⟨half.trans_lt (by norm_num),?_⟩
  have Lpos : 0<(L:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<1) v.1)
  have LL : (L:ℝ)≤Real.exp (K*β) := by
    have hv := Real.exp_le_exp.mpr v.2
    rwa [Real.exp_log Lpos] at hv
  have LL2 : (L:ℝ)^2≤Real.exp (2*K*β) := by
    have hv := pow_le_pow_left₀ Lpos.le LL 2
    rw [←Real.exp_natCast_mul] at hv
    exact hv.trans_eq (congrArg Real.exp (by ring))
  have qR : q^R≤Real.exp (-β*g*(R:ℝ)) := by
    have hv := pow_le_pow_left₀ q0 qq R
    rw [←Real.exp_natCast_mul] at hv
    exact hv.trans_eq (congrArg Real.exp (by ring))
  have qdiv : q^R/(1-q)≤2*Real.exp (-β*g*(R:ℝ)) := by
    apply (div_le_iff₀ (show 0<1-q by linarith)).mpr
    calc
      _≤Real.exp (-β*g*(R:ℝ)) := qR
      _≤(2*(1-q))*Real.exp (-β*g*(R:ℝ)) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith)
      _=_ := by ring
  have b0 : 0≤β := by linarith
  have b2 : β≤β^2 := by nlinarith [mul_nonneg b0 (sub_nonneg.mpr b)]
  have ceil : β^2≤(R:ℝ) := Nat.le_ceil _
  have x1 := mul_le_mul_of_nonneg_right a3 b0
  have x2 := mul_le_mul_of_nonneg_right b2 (mul_nonneg b0 gp.le)
  have x3 := mul_le_mul_of_nonneg_right ceil (mul_nonneg b0 gp.le)
  have bound :
      (2*(L:ℝ)^2)*(q^R/(1-q))≤4*Real.exp (-(g/2)*β^3) := by
    calc
      _≤(2*Real.exp (2*K*β))*(2*Real.exp (-β*g*(R:ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left LL2 (by norm_num)) qdiv
          (div_nonneg (pow_nonneg q0 _) (by linarith)) (by positivity)
      _=4*Real.exp (2*K*β + (-β*g*(R:ℝ))) := by rw [Real.exp_add]; ring
      _≤_ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
        nlinarith only [x1,x2,x3]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr bound) 1) (by norm_num)

open scoped Classical in
open C183Dipole C183Cold C183Walls C183Skeleton C183Compat C183Color C183Gradient in
open C183Screened C183Mixed C183Local C183Reach C183Exp in
/-- Original cold increasing-volume window with the cubic exponent in the
native long wall cutoff. A common bias can differ with size and temperature.
The numerator is the full long-sector mass and the denominator the two
literal short-empty Gibbs masses. -/
theorem joint_cold_common_bias_actual_long_wall_mass {J t K : ℝ}
    (t0 : 0 ≤ t) (gap : t < J) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 4 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β) :
    ∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L],L=Lβ β→∀ (r : ⌈β^2⌉₊≤L) (p : I),
      gridEvent (fun _ : Site L=>p) (fun a=>2*(Real.exp (4*Real.exp (-((J-t)/2)*β^3))-1)<
        longMass β J t (curryMarks a) ⌈β^2⌉₊ /
          (emptyMass β J t (curryMarks a) r true+emptyMass β J t (curryMarks a) r false))≤
            4/(L:ℝ)^3 := by
  have v : ∀ᶠ β : ℝ in atTop,1≤Lβ β ∧ Real.log (Lβ β:ℝ)≤K*β :=
    volume.mono (fun _ h=>⟨(by decide : 1≤4).trans h.1,h.2⟩)
  filter_upwards [scalar_polynomial_reserve_is_eventually_small t0 gap 5,volume,
    cold_cubic_majorant t0 gap Lβ v] with β H h control
  intro L inst eq r p
  subst L
  refine (included_grid_events ?_).trans
    (actual_common_bias_long_wall_mass t0 h.1 H r le_rfl control.1 p)
  intro a z
  exact control.2.trans_lt z

end C183BiasLong
