/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183LogLaw.Full

/-! Keep the true long-cut cubic cost instead of relaxing it to an
ordinary exponential. Pair it with literal strict and empty odds. -/

@[expose] public section

namespace C183LogLaw
noncomputable section
open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach in
theorem original_joint_cold_long_wall_cubic {J t K : ℝ} (t0 : 0 ≤ t) (gap : t < J) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 1 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β) :
    ∀ᶠ β : ℝ in atTop,
      screenedWallFactor β J t (Lβ β)<1 ∧
      screenedLongMassMajorant β J t (Lβ β) ⌈β^2⌉₊≤
        2*(Real.exp (4*Real.exp (-((J-t)/2)*β^3))-1) := by
  let g := J-t
  have gp : 0<g := sub_pos.mpr gap
  let c := (max (Real.log 64+1) (Real.log 2))/g
  have ε := (actual_screened_boundary_coefficient_tends_to_zero t0 gap Lβ volume).eventually
    (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [volume,ε,eventually_ge_atTop c,eventually_ge_atTop (max 1 (4*K/g))]
    with β h hε hc hbig
  have hβ : 1≤β := (le_max_left _ _).trans hbig
  let q := screenedWallFactor β J t (Lβ β)
  let R : ℕ := ⌈β^2⌉₊
  have cβ : max (Real.log 64+1) (Real.log 2)≤β*g := (div_le_iff₀ gp).mp hc
  have c1 : Real.log 64+1≤β*g := (le_max_left _ _).trans cβ
  have c2 : Real.log 2≤β*g := (le_max_right _ _).trans cβ
  have q0 : 0≤q := by unfold q screenedWallFactor; positivity
  have qe : q≤Real.exp (-β*g) := by
    unfold q screenedWallFactor screenedLongRate
    rw [←Real.exp_log (show (0:ℝ)<64 by norm_num),←Real.exp_add,Real.exp_le_exp]
    change nativeScreenedBoundaryCoefficient β J t (Lβ β)∈Set.Iio 1 at hε
    change Real.log 64 + -(2*β*g-nativeScreenedBoundaryCoefficient β J t (Lβ β))≤-β*g
    linarith [Set.mem_Iio.mp hε]
  have qh : q≤(1/2:ℝ) := by
    apply qe.trans
    calc
      _≤Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _=1/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
  refine ⟨qh.trans_lt (by norm_num),?_⟩
  have hhL : 0<(Lβ β:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<1) h.1)
  have hb : (Lβ β:ℝ)≤Real.exp (K*β) := by
    have k := Real.exp_le_exp.mpr h.2
    rwa [Real.exp_log hhL] at k
  have hb2 : (Lβ β:ℝ)^2≤Real.exp (2*K*β) := by
    have z := pow_le_pow_left₀ hhL.le hb 2
    rw [←Real.exp_natCast_mul] at z
    simpa only [Nat.cast_ofNat, mul_assoc] using z
  have β0 : 0≤β := by linarith
  have rr : β^2≤(R:ℝ) := Nat.le_ceil _
  have rq : q^R≤Real.exp (-β*g*(R:ℝ)) := by
    have z := pow_le_pow_left₀ q0 qe R
    rw [←Real.exp_natCast_mul] at z
    exact z.trans_eq (congrArg Real.exp (by ring))
  have d0 : 0<1-q := by linarith
  have hkg : 4*K≤β*g := (div_le_iff₀ gp).mp ((le_max_right _ _).trans hbig)
  have rβ : 2*K≤g*(R:ℝ)/2 := by
    have hβ2 : β≤β^2 := by nlinarith [mul_nonneg β0 (sub_nonneg.mpr hβ)]
    have z := mul_le_mul_of_nonneg_right (hβ2.trans rr) gp.le
    linarith
  have inside : (2*(Lβ β:ℝ)^2)*(q^R/(1-q))≤4*Real.exp (-(g/2)*β^3) := by
    have rdiv : q^R/(1-q)≤2*Real.exp (-β*g*(R:ℝ)) := by
      apply (div_le_iff₀ d0).mpr
      have f : 1≤2*(1-q) := by linarith
      calc
        _≤Real.exp (-β*g*(R:ℝ)) := rq
        _≤(2*(1-q))*Real.exp (-β*g*(R:ℝ)) := le_mul_of_one_le_left (Real.exp_nonneg _) f
        _=_ := by ring
    calc
      _≤(2*Real.exp (2*K*β))*(2*Real.exp (-β*g*(R:ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb2 (by norm_num)) rdiv
          (div_nonneg (pow_nonneg q0 _) d0.le) (by positivity)
      _=4*Real.exp (2*K*β-β*g*(R:ℝ)) := by
        rw [show 2*K*β-β*g*(R:ℝ)=2*K*β+(-β*g*(R:ℝ)) by ring,Real.exp_add]
        ring
      _≤_ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
        nlinarith only [mul_le_mul_of_nonneg_left rβ β0,
          mul_le_mul_of_nonneg_left rr (mul_nonneg β0 gp.le)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr inside) 1) (by norm_num)

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach in
/-- The cubic-exponential majorant for the long-sector mass relative to the two empty sectors. -/
def cubicLongError (β J t : ℝ) : ℝ :=
  2*(Real.exp (4*Real.exp (-((J-t)/2)*β^3))-1)

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach in
/-- The sum of the wrong-empty-sector and cubic long-sector error bounds. -/
def cubicPhaseError (β J t : ℝ) : ℝ :=
  phaseWrongError β J t+cubicLongError β J t

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach in
theorem cubic_phase_error_nonneg (β J t : ℝ) : 0≤cubicPhaseError β J t := by
  apply add_nonneg (native_phase_errors_nonnegative β J t).1
  unfold cubicLongError
  have hh : (0:ℝ)≤4*Real.exp (-((J-t)/2)*β^3) := by positivity
  have ee := Real.exp_le_exp.mpr hh
  rw [Real.exp_zero] at ee
  positivity

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach in
theorem joint_fair_cubic_long_mass_control {J t K : ℝ} (t0 : 0 ≤ t) (gap : t < J)
    (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 4 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β) :
    ∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L],L=Lβ β→∀ (r : ⌈β^2⌉₊≤L),
      gridEvent (fun _ : Site L=>fairMark) (fun a=>cubicLongError β J t<
        longMass β J t (curryMarks a) ⌈β^2⌉₊ /
          nativeEmptyTotal β J t (curryMarks a) r)≤4/(L:ℝ)^3 := by
  have v : ∀ᶠ β : ℝ in atTop,1≤Lβ β ∧ Real.log (Lβ β:ℝ)≤K*β :=
    volume.mono (fun _ h=>⟨(by decide : 1≤4).trans h.1,h.2⟩)
  filter_upwards [scalar_polynomial_reserve_is_eventually_small t0 gap 5,volume,
    original_joint_cold_long_wall_cubic t0 gap Lβ v] with β H h control
  intro L inst eq r
  subst L
  refine (included_grid_events ?_).trans
    (actual_fair_long_sector_failure t0 h.1 H r le_rfl control.1)
  intro a z
  exact control.2.trans_lt z

open Classical Finset Filter Topology C183Phase C183Screened C183Local C183Gradient C183Cold in
open C183Dipole C183Color C183Compat C183Exp C183Mixed C183Skeleton C183X C183Reach in
theorem fair_actual_cubic_phase_and_unrestricted_odds_tail {J t K : ℝ}
    (t0 : 0 ≤ t) (gap : t < J) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 4 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β) :
    ∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L],L=Lβ β→∀ (r : ⌈β^2⌉₊≤L)
      (A : ℝ), 0≤A→cubicPhaseError β J t*(1+Real.exp A)≤1/2→
      gridEvent (fun _ : Site L=>fairMark) (fun a=>
        cubicPhaseError β J t<nativeTieProbability β J t (curryMarks a) ∨
        4*cubicPhaseError β J t*(1+Real.exp A)<
          |actualOdds β J t (curryMarks a)-actualEmptyLogOdds β J t (curryMarks a) r|)≤
      4/(L:ℝ)^3+2*Real.exp (-2*A^2/(nativeEmptyFluctuationScale β J t L)^2) := by
  filter_upwards [joint_fair_cubic_long_mass_control t0 gap Lβ volume, volume,
    scalar_polynomial_reserve_is_eventually_small t0 gap 5,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (32/(J-t)^3)] with β h v H b large
  intro L inst eq r A A0 small
  let P (a : Site L→Bool) := cubicLongError β J t<
    longMass β J t (curryMarks a) ⌈β^2⌉₊/nativeEmptyTotal β J t (curryMarks a) r
  let Q (a : Site L→Bool) := A≤|actualEmptyLogOdds β J t (curryMarks a) r|
  have hP : gridEvent (fun _=>fairMark) P≤4/(L:ℝ)^3 := h L eq r
  have hQ : gridEvent (fun _=>fairMark) Q≤_ :=
    actual_fair_empty_log_tail t0 (by simpa only [eq] using v.1) H r le_rfl A0
  refine (included_grid_events (Q:=fun a=>P a∨Q a) ?_).trans
    ((fair_grid_event_union_le P Q).trans (add_le_add hP hQ))
  intro words bad
  by_contra! n
  let a := curryMarks words
  have C : 0<nativeEmptyTotal β J t a r :=
    add_pos (positive_actual_empties t0 a r true) (positive_actual_empties t0 a r false)
  have bn : longMass β J t a ⌈β^2⌉₊≤cubicLongError β J t*nativeEmptyTotal β J t a r :=
    (div_le_iff₀ C).mp (le_of_not_gt n.1)
  have w0 := (native_phase_errors_nonnegative β J t).1
  have o := native_phase_occupancy_transfer t0 w0 a r
    (true_wrong_empty_mass_cubic_bound b t0 gap large a r) bn
  have e := native_strict_log_odds_stable_on_actual_empty_window t0
    (cubic_phase_error_nonneg β J t) a r (le_of_not_ge n.2) small (fun s=>(o.2 s).1)
  exact bad.elim (not_lt_of_ge o.1) (not_lt_of_ge e)

end
end C183LogLaw
