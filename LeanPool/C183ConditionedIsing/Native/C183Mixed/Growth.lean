/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Mixed.Sectors

/-! In the original joint cold and growing torus range L with log L=O(β),
the genuine long-wall aggregate vanishes at R=ceil(β²). This does not
identify the two empty-sector odds or assert arbitrary activation width. -/

@[expose] public section

namespace C183Mixed
noncomputable section

open Classical Finset Filter Topology C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
/-- The explicit bound for the long-sector mass divided by the total mass of the two empty
sectors. -/
def screenedLongMassMajorant (β J t : ℝ) (L R : ℕ) : ℝ :=
  2*(Real.exp ((2*(L:ℝ)^2)*((screenedWallFactor β J t L)^R/
    (1-screenedWallFactor β J t L)))-1)

open Classical Finset Filter Topology C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem actual_fair_long_sector_failure {L : ℕ} [NeZero L] {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (qh : screenedWallFactor β J t L < 1) :
    gridEvent (fun _ : Site L=>fairMark) (fun a=>screenedLongMassMajorant β J t L R <
      longMass β J t (curryMarks a) R /
        (emptyMass β J t (curryMarks a) r true+emptyMass β J t (curryMarks a) r false))≤
          4/(L:ℝ)^3 := by
  refine (included_grid_events ?_).trans
    (actual_fair_native_simultaneous_cut_exception t0 L4 H r poly)
  intro a fail
  by_contra! no
  exact (not_lt_of_ge (actual_screened_nonempty_backgrounds_ratio t0 L4 H r poly a no qh)) fail

open Classical Finset Filter Topology C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem actual_screened_boundary_coefficient_tends_to_zero {J t K : ℝ}
    (t0 : 0 ≤ t) (gap : t < J) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 1 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β) :
    Tendsto (fun β : ℝ=>nativeScreenedBoundaryCoefficient β J t (Lβ β)) atTop (𝓝 0) := by
  let E := 8*J-4*t
  let C := (2*tailSiteConstant*Real.exp 2)*(2/(1-Real.exp (-(1/28:ℝ))))^2
  have Ep : 0<E := by unfold E; linarith
  have cov : Tendsto (fun β : ℝ=>E*β) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos Ep).mpr tendsto_id
  have ev := Real.tendsto_exp_neg_atTop_nhds_zero.comp cov
  have bulk : Tendsto (fun β : ℝ=>nativeBoundaryBulk β J t) atTop (𝓝 0) := by
    have hh : Tendsto (fun β : ℝ=>C*Real.exp (-(E*β))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ev
    apply hh.congr
    intro β
    unfold nativeBoundaryBulk nativeMixedBoundaryAmplitude nativeLocalActivation C E
    ring_nf
  simpa [nativeScreenedBoundaryCoefficient] using
    bulk.add (native_screen_threshold_tends_to_zero_on_original_growth t0 gap Lβ volume)

open Classical Finset Filter Topology C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem original_joint_cold_long_wall_majorant {J t K : ℝ} (t0 : 0 ≤ t) (gap : t < J) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 1 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β) :
    ∀ᶠ β : ℝ in atTop,
      screenedWallFactor β J t (Lβ β)<1 ∧
      screenedLongMassMajorant β J t (Lβ β) ⌈β^2⌉₊≤
        2*(Real.exp (4*Real.exp (-β))-1) := by
  let g := J-t
  have gp : 0<g := sub_pos.mpr gap
  let c := (max (Real.log 64+1) (max (Real.log 2) (2*K+1)))/g
  have ε := (actual_screened_boundary_coefficient_tends_to_zero t0 gap Lβ volume).eventually
    (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [volume,ε,eventually_ge_atTop c,eventually_ge_atTop (1:ℝ)] with β h hε hc hβ
  let q := screenedWallFactor β J t (Lβ β)
  let R : ℕ := ⌈β^2⌉₊
  have cβ : max (Real.log 64+1) (max (Real.log 2) (2*K+1))≤β*g := (div_le_iff₀ gp).mp hc
  have c1 : Real.log 64+1≤β*g := (le_max_left _ _).trans cβ
  have c2 : Real.log 2≤β*g := ((le_max_left _ _).trans (le_max_right _ _)).trans cβ
  have c3 : 2*K+1≤β*g := ((le_max_right _ _).trans (le_max_right _ _)).trans cβ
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
  have rβ : 2*K+1≤g*(R:ℝ) := by
    have hβ2 : β≤β^2 := by nlinarith [mul_nonneg β0 (sub_nonneg.mpr hβ)]
    have z := mul_le_mul_of_nonneg_left (hβ2.trans rr) gp.le
    linarith
  have inside : (2*(Lβ β:ℝ)^2)*(q^R/(1-q))≤4*Real.exp (-β) := by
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
        nlinarith only [mul_le_mul_of_nonneg_left rβ β0]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr inside) 1) (by norm_num)

open Classical Finset Filter Topology C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem direct_long_mass_vanishing_control :
    Tendsto (fun β : ℝ=>2*(Real.exp (4*Real.exp (-β))-1)) atTop (𝓝 0) := by
  have h : Tendsto (fun β : ℝ=>4*Real.exp (-β)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
  have e : Tendsto (fun β : ℝ=>Real.exp (4*Real.exp (-β))) atTop (𝓝 1) := by
    simpa only [Real.exp_zero] using h.rexp
  have subOne : Tendsto (fun β : ℝ=>Real.exp (4*Real.exp (-β))-1) atTop (𝓝 0) := by
    simpa using e.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1:ℝ)) atTop (𝓝 1))
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(2:ℝ)) atTop (𝓝 2)).mul subOne

open Classical Finset Filter Topology C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Exp C183Screened C183Gradient in
theorem joint_original_fair_long_mass_control {J t K : ℝ} (t0 : 0 ≤ t) (gap : t < J)
    (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 4 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β) :
    ∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L],L=Lβ β→∀ (r : ⌈β^2⌉₊≤L),
      gridEvent (fun _ : Site L=>fairMark) (fun a=>2*(Real.exp (4*Real.exp (-β))-1)<
        longMass β J t (curryMarks a) ⌈β^2⌉₊ /
          (emptyMass β J t (curryMarks a) r true+emptyMass β J t (curryMarks a) r false))≤
            4/(L:ℝ)^3 := by
  have v : ∀ᶠ β : ℝ in atTop,1≤Lβ β ∧ Real.log (Lβ β:ℝ)≤K*β :=
    volume.mono (fun _ h=>⟨(by decide : 1≤4).trans h.1,h.2⟩)
  filter_upwards [scalar_polynomial_reserve_is_eventually_small t0 gap 5,volume,
    original_joint_cold_long_wall_majorant t0 gap Lβ v] with β H h control
  intro L inst eq r
  subst L
  refine (included_grid_events ?_).trans
    (actual_fair_long_sector_failure t0 h.1 H r le_rfl control.1)
  intro a z
  exact control.2.trans_lt z

end
end C183Mixed
