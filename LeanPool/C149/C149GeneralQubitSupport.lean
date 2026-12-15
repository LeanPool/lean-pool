/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitLateDerivatives

/-! Genuine maximizers of the printed general support function. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
open C149.ScalarSupportMax Filter
open scoped Topology
variable (P : C149.GeneralQubitScalar.Params)
/-- The maximum of the scalar supporting-line objective over admissible angles at multiplier
`lambda`. -/
def S (lambda : ℝ) : ℝ :=
  supportMax P.p P.q P.c P.alpha P.beta lambda P.hp P.hq P.hpq P.hc P.hc1
/-- The qubit payoff at `z` minus `lambda` times the capacity at `z`. -/
def obj (lambda z : ℝ) : ℝ := P.Y z-lambda*P.Cap z
/-- The derivative of the supporting-line objective on `d < z`, computed as `yp z - lambda * cp
z`. -/
def objp (lambda z : ℝ) : ℝ := P.yp z-lambda*P.cp z
lemma hasDerivAt_obj (lambda z : ℝ) (hz : P.d < z) :
    HasDerivAt (P.obj lambda) (P.objp lambda z) z :=
  (P.hasDerivAt_Y z hz).sub ((P.hasStrictDerivAt_Cap z hz).hasDerivAt.const_mul lambda)
lemma hasDerivAt_objp (lambda z : ℝ) (hz : P.d < z) :
    HasDerivAt (P.objp lambda)
      (P.alpha*P.wpp z+(P.beta-P.alpha)*(P.a-lambda)*P.mpp z) z := by
  have h := (((P.hasDerivAt_wp z (le_of_lt (lt_trans P.d_pos hz))).const_mul P.alpha).add
    ((P.hasDerivAt_mp z hz).const_mul ((P.beta-P.alpha)*P.a))).sub
    ((P.hasDerivAt_cp z hz).const_mul lambda)
  convert h using 1
  · rfl
  · dsimp only [cpp]; ring
lemma hasDerivAt_deriv_obj (lambda z : ℝ) (hz : P.d < z) :
    HasDerivAt (deriv (P.obj lambda))
      (P.alpha*P.wpp z+(P.beta-P.alpha)*(P.a-lambda)*P.mpp z) z := by
  have hEq : deriv (P.obj lambda) =ᶠ[𝓝 z] P.objp lambda := by
    filter_upwards [Ioi_mem_nhds hz] with u hu
    exact (P.hasDerivAt_obj lambda u hu).deriv
  exact (P.hasDerivAt_objp lambda z hz).congr_of_eventuallyEq hEq
lemma continuousOn_obj (lambda : ℝ) : ContinuousOn (P.obj lambda) (Set.Icc P.d 1) := by
  have hw : ContinuousOn P.w (Set.Icc P.d 1) := by
    intro z hz
    exact (P.hasDerivAt_w z (le_trans P.d_pos.le hz.1)).continuousAt.continuousWithinAt
  have hm : Continuous P.m := by unfold m C149.OnePlaneScalar.mPlus; fun_prop
  have hY : ContinuousOn P.Y (Set.Icc P.d 1) := by
    have he : P.Y=(fun z => P.alpha*P.w z+(P.beta-P.alpha)*P.a*P.m z) := by
      funext z; dsimp [Y,outputValue,w,B,a,m]; ring
    rw [he]; fun_prop
  exact hY.sub (P.Cap_continuous.continuousOn.const_mul lambda)
lemma strictConcaveOn_obj (hc : 0 < P.c) (lambda : ℝ) (hl : lambda ≤ P.a) :
    StrictConcaveOn ℝ (Set.Icc P.d 1) (P.obj lambda) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (P.continuousOn_obj lambda)
  intro z hz
  rw [interior_Icc] at hz
  change deriv (deriv (P.obj lambda)) z<0
  rw [(P.hasDerivAt_deriv_obj lambda z hz.1).deriv]
  exact add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg P.ha (P.wpp_neg hc z (le_of_lt (lt_trans P.d_pos hz.1))))
    (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr P.hab) (sub_nonneg.mpr hl)) (P.mpp_neg z hz.1).le)
lemma stationary_obj_slope (z : ℝ) (hz : P.d < z) :
    HasDerivAt (P.obj (P.slope z)) 0 z := by
  have he : P.objp (P.slope z) z=0 := by rw [objp,←P.yp_eq_slope_mul z hz]; ring
  simpa only [he] using P.hasDerivAt_obj (P.slope z) z hz
lemma obj_slope_strict_max (hc : 0 < P.c) (z u : ℝ) (hz : P.zs < z)
    (hz1 : z ≤ 1) (hu : u ∈ Set.Icc P.d 1) (hne : u ≠ z) :
    P.obj (P.slope z) u<P.obj (P.slope z) z := by
  have hzd := lt_of_le_of_lt P.zs_mem.1 hz
  have hconc := P.strictConcaveOn_obj hc (P.slope z) (P.slope_bounds hc z hz).2.le
  have hstat := P.stationary_obj_slope z hzd
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := hconc.lt_slope_of_hasDerivAt hu ⟨hzd.le,hz1⟩ h hstat
    rw [slope_def_field] at hs
    have hn : 0<z-u := sub_pos.mpr h
    have ht := (lt_div_iff₀ hn).1 hs
    linarith
  · have hs := hconc.slope_lt_of_hasDerivAt ⟨hzd.le,hz1⟩ hu h hstat
    rw [slope_def_field] at hs
    have hn : 0<u-z := sub_pos.mpr h
    have ht := (div_lt_iff₀ hn).1 hs
    linarith
lemma S_slope (hc : 0 < P.c) (z : ℝ) (hz : P.zs < z) (hz1 : z ≤ 1) :
    P.S (P.slope z)=P.Y z-P.slope z*P.Cap z := by
  have hm := maximizer_mem_interval P.p P.q P.c P.alpha P.beta (P.slope z)
    P.hp P.hq P.hpq P.hc P.hc1
  have hmax := objective_le_supportMax P.p P.q P.c P.alpha P.beta (P.slope z)
    P.hp P.hq P.hpq P.hc P.hc1 z ⟨le_trans P.zs_mem.1 hz.le,hz1⟩
  apply le_antisymm
  · change P.obj (P.slope z) (maximizer P.p P.q P.c P.alpha P.beta (P.slope z)
      P.hp P.hq P.hpq P.hc P.hc1)≤P.obj (P.slope z) z
    by_cases he : maximizer P.p P.q P.c P.alpha P.beta (P.slope z)
      P.hp P.hq P.hpq P.hc P.hc1=z
    · rw [he]
    · exact (P.obj_slope_strict_max hc z _ hz hz1 hm he).le
  · exact hmax
lemma S_deriv_H (hc : 0 < P.c) (x : ℝ) (hx : x ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1)) :
    P.S (deriv P.H x)=P.H x-deriv P.H x*x := by
  obtain ⟨z,hz,he⟩ := P.exists_late_angle x hx
  rw [←he,P.deriv_H_capacity z hz.1 hz.2,P.S_slope hc z hz.1 hz.2.le,
    P.H_curved_at_capacity z ⟨hz.1.le,hz.2.le⟩,P.Y_eq]
lemma S_zero : P.S 0=P.a*P.Cap 1 := by
  have hm := maximizer_mem_interval P.p P.q P.c P.alpha P.beta 0
    P.hp P.hq P.hpq P.hc P.hc1
  have hmax := objective_le_supportMax P.p P.q P.c P.alpha P.beta 0
    P.hp P.hq P.hpq P.hc P.hc1 1 ⟨P.d_le_one,le_rfl⟩
  have hY := P.Y_mono hm.1 P.d_le_one hm.2
  apply le_antisymm
  · change P.Y _-0*P.Cap _≤_
    simpa only [zero_mul,sub_zero,P.Y_one] using hY
  · change P.Y 1-0*P.Cap 1≤P.S 0 at hmax
    simpa only [zero_mul,sub_zero,P.Y_one] using hmax

end C149.GeneralQubitScalar.Params
