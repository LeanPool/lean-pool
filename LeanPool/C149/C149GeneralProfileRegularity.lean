/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralRateHomogeneity
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! The literal attained H_tau is radially sublinear, has decreasing H_tau/x,
and is 1-Lipschitz on the complete nonnegative input half-line. No concavity
or equality with a scalar-dual envelope is assumed. -/

@[expose] public section
noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder

namespace C149.GeneralProfileRegularity
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
open C149.GeneralProfileAttainment C149.GeneralRateHomogeneity
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Scaling an actual maximizing tuple proves the source radial inequality. -/
theorem profile_scale_lower
    (tau : Matrix H H ℂ) (c alpha beta xi s : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta)
    (hxi : 0 ≤ xi) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    s*profile tau c alpha beta xi ≤ profile tau c alpha beta (s*xi) := by
  obtain ⟨C0,F0,F1,g0,g1,hF,hmax⟩ :=
    exists_profile_maximizer tau c alpha beta xi htau hc hc1 ha hab hxi
  have hscaled := feasible_scale tau C0 alpha beta xi s F0 F1 g0 g1 hF hs hs1
  have hout := output_le_profile tau C0 c alpha beta (s*xi) hc hc1 (ha.trans hab)
    F0 F1 (fun i => s*g0 i) (fun i => s*g1 i) hscaled
  rw [physicalRateOutput_scale C0 (tau-C0) c beta s hc hc1 hs hs1 F0 F1 g0 g1
    hF.gamma0_nonneg hF.gamma1_nonneg hF.gamma0_cap
    (fun i => (hF.gamma1_cap i).trans hab),← hmax] at hout
  exact hout

/-- The exact source inequality H(x) >= (x/y) H(y), including x=0 and x=y. -/
theorem profile_radial_lower
    (tau : Matrix H H ℂ) (c alpha beta x y : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta)
    (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y) :
    (x/y)*profile tau c alpha beta y ≤ profile tau c alpha beta x := by
  have hh := profile_scale_lower tau c alpha beta y (x/y) htau hc hc1 ha hab hy.le
    (div_nonneg hx hy.le) ((div_le_one hy).mpr hxy)
  simpa only [div_mul_cancel₀ _ (ne_of_gt hy)] using hh

/-- H_tau(x)/x is nonincreasing for positive x, with all physical rate caps
and the arbitrary finite helper left unchanged. -/
theorem profile_ratio_antitone
    (tau : Matrix H H ℂ) (c alpha beta : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) :
    AntitoneOn (fun x => profile tau c alpha beta x/x) (Ioi 0) := by
  intro x hx y hy hxy
  have hh := profile_radial_lower tau c alpha beta x y htau hc hc1 ha hab hx.le hy hxy
  apply (div_le_div_iff₀ hy hx).mpr
  have hm := mul_le_mul_of_nonneg_left hh hy.le
  have he : y*(x/y)=x := by rw [mul_comm y,div_mul_cancel₀ _ (ne_of_gt hy)]
  rw [← mul_assoc,he] at hm
  nlinarith only [hm]

/-- The one-sided source Lipschitz bound comes from the radial inequality,
Y<=X, and budget monotonicity, including the endpoint x=y=0. -/
theorem profile_increment_bounds
    (tau : Matrix H H ℂ) (c alpha beta x y : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ profile tau c alpha beta y-profile tau c alpha beta x ∧
      profile tau c alpha beta y-profile tau c alpha beta x ≤ y-x := by
  have hmono := profile_mono_budget tau c alpha beta x y htau hc hc1 ha (ha.trans hab) hx hxy
  refine ⟨sub_nonneg.mpr hmono,?_⟩
  by_cases hy : y=0
  · have hx0 : x=0 := le_antisymm (by simpa [hy] using hxy) hx
    simp [hy,hx0]
  · have hypos : 0 < y := lt_of_le_of_ne (hx.trans hxy) (Ne.symm hy)
    have hh := profile_radial_lower tau c alpha beta x y htau hc hc1 ha hab hx hypos hxy
    have hb := profile_le_budget tau c alpha beta y htau hc hc1 ha (ha.trans hab) hab hypos.le
    have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-x/y by
      have := (div_le_one hypos).mpr hxy; linarith)
    have he : (x/y)*y=x := div_mul_cancel₀ _ hy
    nlinarith

/-- The actual H_tau is 1-Lipschitz on every nonnegative input. -/
theorem profile_lipschitzOn
    (tau : Matrix H H ℂ) (c alpha beta : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) :
    LipschitzOnWith 1 (profile tau c alpha beta) (Ici 0) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · have hh := profile_increment_bounds tau c alpha beta x y htau hc hc1 ha hab hx hxy
    rw [abs_of_nonpos (by linarith : profile tau c alpha beta x-profile tau c alpha beta y ≤ 0),
      abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith [hh.2]
  · have hh := profile_increment_bounds tau c alpha beta y x htau hc hc1 ha hab hy hyx
    rw [abs_of_nonneg hh.1,abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hh.2

/-- Continuity on the closed input half-line, derived from the literal
profile rather than included as an optimization hypothesis. -/
theorem profile_continuousOn
    (tau : Matrix H H ℂ) (c alpha beta : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) :
    ContinuousOn (profile tau c alpha beta) (Ici 0) :=
  (profile_lipschitzOn tau c alpha beta htau hc hc1 ha hab).continuousOn

end C149.GeneralProfileRegularity
