/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.SoundBase
public import LeanPool.Kepler.Nli.Engines.OxCompact.Y4MonoBase

/-!
# Geom Sound

Kepler.Nli.Engines.AnalyticBase56.GeomSound — Shared `OxCompact` Constant Bounds,
`dXPartY` / `deltaXY` Calculus Helpers, `solY_222222_eq_sol0`, and `dihYPerm` Dihedral Bridge.

Reused by `AnalyticLpSoundBase`, `AnalyticLpSoundGeom`, `AnalyticLpSound`,
`Analytic56SoundBase`, `Analytic56Sound`, `Gamma3fAnalytic56Sound`, and `M2DAnalytic56Sound`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.AnalyticBase56

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 gchi0R gchi1R deltaXY dXPartY dihYPerm
  dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2
  dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5
  pi_bounds_real mm1_bounds_real mm2_bounds_real sol0_bounds_real)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound
open Filter
open scoped Topology BigOperators


/-! ## 1. Shared Verified `2^56` `SI` Constant Enclosures -/

theorem siPi2_mem : siMem siPi2 (Real.pi / 2) := by
  obtain ⟨h1, h2⟩ := pi_bounds_real; push_cast at h1 h2
  exact ⟨by norm_num [siPi2, halfPiLo56, pSNat56]; linarith,
         by norm_num [siPi2, halfPiHi56, pSNat56]; linarith⟩

theorem siPi4_mem : siMem siPi4 (Real.pi / 4) := by
  obtain ⟨h1, h2⟩ := pi_bounds_real; push_cast at h1 h2
  exact ⟨by norm_num [siPi4, qtrPiLo56, pSNat56]; linarith,
         by norm_num [siPi4, qtrPiHi56, pSNat56]; linarith⟩

theorem si8Mm1_mem : siMem si8Mm1 (8 * mm1) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real
  exact ⟨by norm_num [si8Mm1, pSNat56]; linarith, by norm_num [si8Mm1, pSNat56]; linarith⟩

theorem si4Mm1Pi_mem : siMem si4Mm1Pi (4 * mm1 / Real.pi) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real; obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2; have hpi := Real.pi_pos
  exact ⟨by rw [le_div_iff₀ hpi]; norm_num [si4Mm1Pi, pSNat56]; nlinarith,
         by rw [div_le_iff₀ hpi]; norm_num [si4Mm1Pi, pSNat56]; nlinarith⟩

theorem mm2_div_pi_bounds :
    (127072521 / 5000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ mm2 / Real.pi ∧
    mm2 / Real.pi ≤ (254145093 / 10000000000 : ℝ) / (157079632679489661923 / 50000000000000000000)
      := by
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real; obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2; have hpi := Real.pi_pos
  exact ⟨by rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith,
         by rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith⟩

theorem siGchi0_mem : siMem siGchi0 gchi0R := by
  obtain ⟨hm1a, hm1b⟩ := mm1_bounds_real; obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2; have hpi := Real.pi_pos
  obtain ⟨hm2pa, hm2pb⟩ := mm2_div_pi_bounds
  have h4a : 4 * (2024161663 / 2000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ 4
    * mm1 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have h4b : 4 * mm1 / Real.pi ≤ 4 * (5060404461 / 5000000000 : ℝ) / (157079632679489661923 /
    50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  unfold siMem gchi0R
  exact ⟨by norm_num [siGchi0, pSNat56] at h4a hm2pb ⊢; linarith,
         by norm_num [siGchi0, pSNat56] at h4b hm2pa ⊢; linarith⟩

theorem siGchi1_mem : siMem siGchi1 gchi1R := by
  obtain ⟨hm2pa, hm2pb⟩ := mm2_div_pi_bounds
  unfold siMem gchi1R
  exact ⟨by norm_num [siGchi1, pSNat56] at hm2pa ⊢; linarith,
         by norm_num [siGchi1, pSNat56] at hm2pb ⊢; linarith⟩

theorem siSol0_mem : siMem siSol0 sol0 := by
  obtain ⟨hm1, hm2⟩ := sol0_bounds_real; push_cast at hm1 hm2
  exact ⟨by norm_num [siSol0, pSNat56]; linarith, by norm_num [siSol0, pSNat56]; linarith⟩

/-! ## 2. Exact `solY 2 2 2 2 2 2 = sol0`, `siRhoSlope_mem`, Regularity, & `dihYPerm` Bridge -/

theorem solY_222222_eq_sol0 : solY 2 2 2 2 2 2 = sol0 := by
  have hdx : (deltaX 4 4 4 4 4 4 : ℝ) = 128 := by norm_num [deltaX]
  have hdx4 : (deltaX4 4 4 4 4 4 4 : ℝ) = 16 := by norm_num [deltaX4]
  have hd : dihY 2 2 2 2 2 2 = Real.pi / 2 + atn2 (Real.sqrt 2048) (-16) := by
    simp only [dihY, dihXf]; norm_num [hdx, hdx4]
  have hsqrt2 : Real.sqrt (2048 : ℝ) = 32 * Real.sqrt 2 := by
    rw [show (2048 : ℝ) = 1024 * 2 by norm_num, Real.sqrt_mul (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sin (Real.arctan (1 / (2 * Real.sqrt 2))) = 1 / 3 := by
    rw [Real.sin_arctan]
    have hden : (1 : ℝ) + (1 / (2 * Real.sqrt 2)) ^ 2 = 9 / 8 := by
      rw [one_div_pow, mul_pow, hsq2]; norm_num
    have hr8 : Real.sqrt (9 / 8) = 3 / (2 * Real.sqrt 2) := by
      rw [show (9 / 8 : ℝ) = (3 / (2 * Real.sqrt 2)) ^ 2 by rw [div_pow, mul_pow, hsq2]; norm_num,
          Real.sqrt_sq (by positivity)]
    rw [hden, hr8]; field_simp
  have hθ : Real.arcsin (1 / 3) = Real.arctan (1 / (2 * Real.sqrt 2)) := by
    rw [← hs]; obtain ⟨hm1, hm2⟩ := Real.arctan_mem_Ioo (1 / (2 * Real.sqrt 2))
    exact Real.arcsin_sin' ⟨le_of_lt hm1, le_of_lt hm2⟩
  have hv : atn2 (32 * Real.sqrt 2) (-16) = -(Real.arcsin (1 / 3)) := by
    have h1s : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (x := (1 : ℝ)) (by norm_num)).mpr (by
      norm_num)
    have hbr : |(-16 : ℝ)| < 32 * Real.sqrt 2 := by
      rw [abs_of_neg (by norm_num : (-16 : ℝ) < 0), neg_neg]; linarith
    have hconv : (-16 : ℝ) / (32 * Real.sqrt 2) = -(1 / (2 * Real.sqrt 2)) := by field_simp; ring
    simp only [atn2, hbr, ite_true, hconv, Real.arctan_neg, ← hθ]
  have hd222 : dihY 2 2 2 2 2 2 = Real.arccos (1 / 3) := by
    rw [hd, hsqrt2, hv, Real.arccos_eq_pi_div_two_sub_arcsin (1 / 3)]; ring
  change dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 - Real.pi = sol0
  rw [hd222]; unfold sol0; ring

theorem siRhoSlope_mem : siMem siRhoSlope ((25 / 13 : ℝ) * const1) := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  obtain ⟨hs1, hs2⟩ := sol0_bounds_real
  push_cast at hp1 hp2 hs1 hs2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hc : const1 = sol0 / Real.pi := by unfold const1; rw [solY_222222_eq_sol0]
  rw [hc, show (25 / 13 : ℝ) * (sol0 / Real.pi) = 25 * sol0 / (13 * Real.pi) by ring]
  exact ⟨by rw [le_div_iff₀ (by positivity)]; norm_num [siRhoSlope, pSNat56]; nlinarith,
         by rw [div_le_iff₀ (by positivity)]; norm_num [siRhoSlope, pSNat56]; nlinarith⟩

theorem contDiff_dXPartY (m : Nat) : ContDiff ℝ 2 (dXPartY m) := by
  have h := contDiff_sq6
  match m with
  | 0 => change ContDiff ℝ 2 (fun x => g4dDX1 _ _ _ _ _ _); unfold g4dDX1; fun_prop
  | 1 => change ContDiff ℝ 2 (fun x => g4dDX2 _ _ _ _ _ _); unfold g4dDX2; fun_prop
  | 2 => change ContDiff ℝ 2 (fun x => g4dDX3 _ _ _ _ _ _); unfold g4dDX3; fun_prop
  | 3 => change ContDiff ℝ 2 (fun x => deltaX4 _ _ _ _ _ _); unfold deltaX4; fun_prop
  | 4 => change ContDiff ℝ 2 (fun x => deltaX5 _ _ _ _ _ _); unfold deltaX5; fun_prop
  | _ + 5 => change ContDiff ℝ 2 (fun x => g4dDX6 _ _ _ _ _ _); unfold g4dDX6; fun_prop

theorem contDiff_deltaXY : ContDiff ℝ 2 deltaXY := by
  unfold deltaXY deltaX; fun_prop

theorem dihYPerm_eq_atn (k : Fin 6) {x : Fin 6 → ℝ}
    (hpos : 0 < x k) (hdel : 0 < deltaXY x) :
    dihYPerm k.val x =
      Real.pi / 2 + Real.arctan
        (-(dXPartY (match k.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2) x) *
        ((Real.sqrt (deltaXY x) + Real.sqrt (deltaXY x)) * x k)⁻¹) := by
  have finish : ∀ {y1 y2 y3 y4 y5 y6 : ℝ},
      0 < y1 → deltaXY x = deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) →
      dihY y1 y2 y3 y4 y5 y6 =
        Real.pi / 2 + Real.arctan (-(deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) *
          ((Real.sqrt (deltaXY x) + Real.sqrt (deltaXY x)) * y1)⁻¹) := by
    intro y1 y2 y3 y4 y5 y6 hy1 hdeq
    rw [hdeq] at hdel ⊢
    rw [OxCompact.dihY_eq_atn hy1 hdel]
    have hsq : Real.sqrt (4 * (y1 * y1) * deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) =
        (Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) +
         Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))) * y1 := by
      have h1 : 4 * (y1 * y1) * deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) =
          (2 * y1) ^ 2 * deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring
    rw [hsq]
  rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = _; rw [finish hpos rfl, dXPartY_eq_dX4_3]; rfl
  · change dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) = _
    rw [finish hpos (by unfold deltaXY deltaX; ring), dXPartY_eq_dX4_4]
    rfl
  · change dihY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) = _
    rw [finish hpos (by unfold deltaXY deltaX; ring), dXPartY_eq_dX4_5]
    rfl
  · change dihY (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) = _
    rw [finish hpos (by unfold deltaXY deltaX; ring), dXPartY_eq_dX4_0]
    rfl
  · change dihY (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) = _
    rw [finish hpos (by unfold deltaXY deltaX; ring), dXPartY_eq_dX4_1]
    rfl
  · change dihY (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) = _
    rw [finish hpos (by unfold deltaXY deltaX; ring), dXPartY_eq_dX4_2]
    rfl

theorem evalDihMobiusFromDen_dihYPerm_encl {b : CBox6} (k : Fin 6)
    (hpos : ∀ x, boxMemV2 b x → 0 < x k)
    (hdel : ∀ x, boxMemV2 b x → 0 < deltaXY x)
    {den0 dxOpp : AJ} {sm : Nat} {R : AJ}
    (hden0 : AEncl b (fun x => (Real.sqrt (deltaXY x) + Real.sqrt (deltaXY x)) * x k) den0)
    (hdx : AEncl b
      (dXPartY (match k.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2)) dxOpp)
    (hres : evalDihMobiusFromDen (mkSBox56 b) den0 dxOpp sm = some R) :
    AEncl b (fun x => dihYPerm k.val x) R :=
  evalDihMobiusFromDen_encl siPi2_mem siPi4_mem hden0 hdx
    (fun x hx => mul_pos (add_pos (Real.sqrt_pos.mpr (hdel x hx)) (Real.sqrt_pos.mpr (hdel x hx)))
      (hpos x hx))
    (by
      have h1 : Continuous fun x : Fin 6 → ℝ => Real.sqrt (deltaXY x) :=
        Real.continuous_sqrt.comp contDiff_deltaXY.continuous
      exact (h1.add h1).mul (contDiff_coord6 k).continuous)
    (fun x hx => by
      have ho : ∀ᶠ y in 𝓝 x, 0 < y k ∧ 0 < deltaXY y :=
        ((contDiff_coord6 k).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds (hpos x
          hx))).and
        (contDiff_deltaXY.continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds (hdel x hx)))
      filter_upwards [ho] with y ⟨hyk, hyd⟩
      exact ⟨mul_pos (add_pos (Real.sqrt_pos.mpr hyd) (Real.sqrt_pos.mpr hyd)) hyk,
             dihYPerm_eq_atn k hyk hyd⟩)
    hres

end Kepler.Nli.Engines.AnalyticBase56
