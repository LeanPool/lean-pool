/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: EulerGamma3, ConvexBisector
module

public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.CellCluster.PeriodicModel
public import LeanPool.Kepler.Text.Packing.LeafCell.ChiMsbCell
public import LeanPool.Kepler.Text.Packing.LeafCell.WedgeSplit
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellCovering
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellRigidity
public import LeanPool.Kepler.Text.Packing.MarchalCells.Mcell2RogersCover
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.MarchalCells.NullBoundary
public import LeanPool.Kepler.Text.Packing.MarchalCells.RadialAnnotations
public import LeanPool.Kepler.Text.Packing.PA21.Defs
public import LeanPool.Kepler.Text.Packing.Rogers.PermutationInvariance
public import LeanPool.Kepler.Text.Packing.Rogers.VoronoiAffDim
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList
public import LeanPool.Kepler.Text.Trig.EulerAssembly
public import Mathlib.Data.Set.SymmDiff

/-! ### Section: `EulerGamma3` -/

@[expose] public section

section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Matrix

/-! ## `atn2`, `dihXf`, `solY`, and `gamma3f` Bridge -/

private theorem mi_atn2_pos_x {a b : ℝ} (ha : 0 < a) : atn2 a b = Real.arctan (b / a) := by
  rw [atn2]; split_ifs with h1 h2 h3
  · rfl
  · rw [show a / b = (b / a)⁻¹ by field_simp, Real.arctan_inv_of_pos (div_pos h2 ha)]; ring
  · have hxy : a / b < 0 := div_neg_of_pos_of_neg ha h3
    have hinv := Real.arctan_inv_of_neg hxy; rw [inv_div] at hinv; exact hinv.symm
  · exact absurd (by rw [show b = 0 by linarith]; simpa using ha) h1

private theorem mi_atn2_pos_y {x y : ℝ} (hy : 0 < y) :
    atn2 x y = Real.pi / 2 - Real.arctan (x / y) := by
  rw [atn2]; split_ifs with h1
  · have hinv := Real.arctan_inv_of_pos (div_pos hy (by linarith [le_abs_self y]))
    rw [inv_div] at hinv; linarith
  · rfl

private theorem mi_dihXf_sym2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    dihXf x1 x2 x3 x4 x5 x6 = dihXf x1 x5 x6 x4 x2 x3 := by
  have hd : deltaX x1 x5 x6 x4 x2 x3 = deltaX x1 x2 x3 x4 x5 x6 := by simp only [deltaX]; ring
  have hd4 : deltaX4 x1 x5 x6 x4 x2 x3 = deltaX4 x1 x2 x3 x4 x5 x6 := by simp only [deltaX4]; ring
  simp only [dihXf, hd, hd4]

private theorem mi_dihXf_g1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    dihXf x1 x2 x3 x4 x5 x6 = dihXf x1 x3 x2 x4 x6 x5 := by
  have hd : deltaX x1 x3 x2 x4 x6 x5 = deltaX x1 x2 x3 x4 x5 x6 := by simp only [deltaX]; ring
  have hd4 : deltaX4 x1 x3 x2 x4 x6 x5 = deltaX4 x1 x2 x3 x4 x5 x6 := by simp only [deltaX4]; ring
  simp only [dihXf, hd, hd4]

private theorem mi_dihXf_2635 (x1 x2 x3 x4 x5 x6 : ℝ) :
    dihXf x1 x2 x3 x4 x5 x6 = dihXf x1 x6 x5 x4 x3 x2 := by
  rw [mi_dihXf_g1, mi_dihXf_sym2]

private theorem mi_solX_cycle (x1 x2 x3 x4 x5 x6 : ℝ) :
    solX x1 x2 x3 x4 x5 x6 = solX x2 x3 x1 x5 x6 x4 := by simp only [solX]; ring

private theorem mi_solY_rot (a b c : ℝ) :
    solY a b (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) c =
      solX (b * b) 2 (a * a) 2 (c * c) 2 := by
  change solX (a * a) (b * b) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2)
    (Real.sqrt 2 * Real.sqrt 2) (c * c) = _
  rw [Real.mul_self_sqrt (by norm_num)]; exact mi_solX_cycle _ _ _ _ _ _

private theorem mi_dihY_rot (a b c : ℝ) :
    dihY a b (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) c =
      dihXf (a * a) 2 (c * c) 2 (b * b) 2 := by
  change dihXf (a * a) (b * b) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2)
    (Real.sqrt 2 * Real.sqrt 2) (c * c) = _
  rw [Real.mul_self_sqrt (by norm_num)]; exact mi_dihXf_sym2 _ _ _ _ _ _

theorem mi_p21e_dih_atn (x1 x2 x3 x4 x5 x6 : ℝ) (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6
      = Real.pi / 2 - Real.arctan (deltaX4 x1 x2 x3 x4 x5 x6
          / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
  unfold dihXf
  rw [mi_atn2_pos_x (Real.sqrt_pos.mpr (by positivity)), neg_div, Real.arctan_neg]; ring

theorem mi_p21e_dihalg (a d d4 D : ℝ) (ha : 0 < a) (hd : 0 < d) (hd4 : 0 < d4) (hD : D = d) :
    Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d))
      = Real.sqrt D * (Real.sqrt (4 * a) / d4 * matan (4 * a * d / d4 ^ 2)) := by
  set z : ℝ := Real.sqrt (4 * a * d) / d4
  have harg : 0 < 4 * a * d / d4 ^ 2 := by positivity
  have hsqd : Real.sqrt (4 * a * d / d4 ^ 2) = z := by
    rw [show 4 * a * d / d4 ^ 2 = z ^ 2 by
        simp only [z, div_pow]; rw [Real.sq_sqrt (by positivity)],
      Real.sqrt_sq (by positivity)]
  have hmat : matan (4 * a * d / d4 ^ 2) = Real.arctan z / z := by
    simp only [matan, harg.ne', harg, ↓reduceIte, hsqd]
  have hcomp : Real.arctan z = Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d)) := by
    rw [show z = (d4 / Real.sqrt (4 * a * d))⁻¹ by simp only [z]; field_simp,
      Real.arctan_inv_of_pos (div_pos hd4 (Real.sqrt_pos.mpr (by positivity)))]
  rw [← hcomp, hmat, hD]
  have hsq : Real.sqrt d * Real.sqrt (4 * a) = Real.sqrt (4 * a * d) := by
    rw [mul_comm, ← Real.sqrt_mul (by positivity)]
  simp only [z]; field_simp [Real.sqrt_pos.mpr hd |>.ne', hd4.ne']; exact hsq.symm

private theorem mi_p21e_tri (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) : y4 * y4 < y5 * y5 + y6 * y6 := by
  obtain ⟨hlt4, -, -⟩ := mi_ETA_Y_LE_IMP_LT_ALL y4 y5 y6 h4 h4' h5 h5' h6 h6' het
  have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private theorem mi_p21e_sol_bridge (y1 y2 y3 : ℝ) (hy1 : 2 ≤ y1) (hy1' : y1 ≤ Real.sqrt 8)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ Real.sqrt 8) (hy3 : 2 ≤ y3) (hy3' : y3 ≤ Real.sqrt 8)
    (het : eta_y y1 y2 y3 < Real.sqrt 2) :
    solY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y3
      = Real.sqrt (deltaX 2 2 2 (y1 * y1) (y2 * y2) (y3 * y3))
        * solEulerXDivSqrtdelta (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨hlt1, hlt2, -⟩ := mi_ETA_Y_LE_IMP_LT_ALL y1 y2 y3 hy1 hy1' hy2 hy2' hy3 hy3' het
  obtain ⟨hups1, hDpos⟩ := mi_ETA_Y_BOUNDS y1 y2 y3 hy1 hy1' hy2 hy2' hy3 hy3' het
  have hdelta_eq : deltaX 2 2 2 (y1 * y1) (y2 * y2) (y3 * y3) =
      deltaX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by simp only [deltaX]; ring
  have hups_2 : ∀ {y : ℝ}, 2 ≤ y → y < Real.sqrt 8 → 0 < upsX (y * y) 2 2 := fun {y} hy hlt => by
    rw [show upsX (y * y) 2 2 = (y * y) * (8 - y * y) by simp only [upsX]; ring]
    exact mul_pos (by nlinarith) (by nlinarith)
  have heta312 : eta_y y3 y1 y2 < Real.sqrt 2 := by
    rwa [(mi_eta_y_sym y1 y2 y3).2, (mi_eta_y_sym y1 y3 y2).1] at het
  have htri3 := mi_p21e_tri y3 y1 y2 hy3 hy3' hy1 hy1' hy2 hy2' heta312
  have heuler_pos : 0 < ea1_eulerAX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by
    unfold ea1_eulerAX
    rw [Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith)]
    have h1 : 0 < y1 * y2 * Real.sqrt 2 := by positivity
    have h2 : 0 < y1 * (y2 * y2 + 2 - 2) / 2 := div_pos (mul_pos (by linarith) (by nlinarith))
      two_pos
    have h3 : 0 < y2 * (y1 * y1 + 2 - 2) / 2 := div_pos (mul_pos (by linarith) (by nlinarith))
      two_pos
    have h4 : 0 < Real.sqrt 2 * (y1 * y1 + y2 * y2 - y3 * y3) / 2 :=
      div_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith)) two_pos
    linarith
  rw [show solY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y3 =
      solX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) by simp only [solY, dihY, solX, hs2], hdelta_eq]
  exact ea4_euler_anchor6 _ _ 2 2 2 _ (by positivity) hups1
    (hups_2 hy2 hlt2) (hups_2 hy1 hlt1) heuler_pos (hdelta_eq ▸ hDpos)

private theorem mi_p21e_dih_bridge (y4 y5 y6 : ℝ) (hy4 : 2 ≤ y4) (hy4' : y4 ≤ Real.sqrt 8)
    (hy5 : 2 ≤ y5) (hy5' : y5 ≤ Real.sqrt 8) (hy6 : 2 ≤ y6) (hy6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * dihXDivSqrtdeltaPosbranch (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
  set a := y4 * y4; set b := y5 * y5; set c := y6 * y6
  have hapos : 0 < a := by nlinarith
  have hd : deltaX a 2 c 2 b 2 = deltaX 2 2 2 a b c := by simp only [deltaX]; ring
  have hdpos : 0 < deltaX a 2 c 2 b 2 :=
    hd ▸ (mi_ETA_Y_BOUNDS y4 y5 y6 hy4 hy4' hy5 hy5' hy6 hy6' het).2
  have hd4pos : 0 < deltaX4 a 2 c 2 b 2 := by
    rw [show deltaX4 a 2 c 2 b 2 = a * (b + c - a) by simp only [deltaX4]; ring]
    exact mul_pos hapos (by linarith [mi_p21e_tri y4 y5 y6 hy4 hy4' hy5 hy5' hy6 hy6' het])
  rw [mi_dihY_rot, mi_p21e_dih_atn a 2 c 2 b 2 hapos hdpos]
  exact mi_p21e_dihalg a (deltaX a 2 c 2 b 2) (deltaX4 a 2 c 2 b 2) (deltaX 2 2 2 a b c)
    hapos hdpos hd4pos hd.symm

private theorem mi_solE_swap (y1 y2 y3 : ℝ) (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) :
    solEulerXDivSqrtdelta (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3)
      = solEulerXDivSqrtdelta (y2 * y2) 2 (y1 * y1) 2 (y3 * y3) 2 := by
  have hmul : ∀ p : ℝ, Real.sqrt ((y1 * y1) * (y2 * y2) * 2) = y1 * y2 * Real.sqrt 2 := fun _ => by
    rw [show (y1 * y1) * (y2 * y2) * 2 = (y1 * y2) ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg h1 h2)]
  have hD : deltaX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) =
      deltaX (y2 * y2) 2 (y1 * y1) 2 (y3 * y3) 2 := by simp only [deltaX]; ring
  unfold solEulerXDivSqrtdelta; dsimp only
  rw [Real.sqrt_mul_self h1, Real.sqrt_mul_self h2,
    show (y2 * y2) * 2 * (y1 * y1) = (y1 * y1) * (y2 * y2) * 2 by ring, hmul 0, hD]
  have hA : y1 * y2 * Real.sqrt 2 + y1 * (y2 * y2 + 2 - 2) / 2 +
      y2 * (y1 * y1 + 2 - 2) / 2 + Real.sqrt 2 * (y1 * y1 + y2 * y2 - y3 * y3) / 2 =
    y1 * y2 * Real.sqrt 2 + y2 * (2 + y1 * y1 - 2) / 2 +
      Real.sqrt 2 * (y2 * y2 + y1 * y1 - y3 * y3) / 2 + y1 * (y2 * y2 + 2 - 2) / 2 := by ring
  rw [hA]

theorem mi_gamma3fXDivSqrtdelta_unfold (m4 m5 m6 x1 x2 x3 x4 x5 x6 : ℝ) :
    gamma3fXDivSqrtdelta m4 m5 m6 x1 x2 x3 x4 x5 x6
      = 1 / 12
        - (2 * mm1 / Real.pi) * (solEulerXDivSqrtdelta x5 2 x4 2 x6 2
            + solEulerXDivSqrtdelta x6 2 x5 2 x4 2
            + solEulerXDivSqrtdelta x4 2 x6 2 x5 2)
        + (8 * mm2 / Real.pi) * (lfun (Real.sqrt x4 * 0.5) * m4
              * dihXDivSqrtdeltaPosbranch x4 2 x6 2 x5 2
            + lfun (Real.sqrt x5 * 0.5) * m5
              * dihXDivSqrtdeltaPosbranch x5 2 x4 2 x6 2
            + lfun (Real.sqrt x6 * 0.5) * m6
              * dihXDivSqrtdeltaPosbranch x6 2 x5 2 x4 2) := by
  simp only [gamma3fXDivSqrtdelta, scalar6, uni, mk456, compose6, projX4, projX5, projX6,
    projY4, projY5, projY6, constant6, two6, rotate4, rotate5, rotate6,
    Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  ring

theorem mi_gamma3f_gamma3f_x_div_sqrtdelta (a b c y4 y5 y6 : ℝ)
    (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6) (h4' : y4 ≤ 2 * Real.sqrt 2)
    (h5' : y5 ≤ 2 * Real.sqrt 2) (h6' : y6 ≤ 2 * Real.sqrt 2)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    gamma3f y4 y5 y6 (Real.sqrt 2) lmfun
      = gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) (h0cut y6) a b c
          (y4 * y4) (y5 * y5) (y6 * y6)
        * Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)) := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8a : y4 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h4'
  have h8b : y5 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h5'
  have h8c : y6 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h6'
  have heta234 : eta_y y5 y6 y4 < Real.sqrt 2 := by
    rwa [(mi_eta_y_sym y4 y5 y6).1, (mi_eta_y_sym y5 y4 y6).2] at het
  have heta342 : eta_y y6 y4 y5 < Real.sqrt 2 := by
    rwa [(mi_eta_y_sym y4 y5 y6).2, (mi_eta_y_sym y4 y6 y5).1] at het
  have hDc2 : deltaX 2 2 2 (y5 * y5) (y6 * y6) (y4 * y4) =
      deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by simp only [deltaX]; ring
  have hDc3 : deltaX 2 2 2 (y6 * y6) (y4 * y4) (y5 * y5) =
      deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by simp only [deltaX]; ring
  have hS1 := mi_p21e_sol_bridge y4 y5 y6 h4 h8a h5 h8b h6 h8c het
  have hS2 := hDc2 ▸ mi_p21e_sol_bridge y5 y6 y4 h5 h8b h6 h8c h4 h8a heta234
  have hS3 := hDc3 ▸ mi_p21e_sol_bridge y6 y4 y5 h6 h8c h4 h8a h5 h8b heta342
  have hT1 := mi_p21e_dih_bridge y4 y5 y6 h4 h8a h5 h8b h6 h8c het
  have hT2 := hDc2 ▸ mi_p21e_dih_bridge y5 y6 y4 h5 h8b h6 h8c h4 h8a heta234
  have hT3 := hDc3 ▸ mi_p21e_dih_bridge y6 y4 y5 h6 h8c h4 h8a h5 h8b heta342
  rw [mi_solE_swap y4 y5 y6 (by linarith) (by linarith)] at hS1
  rw [mi_solE_swap y5 y6 y4 (by linarith) (by linarith)] at hS2
  rw [mi_solE_swap y6 y4 y5 (by linarith) (by linarith)] at hS3
  rw [mi_gamma3fXDivSqrtdelta_unfold, Real.sqrt_mul_self (by linarith),
    Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith)]
  unfold gamma3f vol3f vol3r volY volXf
  rw [hs2, mi_lmfun_h0cut y4, mi_lmfun_h0cut y5, mi_lmfun_h0cut y6,
    show y4 * 0.5 = y4 / 2 by ring, show y5 * 0.5 = y5 / 2 by ring,
    show y6 * 0.5 = y6 / 2 by ring, hS1, hS2, hS3, hT1, hT2, hT3]
  ring

/-! ## `gamma3f_sym` and `REAL_WLOG_SIMPLEX_3d` -/

theorem mi_gamma3f_sym (y4 y5 y6 : ℝ) :
    gamma3f y4 y5 y6 (Real.sqrt 2) lmfun = gamma3f y4 y6 y5 (Real.sqrt 2) lmfun ∧
      gamma3f y4 y5 y6 (Real.sqrt 2) lmfun = gamma3f y5 y6 y4 (Real.sqrt 2) lmfun := by
  have hsol12 : ∀ u v w : ℝ, solY u v (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) w =
      solY v u (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) w := fun u v w => by
    unfold solY dihY
    rw [mi_dihXf_g1 (v * v), mi_dihXf_g1 (u * u), mi_dihXf_g1 (Real.sqrt 2 * Real.sqrt 2)]; ring
  have hdih23 : ∀ u v w : ℝ, dihY u v (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) w =
      dihY u w (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) v := fun u v w => mi_dihXf_2635 ..
  have hV1 : vol3r y4 y5 y6 (Real.sqrt 2) = vol3r y4 y6 y5 (Real.sqrt 2) := by
    unfold vol3r volY volXf; congr 2; simp only [deltaX]; ring
  have hV2 : vol3r y4 y5 y6 (Real.sqrt 2) = vol3r y5 y6 y4 (Real.sqrt 2) := by
    unfold vol3r volY volXf; congr 2; simp only [deltaX]; ring
  constructor
  · unfold gamma3f vol3f
    rw [hV1, hsol12 y4 y6 y5, hsol12 y6 y5 y4, hsol12 y5 y4 y6,
      hdih23 y4 y5 y6, hdih23 y6 y5 y4, hdih23 y5 y4 y6]; ring
  · unfold gamma3f vol3f; rw [hV2]; ring

theorem mi_REAL_WLOG_SIMPLEX_3d {P : ℝ → ℝ → ℝ → Prop}
    (h1 : ∀ y4 y5 y6 : ℝ, P y4 y5 y6 ↔ P y4 y6 y5)
    (h2 : ∀ y4 y5 y6 : ℝ, P y4 y5 y6 ↔ P y5 y6 y4)
    (h3 : ∀ y4 y5 y6 : ℝ, y6 ≤ y5 → y5 ≤ y4 → P y4 y5 y6)
    (y4 y5 y6 : ℝ) : P y4 y5 y6 := by
  rcases le_total y5 y4 with h54 | h45 <;> rcases le_total y6 y5 with h65 | h56
  · exact h3 y4 y5 y6 h65 h54
  · rcases le_total y6 y4 with h64 | h46
    · rw [h1]; exact h3 y4 y6 y5 h56 h64
    · rw [h2, h2]; exact h3 y6 y4 y5 h54 h46
  · rcases le_total y6 y4 with h64 | h46
    · rw [h2, h1]; exact h3 y5 y4 y6 h64 h45
    · rw [h2]; exact h3 y5 y6 y4 h46 h65
  · rw [h2, h2, h1]; exact h3 y6 y5 y4 h45 h56

/-! ## `lindihpi` Channel -/

theorem mi_dih_gt_pi2 {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) (hdih : Real.pi / 2 < dihXf x1 x2 x3 x4 x5 x6) :
    deltaX4 x1 x2 x3 x4 x5 x6 < 0 := by
  have hsqrt : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := Real.sqrt_pos.mpr (by
    positivity)
  have h0 : 0 < atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6)) := by unfold dihXf at hdih; linarith
  rw [mi_atn2_pos_x hsqrt] at h0
  rcases div_pos_iff.mp (Real.arctan_pos.mp h0) with ⟨hpos, -⟩ | ⟨-, hneg⟩ <;> linarith

private theorem mi_dihXf_pi_sub_arctan {x1 x2 x3 x4 x5 x6 : ℝ}
    (hd4 : deltaX4 x1 x2 x3 x4 x5 x6 < 0) :
    dihXf x1 x2 x3 x4 x5 x6 =
      Real.pi - Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        / -(deltaX4 x1 x2 x3 x4 x5 x6)) := by
  unfold dihXf; rw [mi_atn2_pos_y (neg_pos.mpr hd4)]; ring

theorem mi_lindihpi_lt {u x1 x2 x3 x4 x5 x6 : ℝ} (hu : |u| < Real.pi / 2)
    (h1 : 0 < x1) (hd4 : deltaX4 x1 x2 x3 x4 x5 x6 < 0) :
    (dihXf x1 x2 x3 x4 x5 x6 < Real.pi - u ↔
      -(Real.tan u) * deltaX4 x1 x2 x3 x4 x5 x6
        < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
  have _ := h1
  have htpos : 0 < -(deltaX4 x1 x2 x3 x4 x5 x6) := neg_pos.mpr hd4
  rw [mi_dihXf_pi_sub_arctan hd4, sub_lt_sub_iff_left,
    ← Real.strictMonoOn_tan.lt_iff_lt (abs_lt.mp hu) (Real.arctan_mem_Ioo _),
    Real.tan_arctan, lt_div_iff₀ htpos]
  rw [show Real.tan u * -(deltaX4 x1 x2 x3 x4 x5 x6) =
    -(Real.tan u) * deltaX4 x1 x2 x3 x4 x5 x6 by ring]

theorem mi_lindihpi_gt {u x1 x2 x3 x4 x5 x6 : ℝ} (hu : |u| < Real.pi / 2)
    (h1 : 0 < x1) (hd4 : deltaX4 x1 x2 x3 x4 x5 x6 < 0) :
    (Real.pi - u < dihXf x1 x2 x3 x4 x5 x6 ↔
      Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        < -(Real.tan u) * deltaX4 x1 x2 x3 x4 x5 x6) := by
  have _ := h1
  have htpos : 0 < -(deltaX4 x1 x2 x3 x4 x5 x6) := neg_pos.mpr hd4
  rw [mi_dihXf_pi_sub_arctan hd4, sub_lt_sub_iff_left,
    ← Real.strictMonoOn_tan.lt_iff_lt (Real.arctan_mem_Ioo _) (abs_lt.mp hu),
    Real.tan_arctan, div_lt_iff₀ htpos]
  rw [show Real.tan u * -(deltaX4 x1 x2 x3 x4 x5 x6) =
    -(Real.tan u) * deltaX4 x1 x2 x3 x4 x5 x6 by ring]

theorem mi_lindihpi_lt_y {a y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1) (ha : 0 < a)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hd4 : delta4Y y1 y2 y3 y4 y5 y6 < 0) :
    (dihY y1 y2 y3 y4 y5 y6 < Real.pi - Real.arctan a ↔
      a ^ 2 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6
        < 4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6) := by
  have hcore := mi_lindihpi_lt (u := Real.arctan a)
    (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a⟩)
    (mul_pos hy1 hy1) hd4
  rw [Real.tan_arctan] at hcore
  refine hcore.trans ?_
  have hA0 : 0 ≤ 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 := by positivity
  change -a * delta4Y y1 y2 y3 y4 y5 y6 < Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ↔ _
  rw [← sq_lt_sq₀ (by nlinarith) (Real.sqrt_nonneg _), Real.sq_sqrt hA0]
  change (-a * delta4Y y1 y2 y3 y4 y5 y6) ^ 2 < 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 ↔
    a ^ 2 * delta4Y y1 y2 y3 y4 y5 y6 ^ 2 < 4 * (y1 * y1 * deltaY y1 y2 y3 y4 y5 y6)
  rw [show (-a * delta4Y y1 y2 y3 y4 y5 y6) ^ 2 = a ^ 2 * delta4Y y1 y2 y3 y4 y5 y6 ^ 2 by ring,
    mul_assoc]

theorem mi_lindihpi_gt_y {a y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1) (ha : 0 < a)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hd4 : delta4Y y1 y2 y3 y4 y5 y6 < 0) :
    (Real.pi - Real.arctan a < dihY y1 y2 y3 y4 y5 y6 ↔
      4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6
        < a ^ 2 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6) := by
  have hcore := mi_lindihpi_gt (u := Real.arctan a)
    (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a⟩)
    (mul_pos hy1 hy1) hd4
  rw [Real.tan_arctan] at hcore
  refine hcore.trans ?_
  have hA0 : 0 ≤ 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 := by positivity
  change Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) < -a * delta4Y y1 y2 y3 y4 y5 y6 ↔ _
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by nlinarith), Real.sq_sqrt hA0]
  change 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 < (-a * delta4Y y1 y2 y3 y4 y5 y6) ^ 2 ↔
    4 * (y1 * y1 * deltaY y1 y2 y3 y4 y5 y6) < a ^ 2 * delta4Y y1 y2 y3 y4 y5 y6 ^ 2
  rw [show (-a * delta4Y y1 y2 y3 y4 y5 y6) ^ 2 = a ^ 2 * delta4Y y1 y2 y3 y4 y5 y6 ^ 2 by ring,
    mul_assoc]

/-! ## `pack_nonlinear_non_ox3q1h` Bank Projections -/

theorem proj_bank_IXPOTPA (h : pack_nonlinear_non_ox3q1h) : bank_IXPOTPA := h.2.2.2.2.2.2.2.2.1
theorem proj_bank_TXQTPVC (h : pack_nonlinear_non_ox3q1h) : bank_TXQTPVC := h.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_TEWNSCJ (h : pack_nonlinear_non_ox3q1h) : bank_TEWNSCJ :=
  h.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_6096597438b (h : pack_nonlinear_non_ox3q1h) : bank_6096597438b := h.2.2.2.1
theorem proj_bank_6096597438a (h : pack_nonlinear_non_ox3q1h) : bank_6096597438a := h.2.2.2.2.1
theorem proj_bank_1965189142a (h : pack_nonlinear_non_ox3q1h) : bank_1965189142a := h.2.2.2.2.2.1
theorem proj_bank_1965189142x34 (h : pack_nonlinear_non_ox3q1h) : bank_1965189142x34 :=
  h.2.2.2.2.2.2.1
theorem proj_bank_JSPEVYT (h : pack_nonlinear_non_ox3q1h) : bank_JSPEVYT := h.2.2.2.2.2.2.2.1
theorem proj_bank_PEMKWU (h : pack_nonlinear_non_ox3q1h) : bank_PEMKWU := h.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA5400790175b (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA5400790175b :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA5400790175a (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA5400790175a :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA3848804089 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA3848804089 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA6206775865 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA6206775865 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA5653753305 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA5653753305 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_BIXPCGW9455898160 (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW9455898160 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_FWGKMBZ (h : pack_nonlinear_non_ox3q1h) : bank_FWGKMBZ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_FHBVYXZb (h : pack_nonlinear_non_ox3q1h) : bank_FHBVYXZb :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_FHBVYXZa (h : pack_nonlinear_non_ox3q1h) : bank_FHBVYXZa :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_FHBVYXZv2a (h : pack_nonlinear_non_ox3q1h) : bank_FHBVYXZv2a :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA2134082733 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA2134082733 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA1_2_2 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_2_2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA1_2_1 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_2_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA1_2_0 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_2_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA1_1_2 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_1_2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA1_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_1_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA1_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_1_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA9939613598 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA9939613598 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_BIXPCGW7274157868a (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW7274157868a :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_BIXPCGW1738910218a2 (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW1738910218a2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_BIXPCGW7080972881a2 (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW7080972881a2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_BIXPCGW6652007036a2 (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW6652007036a2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_GLFVCVK4y4supercrit (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4y4supercrit :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_GLFVCVK4a8328676778 (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4a8328676778 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_GLFVCVK4 (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_MKFKQWU (h : pack_nonlinear_non_ox3q1h) : bank_MKFKQWU :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_1_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_1_1_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_1_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_1_1_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_1_0_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_1_0_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_1_0_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_1_0_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_0_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_0_1_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_0_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_0_1_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_0_0_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_0_0_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_0_0_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_0_0_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_1_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_1_1_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_1_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_1_1_0 := by
  have htail := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact htail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_1_0_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_1_0_1 := by
  have htail := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact htail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_1_0_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_1_0_0 := by
  have htail := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact htail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_0_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_0_1_1 := by
  have htail := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact htail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_0_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_0_1_0 := by
  have htail := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact htail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_0_0_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_0_0_1 := by
  have htail := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact htail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_0_0_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_0_0_0 := by
  have htail := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact htail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_GCKBQEA (h : pack_nonlinear_non_ox3q1h) : bank_GCKBQEA := by
  have htail := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact htail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_RQWUDDU (h : pack_nonlinear_non_ox3q1h) : bank_RQWUDDU := by
  have htail := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact htail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ## `gamma3_x_gamma3f` and `cell3_from_ineq_thm` -/

theorem mi_gamma3_x_gamma3f (a b c y4 y5 y6 : ℝ)
    (h4 : 2 * hminus ≤ y4) (h5 : 2 ≤ y5) (h5' : y5 ≤ 2 * hminus)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2 * hminus) :
    gamma3f y4 y5 y6 (Real.sqrt 2) lmfun
      = gamma3X (h0cut y4) a b c (y4 * y4) (y5 * y5) (y6 * y6) := by
  have h2le4 : (2 : ℝ) ≤ y4 := mi_two_le_two_hminus.trans h4
  have h05 : ∀ z : ℝ, z * 0.5 = z / 2 := fun z => by ring
  have hc5 : h0cut y5 = 1 := p21_h0cutA y5 (h5'.trans mi_two_hminus_le_two_h0)
  have hc6 : h0cut y6 = 1 := p21_h0cutA y6 (h6'.trans mi_two_hminus_le_two_h0)
  have hvol3f : vol3f456 (h0cut y4) a b c (y4 * y4) (y5 * y5) (y6 * y6) =
      (2 * mm1 / Real.pi) * (solX (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2
        + solX (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2 + solX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2)
      - (8 * mm2 / Real.pi) * (lfun (Real.sqrt (y4 * y4) * 0.5) * h0cut y4 * dihXf (y4 * y4) 2 (y6 *
        y6) 2 (y5 * y5) 2
        + lfun (Real.sqrt (y5 * y5) * 0.5) * dihXf (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2
        + lfun (Real.sqrt (y6 * y6) * 0.5) * dihXf (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2) := by
    simp only [vol3f456, scalar6, uni, mk456, compose6, projX4, projX5, projX6,
      projY4, projY5, projY6, constant6, two6, rotate4, rotate5, rotate6,
      Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; ring
  change vol3r y4 y5 y6 (Real.sqrt 2) - vol3f y4 y5 y6 (Real.sqrt 2) lmfun =
    volXf 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) - vol3f456 (h0cut y4) a b c (y4 * y4) (y5 * y5) (y6 *
      y6)
  rw [hvol3f, Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith),
    Real.sqrt_mul_self (by linarith), h05, h05, h05]
  unfold vol3r volY vol3f
  rw [Real.mul_self_sqrt (by norm_num), mi_solY_rot, mi_solY_rot, mi_solY_rot,
    mi_dihY_rot, mi_dihY_rot, mi_dihY_rot,
    mi_lmfun_h0cut y4, mi_lmfun_h0cut y5, mi_lmfun_h0cut y6, hc5, hc6, mul_one, mul_one]

private theorem p21_cell3_core (h_wt0 : bank_QZECFICwt0) (h_corner : bank_QZECFICwt0corner)
    (h_sqrt8 : bank_QZECFICwt0sqrt8) (h_wt1 : bank_QZECFICwt1) (h_wt2 : bank_QZECFICwt2A)
    (h_ciht : bank_CIHTIUM)
    (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6)
    (h4' : y4 ≤ 2 * Real.sqrt 2) (h5' : y5 ≤ 2 * Real.sqrt 2) (h6' : y6 ≤ 2 * Real.sqrt 2)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) (h65 : y6 ≤ y5) (h54 : y5 ≤ y4) :
    0 ≤ gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) (h0cut y6) 1 1 1
      (y4 * y4) (y5 * y5) (y6 * y6) := by
  have b4 : y4 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h4'
  have b5 : y5 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h5'
  have b6 : y6 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h6'
  have hups := (mi_ETA_Y_BOUNDS y4 y5 y6 h4 b4 h5 b5 h6 b6 het).1
  have hq0 : 0 ≤ (y4 * y4) * (y5 * y5) * (y6 * y6) / upsX (y4 * y4) (y5 * y5) (y6 * y6) :=
    div_nonneg (by positivity) hups.le
  have het2 : eta_y y4 y5 y6 ^ 2 < 2 := by
    rw [show eta_y y4 y5 y6 ^ 2 = (y4 * y4) * (y5 * y5) * (y6 * y6) /
      upsX (y4 * y4) (y5 * y5) (y6 * y6) from Real.sq_sqrt hq0]
    exact (mi_sqrt_lt_sqrt2 hq0).1 het
  have hdih := mi_dih_y_div_sqrtdelta_pos y4 y5 y6 h4 h5 h6 h4' h5' h6' het
  have hproj : ∀ m4 m5 m6 v1 v2 v3 : ℝ, yOfX (gamma3fXDivSqrtdelta m4 m5 m6) v1 v2 v3 y4 y5 y6 =
      gamma3fXDivSqrtdelta m4 m5 m6 1 1 1 (y4 * y4) (y5 * y5) (y6 * y6) :=
    fun m4 m5 m6 _ _ _ => mi_gamma3fXDivSqrtdelta_arg3 m4 m5 m6 ..
  rcases le_or_gt y4 (2 * hminus) with hk4 | hk4
  · have h5k : y5 ≤ 2 * hminus := h54.trans hk4
    have h6k : y6 ≤ 2 * hminus := h65.trans h5k
    rw [p21_h0cutA y4 (hk4.trans mi_two_hminus_le_two_h0),
      p21_h0cutA y5 (h5k.trans mi_two_hminus_le_two_h0),
      p21_h0cutA y6 (h6k.trans mi_two_hminus_le_two_h0), ← hproj 1 1 1 1 1 1]
    rcases le_or_gt (2.01 : ℝ) y4 with h201 | h201
    · exact (h_wt0 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h201 hk4 h5 h5k h6
      h6k).le
    · exact h_corner 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
        h4 h201.le h5 (by linarith) h6 (by linarith)
  · have h6k : y6 < 2 * hminus := lt_of_not_ge fun hh =>
      (h_ciht 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hk4.le b4 (hh.trans h65) b5
        hh b6).not_ge het2.le
    rw [p21_h0cutA y6 (h6k.le.trans mi_two_hminus_le_two_h0)]
    rcases le_or_gt (2 * hminus) y5 with h5k | h5k
    · rcases h_wt2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6
          le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hk4.le b4 h5k b5 h6 h6k.le with hcon | hcon
      · rw [← hproj _ _ 1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)]; linarith
      · linarith
    · rw [p21_h0cutA y5 (h5k.le.trans mi_two_hminus_le_two_h0)]
      rcases le_or_gt (2 * hplus) y4 with h4p | h4p
      · rcases h_sqrt8 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
            h4p b4 h5 h5k.le h6 h6k.le with hcon | hcon
        · rw [p21_h0cutB y4 (by linarith [p21_h0_lt_hplus]), ← hproj 0 1 1 1 1 1]; exact hcon.le
        · linarith
      · rcases h_wt1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6
            le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hk4.le h4p.le h5 h5k.le h6 h6k.le with hcon |
              hcon
        · rw [← hproj _ 1 1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)]; linarith
        · linarith

theorem cell3_from_ineq_thm : cell3_bank → cell3_from_ineq := by
  rintro ⟨h_wt0, h_corner, h_sqrt8, h_wt1, h_wt2, h_ciht⟩ y4 y5 y6 h4 h5 h6 h4' h5' h6' het
  let P : ℝ → ℝ → ℝ → Prop := fun a b c =>
    2 ≤ a → 2 ≤ b → 2 ≤ c → a ≤ 2 * Real.sqrt 2 → b ≤ 2 * Real.sqrt 2 →
      c ≤ 2 * Real.sqrt 2 → eta_y a b c < Real.sqrt 2 → 0 ≤ gamma3f a b c (Real.sqrt 2) lmfun
  have h1 : ∀ a b c, P a b c ↔ P a c b := fun a b c => by
    constructor <;> intro h ha hb hc ha' hb' hc' heta
    · rw [← (mi_gamma3f_sym a b c).1]
      exact h ha hc hb ha' hc' hb' ((mi_eta_y_sym a b c).2 ▸ heta)
    · rw [← (mi_gamma3f_sym a c b).1]
      exact h ha hc hb ha' hc' hb' ((mi_eta_y_sym a b c).2.symm ▸ heta)
  have h2 : ∀ a b c, P a b c ↔ P b c a := fun a b c => by
    have heta_cyc : eta_y a b c = eta_y b c a :=
      (mi_eta_y_sym a b c).1.trans (mi_eta_y_sym b a c).2
    constructor <;> intro h ha hb hc ha' hb' hc' heta
    · rw [← (mi_gamma3f_sym a b c).2]; exact h hc ha hb hc' ha' hb' (heta_cyc.symm ▸ heta)
    · rw [(mi_gamma3f_sym a b c).2]; exact h hb hc ha hb' hc' ha' (heta_cyc ▸ heta)
  exact mi_REAL_WLOG_SIMPLEX_3d h1 h2 (fun a b c hcb hba ha hb hc ha' hb' hc' heta => by
    rw [mi_gamma3f_gamma3f_x_div_sqrtdelta 1 1 1 a b c ha hb hc ha' hb' hc' heta]
    exact mul_nonneg (p21_cell3_core h_wt0 h_corner h_sqrt8 h_wt1 h_wt2 h_ciht
      a b c ha hb hc ha' hb' hc' heta hcb hba) (Real.sqrt_nonneg _))
    y4 y5 y6 h4 h5 h6 h4' h5' h6' het

/-- HOL `TSKAJXY_statement_special_case` (TSKAJXY2.hl:80-88). -/
def TSKAJXY_statement_special_case : Prop :=
  ∀ (V X : Set V3), saturated V → Packing V → X ∈ mcellSet V →
    ¬(∃ i ul, barV V 3 ul ∧ (i = 1 ∨ i = 2) ∧ X = mcell i V ul) →
    criticalEdgeX V X = ∅ → gammaX V X lmfun ≥ 0

end Kepler.Text
end

/-! ### Section: `ConvexBisector` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Matrix

/-! ## Dot-algebra bridges (`V3 = WithLp 2 (Fin 3 → ℝ)`) -/

theorem p21_smul_dot (t : ℝ) (a b : V3) : (t • a) ⬝ᵥ b = t * (a ⬝ᵥ b) :=
  smul_dotProduct t (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)

theorem p21_dot_smul (a b : V3) (t : ℝ) : a ⬝ᵥ (t • b) = t * (a ⬝ᵥ b) :=
  dotProduct_smul t (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)

theorem p21_dot_comm (a b : V3) : a ⬝ᵥ b = b ⬝ᵥ a :=
  dotProduct_comm (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)

theorem p21_norm_sq (w : V3) : ‖w‖ ^ 2 = w ⬝ᵥ w := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem p21_dot_apply (a b : V3) : a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [dotProduct, Fin.sum_univ_three]

theorem p21_apply_sub (v w : V3) (i : Fin 3) : (v - w) i = v i - w i := rfl

theorem p21_dotPi_sub_l (a b c : Fin 3 → ℝ) :
    dotProduct (a - b) c = dotProduct a c - dotProduct b c := sub_dotProduct a b c

theorem p21_dotPi_sub_r (a b c : Fin 3 → ℝ) :
    dotProduct a (b - c) = dotProduct a b - dotProduct a c := dotProduct_sub a b c

theorem p21_dotPi_comm (a b : Fin 3 → ℝ) : dotProduct a b = dotProduct b a := dotProduct_comm a b

theorem p21_dot_add_whole (a b c : V3) : a ⬝ᵥ (b + c) = a ⬝ᵥ b + a ⬝ᵥ c :=
  dotProduct_add (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

theorem p21_dot_sub_whole (a b c : V3) : a ⬝ᵥ (b - c) = a ⬝ᵥ b - a ⬝ᵥ c :=
  dotProduct_sub (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

theorem p21_sub_dot_whole (a b c : V3) : (a - b) ⬝ᵥ c = a ⬝ᵥ c - b ⬝ᵥ c :=
  sub_dotProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

private lemma p21_add_dot (a b c : V3) : (a + b) ⬝ᵥ c = a ⬝ᵥ c + b ⬝ᵥ c :=
  add_dotProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

private lemma p21_sq_sub (x a : V3) : ‖x - a‖ ^ 2 = x ⬝ᵥ x - 2 * (x ⬝ᵥ a) + a ⬝ᵥ a := by
  rw [p21_norm_sq]; simp only [p21_dot_apply, p21_apply_sub]; ring

theorem p21_dist_le_half2 (x a b : V3) :
    dist x a ≤ dist x b ↔ (x - a) ⬝ᵥ (b - a) ≤ ‖b - a‖ ^ 2 / 2 := by
  have key : ‖x - b‖ ^ 2 - ‖x - a‖ ^ 2 = -2 * ((x - a) ⬝ᵥ (b - a)) + ‖b - a‖ ^ 2 := by
    rw [p21_sq_sub, p21_sq_sub, p21_norm_sq,
      show (x - a) ⬝ᵥ (b - a) = (x - a) 0 * (b - a) 0 + (x - a) 1 * (b - a) 1 + (x - a) 2 * (b - a)
        2 by
        rw [dotProduct, Fin.sum_univ_three]; rfl]
    simp only [p21_dot_apply, p21_apply_sub]; ring
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro <;> linarith

/-! ## `gammaX`, `mcell1`, `mcell2`, and bisector cones (`TSKAJXY3.hl`) -/

theorem GAMMAX_NULLSET (V : Set V3) (f : ℝ → ℝ) (X : Set V3) (ul : List V3) (k : ℕ)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) (_hX : X = mcell k V ul)
    (hnull : nullSet X) : gammaX V X f = 0 := by
  classical
  have hVX : VX V X = ∅ := by rw [VX, ite_eq_left_iff.2 fun h => absurd hnull h]
  have hEdge : edgeX V X = ∅ := by ext e; simp [edgeX, hVX]
  rw [gammaX, Measure.real_def, hnull, totalSolid, hVX, hEdge]; simp [setSum]

theorem GAMMAX_MCELL1 (V X : Set V3) (ul : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) (_hX : X = mcell1 V ul)
    (_hn : ¬nullSet X) :
    gammaX V X lmfun =
      volume.real X - (2 * mm1 / Real.pi) * sol (elV ul 0) X := by
  have hneX : X ≠ ∅ := fun he => _hn (he ▸ measure_empty)
  have hedge : edgeX V X = ∅ := by
    rw [_hX, BumpP4.MCELL1]; exact BumpP4.EDGE_IMP_K2 V ul 1 _hs _hp _hb (by omega)
  have hhd : hdV ul = elV ul 0 := by cases ul <;> rfl
  have hvx : VX V X = {elV ul 0} := by
    rw [BumpP4.HDTFNFZ_ALT V ul 1 X _hs _hp _hb (by rw [_hX, BumpP4.MCELL1]) _hn]
    refine Set.Subset.antisymm ((_hX ▸ BumpP4.V_CELL1_SINGLE V ul _hs _hp _hb).trans (by rw [hhd]))
      ?_
    rintro _ rfl
    refine ⟨(_hb.2 ul ⟨⟨[], (List.append_nil ul).symm⟩, by rw [_hb.1]; omega⟩).2.1 ?_,
      hhd ▸ HD_IN_MCELL V ul 1 X _hp _hs _hb (by rw [_hX, BumpP4.MCELL1]) hneX (by omega)⟩
    cases ul with | nil => exact absurd _hb.1 (by simp) | cons _ _ => simp [elV]
  have hTS : totalSolid V X = sol (elV ul 0) X := by
    rw [totalSolid, hvx, setSum, dite_eq_left (Set.finite_singleton _)]
    simp [Set.Finite.toFinset]
  rw [gammaX, hedge, hTS]; simp [setSum]

/-- Any affine subspace of dimension at most 2 in `V3` has Lebesgue measure zero. -/
private lemma p21_volume_mk'_span2_zero (a b c : V3) :
    volume ((AffineSubspace.mk' a (Submodule.span ℝ ({b, c} : Set V3)) : AffineSubspace ℝ V3) : Set
      V3) = 0 := by
  refine MeasureTheory.Measure.addHaar_affineSubspace volume _ fun htop => ?_
  have hW : Submodule.span ℝ ({b, c} : Set V3) = ⊤ := by
    have h := AffineSubspace.direction_mk' a (Submodule.span ℝ ({b, c} : Set V3))
    rw [htop, AffineSubspace.direction_top] at h; exact h.symm
  have hfr : Module.finrank ℝ (Submodule.span ℝ ({b, c} : Set V3)) ≤ 2 := by
    refine (finrank_span_le_card (R := ℝ) (M := V3) (s := ({b, c} : Set V3))).trans ?_
    have h1 := Set.ncard_insert_le b ({c} : Set V3)
    have h2 : ({c} : Set V3).ncard = 1 := Set.ncard_singleton _
    have h3 : ({b, c} : Set V3).ncard = ({b, c} : Set V3).toFinset.card :=
      Set.ncard_eq_toFinset_card' _
    omega
  rw [hW] at hfr; simp at hfr

theorem p21_mcell2_uv_null (V : Set V3) (ul : List V3)
    (huv : elV ul 0 = elV ul 1) : nullSet (mcell2 V ul) := by
  by_cases hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
  · have hcent : hdV ul = elV ul 0 ∧ hdV ul.tail = elV ul 1 := by
      rcases ul with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> exact ⟨rfl, rfl⟩
    refine measure_mono_null (t := ((AffineSubspace.mk' (elV ul 0)
        (Submodule.span ℝ ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3))
        : AffineSubspace ℝ V3) : Set V3)) ?_ (p21_volume_mk'_span2_zero ..)
    intro x hx
    rw [mcell2, ite_eq_left_iff.2 fun h => absurd hcond h] at hx
    obtain ⟨f, hfin, hxv, _, hsum⟩ := hx.2
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    have hkey : x - elV ul 0 = ∑ w ∈ hfin.toFinset, f w • (w - elV ul 0) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hxv, hsum, one_smul]
    rw [hkey]
    refine Submodule.sum_mem _ fun w hw => ?_
    have hw' : w = elV ul 0 ∨ w = mxi V ul ∨ w = omegaListN V ul 3 := by
      have := hfin.mem_toFinset.1 hw
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        hcent.1, hcent.2.trans huv.symm] at this
      tauto
    rcases hw' with rfl | rfl | rfl
    · simp
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
      (Set.mem_singleton _)))
  · rw [mcell2, ite_eq_right_iff.2 fun h => absurd h hcond]; exact measure_empty

theorem MCELL2_VX_PROPS (V X : Set V3) (ul : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) (_hX : X = mcell2 V ul)
    (_hn : ¬nullSet X) :
    VX V X = {elV ul 0, elV ul 1} ∧ elV ul 0 ≠ elV ul 1 ∧
      edgeX V X = {{elV ul 0, elV ul 1}} := by
  have huv : elV ul 0 ≠ elV ul 1 := fun heq => _hn (_hX ▸ p21_mcell2_uv_null V ul heq)
  have hne : mcell2 V ul ≠ ∅ := fun he => _hn (by rw [_hX, he]; exact measure_empty)
  have hvx : VX V X = {elV ul 0, elV ul 1} := by
    rw [BumpP4.HDTFNFZ_ALT V ul 2 X _hs _hp _hb _hX _hn, _hX, BumpP4.MCELL2,
      LEPJBDJ V ul 2 _hs _hp _hb (by norm_num) (by norm_num) hne,
      BumpP4.SET_OF_LIST_TRUNCATE_1 ul (by have := _hb.1; omega)]
  refine ⟨hvx, huv, Set.Subset.antisymm ?_ fun e he => ?_⟩
  · rintro e ⟨a, b, rfl, ha, hb', hab⟩
    rw [hvx] at ha hb'
    rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Set.pair_comm _ _
    · exact absurd rfl hab
  · rw [Set.mem_singleton_iff.1 he]
    exact ⟨elV ul 0, elV ul 1, rfl, by simp [hvx], by simp [hvx], huv⟩

theorem GAMMAX_MCELL2 (V X : Set V3) (ul : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) (_hX : X = mcell2 V ul)
    (_hn : ¬nullSet X) :
    gammaX V X lmfun =
      volume.real X - (2 * mm1 / Real.pi) * (sol (elV ul 0) X + sol (elV ul 1) X) +
        (8 * mm2 / Real.pi) * lmfun (hl [elV ul 0, elV ul 1]) *
          dihX V X (elV ul 0, elV ul 1) := by
  classical
  obtain ⟨hvx, huv, hedg⟩ := MCELL2_VX_PROPS V X ul _hs _hp _hb _hX _hn
  have hTS : totalSolid V X = sol (elV ul 0) X + sol (elV ul 1) X := by
    have hfin : ({elV ul 0, elV ul 1} : Set V3).Finite := by simp
    rw [totalSolid, hvx, setSum, dite_eq_left hfin,
      show hfin.toFinset = {elV ul 0, elV ul 1} by ext z; simp, Finset.sum_pair huv]
  have hms : X ∈ mcellSet V := ⟨2, ul, _hX ▸ BumpP4.MCELL2 V ul, _hb⟩
  have hedg_in : ({elV ul 0, elV ul 1} : Set V3) ∈ edgeX V X := by rw [hedg]; simp
  have heps := Classical.epsilon_spec
    (p := fun r : V3 × V3 => ({elV ul 0, elV ul 1} : Set V3) = {r.1, r.2})
    ⟨(elV ul 0, elV ul 1), rfl⟩
  have hEdge : (setSum (edgeX V X) fun e =>
      if e ∈ edgeX V X then
        let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
        dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2])
      else 0) = dihX V X (elV ul 0, elV ul 1) * lmfun (hl [elV ul 0, elV ul 1]) := by
    have hfin : (edgeX V X).Finite := by rw [hedg]; simp
    rw [setSum, dite_eq_left hfin,
      show hfin.toFinset = {{elV ul 0, elV ul 1}} by ext e; simp [hedg],
      Finset.sum_singleton, ite_eq_left_iff.2 fun h => absurd hedg_in h]
    dsimp only
    rcases Set.pair_eq_pair_iff.1 heps with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
    · rw [← h1, ← h2, ← DIHX_SYM V X (elV ul 0) (elV ul 1) _hp _hs hms hedg_in,
        HL_2, HL_2, dist_comm]
  rw [gammaX, hTS, hEdge]; ring

theorem BALL_DIFF_RCONE_GT (u0 u1 p : V3) (a r : ℝ)
    (hp : p ∈ Metric.ball u0 r \ rconeGt u0 u1 a) (ha : 0 ≤ a) :
    p ⬝ᵥ (u1 - u0) ≤ u0 ⬝ᵥ (u1 - u0) + r * a * dist u1 u0 := by
  have hd : dist p u0 < r := hp.1
  have hle : (p - u0) ⬝ᵥ (u1 - u0) ≤ dist p u0 * dist u1 u0 * a := le_of_not_gt hp.2
  have hsplit : p ⬝ᵥ (u1 - u0) = (p - u0) ⬝ᵥ (u1 - u0) + u0 ⬝ᵥ (u1 - u0) := by
    rw [p21_sub_dot_whole]; ring
  have hprod := mul_le_mul_of_nonneg_right hd.le (mul_nonneg (dist_nonneg (x := u1) (y := u0)) ha)
  linarith

theorem BALL_DIFF_RCONE_GT_BISECTOR (u0 u1 p : V3) (r h : ℝ)
    (hp : p ∈ Metric.ball u0 r \ rconeGt u0 u1 (h / r))
    (hdist : 2 * h = dist u1 u0) (hr : 0 < r) :
    dist p u0 ≤ dist p u1 := by
  have hh : 0 ≤ h := by linarith [dist_nonneg (x := u1) (y := u0)]
  have hkey := BALL_DIFF_RCONE_GT u0 u1 p (h / r) r hp (div_nonneg hh hr.le)
  have hmul : r * (h / r) * dist u1 u0 = 2 * h * h := by
    rw [mul_div_cancel₀ _ hr.ne', ← hdist]
    ring
  have hnorm : ‖u1 - u0‖ ^ 2 / 2 = 2 * h * h := by rw [← dist_eq_norm, ← hdist]; ring
  rw [p21_dist_le_half2, p21_sub_dot_whole]; linarith

theorem MCELL1_EXPLICIT (V X : Set V3) (ul : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) (hX : X = mcell1 V ul)
    (hn : ¬nullSet X) :
    X = (rogers V ul ∩ Metric.closedBall (hdV ul) (Real.sqrt 2)) \
      rconeGt (hdV ul) (hdV ul.tail) (hl (truncateSimplex 1 ul) / Real.sqrt 2) := by
  by_cases hcond : Real.sqrt 2 ≤ hl ul
  · rw [hX, mcell1, ite_eq_left_iff.2 fun h => absurd hcond h]
  · exact absurd (by rw [hX, mcell1, ite_eq_right_iff.2 fun h => absurd h hcond]; exact
    measure_empty) hn

theorem NULLSET_MCELL1 (V : Set V3) (ul : List V3) (_hp : Packing V)
    (_hs : saturated V) (_hb : barV V 3 ul) (h1 : ¬nullSet (mcell1 V ul)) :
    ¬nullSet (rogers V ul) := fun hnull =>
  h1 (measure_mono_null (by rw [MCELL1_EXPLICIT V _ ul _hs _hp _hb rfl h1]; exact fun _ hx =>
    hx.1.1) hnull)

theorem MCELL1_VOL_RESTRICT (V X : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell1 V ul)
    (hn : ¬nullSet X) :
    volume.real X = volume.real (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) := by
  have hcent : hdV ul = elV ul 0 := by cases ul <;> rfl
  have hsub : X \ (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) ⊆
      Metric.sphere (elV ul 0) (Real.sqrt 2) := fun x ⟨hxX, hxnb⟩ => by
    have hnb : ¬ dist x (elV ul 0) < Real.sqrt 2 := fun h => hxnb ⟨hxX, h⟩
    rw [MCELL1_EXPLICIT V X ul hs hp hb hX hn] at hxX
    have hcb : dist x (elV ul 0) ≤ Real.sqrt 2 := hcent ▸ hxX.1.2
    exact Metric.mem_sphere.2 (le_antisymm hcb (not_lt.1 hnb))
  have hvol0 := measure_mono_null hsub (Measure.addHaar_sphere volume (elV ul 0) (Real.sqrt 2))
  have hEQ : volume X = volume (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) :=
    le_antisymm (by
      calc volume X = volume ((X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) ∪
              (X \ (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)))) := by
            rw [Set.union_sdiff_self, Set.union_eq_right.2 Set.inter_subset_left]
        _ ≤ volume (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) + 0 :=
            hvol0 ▸ measure_union_le _ _
        _ = _ := add_zero _) (measure_mono Set.inter_subset_left)
  rw [Measure.real_def, Measure.real_def, hEQ]

/-! ## 4-point convex hull vs `affGe` and non-coplanarity -/

private lemma p21_mem_affGe_of_mem {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
    (hv : v ∈ s ∪ t) : v ∈ affGe s t := by
  have hvF : v ∈ hfin.toFinset := hfin.mem_toFinset.2 hv
  refine ⟨fun p => if p = v then 1 else 0, hfin, ?_, fun p _ => by dsimp; split_ifs <;> norm_num,
    ?_⟩
  · rw [Finset.sum_eq_single v (fun p _ hp => by simp [hp]) (fun h => absurd hvF h)]; simp
  · rw [Finset.sum_eq_single v (fun p _ hp => by simp [hp]) (fun h => absurd hvF h)]; simp

private lemma p21_convex_affGe {s t : Set V3} (hfin : (s ∪ t).Finite) :
    Convex ℝ (affGe s t) := by
  rintro x ⟨f1, _, hx1, hx2, hx3⟩ y ⟨f2, _, hy1, hy2, hy3⟩ a b ha hb hab
  refine ⟨fun p => a * f1 p + b * f2 p, hfin, ?_, fun p hp => add_nonneg (mul_nonneg ha (hx2 p hp))
    (mul_nonneg hb (hy2 p hp)), ?_⟩
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hx1, hy1]
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx3, hy3, mul_one, hab]

private lemma p21_ne_of_notCoplanar {w0 w1 w2 w3 : V3}
    (hcp : ¬Coplanar ({w0, w1, w2, w3} : Set V3)) :
    w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 := by
  have hcol : ∀ {x y p q : V3}, x = y → ({w0, w1, w2, w3} : Set V3) ⊆ {x, y, p, q} → False :=
    fun {x _ p q} hxy hsub => hcp ⟨x, p, q, fun z hz => by
      subst hxy; rcases hsub hz with rfl | rfl | rfl | rfl <;> exact mem_affineSpan ℝ (by simp)⟩
  refine ⟨fun h => hcol h (by intro z hz; simp at hz ⊢; tauto),
    fun h => hcol h (by intro z hz; simp at hz ⊢; tauto),
    fun h => hcol h (by intro z hz; simp at hz ⊢; tauto),
    fun h => hcol h (by intro z hz; simp at hz ⊢; tauto),
    fun h => hcol h (by intro z hz; simp at hz ⊢; tauto),
    fun h => hcol h (by intro z hz; simp at hz ⊢; tauto)⟩

theorem p21_mem_affineSpan_of_sum {p0 p1 p2 x : V3} {c0 c1 c2 : ℝ}
    (hsum : c0 + c1 + c2 = 1) (hx : x = c0 • p0 + c1 • p1 + c2 • p2) :
    x ∈ (affineSpan ℝ ({p0, p1, p2} : Set V3) : Set V3) := by
  refine (mem_affineSpan_iff_exists (k := ℝ)).2 ⟨p2, by simp, x - p2, ?_, by simp⟩
  rw [vectorSpan_def, show x - p2 = c0 • (p0 - p2) + c1 • (p1 - p2) by
    rw [hx]
    calc (c0 • p0 + c1 • p1 + c2 • p2) - p2
        = (c0 • p0 + c1 • p1 + c2 • p2) - (c0 + c1 + c2) • p2 := by rw [hsum, one_smul]
      _ = _ := by module]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p0, by simp, p2, by simp, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p1, by simp, p2, by simp, rfl⟩))

private lemma p21_coeff_unique {w0 w1 w2 w3 : V3}
    (hcp : ¬Coplanar ({w0, w1, w2, w3} : Set V3)) {t0 t1 t2 t3 s0 s1 s2 s3 : ℝ}
    (htsum : t0 + t1 + t2 + t3 = 1) (hssum : s0 + s1 + s2 + s3 = 1)
    (hy : t0 • w0 + t1 • w1 + t2 • w2 + t3 • w3 = s0 • w0 + s1 • w1 + s2 • w2 + s3 • w3) :
    t0 = s0 ∧ t1 = s1 ∧ t2 = s2 ∧ t3 = s3 := by
  have hvec : (t0 - s0) • w0 + (t1 - s1) • w1 + (t2 - s2) • w2 + (t3 - s3) • w3 = 0 := by
    have h0 : (t0 • w0 + t1 • w1 + t2 • w2 + t3 • w3) - (s0 • w0 + s1 • w1 + s2 • w2 + s3 • w3) = 0
      :=
      sub_eq_zero.2 hy
    calc
      _ = (t0 • w0 + t1 • w1 + t2 • w2 + t3 • w3) -
          (s0 • w0 + s1 • w1 + s2 • w2 + s3 • w3) := by module
      _ = 0 := h0
  have key : ∀ (e a b c : V3) (de da db dc : ℝ), de ≠ 0 → da + db + dc + de = 0 →
      da • a + db • b + dc • c + de • e = 0 → ({w0, w1, w2, w3} : Set V3) ⊆ {e, a, b, c} → False :=
    fun e a b c de da db dc hde hs hv hS => hcp ⟨a, b, c, fun z hz => by
      have he : e ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) :=
        p21_mem_affineSpan_of_sum (c0 := -da / de) (c1 := -db / de) (c2 := -dc / de)
          (by field_simp; linarith) (by
            have hde' : de • e = -(da • a + db • b + dc • c) := eq_neg_of_add_eq_zero_right hv
            calc e = de⁻¹ • (de • e) := by rw [smul_smul, inv_mul_cancel₀ hde, one_smul]
              _ = de⁻¹ • -(da • a + db • b + dc • c) := by rw [hde']
              _ = _ := by module)
      rcases hS hz with rfl | rfl | rfl | rfl
      · exact he
      · exact mem_affineSpan ℝ (by simp)
      · exact mem_affineSpan ℝ (by simp)
      · exact mem_affineSpan ℝ (by simp)⟩
  have h0 : t0 - s0 = 0 := by_contra fun h => key w0 w1 w2 w3 (t0 - s0) (t1 - s1) (t2 - s2) (t3 -
    s3)
    h (by linarith) (by linear_combination (norm := module) hvec) le_rfl
  have h1 : t1 - s1 = 0 := by_contra fun h => key w1 w0 w2 w3 (t1 - s1) (t0 - s0) (t2 - s2) (t3 -
    s3)
    h (by linarith) (by linear_combination (norm := module) hvec) (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto)
  have h2 : t2 - s2 = 0 := by_contra fun h => key w2 w0 w1 w3 (t2 - s2) (t0 - s0) (t1 - s1) (t3 -
    s3)
    h (by linarith) (by linear_combination (norm := module) hvec) (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto)
  have h3 : t3 - s3 = 0 := by linarith
  exact ⟨sub_eq_zero.1 h0, sub_eq_zero.1 h1, sub_eq_zero.1 h2, sub_eq_zero.1 h3⟩

private lemma p21_affGe_4_char {s t : Set V3} {w0 w1 w2 w3 : V3}
    (hd : w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3)
    (hu : s ∪ t = {w0, w1, w2, w3}) (y : V3) :
    y ∈ affGe s t ↔ ∃ c0 c1 c2 c3 : ℝ,
      (w0 ∈ t → 0 ≤ c0) ∧ (w1 ∈ t → 0 ≤ c1) ∧ (w2 ∈ t → 0 ≤ c2) ∧ (w3 ∈ t → 0 ≤ c3) ∧
      c0 + c1 + c2 + c3 = 1 ∧ y = c0 • w0 + c1 • w1 + c2 • w2 + c3 • w3 := by
  have hfin : (s ∪ t).Finite := by rw [hu]; simp
  have hF : hfin.toFinset = {w0, w1, w2, w3} :=
    Finset.coe_inj.1 (by rw [hfin.coe_toFinset, hu]; simp)
  have h0 : w0 ∉ ({w1, w2, w3} : Finset V3) := by simp [hd.1, hd.2.1, hd.2.2.1]
  have h1 : w1 ∉ ({w2, w3} : Finset V3) := by simp [hd.2.2.2.1, hd.2.2.2.2.1]
  have h2 : w2 ∉ ({w3} : Finset V3) := by simp [hd.2.2.2.2.2]
  constructor
  · rintro ⟨f, _, hy, hpos, hsum⟩
    rw [hF, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      at hy hsum
    exact ⟨f w0, f w1, f w2, f w3, hpos w0, hpos w1, hpos w2, hpos w3,
      by linarith, by rw [hy]; module⟩
  · rintro ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hsum, hy⟩
    refine ⟨fun w => if w = w0 then c0 else if w = w1 then c1 else if w = w2 then c2 else c3,
      hfin, ?_, fun w hw => ?_, ?_⟩
    · rw [hF, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_singleton]
      simp only [↓reduceIte, hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.1.symm,
        hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm]
      rw [hy]; module
    · have hmem : w ∈ ({w0, w1, w2, w3} : Set V3) := hu ▸ Set.mem_union_right s hw
      rcases hmem with rfl | rfl | rfl | rfl
      · simpa using hc0 hw
      · simpa [hd.1.symm] using hc1 hw
      · simpa [hd.2.1.symm, hd.2.2.2.1.symm] using hc2 hw
      · simpa [hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm] using hc3 hw
    · rw [hF, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_singleton]
      simp only [↓reduceIte, hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.1.symm,
        hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm]; linarith

private lemma p21_mem_hull4 {w0 w1 w2 w3 y : V3} {c0 c1 c2 c3 : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hcsum : c0 + c1 + c2 + c3 = 1) (hy : y = c0 • w0 + c1 • w1 + c2 • w2 + c3 • w3) :
    y ∈ convexHull ℝ ({w0, w1, w2, w3} : Set V3) :=
  mem_convexHull_of_exists_fintype ![c0, c1, c2, c3] ![w0, w1, w2, w3]
    (fun i => by fin_cases i <;> simp [hc0, hc1, hc2, hc3])
    (by simpa [Fin.sum_univ_four] using hcsum)
    (fun i => by fin_cases i <;> simp)
    (by simp [Fin.sum_univ_four, hy])

theorem CONVEX_HULL_4_AFF_GE (w0 w1 w2 w3 : V3) (hcp : ¬Coplanar ({w0, w1, w2, w3} : Set V3)) :
    convexHull ℝ ({w0, w1, w2, w3} : Set V3) =
      affGe ({w0} : Set V3) {w1, w2, w3} ∩
        affGe ({w1, w2, w3} : Set V3) ({w0} : Set V3) := by
  have hd := p21_ne_of_notCoplanar hcp
  have hu1 : ({w0} : Set V3) ∪ {w1, w2, w3} = {w0, w1, w2, w3} := Set.singleton_union
  have hu2 : ({w1, w2, w3} : Set V3) ∪ {w0} = {w0, w1, w2, w3} := by
    ext; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hfin1 : (({w0} : Set V3) ∪ {w1, w2, w3}).Finite := by simp
  have hfin2 : (({w1, w2, w3} : Set V3) ∪ {w0}).Finite := by simp
  refine Set.Subset.antisymm (convexHull_min (fun z hz =>
    ⟨p21_mem_affGe_of_mem hfin1 (hu1.symm ▸ hz), p21_mem_affGe_of_mem hfin2 (hu2.symm ▸ hz)⟩)
    ((p21_convex_affGe hfin1).inter (p21_convex_affGe hfin2))) fun y hy => ?_
  obtain ⟨t0, t1, t2, t3, _, ht1, ht2, ht3, htsum, hty⟩ := (p21_affGe_4_char hd hu1 y).1 hy.1
  obtain ⟨s0, s1, s2, s3, hs0, _, _, _, hssum, hsy⟩ := (p21_affGe_4_char hd hu2 y).1 hy.2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := p21_coeff_unique hcp htsum hssum (hty.symm.trans hsy)
  exact p21_mem_hull4 (hs0 rfl) (ht1 (by simp)) (ht2 (by simp)) (ht3 (by simp)) htsum hty

theorem CONVEX_HULL_SCALE (w0 w1 w2 w3 w : V3) (t : ℝ)
    (hcp : ¬Coplanar ({w0, w1, w2, w3} : Set V3)) (hw : w ∈ convexHull ℝ ({w0, w1, w2, w3} : Set
      V3))
    (ht : 0 ≤ t)
    (hmem : w0 + t • (w - w0) ∈ affGe ({w1, w2, w3} : Set V3) ({w0} : Set V3)) :
    w0 + t • (w - w0) ∈ convexHull ℝ ({w0, w1, w2, w3} : Set V3) := by
  have hd := p21_ne_of_notCoplanar hcp
  have hu1 : ({w0} : Set V3) ∪ {w1, w2, w3} = {w0, w1, w2, w3} := Set.singleton_union
  have hu2 : ({w1, w2, w3} : Set V3) ∪ {w0} = {w0, w1, w2, w3} := by
    ext; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [CONVEX_HULL_4_AFF_GE w0 w1 w2 w3 hcp] at hw
  obtain ⟨u0, u1, u2, u3, _, hu1', hu2', hu3', husum, huw⟩ := (p21_affGe_4_char hd hu1 w).1 hw.1
  obtain ⟨s0, s1, s2, s3, hs0, _, _, _, hssum, hsy⟩ :=
    (p21_affGe_4_char hd hu2 (w0 + t • (w - w0))).1 hmem
  have hc0 : (1 - t + t * u0) + t * u1 + t * u2 + t * u3 = 1 := by
    linear_combination t * husum
  have hvec : w0 + t • (w - w0) =
      (1 - t + t * u0) • w0 + (t * u1) • w1 + (t * u2) • w2 + (t * u3) • w3 := by rw [huw]; module
  obtain ⟨hc0eq, -, -, -⟩ := p21_coeff_unique hcp hc0 hssum (hvec.symm.trans hsy)
  exact p21_mem_hull4 (hc0eq ▸ hs0 rfl) (mul_nonneg ht (hu1' (by simp)))
    (mul_nonneg ht (hu2' (by simp))) (mul_nonneg ht (hu3' (by simp))) hc0 hvec

theorem IMAGE_4_EXPLICIT {B : Type*} (f : ℕ → B) :
    {f i | i ≤ 3} = {f 0, f 1, f 2, f 3} := by
  ext y
  exact ⟨fun ⟨i, hi, hy⟩ => by interval_cases i <;> simp [hy.symm],
    fun h => by rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, by norm_num, rfl⟩⟩

theorem NOT_COPLANAR_OMEGA_LIST_N (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (h1 : ¬nullSet (mcell1 V ul)) :
    ¬Coplanar {omegaListN V ul i | i ≤ 3} := by
  have _ := hp; have _ := hs
  rintro ⟨p, q, r, hsub⟩
  have hlen : ul.length = 4 := hb.1
  have hspan : rogers V ul ⊆ (affineSpan ℝ ({p, q, r} : Set V3) : Set V3) :=
    (convexHull_subset_affineSpan _).trans (affineSpan_le.2 fun _ ⟨j, hj, hx⟩ =>
      hx ▸ hsub ⟨j, by simp only [Set.mem_ofPred_eq] at hj; omega, rfl⟩)
  have hsub1 : mcell1 V ul ⊆ rogers V ul := by
    rw [mcell1]; split_ifs
    · exact Set.sdiff_subset.trans Set.inter_subset_left
    · exact Set.empty_subset _
  have haffsub : (affineSpan ℝ ({p, q, r} : Set V3) : Set V3) ⊆
      ((AffineSubspace.mk' p (Submodule.span ℝ ({q - p, r - p} : Set V3)) : AffineSubspace ℝ V3) :
        Set V3) := by
    refine affineSpan_le.2 fun z hz => ?_
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    rcases hz with rfl | rfl | rfl
    · simp
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact h1 (measure_mono_null (hsub1.trans (hspan.trans haffsub)) (p21_volume_mk'_span2_zero ..))

theorem NOT_COPLANAR_R3 (s : Set V3) (h : ¬Coplanar s) :
    (affineSpan ℝ s : Set V3) = Set.univ := by
  have hne : s ≠ ∅ := fun he => h (he ▸ coplanar_empty)
  have hge3 : 3 ≤ affDim s := by
    by_contra hle; exact h (AFF_DIM_LE_2_IMP_COPLANAR s (by omega))
  have hfr : Module.finrank ℝ (vectorSpan ℝ s) = 3 := by
    have hle := (Submodule.finrank_mono (le_top : vectorSpan ℝ s ≤ ⊤)).trans_eq
      ((finrank_top ℝ V3).trans finrank_euclideanSpace_fin)
    rw [affDim_ne_empty hne] at hge3; omega
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have htop : affineSpan ℝ s = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, mem_affineSpan ℝ hx⟩).1
      (direction_affineSpan ℝ s ▸ Submodule.eq_top_of_finrank_eq
        (hfr.trans finrank_euclideanSpace_fin.symm))
  rw [htop]; rfl

theorem BARV_DISTINCT (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturated V)
    (hb : barV V 1 ul) : elV ul 0 ≠ elV ul 1 := by
  have _ := hp; have _ := hs
  have hlen : ul.length = 2 := hb.1
  rcases ul with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
  intro heq
  have h1 : affDim (voronoiList V [a, b]) + 2 = 4 := by
    simpa using (hb.2 [a, b] ⟨⟨[], rfl⟩, by simp⟩).2.2
  have h2 : affDim (voronoiList V [a]) + 1 = 4 := by
    simpa using (hb.2 [a] ⟨⟨[b], rfl⟩, by simp⟩).2.2
  have hset : ([a, b].toFinset : Set V3) = ([a] : List V3).toFinset := by
    ext x; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => h.elim id fun h' => h'.trans heq.symm, Or.inl⟩
  rw [show voronoiList V [a, b] = voronoiList V [a] by rw [voronoiList, voronoiList, hset]] at h1
  omega

/-! ## `OMEGA_LIST_BISECTOR` and `MCELL1_RADIAL` / `TSKAJXY_1` -/

private lemma p21_omega4_ncp (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (h1 : ¬nullSet (mcell1 V ul)) :
    ¬Coplanar ({hdV ul, omegaListN V ul 1, omegaListN V ul 2, omegaListN V ul 3} : Set V3) := by
  have h := NOT_COPLANAR_OMEGA_LIST_N V ul hp hs hb h1
  rwa [IMAGE_4_EXPLICIT] at h

private lemma p21_omega_dist_eq (V : Set V3) (ul : List V3) (hb : barV V 3 ul)
    (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    dist (omegaListN V ul j) (elV ul 0) = dist (omegaListN V ul j) (elV ul 1) := by
  have htr1 : truncateSimplex 1 ul = [elV ul 0, elV ul 1] := by
    obtain ⟨a, b, c, d, rfl⟩ := BARV_3_EXPLICIT V ul hb
    exact (TRUNCATE_SIMPLEX_EXPLICIT_1 a b c d).2.2
  have hmem := VORONOI_SET_SUBSET V ((truncateSimplex 1 ul).toFinset : Set V3)
    ((truncateSimplex j ul).toFinset : Set V3)
    (TRUNCATE_SIMPLEX_SUBSET ul j 1 hj1 (by have := hb.1; omega))
    (OMEGA_LIST_N_IN_VORONOI_LIST V ul 3 j hb hj3)
  have hsub : ((truncateSimplex 1 ul).toFinset : Set V3) ⊆ V :=
    BARV_SUBSET V 1 _ (TRUNCATE_SIMPLEX_BARV V 1 3 ul hb (by omega))
  rw [htr1] at hmem hsub
  have h0 : omegaListN V ul j ∈ voronoiClosed V (elV ul 0) :=
    hmem _ ⟨elV ul 0, by simp, rfl⟩
  have h1 : omegaListN V ul j ∈ voronoiClosed V (elV ul 1) :=
    hmem _ ⟨elV ul 1, by simp, rfl⟩
  exact le_antisymm (h0 (elV ul 1) (hsub (by simp)))
    (h1 (elV ul 0) (hsub (by simp)))

theorem OMEGA_LIST_BISECTOR (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (h1 : ¬nullSet (mcell1 V ul)) :
    affGe {omegaListN V ul 1, omegaListN V ul 2, omegaListN V ul 3} ({elV ul 0} : Set V3)
      = bisLe (elV ul 0) (elV ul 1) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  set L : List V3 := [u0, u1, u2, u3]
  have hncp : ¬Coplanar ({u0, omegaListN V L 1, omegaListN V L 2, omegaListN V L 3} : Set V3) :=
    p21_omega4_ncp V L hp hs hb h1
  have hd := p21_ne_of_notCoplanar hncp
  have hd01 : u0 ≠ u1 := BARV_DISTINCT V [u0, u1] hp hs
    ((TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2 ▸ TRUNCATE_SIMPLEX_BARV V 1 3 L hb (by omega))
  have hk : 0 < ‖u1 - u0‖ ^ 2 / 2 :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hd01.symm |> norm_ne_zero_iff.2)) two_pos
  have hdot : ∀ i, 1 ≤ i → i ≤ 3 → (omegaListN V L i - u0) ⬝ᵥ (u1 - u0) = ‖u1 - u0‖ ^ 2 / 2 :=
    fun i hi1 hi3 => by
      have hdeq := p21_omega_dist_eq V L hb i hi1 hi3
      exact le_antisymm ((p21_dist_le_half2 _ u0 u1).1 hdeq.le)
        (by
          have := (p21_dist_le_half2 (omegaListN V L i) u1 u0).1 hdeq.symm.le
          rw [show ‖u0 - u1‖ ^ 2 = ‖u1 - u0‖ ^ 2 by rw [norm_sub_rev]] at this
          rw [p21_norm_sq, p21_dot_apply, p21_dot_apply] at this ⊢
          simp only [p21_apply_sub, Pi.sub_apply] at this ⊢; linarith)
  have hhalf : ∀ (x : V3) (s0 s1 s2 s3 : ℝ), s0 + s1 + s2 + s3 = 1 →
      x = s0 • u0 + s1 • omegaListN V L 1 + s2 • omegaListN V L 2 + s3 • omegaListN V L 3 →
      (0 ≤ s0 ↔ dist x u0 ≤ dist x u1) := fun x s0 s1 s2 s3 hsum hxy => by
    have hxd : x - u0 = s1 • (omegaListN V L 1 - u0) + s2 • (omegaListN V L 2 - u0) +
        s3 • (omegaListN V L 3 - u0) := by
      rw [hxy, show s0 = 1 - s1 - s2 - s3 by linarith]; module
    have hdotx : (x - u0) ⬝ᵥ (u1 - u0) = (1 - s0) * (‖u1 - u0‖ ^ 2 / 2) := by
      rw [hxd, p21_add_dot, p21_add_dot, p21_smul_dot, p21_smul_dot, p21_smul_dot,
        hdot 1 (by omega) (by omega), hdot 2 (by omega) (by omega), hdot 3 (by omega) (by omega)]
      have : s1 + s2 + s3 = 1 - s0 := by linarith
      linear_combination this * (‖u1 - u0‖ ^ 2 / 2)
    rw [p21_dist_le_half2, hdotx]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  have hu2 : ({omegaListN V L 1, omegaListN V L 2, omegaListN V L 3} : Set V3) ∪ {u0} =
      {u0, omegaListN V L 1, omegaListN V L 2, omegaListN V L 3} := by
    ext; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  ext x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨s0, s1, s2, s3, hs0, _, _, _, hssum, hsy⟩ := (p21_affGe_4_char hd hu2 x).1 hx
    exact (hhalf x s0 s1 s2 s3 hssum hsy).1 (hs0 rfl)
  · have hspan : Submodule.span ℝ (Set.range ![omegaListN V L 1 - u0,
        omegaListN V L 2 - u0, omegaListN V L 3 - u0]) = ⊤ := by
      have htop : vectorSpan ℝ ({u0, omegaListN V L 1, omegaListN V L 2, omegaListN V L 3} : Set V3)
        = ⊤ := by
        rw [← direction_affineSpan,
          show affineSpan ℝ ({u0, omegaListN V L 1, omegaListN V L 2, omegaListN V L 3} : Set V3) =
            ⊤ by
            rw [AffineSubspace.ext_iff, AffineSubspace.top_coe]; exact NOT_COPLANAR_R3 _ hncp,
          AffineSubspace.direction_top]
      refine le_antisymm le_top (htop ▸ ?_)
      rw [vectorSpan_eq_span_vsub_set_left (k := ℝ) (Set.mem_insert u0 _), Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      simp only [vsub_eq_sub]
      rcases hy with rfl | rfl | rfl | rfl
      · simp
      · exact neg_sub (omegaListN V L 1) u0 ▸ Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact neg_sub (omegaListN V L 2) u0 ▸ Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact neg_sub (omegaListN V L 3) u0 ▸ Submodule.neg_mem _ (Submodule.subset_span ⟨2, rfl⟩)
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ) (x := x - u0)).1
      (hspan ▸ Submodule.mem_top)
    have hxy : x = (1 - (t 0 + t 1 + t 2)) • u0 + t 0 • omegaListN V L 1 +
        t 1 • omegaListN V L 2 + t 2 • omegaListN V L 3 := by
      have ht' : x - u0 = t 0 • (omegaListN V L 1 - u0) + t 1 • (omegaListN V L 2 - u0) +
          t 2 • (omegaListN V L 3 - u0) := by simpa [Fin.sum_univ_three] using ht.symm
      calc x = u0 + (x - u0) := by abel
        _ = _ := by rw [ht']; module
    have hsum : (1 - (t 0 + t 1 + t 2)) + t 0 + t 1 + t 2 = 1 := by ring
    exact (p21_affGe_4_char hd hu2 x).2 ⟨_, t 0, t 1, t 2,
      fun _ => (hhalf x _ _ _ _ hsum hxy).2 hx,
      fun h => absurd (Set.mem_singleton_iff.1 h) hd.1.symm,
      fun h => absurd (Set.mem_singleton_iff.1 h) hd.2.1.symm,
      fun h => absurd (Set.mem_singleton_iff.1 h) hd.2.2.1.symm, hsum, hxy⟩

theorem DIFF_INTER (X Y Z : Set V3) : (X \ Y) ∩ Z = (X ∩ Z) \ Y := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto

theorem BARV3_TRUNC1 (V : Set V3) (ul : List V3) (hb : barV V 3 ul) :
    truncateSimplex 1 ul = [elV ul 0, elV ul 1] := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  exact (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2

private lemma p21_rcone_gt_scale {u0 u1 u : V3} {a t : ℝ} (ht : 0 < t)
    (h : u0 + u ∈ rconeGt u0 u1 a) : u0 + t • u ∈ rconeGt u0 u1 a := by
  simp only [rconeGt, Set.mem_ofPred_eq, add_sub_cancel_left, dist_eq_norm] at h ⊢
  rw [p21_smul_dot, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have := mul_lt_mul_of_pos_left h ht; linarith

theorem MCELL1_RADIAL (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell1 V ul) (hn : ¬nullSet X) :
    radialNorm (Real.sqrt 2) (elV ul 0) (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  let L : List V3 := [u0, u1, u2, u3]
  change radialNorm (Real.sqrt 2) u0 (X ∩ Metric.ball u0 (Real.sqrt 2))
  have h1 : ¬nullSet (mcell1 V L) := hX ▸ hn
  have hncp : ¬Coplanar ({u0, omegaListN V L 1, omegaListN V L 2, omegaListN V L 3} : Set V3) :=
    p21_omega4_ncp V L hp hs hb h1
  have hreq : rogers V L = convexHull ℝ ({u0, omegaListN V L 1, omegaListN V L 2, omegaListN V L 3}
    : Set V3) := by
    rw [rogers]; congr 1; ext y
    refine ⟨fun ⟨j, hj, hy⟩ => by
      have hj4 : j < 4 := hj; interval_cases j <;> simp [← hy, omegaListN, hdV, L],
      fun hy => by
        rcases hy with rfl | rfl | rfl | rfl
        · exact ⟨0, by simp [L], rfl⟩
        · exact ⟨1, by simp [L], rfl⟩
        · exact ⟨2, by simp [L], rfl⟩
        · exact ⟨3, by simp [L], rfl⟩⟩
  refine ⟨Set.inter_subset_right, fun u ⟨hx, _⟩ t ht htn => ?_⟩
  have hballmem : u0 + t • u ∈ Metric.ball u0 (Real.sqrt 2) := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht] using htn
  have hXeq := MCELL1_EXPLICIT V X L hs hp hb hX hn
  rw [hXeq] at hx ⊢
  obtain ⟨⟨hR, -⟩, hcon⟩ := hx
  have hnotcone : u0 + t • u ∉ rconeGt u0 u1 (hl (truncateSimplex 1 L) / Real.sqrt 2) := fun hm =>
    hcon (by
      have := p21_rcone_gt_scale (div_pos one_pos ht) hm
      rwa [smul_smul, one_div_mul_cancel ht.ne', one_smul] at this)
  refine ⟨⟨⟨?_, Metric.ball_subset_closedBall hballmem⟩, hnotcone⟩, hballmem⟩
  rw [hreq] at hR ⊢
  have hbis : u0 + t • u ∈ affGe {omegaListN V L 1, omegaListN V L 2, omegaListN V L 3} {u0} := by
    rw [show u0 = elV L 0 from rfl, OMEGA_LIST_BISECTOR V L hp hs hb h1]
    exact BALL_DIFF_RCONE_GT_BISECTOR u0 u1 (u0 + t • u) (Real.sqrt 2) (hl (truncateSimplex 1 L))
      ⟨hballmem, hnotcone⟩
      (by rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, HL_2 u0 u1, dist_comm]; ring)
      (Real.sqrt_pos.2 two_pos)
  simpa [add_sub_cancel_left] using CONVEX_HULL_SCALE u0 (omegaListN V L 1) (omegaListN V L 2)
    (omegaListN V L 3) (u0 + u) t hncp hR ht.le (by simpa [add_sub_cancel_left] using hbis)

theorem MCELL1_SOL_RESTRICT (V X : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell1 V ul)
    (hn : ¬nullSet X) :
    sol (elV ul 0) X =
      sol (elV ul 0) (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) := by
  have hmeas2 : MeasurableSet (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) := by
    rw [hX, BumpP4.MCELL1]; exact (MEASURABLE_MCELL V ul 1 hs hp hb).inter
      Metric.isOpen_ball.measurableSet
  have hrad := MCELL1_RADIAL V X ul hs hp hb hX hn
  have hbb : (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) ∩ Metric.ball (elV ul 0) (Real.sqrt 2) =
      X ∩ Metric.ball (elV ul 0) (Real.sqrt 2) := by rw [Set.inter_assoc, Set.inter_self]
  rw [sol_spec (Real.sqrt_pos.2 two_pos) hmeas2 hrad,
    sol_spec (Real.sqrt_pos.2 two_pos) (hbb.symm ▸ hmeas2) (hbb.symm ▸ hrad), hbb]

theorem CONV_CONVEX_HULL (s : Set V3) : Convex ℝ s ↔ (convexHull ℝ s : Set V3) = s :=
  ⟨fun h => Subset.antisymm (convexHull_min le_rfl h) (subset_convexHull ℝ s),
   fun h => h ▸ convex_convexHull ℝ s⟩

theorem MCELL1_VOL (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell1 V ul) (hn : ¬nullSet X) :
    volume.real X = Real.sqrt 2 ^ 3 / 3 * sol (elV ul 0) X := by
  have hmeas : MeasurableSet (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) := by
    rw [hX, BumpP4.MCELL1]; exact (MEASURABLE_MCELL V ul 1 hs hp hb).inter
      Metric.isOpen_ball.measurableSet
  rw [MCELL1_VOL_RESTRICT V X ul hs hp hb hX hn,
    sol_spec (Real.sqrt_pos.2 two_pos) hmeas (MCELL1_RADIAL V X ul hs hp hb hX hn)]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  field_simp

theorem TSKAJXY_1 (V : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) : gammaX V (mcell1 V ul) lmfun ≥ 0 := by
  by_cases hnull : nullSet (mcell1 V ul)
  · rw [GAMMAX_NULLSET V lmfun (mcell1 V ul) ul 1 hs hp hb (BumpP4.MCELL1 V ul) hnull]
  have hv := GAMMAX_MCELL1 V (mcell1 V ul) ul hs hp hb rfl hnull
  have hv1 := MCELL1_VOL V (mcell1 V ul) ul hs hp hb rfl hnull
  have hsolnn : 0 ≤ sol (elV ul 0) (mcell1 V ul) := by
    have hpos : 0 < Real.sqrt 2 ^ 3 / 3 := by positivity
    have hvn : 0 ≤ volume.real (mcell1 V ul) := ENNReal.toReal_nonneg
    nlinarith
  have h8 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_two, pow_one, Real.mul_self_sqrt two_pos.le]
  have hdiff : 0 ≤ Real.sqrt 2 ^ 3 / 3 - 2 * mm1 / Real.pi := by
    rw [h8, sub_nonneg, div_le_div_iff₀ Real.pi_pos (by norm_num)]
    linarith [HJKDESR1a_1cell]
  rw [ge_iff_le, hv, hv1,
    show Real.sqrt 2 ^ 3 / 3 * sol (elV ul 0) (mcell1 V ul) -
        2 * mm1 / Real.pi * sol (elV ul 0) (mcell1 V ul) =
      sol (elV ul 0) (mcell1 V ul) * (Real.sqrt 2 ^ 3 / 3 - 2 * mm1 / Real.pi) by ring]
  exact mul_nonneg hsolnn hdiff

end Kepler.Text
end
