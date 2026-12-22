/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: TrigHelpersCompat, DihedralBridge
module

public import LeanPool.Kepler.Geom.LuneVolume
public import LeanPool.Kepler.Text.Fan.TopologyFan
public import LeanPool.Kepler.Text.Local.PentHexDirect.TrigHelpers
public import LeanPool.Kepler.Text.Trig.SphereKit
public import Mathlib.Data.Matrix.Mul

/-! ### Section: `TrigHelpersCompat` -/

@[expose] public section

section
namespace Kepler.Text

open Kepler.Geom

theorem taum_sym_cases2_p19 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y2 y1 y3 y5 y4 y6 = taum y1 y2 y3 y4 y5 y6 ∧
      taum y1 y3 y2 y4 y6 y5 = taum y1 y2 y3 y4 y5 y6 ∧
      taum y3 y1 y2 y6 y4 y5 = taum y1 y2 y3 y4 y5 y6 ∧
      taum y3 y2 y1 y6 y5 y4 = taum y1 y2 y3 y4 y5 y6 :=
  Kepler.Text.Local.PentHexDirect.taum_sym_cases2_p19 y1 y2 y3 y4 y5 y6

theorem xrr_sym_p22 (y1 y2 y6 : ℝ) : xrr y1 y2 y6 = xrr y2 y1 y6 :=
  Kepler.Text.Local.PentHexDirect.xrr_sym_p22 y1 y2 y6

theorem derived_form_xrr_p22 (y1 y2 y6 : ℝ) :
    derivedForm (0 < y1 ∧ 0 < y2) (fun q => xrr y1 y2 q) (8 * y6 / (y1 * y2)) y6
      Set.univ :=
  Kepler.Text.Local.PentHexDirect.derived_form_xrr_p22 y1 y2 y6

theorem delta_x_xrr_p22 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (hy3 : y3 ≠ 0) :
    deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) =
      64 * deltaY y1 y2 y3 y4 y5 y6 / (y1 * y2 * y3) ^ 2 :=
  Kepler.Text.Local.PentHexDirect.delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3

theorem delta_x4_dim_reduction_p22 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : y1 ≠ 0)
    (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0) :
    deltaX4 4 4 4 (8 * (1 - (y2 * y2 + y3 * y3 - y4 * y4) / (2 * y2 * y3)))
        (8 * (1 - (y1 * y1 + y3 * y3 - y5 * y5) / (2 * y1 * y3)))
        (8 * (1 - (y1 * y1 + y2 * y2 - y6 * y6) / (2 * y1 * y2))) =
      16 * yOfX deltaX4 y1 y2 y3 y4 y5 y6 / (y1 * y1 * y2 * y3) :=
  Kepler.Text.Local.PentHexDirect.delta_x4_dim_reduction_p22 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3

theorem xrr_bounds_2_p22 (y1 y2 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy6 : 0 < y6) :
    (0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) ↔
      0 < xrr y1 y2 y6 ∧ xrr y1 y2 y6 < 16) :=
  Kepler.Text.Local.PentHexDirect.xrr_bounds_2_p22 y1 y2 y6 hy1 hy2 hy6

theorem dih_y_mono_p22 (y1 y2 y3 y4 y5 y6 y4' : ℝ)
    (hle : y4 ≤ y4') (hy1 : 0 < y1) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hd' : 0 ≤ deltaY y1 y2 y3 y4' y5 y6) :
    dihY y1 y2 y3 y4 y5 y6 ≤ dihY y1 y2 y3 y4' y5 y6 :=
  Kepler.Text.Local.PentHexDirect.dih_y_mono_p22 y1 y2 y3 y4 y5 y6 y4' hle hy1 hy4 hd hd'

theorem DELTA_Y_POS_4POINTS (v0 v1 v2 v3 : V3) :
    0 ≤ deltaY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3)
      (dist v1 v3) (dist v1 v2) :=
  Kepler.Text.Local.PentHexDirect.DELTA_Y_POS_4POINTS v0 v1 v2 v3

/-- Partial derivative of the tetrahedral determinant in its first squared edge length. -/
noncomputable def deltaX1f_p11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x4 * (-x1 + x2 + x3 - x4 + x5 + x6) - x1 * x4 +
    x2 * x5 + x3 * x6 - x2 * x6 - x3 * x5

/-- Larger quadratic root for the first squared edge length at a prescribed determinant. -/
noncomputable def edge2FlatD_x1f_p11 (d x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  quadraticRootPlus x4 (-(deltaX1f_p11 0 x2 x3 x4 x5 x6))
    (d - deltaX 0 x2 x3 x4 x5 x6)

theorem delta_x1_decreasing_p11 {x1 x2 x3 x4 x5 x6 x1' : ℝ} (hle : x1 ≤ x1')
    (hx4 : 0 ≤ x4) :
    deltaX1f_p11 x1' x2 x3 x4 x5 x6 ≤ deltaX1f_p11 x1 x2 x3 x4 x5 x6 :=
  Kepler.Text.Local.PentHexDirect.delta_x1_decreasing_p11 hle hx4

theorem edge2_flatD_x1_expanded_p11 (d x2 x3 x4 x5 x6 : ℝ) :
    edge2FlatD_x1f_p11 d x2 x3 x4 x5 x6 =
      (deltaX1f_p11 0 x2 x3 x4 x5 x6 +
        Real.sqrt (upsX x2 x3 x4 * upsX x4 x5 x6 - 4 * x4 * d)) /
        (2 * x4) :=
  Kepler.Text.Local.PentHexDirect.edge2_flatD_x1_expanded_p11 d x2 x3 x4 x5 x6

theorem edge2_flatD_x1_continuous_p11 {x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 < upsX x2 x3 x4) (h2 : 0 < upsX x4 x5 x6) (hx4 : 0 < x4) :
    ContinuousAt (fun q => edge2FlatD_x1f_p11 0 q x3 x4 x5 x6) x2 :=
  Kepler.Text.Local.PentHexDirect.edge2_flatD_x1_continuous_p11 h1 h2 hx4

theorem edge2_flatD_x1_works_p11 {x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 ≤ upsX x2 x3 x4) (h2 : 0 ≤ upsX x4 x5 x6) (hx4 : x4 ≠ 0) :
    deltaX (edge2FlatD_x1f_p11 0 x2 x3 x4 x5 x6) x2 x3 x4 x5 x6 = 0 :=
  Kepler.Text.Local.PentHexDirect.edge2_flatD_x1_works_p11 h1 h2 hx4

/-! ### Additional transitive `LocalAuto11/19/38` tiny utilities consumed by LP/Tame/Kc -/

/-- Box implication that holds if a coordinate lies outside its interval or the target holds. -/
def ineq_p11 : List (ℝ × ℝ × ℝ) → Prop → Prop
  | [], u => u
  | (p, x, q) :: t, u => x < p ∨ q < x ∨ ineq_p11 t u

theorem sol0Pos_p19 : 0 < sol0 := by
  have h2 : (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
  have h3 : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [h2]; exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h4 : Real.arccos (1 / 2) < Real.arccos (1 / 3) :=
    Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have h5 : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  linarith

theorem dihY_swap23_p19 (a b c d e f : ℝ) :
    dihY a b c d e f = dihY a c b d f e := by
  have hD2 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := fun _ _ _ _ _ _ =>
    by simp only [deltaX]; ring
  have hD4 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x3 x2 x4 x6 x5 := fun _ _ _ _ _ _ =>
    by simp only [deltaX4]; ring
  change dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (f * f)
      = dihXf (a * a) (c * c) (b * b) (d * d) (f * f) (e * e)
  unfold dihXf
  rw [hD2 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f),
    hD4 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f)]

theorem taum_sym2 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y2 y1 y3 y5 y4 y6 ∧
    taum y1 y2 y3 y4 y5 y6 = taum y1 y3 y2 y4 y6 y5 :=
  ⟨(taum_sym_cases2_p19 y1 y2 y3 y4 y5 y6).1.symm,
   (taum_sym_cases2_p19 y1 y2 y3 y4 y5 y6).2.1.symm⟩

theorem FORALL_BIJ_SQUARE_p11 {P : ℝ → Prop} {ym yM : ℝ} (h1 : 0 ≤ ym)
    (h2 : 0 ≤ yM) :
    ((∀ x, ym * ym ≤ x ∧ x ≤ yM * yM → P x) ↔
      ∀ y, ym ≤ y ∧ y ≤ yM → P (y * y)) := by
  constructor
  · intro hP y hy
    obtain ⟨hy1, hy2⟩ := hy
    exact hP (y * y) ⟨by nlinarith, by nlinarith⟩
  · intro hP x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hx0 : 0 ≤ x := by nlinarith [sq_nonneg ym, hx1]
    have hy4 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    have e1 : ym ≤ Real.sqrt x := by
      have hle : Real.sqrt (ym * ym) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx1
      rwa [Real.sqrt_mul_self h1] at hle
    have e2 : Real.sqrt x ≤ yM := by
      have hle : Real.sqrt x ≤ Real.sqrt (yM * yM) := Real.sqrt_le_sqrt hx2
      rwa [Real.sqrt_mul_self h2] at hle
    have hv := hP (Real.sqrt x) ⟨e1, e2⟩
    have hx' : x = Real.sqrt x * Real.sqrt x := hy4.symm
    rw [hx']
    exact hv

theorem REAL_WLOG_DS_LEMMA_p11 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h23 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6 ↔ P y1 y3 y2 y4 y6 y5)
    (h56 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6 ↔ P y1 y5 y6 y4 y2 y3)
    (hmax : ∀ y1 y2 y3 y4 y5 y6 : ℝ, y3 ≤ y2 → y5 ≤ y2 → y6 ≤ y2 →
      P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6
  have hne : ({y2, y3, y5, y6} : Finset ℝ).Nonempty := ⟨y2, by simp⟩
  have ha1 : ({y2, y3, y5, y6} : Finset ℝ).max' hne ∈ {y2, y3, y5, y6} :=
    Finset.max'_mem _ hne
  have ha2 : ∀ x ∈ ({y2, y3, y5, y6} : Finset ℝ),
      x ≤ ({y2, y3, y5, y6} : Finset ℝ).max' hne := fun x hx => Finset.le_max' _ x hx
  rcases Finset.mem_insert.mp ha1 with heq | ha1
  · have b3 := ha2 y3 (by simp); rw [heq] at b3
    have b5 := ha2 y5 (by simp); rw [heq] at b5
    have b6 := ha2 y6 (by simp); rw [heq] at b6
    exact hmax y1 y2 y3 y4 y5 y6 b3 b5 b6
  rcases Finset.mem_insert.mp ha1 with heq | ha1
  · have b2 := ha2 y2 (by simp); rw [heq] at b2
    have b5 := ha2 y5 (by simp); rw [heq] at b5
    have b6 := ha2 y6 (by simp); rw [heq] at b6
    rw [← h23 y1 y3 y2 y4 y6 y5]
    exact hmax y1 y3 y2 y4 y6 y5 b2 b6 b5
  rcases Finset.mem_insert.mp ha1 with heq | ha1
  · have b2 := ha2 y2 (by simp); rw [heq] at b2
    have b3 := ha2 y3 (by simp); rw [heq] at b3
    have b6 := ha2 y6 (by simp); rw [heq] at b6
    rw [← h56 y1 y5 y6 y4 y2 y3]
    exact hmax y1 y5 y6 y4 y2 y3 b6 b2 b3
  · rcases Finset.mem_singleton.mp ha1 with heq
    have b2 := ha2 y2 (by simp); rw [heq] at b2
    have b3 := ha2 y3 (by simp); rw [heq] at b3
    have b5 := ha2 y5 (by simp); rw [heq] at b5
    rw [← h56 y1 y5 y6 y4 y2 y3, ← h23 y1 y6 y5 y4 y3 y2]
    exact hmax y1 y6 y5 y4 y3 y2 b5 b3 b2

private theorem quadRootPlus_works_compat {a b c : ℝ} (ha : a ≠ 0)
    (hD : 0 ≤ b ^ 2 - 4 * a * c) :
    a * quadraticRootPlus a b c ^ 2 + b * quadraticRootPlus a b c + c = 0 := by
  have hsq : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := by
    rw [pow_two]; exact Real.mul_self_sqrt hD
  have hden : ((2:ℝ) * a) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero ha)
  have key : ((2:ℝ) * a) ^ 2 * (a * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) /
      ((2:ℝ) * a)) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) /
      ((2:ℝ) * a)) + c)
      = a * Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 - a * b ^ 2 + 4 * a ^ 2 * c := by
    field_simp
    ring
  rw [hsq] at key
  have key2 : ((2:ℝ) * a) ^ 2 * (a * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) /
      ((2:ℝ) * a)) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) /
      ((2:ℝ) * a)) + c) = 0 := by rw [key]; ring
  rcases mul_eq_zero.mp key2 with h0 | h0
  · exact absurd h0 hden
  · exact h0

private theorem quadratic_root_exists_compat {a b c x : ℝ} (ha : 0 < a)
    (h : a * x ^ 2 + b * x + c ≤ 0) :
    ∃ y, x ≤ y ∧ a * y ^ 2 + b * y + c = 0 := by
  have key : (b + 2 * a * x) ^ 2 - 4 * a * (a * x ^ 2 + b * x + c)
      = b ^ 2 - 4 * a * c := by ring
  have hD : 0 ≤ b ^ 2 - 4 * a * c := by
    have h1 : 0 ≤ (2 * a * x + b) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ -4 * a * (a * x ^ 2 + b * x + c) := by nlinarith
    nlinarith [h1, h2]
  have hX : 0 ≤ -(4 * a * (a * x ^ 2 + b * x + c)) := by nlinarith
  have hnum : 0 ≤ -(b + 2 * a * x) + Real.sqrt ((b + 2 * a * x) ^ 2
      - 4 * a * (a * x ^ 2 + b * x + c)) := by
    have hmono : Real.sqrt ((b + 2 * a * x) ^ 2)
        ≤ Real.sqrt ((b + 2 * a * x) ^ 2 - 4 * a * (a * x ^ 2 + b * x + c)) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg (b + 2 * a * x), hX])
    have habs : b + 2 * a * x ≤ Real.sqrt ((b + 2 * a * x) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]; exact le_abs_self (a := b + 2 * a * x)
    linarith
  have ha2 : 0 ≤ (2:ℝ) * a := by linarith
  refine ⟨x + quadraticRootPlus a (b + 2 * a * x) (a * x ^ 2 + b * x + c),
    ?_, ?_⟩
  · unfold quadraticRootPlus
    exact le_add_of_nonneg_right (div_nonneg hnum ha2)
  · have hw := quadRootPlus_works_compat (a := a) (b := b + 2 * a * x)
      (c := a * x ^ 2 + b * x + c) (by linarith) (by rw [key]; exact hD)
    set q := quadraticRootPlus a (b + 2 * a * x) (a * x ^ 2 + b * x + c)
    calc a * (x + q) ^ 2 + b * (x + q) + c
        = a * q ^ 2 + (b + 2 * a * x) * q + (a * x ^ 2 + b * x + c) := by ring
      _ = 0 := hw

theorem delta_y_root_exists_p11 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) (hy1 : 0 < y1) (hy4 : 0 < y4) :
    ∃ y4', y4 ≤ y4' ∧ deltaY y1 y2 y3 y4' y5 y6 = 0 := by
  have hy4nn : 0 ≤ y4 := le_of_lt hy4
  have hx1p : 0 < y1 * y1 := by nlinarith
  have hquad : ∀ z : ℝ, deltaX (y1 * y1) (y2 * y2) (y3 * y3) z (y5 * y5) (y6 * y6)
      = (-(y1 * y1)) * z ^ 2 + deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) 0 (y5 * y5) (y6 * y6) * z
        + deltaX (y1 * y1) (y2 * y2) (y3 * y3) 0 (y5 * y5) (y6 * y6) := by
    intro z; simp only [deltaX, deltaX4]; ring
  obtain ⟨x4', hx4'1, hx4'2⟩ := quadratic_root_exists_compat
    (a := y1 * y1) (b := -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) 0 (y5 * y5) (y6 * y6))
    (c := -deltaX (y1 * y1) (y2 * y2) (y3 * y3) 0 (y5 * y5) (y6 * y6))
    (x := y4 * y4) hx1p (by have := hquad (y4 * y4); unfold deltaY at h; linarith)
  have hx4'0 : 0 ≤ x4' := by nlinarith [sq_nonneg y4, hx4'1]
  refine ⟨Real.sqrt x4', ?_, ?_⟩
  · have h1 : Real.sqrt (y4 * y4) ≤ Real.sqrt x4' := Real.sqrt_le_sqrt hx4'1
    rwa [Real.sqrt_mul_self hy4nn] at h1
  · have hsq : Real.sqrt x4' * Real.sqrt x4' = x4' := Real.mul_self_sqrt hx4'0
    change deltaX (y1 * y1) (y2 * y2) (y3 * y3) (Real.sqrt x4' * Real.sqrt x4')
      (y5 * y5) (y6 * y6) = 0
    rw [hsq, hquad x4']; linarith

end Kepler.Text
end

/-! ### Section: `DihedralBridge` -/
section
/-!
# Clash-Free 4-Point Dihedral Angle Bridge (`DIHV_EQ_DIH_Y`)

Self-contained re-host of the 4-point tetrahedral dihedral identity
`dihV v0 v1 v2 v3 = dihY (dist v0 v1) ... (dist v1 v2)` and its companions:
- `DIH_Y_NN_B` (`terminal.hl:114`): nonnegativity of analytic `dihY`;
- `DELTA_Y_POS_4POINTS_B` (`terminal.hl:537`): Cayley-Menger determinant nonnegativity for 4 points;
- `DIHV_EQ_DIH_Y_4PT_B`: geometric `dihV` equals analytic `dihY` under non-collinearity;
- `DIHV_NN_4PT_B`: nonnegativity of `dihV` at a proper tetrahedron.

Avoids importing `Kepler.Text.Local.Scs.Defs` (whose `rho` homograph would collide with
`IneqClosureDefs.rho` in packing and LP consumers).
-/


namespace Kepler.Text

open Kepler.Geom Set

/-- verbatim twin: LocalAuto38 `half_pi_add_atn2_nn_p38` -/
private theorem half_pi_add_atn2_nn_p38 {x y : ℝ} (hx : 0 ≤ x) :
    (0 : ℝ) ≤ Real.pi / 2 + atn2 x y := by
  rw [atn2]
  split
  · have h := Real.neg_pi_div_two_lt_arctan (y / x)
    linarith
  split
  · have h := Real.arctan_lt_pi_div_two (x / y)
    linarith [Real.pi_pos, h]
  split
  · have hxy : x / y ≤ 0 := by
      refine div_nonpos_of_nonneg_of_nonpos hx ?_
      linarith
    have h1 : Real.arctan (x / y) ≤ 0 := Real.arctan_le_zero.mpr hxy
    linarith
  · have h := Real.pi_pos
    linarith

/-- copied: LocalAuto38:309 -/
theorem DIH_Y_NN_B :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      0 < y1 → 0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
      0 ≤ dihY y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6 _ _
  change 0 ≤ Real.pi / 2 + atn2
      (Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (y4 * y4) (y5 * y5) (y6 * y6)))
      (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))
  exact half_pi_add_atn2_nn_p38 (Real.sqrt_nonneg _)

private theorem p38_coe_sub (a b : V3) :
    ((a - b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) - (b : Fin 3 → ℝ) := rfl

private theorem p38_coe_smul (t : ℝ) (a : V3) :
    ((t • a : V3) : Fin 3 → ℝ) = t • (a : Fin 3 → ℝ) := rfl

private theorem p38_coe_zero : ((0 : V3) : Fin 3 → ℝ) = 0 := rfl

/-- Helper (2026-09-28): the cosine law — `2·(x⬝y)` from the squared
lengths. -/
private theorem p38_cos_law (x y : V3) :
    2 * (x ⬝ᵥ y) = ‖x‖ * ‖x‖ + ‖y‖ * ‖y‖ - dist x y * dist x y := by
  have h1 : dist x y * dist x y
      = ((x - y : V3) : Fin 3 → ℝ) ⬝ᵥ ((x - y : V3) : Fin 3 → ℝ) := by
    rw [dist_eq_norm, ← pow_two]
    exact norm_sq_eq_dot (x - y)
  have h2 : ‖x‖ * ‖x‖ = (x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ) := by
    rw [← norm_sq_eq_dot, pow_two]
  have h3 : ‖y‖ * ‖y‖ = (y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ) := by
    rw [← norm_sq_eq_dot, pow_two]
  rw [h1, h2, h3, p38_coe_sub]
  simp only [dotProduct_sub, dotProduct_comm]
  ring

/-- Helper (2026-09-28): the analytic rendering `π/2 + atn2 s (−t) =
arccos (t / √(s²+t²))` on the nondegenerate half-plane `0 ≤ s`,
`0 < s² + t²`. -/
private theorem p38_atn2_arccos {s t : ℝ} (hs : 0 ≤ s) (hr : 0 < s ^ 2 + t ^ 2) :
    Real.pi / 2 + atn2 s (-t) = Real.arccos (t / Real.sqrt (s * s + t * t)) := by
  have hr0 : 0 < s * s + t * t := by
    have h9 : s * s = s ^ 2 := by ring
    have h10 : t * t = t ^ 2 := by ring
    rw [h9, h10]
    exact hr
  have hr' : Real.sqrt (s * s + t * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr0)
  rw [atn2]
  split
  · next h =>
    -- branch `|−t| < s`: atn2 = arctan (−t/s)
    have hs1 : 0 < s := by
      rcases abs_lt.mp h with ⟨h1, h2⟩
      have h9 : -t = -1 * t := by ring
      linarith
    have hden : Real.sqrt (1 + (-(t / s)) ^ 2) = Real.sqrt (s * s + t * t) / s := by
      have he : 1 + (-(t / s)) ^ 2 = (s * s + t * t) / (s * s) := by
        field_simp
      rw [he, Real.sqrt_div (by positivity : (0:ℝ) ≤ s * s + t * t),
        Real.sqrt_mul_self (le_of_lt hs1)]
    have hcos : t / Real.sqrt (s * s + t * t)
        = Real.cos (Real.pi / 2 + Real.arctan (-(t / s))) := by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arctan,
        hden]
      field_simp [show s ≠ 0 from ne_of_gt hs1, hr']
      ring
    rw [hcos, show -t / s = -(t / s) from by ring]
    exact (Real.arccos_cos
      (x := Real.pi / 2 + Real.arctan (-(t / s)))
      (by linarith [Real.neg_pi_div_two_lt_arctan (-(t / s))])
      (by linarith [Real.arctan_lt_pi_div_two (-(t / s))])).symm
  · next h1 =>
    split
    · next h2 =>
      -- branch `0 < −t`: atn2 = π/2 − arctan (s/(−t))
      have hyt : t < 0 := by
        have h9 : -t = -1 * t := by ring
        linarith
      have ht0 : (t : ℝ) ≠ 0 := ne_of_lt hyt
      have hden : Real.sqrt (1 + (s / -t) ^ 2) = Real.sqrt (s * s + t * t) / -t := by
        have he : 1 + (s / -t) ^ 2 = (s * s + t * t) / (t * t) := by
          rw [div_pow, show (-t) ^ 2 = t ^ 2 from by ring,
            eq_div_iff (mul_ne_zero ht0 ht0)]
          field_simp
          ring
        rw [he, Real.sqrt_div (by positivity : (0:ℝ) ≤ s * s + t * t),
          show (t * t) = t ^ 2 from by ring, Real.sqrt_sq_eq_abs, abs_of_neg hyt]
      have hcos : t / Real.sqrt (s * s + t * t)
          = Real.cos (Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t))) := by
        have eA : Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t))
            = Real.pi - Real.arctan (s / -t) := by ring
        rw [eA, Real.cos_pi_sub, Real.cos_arctan, hden]
        field_simp [ht0, hr']
      rw [hcos]
      have hA0 : 0 ≤ s / -t := div_nonneg hs (le_of_lt h2)
      exact (Real.arccos_cos
        (x := Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t)))
        (by linarith [Real.arctan_nonneg.mpr hA0, Real.arctan_lt_pi_div_two (s / -t),
          Real.pi_pos])
        (by linarith [Real.arctan_nonneg.mpr hA0, Real.arctan_lt_pi_div_two (s / -t),
          Real.pi_pos])).symm
    · next h3 =>
      split
      · next h4 =>
        -- branch `−t < 0`: atn2 = −π/2 − arctan (s/(−t))
        have hyt : 0 < t := by
          have h9 : -t = -1 * t := by ring
          linarith
        have ht0 : (t : ℝ) ≠ 0 := ne_of_gt hyt
        have hden : Real.sqrt (1 + (s / -t) ^ 2) = Real.sqrt (s * s + t * t) / t := by
          have he : 1 + (s / -t) ^ 2 = (s * s + t * t) / (t * t) := by
            rw [div_pow, show (-t) ^ 2 = t ^ 2 from by ring,
              eq_div_iff (mul_ne_zero ht0 ht0)]
            field_simp
            ring
          rw [he, Real.sqrt_div (by positivity : (0:ℝ) ≤ s * s + t * t),
            show (t * t) = t ^ 2 from by ring, Real.sqrt_sq_eq_abs, abs_of_pos hyt]
        have hcos : t / Real.sqrt (s * s + t * t)
            = Real.cos (Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t))) := by
          have eA : Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t))
              = -(Real.arctan (s / -t)) := by ring
          rw [eA, Real.cos_neg, Real.cos_arctan, hden]
          field_simp [ht0, hr']
        rw [hcos]
        have hA0 : s / -t ≤ 0 := div_nonpos_of_nonneg_of_nonpos hs (le_of_lt h4)
        have hA1 : Real.arctan (s / -t) ≤ 0 := by
          have h2x : 0 ≤ -(s / -t) := by linarith
          have h3x := Real.arctan_nonneg.mpr h2x
          rw [Real.arctan_neg] at h3x
          linarith
        exact (Real.arccos_cos
          (x := Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t)))
          (by linarith)
          (by linarith [Real.neg_pi_div_two_lt_arctan (s / -t), Real.pi_pos])).symm
      · next h5 =>
        -- junk branch: `−t = 0` and `s = 0` contradict `0 < s² + t²`
        exfalso
        have h6 : -t = 0 := le_antisymm (not_lt.mp h3) (not_lt.mp h5)
        have ht0 : t = 0 := by
          have h9 : -t = -1 * t := by ring
          linarith
        have h7 : s = 0 := by
          have h8 : ¬ (0 < s) := fun hc => h1 (by simpa [h6] using hc)
          linarith
        rw [h7, ht0] at hr0
        norm_num at hr0
/-- Helper (2026-09-28): `ups_x` in Gram form from `2p = a + b − f`. -/
private theorem p38_upsX_gram (a b f p : ℝ) (h : 2 * p = a + b - f) :
    upsX a b f = 4 * (a * b - p * p) := by
  simp only [upsX]
  linear_combination (2 * p + a + b - f) * h

/-- Helper (2026-09-28): `delta_x4` is `4·(a·r_normalized − p_normalized·q_normalized)` in Gram
form. -/
private theorem p38_deltaX4_gram (a b c d e f p q r : ℝ)
    (hp : 2 * p = a + b - f) (hq : 2 * q = a + c - e) (hr : 2 * r = b + c - d) :
    deltaX4 a b c d e f = 4 * (a * r - p * q) := by
  have hd : d = b + c - 2 * r := by linarith
  have he : e = a + c - 2 * q := by linarith
  have hf : f = a + b - 2 * p := by linarith
  subst hd; subst he; subst hf
  simp only [deltaX4]
  ring

/-- Helper (2026-09-28): `4·x1·delta_x + delta_x4² =
ups_x(x1,x2,x6)·ups_x(x1,x3,x5)`. -/
private theorem p38_ups_delta (a b c d e f p q r : ℝ)
    (hp : 2 * p = a + b - f) (hq : 2 * q = a + c - e) (hr : 2 * r = b + c - d) :
    4 * a * deltaX a b c d e f + deltaX4 a b c d e f ^ 2 =
      upsX a b f * upsX a c e := by
  have hd : d = b + c - 2 * r := by linarith
  have he : e = a + c - 2 * q := by linarith
  have hf : f = a + b - 2 * p := by linarith
  subst hd; subst he; subst hf
  simp only [deltaX, deltaX4, upsX]
  ring

/-- Helper (proved here 2026-09-28): the Gram-form of `delta_x` with the
Gram entries given directly (`2p = a+b−f`, `2q = a+c−e`, `2r = b+c−d`). -/
private theorem p38_deltaX_gram_aux (a b c d e f p q r : ℝ)
    (hp : 2 * p = a + b - f) (hq : 2 * q = a + c - e) (hr : 2 * r = b + c - d) :
    deltaX a b c d e f =
      4 * (a * (b * c - r ^ 2) - p * (p * c - q * r) + q * (p * r - b * q)) := by
  have hd : d = b + c - 2 * r := by linarith
  have he : e = a + c - 2 * q := by linarith
  have hf : f = a + b - 2 * p := by linarith
  subst hd; subst he; subst hf
  simp only [deltaX]
  ring

/-- Helper (proved here 2026-09-28): the Gram determinant of three vectors
equals the determinant of the matrix with those rows, squared — hence
nonnegative. -/
private theorem p38_det_gram_eq (u v w : Fin 3 → ℝ) :
    u ⬝ᵥ u * (v ⬝ᵥ v * w ⬝ᵥ w - (v ⬝ᵥ w) ^ 2)
      - (u ⬝ᵥ v) * ((u ⬝ᵥ v) * w ⬝ᵥ w - (u ⬝ᵥ w) * (v ⬝ᵥ w))
      + (u ⬝ᵥ w) * ((u ⬝ᵥ v) * (v ⬝ᵥ w) - v ⬝ᵥ v * (u ⬝ᵥ w))
      = Matrix.det
          (Matrix.of fun i j =>
            (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i ⬝ᵥ
              (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) j) := by
  rw [Matrix.det_fin_three]
  simp [dotProduct, Matrix.of_apply, mul_comm]
  ring

private theorem p38_det_gram_nn (u v w : Fin 3 → ℝ) :
    0 ≤ u ⬝ᵥ u * (v ⬝ᵥ v * w ⬝ᵥ w - (v ⬝ᵥ w) ^ 2)
      - (u ⬝ᵥ v) * ((u ⬝ᵥ v) * w ⬝ᵥ w - (u ⬝ᵥ w) * (v ⬝ᵥ w))
      + (u ⬝ᵥ w) * ((u ⬝ᵥ v) * (v ⬝ᵥ w) - v ⬝ᵥ v * (u ⬝ᵥ w)) := by
  have hdet := p38_det_gram_eq u v w
  have hGM : (Matrix.of fun i j =>
      (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i ⬝ᵥ
        (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) j)
      = (Matrix.of fun i j => (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i j) *
        (Matrix.of fun i j => (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) j i) := by
    ext i j
    simp [Matrix.mul_apply, dotProduct, Matrix.of_apply]
  have hdMt : Matrix.det (Matrix.of fun i j =>
      (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) j i)
      = Matrix.det (Matrix.of fun i j =>
        (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i j) := by
    rw [← show Matrix.transpose (Matrix.of fun i j =>
          (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) j i)
        = (Matrix.of fun i j => (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i j) from rfl,
      Matrix.det_transpose]
  rw [hdet, hGM, Matrix.det_mul, hdMt]
  linarith [sq_nonneg (Matrix.det (Matrix.of fun i j =>
    (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i j)), pow_two (Matrix.det (Matrix.of
    fun i j => (![u, v, w] : Fin 3 → (Fin 3 → ℝ)) i j))]

/-- Helper (2026-09-28): Cayley–Menger nonnegativity for a tetrahedron with
apex `0` — the `DELTA_Y_POS_4POINTS` content (that theorem now cites this
lemma; the copy here is needed because `tau3_taum` precedes it). -/
private theorem p38_deltaY_pos_4 (v0 v1 v2 v3 : V3) :
    0 ≤ deltaY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3)
      (dist v1 v3) (dist v1 v2) := by
  have hA : dist v0 v1 * dist v0 v1
      = ((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v1 - v0 : V3) : Fin 3 → ℝ) := by
    rw [dist_eq_norm, ← pow_two, norm_sub_rev]
    exact norm_sq_eq_dot (v1 - v0)
  have hB : dist v0 v2 * dist v0 v2
      = ((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ) := by
    rw [dist_eq_norm, ← pow_two, norm_sub_rev]
    exact norm_sq_eq_dot (v2 - v0)
  have hC : dist v0 v3 * dist v0 v3
      = ((v3 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ) := by
    rw [dist_eq_norm, ← pow_two, norm_sub_rev]
    exact norm_sq_eq_dot (v3 - v0)
  have hP : 2 * (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ))
      = ((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v1 - v0 : V3) : Fin 3 → ℝ)
        + ((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ)
        - dist v1 v2 * dist v1 v2 := by
    have hc := p38_cos_law (v1 - v0) (v2 - v0)
    rw [show ‖(v1 - v0 : V3)‖ = dist v0 v1 from by rw [dist_eq_norm, norm_sub_rev],
      show ‖(v2 - v0 : V3)‖ = dist v0 v2 from by rw [dist_eq_norm, norm_sub_rev]] at hc
    rw [hA, hB] at hc
    rw [show dist v1 v2 = dist (v1 - v0) (v2 - v0) from by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]]
    exact hc
  have hQ : 2 * (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
      = ((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v1 - v0 : V3) : Fin 3 → ℝ)
        + ((v3 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ)
        - dist v1 v3 * dist v1 v3 := by
    have hc := p38_cos_law (v1 - v0) (v3 - v0)
    rw [show ‖(v1 - v0 : V3)‖ = dist v0 v1 from by rw [dist_eq_norm, norm_sub_rev],
      show ‖(v3 - v0 : V3)‖ = dist v0 v3 from by rw [dist_eq_norm, norm_sub_rev]] at hc
    rw [hA, hC] at hc
    rw [show dist v1 v3 = dist (v1 - v0) (v3 - v0) from by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]]
    exact hc
  have hR : 2 * (((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
      = ((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ)
        + ((v3 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ)
        - dist v2 v3 * dist v2 v3 := by
    have hc := p38_cos_law (v2 - v0) (v3 - v0)
    rw [show ‖(v2 - v0 : V3)‖ = dist v0 v2 from by rw [dist_eq_norm, norm_sub_rev],
      show ‖(v3 - v0 : V3)‖ = dist v0 v3 from by rw [dist_eq_norm, norm_sub_rev]] at hc
    rw [hB, hC] at hc
    rw [show dist v2 v3 = dist (v2 - v0) (v3 - v0) from by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]]
    exact hc
  rw [deltaY, hA, hB, hC,
    p38_deltaX_gram_aux
      (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v1 - v0 : V3) : Fin 3 → ℝ))
      (((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ))
      (((v3 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
      (dist v2 v3 * dist v2 v3) (dist v1 v3 * dist v1 v3)
      (dist v1 v2 * dist v1 v2)
      (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ))
      (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
      (((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
      hP hQ hR]
  linarith [p38_det_gram_nn ((v1 - v0 : V3) : Fin 3 → ℝ)
    ((v2 - v0 : V3) : Fin 3 → ℝ) ((v3 - v0 : V3) : Fin 3 → ℝ)]

/-- The `DIHV_EQ_DIH_Y` bridge (2026-09-28): at a tetrahedron with apex `0`,
the geometric dihedral `dihV 0 w1 w2 w3` equals the analytic `dih_y` of the
squared-length box — both angles have cosine
`deltaX4 x / √(4·x1·deltaX x + deltaX4 x²)`.  `hΔy` is the Cayley–Menger
nonnegativity (`p38_deltaY_pos_4`). -/
private theorem p38_dihV_eq_dihY (w1 w2 w3 : V3)
    (hw1 : 0 < ‖w1‖)
    (hΔy : 0 ≤ deltaY ‖w1‖ ‖w2‖ ‖w3‖ (dist w2 w3) (dist w1 w3) (dist w1 w2))
    (hu2 : 0 < upsX (‖w1‖ * ‖w1‖) (‖w2‖ * ‖w2‖) (dist w1 w2 * dist w1 w2))
    (hu3 : 0 < upsX (‖w1‖ * ‖w1‖) (‖w3‖ * ‖w3‖) (dist w1 w3 * dist w1 w3)) :
    dihV 0 w1 w2 w3 =
      dihY ‖w1‖ ‖w2‖ ‖w3‖ (dist w2 w3) (dist w1 w3) (dist w1 w2) := by
  set a : ℝ := ‖w1‖ * ‖w1‖ with ha
  set b : ℝ := ‖w2‖ * ‖w2‖ with hb
  set c : ℝ := ‖w3‖ * ‖w3‖ with hc
  set d : ℝ := dist w2 w3 * dist w2 w3 with hd
  set e : ℝ := dist w1 w3 * dist w1 w3 with he
  set f : ℝ := dist w1 w2 * dist w1 w2 with hf
  set p : ℝ := w1 ⬝ᵥ w2 with hp
  set q : ℝ := w1 ⬝ᵥ w3 with hq
  set r : ℝ := w2 ⬝ᵥ w3 with hr
  have gA : a = w1 ⬝ᵥ w1 := by rw [ha, ← norm_sq_eq_dot, pow_two]
  have gB : b = w2 ⬝ᵥ w2 := by rw [hb, ← norm_sq_eq_dot, pow_two]
  have gC : c = w3 ⬝ᵥ w3 := by rw [hc, ← norm_sq_eq_dot, pow_two]
  have hP' : 2 * p = a + b - f := p38_cos_law w1 w2
  have hQ' : 2 * q = a + c - e := p38_cos_law w1 w3
  have hR' : 2 * r = b + c - d := p38_cos_law w2 w3
  have hU2 : upsX a b f = 4 * (a * b - p * p) := p38_upsX_gram a b f p hP'
  have hU3 : upsX a c e = 4 * (a * c - q * q) := p38_upsX_gram a c e q hQ'
  have hD4 : deltaX4 a b c d e f = 4 * (a * r - p * q) :=
    p38_deltaX4_gram a b c d e f p q r hP' hQ' hR'
  have hUD : 4 * a * deltaX a b c d e f + deltaX4 a b c d e f ^ 2
      = upsX a b f * upsX a c e := p38_ups_delta a b c d e f p q r hP' hQ' hR'
  have hap : (0:ℝ) < a := by positivity
  have hΔx : deltaX a b c d e f
      = deltaY ‖w1‖ ‖w2‖ ‖w3‖ (dist w2 w3) (dist w1 w3) (dist w1 w2) := by
    rw [deltaY, ← ha, ← hb, ← hc, ← hd, ← he, ← hf]
  have hΔ0 : 0 ≤ 4 * a * deltaX a b c d e f := by
    have h1x : 0 ≤ deltaX a b c d e f := by rw [hΔx]; exact hΔy
    exact mul_nonneg (by positivity) h1x
  have hden : 0 < 4 * a * deltaX a b c d e f + deltaX4 a b c d e f ^ 2 := by
    rw [hUD]; exact mul_pos hu2 hu3
  have hdihY : dihY ‖w1‖ ‖w2‖ ‖w3‖ (dist w2 w3) (dist w1 w3) (dist w1 w2)
      = Real.pi / 2 + atn2 (Real.sqrt (4 * a * deltaX a b c d e f))
          (-(deltaX4 a b c d e f)) := by
    rw [dihY, show ‖w1‖ * ‖w1‖ = a from ha.symm, show ‖w2‖ * ‖w2‖ = b from hb.symm,
      show ‖w3‖ * ‖w3‖ = c from hc.symm,
      show dist w2 w3 * dist w2 w3 = d from hd.symm,
      show dist w1 w3 * dist w1 w3 = e from he.symm,
      show dist w1 w2 * dist w1 w2 = f from hf.symm, dihXf]
  have hdihv0 : dihV 0 w1 w2 w3
      = arcV 0 (a • w2 - p • w1) (a • w3 - q • w1) := by
    unfold dihV
    dsimp only
    simp only [sub_zero]
    rw [dotProduct_comm w2 w1, dotProduct_comm w3 w1, ← gA, ← hp, ← hq]
  have harc : arcV 0 (a • w2 - p • w1) (a • w3 - q • w1)
      = Real.arccos (((a • w2 - p • w1 : V3) ⬝ᵥ (a • w3 - q • w1))
        / (dist (a • w2 - p • w1) (0:V3) * dist (a • w3 - q • w1) (0:V3))) := by
    rw [arcV]
    simp only [p38_coe_zero, p38_coe_sub, p38_coe_smul, sub_zero, dist_zero_right]
  have hnum : ((a • w2 - p • w1 : V3) ⬝ᵥ (a • w3 - q • w1)) = a * (a * r - p * q) := by
    simp only [p38_coe_sub, p38_coe_smul]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct]
    rw [dotProduct_comm w2 w1, ← gA, ← hp, ← hq, ← hr]
    ring
  have hab1 : 0 < a * b - p * p := by linarith
  have hab2 : 0 < a * c - q * q := by linarith
  have hnn2 : ((a • w2 - p • w1 : V3) ⬝ᵥ (a • w2 - p • w1)) = a * (a * b - p * p) := by
    simp only [p38_coe_sub, p38_coe_smul]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct]
    rw [dotProduct_comm w2 w1, ← gA, ← hp, ← gB]
    ring
  have hnn3 : ((a • w3 - q • w1 : V3) ⬝ᵥ (a • w3 - q • w1)) = a * (a * c - q * q) := by
    simp only [p38_coe_sub, p38_coe_smul]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct]
    rw [dotProduct_comm w3 w1, ← gA, ← hq, ← gC]
    ring
  have hdist2 : dist (a • w2 - p • w1) (0:V3) = Real.sqrt (a * (a * b - p * p)) := by
    rw [dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_dot]
    exact congrArg Real.sqrt hnn2
  have hdist3 : dist (a • w3 - q • w1) (0:V3) = Real.sqrt (a * (a * c - q * q)) := by
    rw [dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_dot]
    exact congrArg Real.sqrt hnn3
  have hden' : dist (a • w2 - p • w1) (0:V3) * dist (a • w3 - q • w1) (0:V3)
      = a * Real.sqrt ((a * b - p * p) * (a * c - q * q)) := by
    rw [hdist2, hdist3]
    calc Real.sqrt (a * (a * b - p * p)) * Real.sqrt (a * (a * c - q * q))
        = Real.sqrt ((a * (a * b - p * p)) * (a * (a * c - q * q))) :=
          (Real.sqrt_mul (by positivity : (0:ℝ) ≤ a * (a * b - p * p)) _).symm
      _ = Real.sqrt ((a * a) * ((a * b - p * p) * (a * c - q * q))) := by
          rw [show (a * (a * b - p * p)) * (a * (a * c - q * q))
            = (a * a) * ((a * b - p * p) * (a * c - q * q)) from by ring]
      _ = a * Real.sqrt ((a * b - p * p) * (a * c - q * q)) := by
          rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ a * a),
            Real.sqrt_mul_self (le_of_lt hap)]
  have harg : (a * (a * r - p * q)) / (a * Real.sqrt ((a * b - p * p) * (a * c - q * q)))
      = deltaX4 a b c d e f / Real.sqrt (4 * a * deltaX a b c d e f
        + deltaX4 a b c d e f ^ 2) := by
    rw [hUD, hD4, hU2, hU3]
    have hsq16 : Real.sqrt ((4:ℝ) * (a * b - p * p) * (4 * (a * c - q * q)))
        = 4 * Real.sqrt ((a * b - p * p) * (a * c - q * q)) := by
      rw [show (4:ℝ) * (a * b - p * p) * (4 * (a * c - q * q))
            = 16 * ((a * b - p * p) * (a * c - q * q)) from by ring,
        Real.sqrt_mul (by positivity : (0:ℝ) ≤ 16)]
      have h16 : Real.sqrt 16 = 4 := by norm_num
      rw [h16]
    rw [hsq16]
    have hane : a ≠ 0 := ne_of_gt hap
    have hzne : Real.sqrt ((a * b - p * p) * (a * c - q * q)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (mul_pos hab1 hab2))
    field_simp [hane, hzne]
  rw [hdihv0, harc, hnum, hden', harg, hdihY]
  have hdens : 0 < (Real.sqrt (4 * a * deltaX a b c d e f)) ^ 2
      + deltaX4 a b c d e f ^ 2 := by
    rw [Real.sq_sqrt hΔ0]
    exact hden
  have hz := p38_atn2_arccos (s := Real.sqrt (4 * a * deltaX a b c d e f))
    (t := deltaX4 a b c d e f) (Real.sqrt_nonneg _) hdens
  rw [show Real.sqrt (4 * a * deltaX a b c d e f)
        * Real.sqrt (4 * a * deltaX a b c d e f)
      = (Real.sqrt (4 * a * deltaX a b c d e f)) ^ 2 from by ring,
    show deltaX4 a b c d e f * deltaX4 a b c d e f
      = deltaX4 a b c d e f ^ 2 from by ring,
    Real.sq_sqrt hΔ0] at hz
  exact hz.symm
/-- HOL `DELTA_Y_POS_4POINTS` (terminal.hl:537). DISCHARGED 2026-09-28:
`delta_y` is 4× the Gram determinant of the three edge vectors `v1 − v0`,
`v2 − v0`, `v3 − v0` (via `p38_deltaX_gram`), the cross terms come from
`‖x − y‖²` dot expansions, and the Gram determinant equals
`det M · det Mᵀ = det M² ≥ 0` (`p38_det_gram_nn`). -/
theorem DELTA_Y_POS_4POINTS_B (v0 v1 v2 v3 : V3) :
    0 ≤ deltaY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3)
      (dist v1 v3) (dist v1 v2) :=
  p38_deltaY_pos_4 v0 v1 v2 v3

/-! ### The public 4-point `DIHV_EQ_DIH_Y` bridge (fill wave 2026-09-30)

The apex-0 engine `p38_dihV_eq_dihY` is private; the PA21 lane
(`PackingAuto21.GAMMAX_GAMMA2_X`, the TSKAJXY3.hl:2070 assembly) consumes the
bridge in general position.  The two `¬Collinear` premises feed the matching
`0 < ups_x` factors of the engine through the Gram/Lagrange identity — the
`LocalAuto17.lean:183 upsX_pos_of_noncollinear_p17` route (`cross3`-free
re-derivation: the Gram bracket `‖v1‖²‖v2‖² − (v1·v2)²` vanishes exactly in
the Cauchy–Schwarz equality case, i.e. collinearity). -/

/-- Helper (2026-09-30, the LocalAuto17:183 `upsX_pos_of_noncollinear_p17`
twin re-mirrored on this import lane): the Gram determinant `ups_x` of an
origin-apex pair is positive as soon as the pair is non-collinear at the
origin — `ups_x = 4·(‖v1‖²‖v2‖² − (v1·v2)²)` (`p38_cos_law` + `p38_upsX_gram`),
and the bracket is forced positive by the Cauchy–Schwarz equality case. -/
private theorem p38_upsX_pos_noncollinear {v1 v2 : V3}
    (hnc : ¬ Collinear ℝ ({(0:V3), v1, v2} : Set V3)) :
    0 < upsX (‖v1‖ * ‖v1‖) (‖v2‖ * ‖v2‖) (dist v1 v2 * dist v1 v2) := by
  have hv1 : v1 ≠ 0 := by
    intro h; subst h
    exact hnc (by simpa using collinear_pair ℝ (0:V3) v2)
  have hgram : 0 < (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) - (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2) := by
    by_contra hle
    have hAB : (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) ≤ (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2) :=
      by linarith [not_lt.mp hle]
    have hcs : |v1 ⬝ᵥ v2| ≤ ‖v1‖ * ‖v2‖ := by
      rw [← inner_eq_dot]
      exact abs_real_inner_le_norm (x := v1) (y := v2)
    have hBA : (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2) ≤ (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) := by
      calc (v1 ⬝ᵥ v2) * (v1 ⬝ᵥ v2)
          = |v1 ⬝ᵥ v2| * |v1 ⬝ᵥ v2| := (abs_mul_abs_self _).symm
        _ ≤ (‖v1‖ * ‖v2‖) * (‖v1‖ * ‖v2‖) := by
            nlinarith [hcs, abs_nonneg (v1 ⬝ᵥ v2),
              mul_nonneg (norm_nonneg v1) (norm_nonneg v2)]
        _ = (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) := by ring
    have hsqm : (‖v1‖ * ‖v2‖) * (‖v1‖ * ‖v2‖)
        = (‖v1‖ * ‖v1‖) * (‖v2‖ * ‖v2‖) := by ring
    have habs : |v1 ⬝ᵥ v2| = ‖v1‖ * ‖v2‖ := by
      refine (mul_self_inj_of_nonneg (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
      rw [abs_mul_abs_self, hsqm]
      linarith
    have hinner : ‖inner ℝ v1 v2‖ = ‖v1‖ * ‖v2‖ := by
      rw [inner_eq_dot, Real.norm_eq_abs]; exact habs
    -- Bypass `List.TFAE.out` indexing differences across Lean versions via
    -- `norm_inner_eq_norm_iff`.
    have hncv2 : v2 ≠ 0 := fun h0 =>
      hnc (collinear3_iff_smul (v := (0:V3)) (w := v1) (w1 := v2) hv1 |>.mpr
        ⟨0, by simp [h0]⟩)
    rcases (norm_inner_eq_norm_iff hv1 hncv2).mp hinner with ⟨c, -, hc⟩
    exact hnc (collinear3_iff_smul (v := (0:V3)) (w := v1) (w1 := v2) hv1 |>.mpr
      ⟨c, by simpa using hc⟩)
  rw [p38_upsX_gram (‖v1‖ * ‖v1‖) (‖v2‖ * ‖v2‖) (dist v1 v2 * dist v1 v2)
    (v1 ⬝ᵥ v2) (p38_cos_law v1 v2)]
  linarith

/-- Helper (2026-09-30): `dihV` is translation invariant — the general
tetrahedron reduces to the apex-0 form of `p38_dihV_eq_dihY`. -/
private theorem p38_dihV_sub (v0 v1 v2 v3 : V3) :
    dihV v0 v1 v2 v3 = dihV 0 (v1 - v0) (v2 - v0) (v3 - v0) := by
  unfold dihV
  dsimp only
  simp only [sub_zero]

/-- Helper (2026-09-30): collinearity survives translation — the direction
the 4-point bridge needs (apex-0 triple back to general position). -/
private theorem p38_collinear_sub {v0 v1 v2 : V3}
    (h : Collinear ℝ ({(0:V3), v1 - v0, v2 - v0} : Set V3)) :
    Collinear ℝ ({v0, v1, v2} : Set V3) := by
  rw [collinear_iff_of_mem
    (show (v1 - v0 : V3) ∈ ({(0:V3), v1 - v0, v2 - v0} : Set V3) from by simp)] at h
  obtain ⟨v, hv⟩ := h
  rw [collinear_iff_of_mem (show v1 ∈ ({v0, v1, v2} : Set V3) from by simp)]
  refine ⟨v, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · obtain ⟨r, hr⟩ := hv (0:V3) (by simp)
    refine ⟨r, ?_⟩
    rw [hp]
    change v0 = r • v + v1
    have hr' : (0:V3) = r • v + (v1 - v0) := hr
    linear_combination (norm := module) hr'
  · exact ⟨0, by rw [hp]; simp⟩
  · obtain ⟨r, hr⟩ := hv (v2 - v0) (by simp)
    refine ⟨r, ?_⟩
    rw [hp]
    change v2 = r • v + v1
    have hr' : (v2 - v0 : V3) = r • v + (v1 - v0) := hr
    linear_combination (norm := module) hr'

/-- HOL `DIHV_EQ_DIH_Y` bridge, public 4-point form (2026-09-30; consumer:
PackingAuto21 `GAMMAX_GAMMA2_X`, TSKAJXY3.hl:2070).  At a tetrahedron the
geometric dihedral `dihV v0 v1 v2 v3` equals the analytic `dih_y` of the
squared-length box — both angles have cosine
`deltaX4 x / √(4·x1·deltaX x + deltaX4 x²)`; each `¬Collinear` premise feeds
the matching `0 < ups_x` factor through `p38_upsX_pos_noncollinear`. -/
theorem DIHV_EQ_DIH_Y_4PT_B (v0 v1 v2 v3 : V3)
    (h2 : ¬ Collinear ℝ ({v0, v1, v2} : Set V3))
    (h3 : ¬ Collinear ℝ ({v0, v1, v3} : Set V3)) :
    dihV v0 v1 v2 v3 =
      dihY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3)
        (dist v1 v3) (dist v1 v2) := by
  have hnc2 : ¬ Collinear ℝ ({(0:V3), v1 - v0, v2 - v0} : Set V3) :=
    fun hc => h2 (p38_collinear_sub hc)
  have hnc3 : ¬ Collinear ℝ ({(0:V3), v1 - v0, v3 - v0} : Set V3) :=
    fun hc => h3 (p38_collinear_sub hc)
  have hw1 : 0 < ‖v1 - v0‖ := by
    refine norm_pos_iff.mpr fun h0 => h2 ?_
    rw [show v1 = v0 from sub_eq_zero.mp h0]
    exact (by simpa using collinear_pair ℝ v0 v2 :
      Collinear ℝ ({v0, v0, v2} : Set V3))
  rw [p38_dihV_sub v0 v1 v2 v3,
    p38_dihV_eq_dihY (v1 - v0) (v2 - v0) (v3 - v0) hw1
      (by
        have h := p38_deltaY_pos_4 (0:V3) (v1 - v0) (v2 - v0) (v3 - v0)
        rwa [dist_zero_left, dist_zero_left, dist_zero_left] at h)
      (p38_upsX_pos_noncollinear hnc2) (p38_upsX_pos_noncollinear hnc3)]
  rw [show ‖v1 - v0‖ = dist v0 v1 from by rw [dist_eq_norm, norm_sub_rev],
    show ‖v2 - v0‖ = dist v0 v2 from by rw [dist_eq_norm, norm_sub_rev],
    show ‖v3 - v0‖ = dist v0 v3 from by rw [dist_eq_norm, norm_sub_rev],
    show dist (v2 - v0) (v3 - v0) = dist v2 v3 from by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right],
    show dist (v1 - v0) (v3 - v0) = dist v1 v3 from by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right],
    show dist (v1 - v0) (v2 - v0) = dist v1 v2 from by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]]

/-- The 4-point nonnegativity companion (2026-09-30): the geometric `dihV`
is nonnegative at a proper tetrahedron — the bridge `DIHV_EQ_DIH_Y_4PT`
plus `DIH_Y_NN` over the Cayley–Menger `DELTA_Y_POS_4POINTS`. -/
theorem DIHV_NN_4PT_B (v0 v1 v2 v3 : V3)
    (h2 : ¬ Collinear ℝ ({v0, v1, v2} : Set V3))
    (h3 : ¬ Collinear ℝ ({v0, v1, v3} : Set V3)) :
    0 ≤ dihV v0 v1 v2 v3 := by
  rw [DIHV_EQ_DIH_Y_4PT_B v0 v1 v2 v3 h2 h3]
  refine DIH_Y_NN_B _ _ _ _ _ _ (dist_pos.mpr fun h0 => h2 ?_)
    (DELTA_Y_POS_4POINTS_B v0 v1 v2 v3)
  rw [show v0 = v1 from h0]
  exact (by simpa using collinear_pair ℝ v1 v2 :
    Collinear ℝ ({v1, v1, v2} : Set V3))

end Kepler.Text
end
