/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Slim.DeltaXCorners
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2Plus
public import LeanPool.Kepler.Nli.Engines.OxCompact.ShapeBank
public import LeanPool.Kepler.Nli.Certs.LpCompact.Flat56Bridge
public import LeanPool.Kepler.Nli.Kernels.TextBridges.IneqClosureDefs
import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Tagged

/-!
# Helpers W2

Kepler.Nli.LpCompact.W2.HelpersW2 — Self-contained Analytic, Symmetry, Tag-Gated EulerTaum,
Multi-DAG, CosElim, RhazimCos, SolTan, and Fermat-1D/2D Helpers for Wave W2 (`18` theorems).

100% self-contained & orthogonal to W1/W3.
Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.W2

open OxI hiding idxGetG nthOptG
open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Slim.DeltaXCorners
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI fold_append idxGetG_append
  idxGetG_cons_top fold_append_chain sumX deltaXY vec6 mk2 mkc mks)
open Kepler.Nli.Engines.OxCompact (arctan_shift_lo dX4_S_eq)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Filter
open scoped Topology BigOperators


/-! ## 0. Internal O(1) `FoldI` & Analytic Helpers -/

private theorem pi_bounds_w2 : (3141592 / 1000000 : ℝ) < Real.pi ∧ Real.pi < (3141593 / 1000000 : ℝ)
  :=
  ⟨by have := Real.pi_gt_d6; norm_num at this ⊢; linarith,
   by have := Real.pi_lt_d6; norm_num at this ⊢; linarith⟩

private theorem sum6_vec6 (y1 y2 y3 y4 y5 y6 : ℝ) (L : Fin 6 → ℝ) :
    ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * L i =
      y1 * L 0 + y2 * L 1 + y3 * L 2 + y4 * L 3 + y5 * L 4 + y6 * L 5 := by
  simp only [Fin.sum_univ_six, vec6]

private theorem op_ok_of_all {l : List (NNode 6)}
    (hl : ∀ nd ∈ l, nd.op ≤ 7 ∨ nd.op = 11) {nd : NNode 6} (h : nd ∈ l) :
    nd.op ≤ 7 ∨ nd.op = 11 := hl nd h

/-! ## 1. Elementary Box, `upsX`, `deltaY`, `twoEulerAY`, `sqrt8`, and `rho` Helpers -/

theorem upsX_pos_tri {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < a + c) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [show upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) by
    unfold upsX; ring]
  have : 0 < a + b + c := by linarith
  have : 0 < a + b - c := by linarith
  have : 0 < a - b + c := by linarith
  have : 0 < -a + b + c := by linarith
  positivity

theorem sqrt8_le_hi : sqrt8 ≤ (2828427124747 : ℝ) / 1000000000000 := by
  unfold sqrt8; rw [Real.sqrt_le_iff]; constructor <;> norm_num

theorem lo_le_sqrt8 : (2828427124746 : ℝ) / 1000000000000 ≤ sqrt8 := by
  unfold sqrt8; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

theorem lo5_le_sqrt8 : (1414213562373 : ℝ) / 500000000000 ≤ sqrt8 := by linarith [lo_le_sqrt8]

theorem sqrt8_pos : (0 : ℝ) < sqrt8 := Real.sqrt_pos.mpr (by norm_num)

/-- `deltaY > 0` on `[2, 2.52]^3 × [2, 3] × [2, 2.52]^2`. -/
theorem deltaY_pos_252_30_4 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 40000 90000 40000 63504 40000 63504
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;> constructor <;> norm_num <;> nlinarith

/-- `deltaY > 0` on `[2, 2.52]^4 × [2, 2828427124747/10^12]^2`. -/
theorem deltaY_pos_252_s8_56 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 40000 63504 40000 80001 40000 80001
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;> constructor <;> norm_num <;> nlinarith

theorem twoEulerAY_pos_wide {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 := by
  unfold twoEulerAY
  have : 4 ≤ y2 * y3 := by nlinarith
  have : 8 ≤ y1 * (y2 * y3) := by nlinarith
  have : -1 ≤ y2 * y2 + y3 * y3 - y4 * y4 := by nlinarith
  have : -(1 / 1000 : ℝ) ≤ y1 * y1 + y3 * y3 - y5 * y5 := by nlinarith
  have : -(1 / 1000 : ℝ) ≤ y1 * y1 + y2 * y2 - y6 * y6 := by nlinarith
  nlinarith

theorem rhoICD_eq_rho (y : ℝ) : rhoICD y = rho y := by
  rw [rho_eq]; unfold rhoICD ly; rw [show (2.52 : ℝ) = 63 / 25 by norm_num]; ring

theorem const1_bounds : (175479 / 1000000 : ℝ) ≤ const1 ∧ const1 ≤ (175480 / 1000000 : ℝ) := by
  have hsm := Kepler.Nli.Engines.OxCompact.sol0_bounds_real; push_cast at hsm
  obtain ⟨hp1, hp2⟩ := pi_bounds_w2
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  rw [show const1 = sol0 / Real.pi from eq_div_of_mul_eq (ne_of_gt hpi_pos) (by linarith
    [Kepler.Nli.Kc.pi_mul_const1])]
  exact ⟨(le_div_iff₀ hpi_pos).mpr (by nlinarith [hsm.1, hp2]), (div_le_iff₀ hpi_pos).mpr (by
    nlinarith [hsm.2, hp1])⟩

theorem rho_pos_of_ge2 {y : ℝ} (hy : 2 ≤ y) : 0 < rho y := by
  rw [rho_eq]; nlinarith [const1_bounds.1]

/-! ## 2. Exact Corner Checker for `0 < deltaX4` (justifies `shift_lo` on all W2 boxes) -/

private theorem min_concave_quad (f : ℝ → ℝ) {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b)
    (hf : ∀ t, f t = -(t * t) + (f 1 - f 0 + 1) * t + f 0) (ha : 0 < f a) (hb : 0 < f b) : 0 < f x
      := by
  set B := f 1 - f 0 + 1; set C := f 0
  rw [hf] at ha hb ⊢
  by_cases hba : a = b
  · subst hba; rwa [le_antisymm h2 h1]
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (le_trans h1 h2) hba)
    have hmul : 0 ≤ (b - x) * (x - a) := mul_nonneg (by linarith) (by linarith)
    have hlin : 0 < (b - x) * (-(a * a) + B * a + C) + (x - a) * (-(b * b) + B * b + C) := by
      by_cases hxa : x = a
      · subst hxa; nlinarith
      · have : 0 < x - a := sub_pos.mpr (lt_of_le_of_ne h1 (Ne.symm hxa)); nlinarith
    have hid : (b - a) * (-(x * x) + B * x + C) =
        (b - x) * (-(a * a) + B * a + C) + (x - a) * (-(b * b) + B * b + C) + (b - a) * ((b - x) *
          (x - a)) := by ring
    nlinarith

private theorem min_affine (f : ℝ → ℝ) {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b)
    (hf : ∀ t, f t = (f 1 - f 0) * t + f 0) (ha : 0 < f a) (hb : 0 < f b) : 0 < f x := by
  set K := f 1 - f 0; set C := f 0
  rw [hf] at ha hb ⊢; by_cases hK : 0 ≤ K <;> nlinarith

/-- Integer polynomial for the fourth determinant derivative at one box corner. -/
def d4CornerZ (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  x1 * (-x1 + x2 + x3 - 2 * x4 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6

/-- Check that the fourth determinant derivative is positive at every integer box corner. -/
def allCornersD4PosZ (l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 : Int) : Bool :=
  ([l1, u1].all fun x1 =>
   [l2, u2].all fun x2 =>
   [l3, u3].all fun x3 =>
   [l4, u4].all fun x4 =>
   [l5, u5].all fun x5 =>
   [l6, u6].all fun x6 =>
     decide (0 < d4CornerZ x1 x2 x3 x4 x5 x6))

theorem deltaX4_pos_of_cornersZ (S : Int) (hS : 0 < (S : ℝ))
    (l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 : Int)
    (hok : allCornersD4PosZ l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : (l1 : ℝ) / S ≤ x1 ∧ x1 ≤ (u1 : ℝ) / S)
    (hx2 : (l2 : ℝ) / S ≤ x2 ∧ x2 ≤ (u2 : ℝ) / S)
    (hx3 : (l3 : ℝ) / S ≤ x3 ∧ x3 ≤ (u3 : ℝ) / S)
    (hx4 : (l4 : ℝ) / S ≤ x4 ∧ x4 ≤ (u4 : ℝ) / S)
    (hx5 : (l5 : ℝ) / S ≤ x5 ∧ x5 ≤ (u5 : ℝ) / S)
    (hx6 : (l6 : ℝ) / S ≤ x6 ∧ x6 ≤ (u6 : ℝ) / S) :
    0 < deltaX4 x1 x2 x3 x4 x5 x6 := by
  have hc : ∀ a1 ∈ [l1, u1], ∀ a2 ∈ [l2, u2], ∀ a3 ∈ [l3, u3],
      ∀ a4 ∈ [l4, u4], ∀ a5 ∈ [l5, u5], ∀ a6 ∈ [l6, u6],
      0 < deltaX4 ((a1 : ℝ) / S) ((a2 : ℝ) / S) ((a3 : ℝ) / S) ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 :
        ℝ) / S) := by
    intro a1 h1 a2 h2 a3 h3 a4 h4 a5 h5 a6 h6
    unfold allCornersD4PosZ at hok; simp only [List.all_eq_true, decide_eq_true_eq] at hok
    have hr : (0 : ℝ) < (d4CornerZ a1 a2 a3 a4 a5 a6 : ℝ) := by
      exact_mod_cast hok a1 h1 a2 h2 a3 h3 a4 h4 a5 h5 a6 h6
    rw [show deltaX4 ((a1 : ℝ) / S) ((a2 : ℝ) / S) ((a3 : ℝ) / S) ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6
      : ℝ) / S) =
        (d4CornerZ a1 a2 a3 a4 a5 a6 : ℝ) / ((S : ℝ) * (S : ℝ)) by
          unfold deltaX4 d4CornerZ
          push_cast
          field_simp [ne_of_gt hS]
          ring]
    exact div_pos hr (mul_pos hS hS)
  have h1 : ∀ a2 ∈ [l2, u2], ∀ a3 ∈ [l3, u3], ∀ a4 ∈ [l4, u4], ∀ a5 ∈ [l5, u5], ∀ a6 ∈ [l6, u6],
      0 < deltaX4 x1 ((a2 : ℝ) / S) ((a3 : ℝ) / S) ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S) :=
        fun a2 h2 a3 h3 a4 h4 a5 h5 a6 h6 =>
    min_concave_quad (fun t => deltaX4 t ((a2 : ℝ) / S) ((a3 : ℝ) / S) ((a4 : ℝ) / S) ((a5 : ℝ) / S)
      ((a6 : ℝ) / S))
      hx1.1 hx1.2 (fun _ => by unfold deltaX4; ring) (hc l1 (by simp) a2 h2 a3 h3 a4 h4 a5 h5 a6 h6)
        (hc u1 (by simp) a2 h2 a3 h3 a4 h4 a5 h5 a6 h6)
  have h2 : ∀ a3 ∈ [l3, u3], ∀ a4 ∈ [l4, u4], ∀ a5 ∈ [l5, u5], ∀ a6 ∈ [l6, u6],
      0 < deltaX4 x1 x2 ((a3 : ℝ) / S) ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S) := fun a3 h3 a4
        h4 a5 h5 a6 h6 =>
    min_affine (fun t => deltaX4 x1 t ((a3 : ℝ) / S) ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S))
      hx2.1 hx2.2 (fun _ => by unfold deltaX4; ring) (h1 l2 (by simp) a3 h3 a4 h4 a5 h5 a6 h6) (h1
        u2 (by simp) a3 h3 a4 h4 a5 h5 a6 h6)
  have h3 : ∀ a4 ∈ [l4, u4], ∀ a5 ∈ [l5, u5], ∀ a6 ∈ [l6, u6],
      0 < deltaX4 x1 x2 x3 ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S) := fun a4 h4 a5 h5 a6 h6 =>
    min_affine (fun t => deltaX4 x1 x2 t ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S))
      hx3.1 hx3.2 (fun _ => by unfold deltaX4; ring) (h2 l3 (by simp) a4 h4 a5 h5 a6 h6) (h2 u3 (by
        simp) a4 h4 a5 h5 a6 h6)
  have h4 : ∀ a5 ∈ [l5, u5], ∀ a6 ∈ [l6, u6],
      0 < deltaX4 x1 x2 x3 x4 ((a5 : ℝ) / S) ((a6 : ℝ) / S) := fun a5 h5 a6 h6 =>
    min_affine (fun t => deltaX4 x1 x2 x3 t ((a5 : ℝ) / S) ((a6 : ℝ) / S))
      hx4.1 hx4.2 (fun _ => by unfold deltaX4; ring) (h3 l4 (by simp) a5 h5 a6 h6) (h3 u4 (by simp)
        a5 h5 a6 h6)
  have h5 : ∀ a6 ∈ [l6, u6], 0 < deltaX4 x1 x2 x3 x4 x5 ((a6 : ℝ) / S) := fun a6 h6 =>
    min_affine (fun t => deltaX4 x1 x2 x3 x4 t ((a6 : ℝ) / S))
      hx5.1 hx5.2 (fun _ => by unfold deltaX4; ring) (h4 l5 (by simp) a6 h6) (h4 u5 (by simp) a6 h6)
  exact min_affine (fun t => deltaX4 x1 x2 x3 x4 x5 t)
    hx6.1 hx6.2 (fun _ => by unfold deltaX4; ring) (h5 l6 (by simp)) (h5 u6 (by simp))

theorem t_lt_one_of_d4_pos {d4 y D : ℝ} (hy : 0 < y) (hD : 0 < D) (hd4 : 0 < d4) :
    -d4 * (y * (Real.sqrt D * 2))⁻¹ < 1 := by
  have hden : 0 < y * (Real.sqrt D * 2) := by have := Real.sqrt_pos.mpr hD; positivity
  linarith [mul_neg_of_neg_of_pos (show -d4 < 0 by linarith) (inv_pos.mpr hden)]

theorem deltaX4_pos_7931_k0 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) :
    0 < deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  refine deltaX4_pos_of_cornersZ 10000 (by norm_num)
    40000 63504 40000 63504 40000 63504 40000 63504 63504 80001 63504 80001
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;> constructor <;> norm_num <;> nlinarith

theorem deltaX4_pos_8248_k1 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h5 : y5 = 2) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) := by
  subst h5
  refine deltaX4_pos_of_cornersZ 10000 (by norm_num)
    40000 63504 40000 63504 40000 63504 40000 40000 40000 63504 63504 80001
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;> constructor <;> norm_num <;> nlinarith

theorem deltaX4_pos_8248_k2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h5 : y5 = 2) (h6 : y6 = 2) :
    0 < deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) := by
  subst h5; subst h6
  refine deltaX4_pos_of_cornersZ 10000 (by norm_num)
    40000 63504 40000 63504 40000 63504 40000 40000 63504 80001 40000 40000
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;> constructor <;> norm_num <;> nlinarith

/-! ## 3. Symmetries (`dihY`, `rhazim`, `solY`, `taum`) -/

theorem dihY_sym_wing (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y2 y3 y4 y5 y6 = dihY y1 y3 y2 y4 y6 y5 := dihY_swap23 y1 y2 y3 y4 y5 y6

theorem dihY_sym_fb (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y2 y3 y4 y5 y6 = dihY y1 y6 y5 y4 y3 y2 := by
  unfold dihY dihXf
  rw [show deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
        deltaX (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) by unfold deltaX; ring,
      show deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
        deltaX4 (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) by unfold deltaX4; ring]

theorem rhazim_sym_wing (y1 y2 y3 y4 y5 y6 : ℝ) :
    rhazim y1 y2 y3 y4 y5 y6 = rhazim y1 y3 y2 y4 y6 y5 := by unfold rhazim; rw [dihY_sym_wing]

theorem rhazim_sym_fb (y1 y2 y3 y4 y5 y6 : ℝ) :
    rhazim y1 y2 y3 y4 y5 y6 = rhazim y1 y6 y5 y4 y3 y2 := by unfold rhazim; rw [dihY_sym_fb]

theorem v4_min_dihY {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (hsym_wing : ∀ y1 y2 y3 y4 y5 y6, P y1 y3 y2 y4 y6 y5 → P y1 y2 y3 y4 y5 y6)
    (hsym_fb : ∀ y1 y2 y3 y4 y5 y6, P y1 y6 y5 y4 y3 y2 → P y1 y2 y3 y4 y5 y6)
    (hord : ∀ y1 y2 y3 y4 y5 y6, y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6
  by_cases h23 : y2 ≤ y3 <;> by_cases h25 : y2 ≤ y5 <;> by_cases h26 : y2 ≤ y6
  · exact hord _ _ _ _ _ _ h23 h25 h26
  · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))
  · by_cases h56 : y5 ≤ y6
    · exact hsym_wing _ _ _ _ _ _ (hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ h56 (by linarith) (by
      linarith)))
    · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))
  · by_cases h56 : y5 ≤ y6
    · exact hsym_wing _ _ _ _ _ _ (hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ h56 (by linarith) (by
      linarith)))
    · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))
  · exact hsym_wing _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))
  · by_cases h36 : y3 ≤ y6
    · exact hsym_wing _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) h36 (by linarith))
    · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))
  · by_cases h35 : y3 ≤ y5
    · exact hsym_wing _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) h35)
    · exact hsym_wing _ _ _ _ _ _ (hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith)
      (by linarith)))
  · by_cases h35 : y3 ≤ y5 <;> by_cases h36 : y3 ≤ y6
    · exact hsym_wing _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) h36 h35)
    · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))
    · exact hsym_wing _ _ _ _ _ _ (hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith)
      (by linarith)))
    · by_cases h56 : y5 ≤ y6
      · exact hsym_wing _ _ _ _ _ _ (hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ h56 (by linarith) (by
        linarith)))
      · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))

theorem solY_swap12 (y1 y2 y3 y4 y5 y6 : ℝ) :
    solY y1 y2 y3 y4 y5 y6 = solY y2 y1 y3 y5 y4 y6 := by
  change dihY y1 y2 y3 y4 y5 y6 + dihY y2 y3 y1 y5 y6 y4 + dihY y3 y1 y2 y6 y4 y5 - Real.pi =
    dihY y2 y1 y3 y5 y4 y6 + dihY y1 y3 y2 y4 y6 y5 + dihY y3 y2 y1 y6 y5 y4 - Real.pi
  rw [dihY_sym_wing y2 y1 y3 y5 y4 y6, dihY_sym_wing y1 y3 y2 y4 y6 y5, dihY_sym_wing y3 y2 y1 y6 y5
    y4]; ring

theorem solY_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    solY y1 y2 y3 y4 y5 y6 = solY y1 y3 y2 y4 y6 y5 := by
  change dihY y1 y2 y3 y4 y5 y6 + dihY y2 y3 y1 y5 y6 y4 + dihY y3 y1 y2 y6 y4 y5 - Real.pi =
    dihY y1 y3 y2 y4 y6 y5 + dihY y3 y2 y1 y6 y5 y4 + dihY y2 y1 y3 y5 y4 y6 - Real.pi
  rw [dihY_sym_wing y1 y3 y2 y4 y6 y5, dihY_sym_wing y3 y2 y1 y6 y5 y4, dihY_sym_wing y2 y1 y3 y5 y4
    y6]; ring

theorem s3_sort_6 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (hs12 : ∀ y1 y2 y3 y4 y5 y6, P y2 y1 y3 y5 y4 y6 → P y1 y2 y3 y4 y5 y6)
    (hs23 : ∀ y1 y2 y3 y4 y5 y6, P y1 y3 y2 y4 y6 y5 → P y1 y2 y3 y4 y5 y6)
    (hord : ∀ y1 y2 y3 y4 y5 y6, y1 ≤ y2 → y2 ≤ y3 → P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6
  by_cases h12 : y1 ≤ y2 <;> by_cases h23 : y2 ≤ y3
  · exact hord _ _ _ _ _ _ h12 h23
  · by_cases h13 : y1 ≤ y3
    · exact hs23 _ _ _ _ _ _ (hord _ _ _ _ _ _ h13 (le_of_not_ge h23))
    · exact hs23 _ _ _ _ _ _ (hs12 _ _ _ _ _ _ (hord _ _ _ _ _ _ (le_of_not_ge h13) h12))
  · by_cases h13 : y1 ≤ y3
    · exact hs12 _ _ _ _ _ _ (hord _ _ _ _ _ _ (le_of_not_ge h12) h13)
    · exact hs12 _ _ _ _ _ _ (hs23 _ _ _ _ _ _ (hord _ _ _ _ _ _ h23 (le_of_not_ge h13)))
  · exact hs12 _ _ _ _ _ _ (hs23 _ _ _ _ _ _ (hs12 _ _ _ _ _ _ (hord _ _ _ _ _ _ (le_of_not_ge h23)
    (le_of_not_ge h12))))

theorem taum_swap12 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y2 y1 y3 y5 y4 y6 := (taum_sym2 y1 y2 y3 y4 y5 y6).1

theorem taum_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y1 y3 y2 y4 y6 y5 := (taum_sym2 y1 y2 y3 y4 y5 y6).2

theorem taum_cyc (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y2 y3 y1 y5 y6 y4 := by rw [taum_swap12, taum_swap23]

theorem taum_cyc2 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y3 y1 y2 y6 y4 y5 := by rw [taum_cyc, taum_cyc]

/-! ## 4. CosElim, RhazimCos, and SolTan Box Wrappers -/

theorem dihSlot_of_cosElim {y1 y2 y3 y4 y5 y6 Lc0 rem : ℝ} {Ly : Fin 6 → ℝ}
    (slot : Fin 3) (negSign : Bool)
    (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hu3 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hL_lo : 0 < Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i)
    (hL_hi : Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i < Real.pi)
    (hrem : |Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i - Real.pi / 2| ^ 13 / 6227020800 ≤
      rem)
    (hpos : 0 < cosElimTarget slot negSign Lc0 Ly rem (vec6 y1 y2 y3 y4 y5 y6)) :
    let L := Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i
    let d := match slot.val with
      | 0 => dihY y1 y2 y3 y4 y5 y6
      | 1 => dih2Y y1 y2 y3 y4 y5 y6
      | _ => dih3Y y1 y2 y3 y4 y5 y6
    if negSign then d < L else L < d := by
  have hd2' : 0 < deltaY y2 y1 y3 y5 y4 y6 := by
    rwa [show deltaY y2 y1 y3 y5 y4 y6 = deltaY y1 y2 y3 y4 y5 y6 by unfold deltaY deltaX; ring]
  have hd3 : 0 < deltaY y3 y1 y2 y6 y4 y5 := by
    rwa [show deltaY y3 y1 y2 y6 y4 y5 = deltaY y1 y2 y3 y4 y5 y6 by unfold deltaY deltaX; ring]
  have hu216 : 0 < upsX (y2 * y2) (y1 * y1) (y6 * y6) := by
    rwa [show upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) by
      unfold upsX
      ring]
  have hu315 : 0 < upsX (y3 * y3) (y1 * y1) (y5 * y5) := by
    rwa [show upsX (y3 * y3) (y1 * y1) (y5 * y5) = upsX (y1 * y1) (y3 * y3) (y5 * y5) by
      unfold upsX
      ring]
  have hu324 : 0 < upsX (y3 * y3) (y2 * y2) (y4 * y4) := by
    rwa [show upsX (y3 * y3) (y2 * y2) (y4 * y4) = upsX (y2 * y2) (y3 * y3) (y4 * y4) by
      unfold upsX
      ring]
  fin_cases slot <;> cases negSign <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact dihY_gt_of_cosElim h1 hd hu1 hu2 (le_of_lt hL_lo) (le_of_lt hL_hi) hrem (by simpa
    [cosElimTarget, vec6] using hpos)
  · exact dihY_lt_of_cosElim h1 hd hu1 hu2 (le_of_lt hL_lo) (le_of_lt hL_hi) hrem (by simpa
    [cosElimTarget, vec6] using hpos)
  · exact dihY_gt_of_cosElim h2 hd2' hu216 hu3 (le_of_lt hL_lo) (le_of_lt hL_hi) hrem (by simpa
    [cosElimTarget, vec6] using hpos)
  · exact dihY_lt_of_cosElim h2 hd2' hu216 hu3 (le_of_lt hL_lo) (le_of_lt hL_hi) hrem (by simpa
    [cosElimTarget, vec6] using hpos)
  · exact dihY_gt_of_cosElim h3 hd3 hu315 hu324 (le_of_lt hL_lo) (le_of_lt hL_hi) hrem (by simpa
    [cosElimTarget, vec6] using hpos)
  · exact dihY_lt_of_cosElim h3 hd3 hu315 hu324 (le_of_lt hL_lo) (le_of_lt hL_hi) hrem (by simpa
    [cosElimTarget, vec6] using hpos)

theorem dihSlot_of_cosElim_box {y1 y2 y3 y4 y5 y6 Lc0 rem M_up : ℝ} {Ly : Fin 6 → ℝ}
    (slot : Fin 3) (neg : Bool)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 3) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hL_lo : 0 < Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5))
    (hL_hi : Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) < 3141592
      / 1000000)
    (hM_lo : 3141593 / 2000000 - M_up ≤ Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 *
      Ly 4 + y6 * Ly 5))
    (hM_hi : Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) ≤ 3141592
      / 2000000 + M_up)
    (hrem : M_up ^ 13 / 6227020800 ≤ rem)
    (hpos : 0 < cosElimTarget slot neg Lc0 Ly rem (vec6 y1 y2 y3 y4 y5 y6)) :
    if neg then
      (match slot.val with
      | 0 => dihY y1 y2 y3 y4 y5 y6
      | 1 => dih2Y y1 y2 y3 y4 y5 y6
      | _ => dih3Y y1 y2 y3 y4 y5 y6) <
        Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5)
    else
      Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) <
        (match slot.val with
        | 0 => dihY y1 y2 y3 y4 y5 y6
        | 1 => dih2Y y1 y2 y3 y4 y5 y6
        | _ => dih3Y y1 y2 y3 y4 y5 y6) := by
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds_w2
  have hsum := sum6_vec6 y1 y2 y3 y4 y5 y6 Ly
  have hL_abs : |Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i - Real.pi / 2| ≤ M_up := by
    rw [hsum, abs_le]; constructor <;> linarith
  have hres := dihSlot_of_cosElim (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6)
    slot neg
    (by linarith) (by linarith) (by linarith) (deltaY_pos_252_30_4 h1 h2 h3 h4 h5 h6)
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (by rw [hsum]; linarith) (by rw [hsum]; linarith)
    (by have := pow_le_pow_left₀ (abs_nonneg _) hL_abs 13; linarith) hpos
  rwa [hsum] at hres

/-- Box wrapper for `rhazim` (`slot = 0`) and `rhazim2` (`slot = 1`) with `negSign = false`. -/
theorem rhazimSlot_gt_of_rhazimCos_box {y1 y2 y3 y4 y5 y6 Lc0 rem M_up : ℝ} {Ly : Fin 6 → ℝ}
    (slot : Fin 2)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hu3 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hL_lo : 0 ≤ Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5))
    (hL_hi : Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) ≤
        (3141592 / 1000000 : ℝ) * rho (if slot.val = 0 then y1 else y2))
    (hM_lo : (3141593 / 2000000 - M_up) * rho (if slot.val = 0 then y1 else y2) ≤
        Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5))
    (hM_hi : Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) ≤
        (3141592 / 2000000 + M_up) * rho (if slot.val = 0 then y1 else y2))
    (hrem : M_up ^ 13 / 6227020800 ≤ rem)
    (hpos : 0 < rhazimCosTarget ⟨slot.val, by omega⟩ false Lc0 Ly rem (vec6 y1 y2 y3 y4 y5 y6)) :
    Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) <
      (if slot.val = 0 then rhazim y1 y2 y3 y4 y5 y6 else rhazim2 y1 y2 y3 y4 y5 y6) := by
  have _ := h3
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds_w2
  set L := Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5)
  have hsum := sum6_vec6 y1 y2 y3 y4 y5 y6 Ly
  have hq_bounds : ∀ r : ℝ, 0 < r → L ≤ (3141592 / 1000000) * r →
      (3141593 / 2000000 - M_up) * r ≤ L → L ≤ (3141592 / 2000000 + M_up) * r →
      0 ≤ L * r⁻¹ ∧ L * r⁻¹ ≤ Real.pi ∧ |L * r⁻¹ - Real.pi / 2| ^ 13 / 6227020800 ≤ rem := by
    intro r hr h1r h2r h3r
    have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
    have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr)
    have hq1 : L * r⁻¹ ≤ 3141592 / 1000000 := by
      have := mul_le_mul_of_nonneg_right h1r (le_of_lt hr_inv); rwa [mul_assoc, hmul, mul_one] at
        this
    have hq2 : 3141593 / 2000000 - M_up ≤ L * r⁻¹ := by
      have := mul_le_mul_of_nonneg_right h2r (le_of_lt hr_inv); rwa [mul_assoc, hmul, mul_one] at
        this
    have hq3 : L * r⁻¹ ≤ 3141592 / 2000000 + M_up := by
      have := mul_le_mul_of_nonneg_right h3r (le_of_lt hr_inv); rwa [mul_assoc, hmul, mul_one] at
        this
    have habs : |L * r⁻¹ - Real.pi / 2| ≤ M_up := by rw [abs_le]; constructor <;> linarith
    refine ⟨mul_nonneg hL_lo (le_of_lt hr_inv), by linarith, ?_⟩
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 13
    linarith
  fin_cases slot
  · simp only [↓reduceIte] at hL_hi hM_lo hM_hi ⊢
    obtain ⟨hq0, hqpi, hqrem⟩ := hq_bounds (rho y1) (rho_pos_of_ge2 h1.1) hL_hi hM_lo hM_hi
    have hres := rhazim_gt_of_rhazimCos (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6
      := y6)
      (L := L) (rem := rem) (by linarith) (rho_pos_of_ge2 h1.1) hd hu1 hu2 hq0 hqpi hqrem
      (by simpa [rhazimCosTarget, Fin.sum_univ_six, vec6, hsum, L] using hpos)
    unfold rhazim; rwa [rhoICD_eq_rho]
  · simp only [one_ne_zero, ↓reduceIte] at hL_hi hM_lo hM_hi ⊢
    obtain ⟨hq0, hqpi, hqrem⟩ := hq_bounds (rho y2) (rho_pos_of_ge2 h2.1) hL_hi hM_lo hM_hi
    have hd2 : 0 < deltaY y2 y3 y1 y5 y6 y4 := by
      rwa [show deltaY y2 y3 y1 y5 y6 y4 = deltaY y1 y2 y3 y4 y5 y6 by unfold deltaY deltaX; ring]
    have hu216 : 0 < upsX (y2 * y2) (y1 * y1) (y6 * y6) := by
      rwa [show upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) by
        unfold upsX
        ring]
    have hres := rhazim_gt_of_rhazimCos (y1 := y2) (y2 := y3) (y3 := y1) (y4 := y5) (y5 := y6) (y6
      := y4)
      (L := L) (rem := rem) (by linarith) (rho_pos_of_ge2 h2.1) hd2 hu3 hu216 hq0 hqpi hqrem
      (by simpa [rhazimCosTarget, Fin.sum_univ_six, vec6, hsum, L] using hpos)
    change L < rhazim y2 y3 y1 y5 y6 y4; unfold rhazim; rwa [rhoICD_eq_rho]

/-- Elementary lower bound `cosPoly10 u ≥ 1/2` for `|u| ≤ 1`. -/
theorem cosPoly10_ge_half {u : ℝ} (hu : |u| ≤ 1) : (1 / 2 : ℝ) ≤ cosPoly10 u := by
  have hu2 : u ^ 2 ≤ 1 := by have := abs_le.mp hu; nlinarith
  have : 0 ≤ u ^ 4 := by positivity
  have : 0 ≤ u ^ 8 := by positivity
  rw [show cosPoly10 u = (1 - u ^ 2 / 2) + (u ^ 4 / 24) * (1 - u ^ 2 / 30) +
      (u ^ 8 / 40320) * (1 - u ^ 2 / 90) by unfold cosPoly10; ring]
  nlinarith

/-- Elementary lower bound `sinPoly9 u ≥ 1/12` for `1/10 ≤ u ≤ 1`. -/
theorem sinPoly9_ge_twelfth {u : ℝ} (hlo : 1 / 10 ≤ u) (hhi : u ≤ 1) : (1 / 12 : ℝ) ≤ sinPoly9 u :=
  by
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have : 0 ≤ u ^ 5 := by positivity
  have : 0 ≤ u ^ 9 := by positivity
  rw [show sinPoly9 u = u * (1 - u ^ 2 / 6) + (u ^ 5 / 120) * (1 - u ^ 2 / 42) + u ^ 9 / 362880 by
    unfold sinPoly9; ring]
  nlinarith

/-- Unified box wrapper for ALL 4 `SolTan` combinations (`negSign × useSq`) on `[2, 2.52]^6`. -/
theorem solY_of_solTan_box {y1 y2 y3 y4 y5 y6 uc0 rem U_up : ℝ} {uy : Fin 6 → ℝ}
    (negSign useSq : Bool)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hU_lo : -U_up ≤ uc0 + (y1 * uy 0 + y2 * uy 1 + y3 * uy 2 + y4 * uy 3 + y5 * uy 4 + y6 * uy 5))
    (hU_hi : uc0 + (y1 * uy 0 + y2 * uy 1 + y3 * uy 2 + y4 * uy 3 + y5 * uy 4 + y6 * uy 5) ≤ U_up)
    (hU_lt : U_up ≤ 1)
    (hrem12 : U_up ^ 12 / 479001600 ≤ rem)
    (hrem11 : U_up ^ 11 / 39916800 ≤ rem)
    (hsq_ok : useSq = true →
      (negSign = false → rem ≤ 1 / 2) ∧
      (negSign = true → 1 / 10 ≤ uc0 + (y1 * uy 0 + y2 * uy 1 + y3 * uy 2 + y4 * uy 3 + y5 * uy 4 +
        y6 * uy 5) ∧ rem ≤ 1 / 12))
    (hpos : 0 < solTanTarget negSign useSq uc0 uy rem (vec6 y1 y2 y3 y4 y5 y6)) :
    let u := uc0 + (y1 * uy 0 + y2 * uy 1 + y3 * uy 2 + y4 * uy 3 + y5 * uy 4 + y6 * uy 5)
    if negSign then solY y1 y2 y3 y4 y5 y6 < 2 * u else 2 * u < solY y1 y2 y3 y4 y5 y6 := by
  have hpi_lo := pi_bounds_w2.1
  set u := uc0 + (y1 * uy 0 + y2 * uy 1 + y3 * uy 2 + y4 * uy 3 + y5 * uy 4 + y6 * uy 5)
  have hsum := sum6_vec6 y1 y2 y3 y4 y5 y6 uy
  have habs : |u| ≤ U_up := abs_le.mpr ⟨hU_lo, hU_hi⟩
  have hu_lo : -(Real.pi / 2) < u := by linarith
  have hu_hi : u < Real.pi / 2 := by linarith
  have hr12 : |u| ^ 12 / 479001600 ≤ rem := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 12
    linarith
  have hr11 : |u| ^ 11 / 39916800 ≤ rem := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 11
    linarith
  have hd := deltaY_pos_252_30_4 h1 h2 h3 ⟨h4.1, by linarith⟩ h5 h6
  have hea := twoEulerAY_pos_wide h1 h2 h3 ⟨h4.1, by linarith⟩ ⟨h5.1, by linarith⟩ ⟨h6.1, by
    linarith⟩
  have hu1 := upsX_pos_tri (a := y1) (b := y2) (c := y6) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hu2 := upsX_pos_tri (a := y2) (b := y3) (c := y4) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hu3 := upsX_pos_tri (a := y1) (b := y3) (c := y5) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  cases useSq <;> cases negSign <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact solY_gt_of_solTan_sqrt (by linarith) (by linarith) (by linarith) hu1 hu2 hu3 hea hd
      hu_lo hu_hi hr12 hr11 (by simpa [solTanTarget, Fin.sum_univ_six, vec6, hsum, u] using hpos)
  · exact solY_lt_of_solTan_sqrt (by linarith) (by linarith) (by linarith) hu1 hu2 hu3 hea hd
      hu_lo hu_hi hr12 hr11 (by simpa [solTanTarget, Fin.sum_univ_six, vec6, hsum, u] using hpos)
  · exact solY_gt_of_solTan_sq (by linarith) (by linarith) (by linarith) hu1 hu2 hu3 hea hd hu_lo
      hu_hi (by linarith [cosPoly10_ge_half (le_trans habs hU_lt), (hsq_ok rfl).1 rfl]) hr12 hr11
      (by simpa [solTanTarget, Fin.sum_univ_six, vec6, hsum, u] using hpos)
  · exact solY_lt_of_solTan_sq (by linarith) (by linarith) (by linarith) hu1 hu2 hu3 hea hd hu_lo
      hu_hi (by
        obtain ⟨hulo, hrm⟩ := (hsq_ok rfl).2 rfl
        linarith [sinPoly9_ge_twelfth hulo (le_trans hU_hi hU_lt)]) hr12 hr11
      (by simpa [solTanTarget, Fin.sum_univ_six, vec6, hsum, u] using hpos)

/-! ## 5. Tag-Gated `eulerTaum` Soundness & Reusable Adapter Specs -/

/-- Restrict a certificate-expression adapter to accepted tags. -/
noncomputable def gatedAdapter (ok : Nat → Bool) (mk : Nat → List QR → List (NNode 6)) :
    Nat → List QR → List (NNode 6) :=
  fun tags sqrts => if ok tags then mk tags sqrts else []

/-- Check analytic leaf tags in the selected branch of a disjunctive tree. -/
def treeTagsOkAt (targetDag : Nat) (ok : Nat → Bool) : LpTreeL2Plus → Bool
  | .k2t t _ | .quad t _ | .dualChol t _ _ => if targetDag = 0 then ok t else true
  | .disj d c =>
      if d = targetDag then
        match c with | .k2t t _ | .quad t _ | .dualChol t _ _ => ok t | _ => true
      else true
  | .symPrune _ _ | .guardPrune => true
  | .monoPin _ _ t _ ch => (if targetDag = 0 then ok t else true) && treeTagsOkAt targetDag ok ch
  | .concaveSplit _ t _ lo hi => (if targetDag = 0 then ok t else true) && treeTagsOkAt targetDag ok
    lo && treeTagsOkAt targetDag ok hi
  | .bisect _ _ l r => treeTagsOkAt targetDag ok l && treeTagsOkAt targetDag ok r

private theorem checkLpLeafFlat56_gate_eq (ok : Nat → Bool)
    (mk : Nat → List QR → List (NNode 6)) (cur : CBox6) (leaf : LpTreeL2Plus)
    (ht : match leaf with | .k2t t _ | .quad t _ | .dualChol t _ _ => ok t = true | _ => True) :
    checkLpLeafFlat56 (gatedAdapter ok mk) cur leaf = checkLpLeafFlat56 mk cur leaf := by
  cases leaf <;> simp_all [checkLpLeafFlat56, gatedAdapter]

theorem checkLpTreeFlat56_gate_list_eq (targetDag : Nat) (ok : Nat → Bool)
    (mkDags : List (Nat → List QR → List (NNode 6))) (guard : Option LpGuard) :
    ∀ (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      treeTagsOkAt targetDag ok tree = true →
      checkLpTreeFlat56 (mkDags.mapIdx fun i mk => if i = targetDag then gatedAdapter ok mk else mk)
        guard symPairs cur tree =
        checkLpTreeFlat56 mkDags guard symPairs cur tree := by
  set mkG := mkDags.mapIdx fun i mk => if i = targetDag then gatedAdapter ok mk else mk
  have hget : ∀ i, mkG[i]? = (mkDags[i]?).map (fun mk => if i = targetDag then gatedAdapter ok mk
    else mk) :=
    fun i => by simp [mkG]
  intro tree; induction tree with
  | k2t _ _ | quad _ _ | dualChol _ _ _ =>
    intro _ cur ht; simp only [checkLpTreeFlat56, hget 0]
    cases mkDags[0]? with
    | none => rfl
    | some mk =>
      simp only [Option.map_some]
      by_cases hz : 0 = targetDag
      · subst hz; simp only [↓reduceIte]; simp only [treeTagsOkAt, ↓reduceIte] at ht
        exact checkLpLeafFlat56_gate_eq ok mk cur _ ht
      · simp [hz]
  | disj d c _ =>
    intro _ cur ht; simp only [checkLpTreeFlat56, hget d]
    cases mkDags[d]? with
    | none => rfl
    | some mk =>
      simp only [Option.map_some]
      by_cases heq : d = targetDag
      · subst heq; simp only [↓reduceIte]; simp only [treeTagsOkAt, ↓reduceIte] at ht
        exact checkLpLeafFlat56_gate_eq ok mk cur c (by cases c <;> simp_all)
      · simp [heq]
  | symPrune _ _ | guardPrune => intro _ _ _; rfl
  | bisect _ _ _ _ ihl ihr =>
    intro _ _ ht; simp only [treeTagsOkAt, Bool.and_eq_true] at ht
    simp only [checkLpTreeFlat56, ihl _ _ ht.1, ihr _ _ ht.2]
  | monoPin dim toHi _ _ _ ih =>
    intro sp cur ht; simp only [treeTagsOkAt, Bool.and_eq_true] at ht
    cases mkDags with
    | nil => rfl
    | cons mk rest =>
      cases rest with
      | nil =>
        have hmg : mkG = [if 0 = targetDag then gatedAdapter ok mk else mk] := rfl
        simp only [checkLpTreeFlat56, hmg]
        by_cases hz : 0 = targetDag
        · subst hz; simp only [↓reduceIte] at ht ⊢
          have hch := ih (sp.filter fun p => if toHi then p.1 != dim else p.2 != dim) (boxPinFace
            cur dim toHi) ht.2
          rw [hmg] at hch; simp only [↓reduceIte] at hch
          simp [checkMonoStepFlat56, gatedAdapter, ht.1, hch]
        · simp only [hz, ↓reduceIte]
      | cons mk2 rest2 =>
        have hmg : mkG.length = (mk :: mk2 :: rest2).length := by simp [mkG]
        cases hmk : mkG with
        | nil => simp [hmk] at hmg
        | cons _ tl => cases tl with | nil => simp [hmk] at hmg | cons _ _ => rfl
  | concaveSplit dim _ _ _ _ ihlo ihhi =>
    intro sp cur ht; simp only [treeTagsOkAt, Bool.and_eq_true] at ht
    cases mkDags with
    | nil => rfl
    | cons mk rest =>
      cases rest with
      | nil =>
        have hmg : mkG = [if 0 = targetDag then gatedAdapter ok mk else mk] := rfl
        simp only [checkLpTreeFlat56, hmg]
        by_cases hz : 0 = targetDag
        · subst hz; simp only [↓reduceIte] at ht ⊢
          have hlo := ihlo (sp.filter fun p => p.2 != dim) (boxPinFace cur dim false) ht.1.2
          have hhi := ihhi (sp.filter fun p => p.1 != dim) (boxPinFace cur dim true) ht.2
          rw [hmg] at hlo hhi; simp only [↓reduceIte] at hlo hhi
          simp [checkConcaveStepFlat56, gatedAdapter, ht.1.1, hlo, hhi]
        · simp only [hz, ↓reduceIte]
      | cons mk2 rest2 =>
        have hmg : mkG.length = (mk :: mk2 :: rest2).length := by simp [mkG]
        cases hmk : mkG with
        | nil => simp [hmk] at hmg
        | cons _ tl => cases tl with | nil => simp [hmk] at hmg | cons _ _ => rfl

theorem checkLpTreeOK_gate_list_of (targetDag : Nat) (ok : Nat → Bool)
    (mkDags : List (Nat → List QR → List (NNode 6))) (guard : Option LpGuard)
    (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6)
    (ht : treeTagsOkAt targetDag ok tree = true)
    (hchk : CheckLpTreeOK mkDags guard symPairs cur tree) :
    CheckLpTreeOK (mkDags.mapIdx fun i mk => if i = targetDag then gatedAdapter ok mk else mk) guard
      symPairs cur tree :=
  (checkLpTreeFlat56_gate_list_eq targetDag ok mkDags guard tree symPairs cur ht).trans hchk

/-- Domain positivity and shifted determinant conditions for accepted Taylor tags. -/
structure LpDeltaTagCond (root : CBox6) (allowLo allowHi : Fin 3 → Prop) : Prop where
  coord_pos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i
  delta_pos : ∀ x, (tBox root).mem x → 0 < deltaXY x
  shift_lo_ok : ∀ (k : Fin 3), allowLo k → ∀ x, (tBox root).mem x →
    (let (i1, i2, i3, i4, i5, i6) := cycPerm k.val;
     let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
     -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6))
       *
       (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
  shift_hi_ok : ∀ (k : Fin 3), allowHi k → ∀ x, (tBox root).mem x →
    (let (i1, i2, i3, i4, i5, i6) := cycPerm k.val;
     let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
     -1 < -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p
       i6)) *
       (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹)

theorem fold_lpDihBlock_tagged {root : CBox6} {allowLo allowHi : Fin 3 → Prop}
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (k : Nat) (hk : k < 3) (tag : Nat)
    (htagLo : tag = 1 → allowLo ⟨k, hk⟩)
    (htagHi : tag ≠ 0 ∧ tag ≠ 1 → allowHi ⟨k, hk⟩)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpDeltaInv acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lpDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lpDihBlock k tag acc.length).length ∧
      (∀ x, (tBox root).mem x → f_dih x = cycDihY k x) :=
  Kepler.Nli.LpCompact.CloseW1.fold_lpDihBlock_tagged ⟨hcond.coord_pos, hcond.delta_pos,
      hcond.shift_lo_ok, hcond.shift_hi_ok⟩ k hk tag
    htagLo htagHi acc hinv

theorem fold_mkEulerTaumNodes_tagged {root : CBox6} {allowLo allowHi : Fin 3 → Prop}
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (aDih c0 : QR) (cy : Fin 6 → QR) (sig : Nat) (s0 s1 s2 s3 : QR)
    (h0Lo : sig % 4 = 1 → allowLo 0) (h0Hi : sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → allowHi 0)
    (h1Lo : (sig / 4) % 4 = 1 → allowLo 1) (h1Hi : (sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → allowHi
      1)
    (h2Lo : (sig / 16) % 4 = 1 → allowLo 2) (h2Hi : (sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 →
      allowHi 2) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i =>
        (qrToQ (cy i) : ℝ)) x) :=
  Kepler.Nli.LpCompact.CloseW1.fold_mkEulerTaumNodes_tagged ⟨hcond.coord_pos, hcond.delta_pos,
      hcond.shift_lo_ok, hcond.shift_hi_ok⟩
    hu1 hu2 hu3 hea aDih c0 cy sig s0 s1 s2 s3 h0Lo h0Hi h1Lo h1Hi h2Lo h2Hi

theorem spec_eulerTaum_tagged (aDih c0 : QR) (cy : Fin 6 → QR)
    (ok : Nat → Bool) (allowLo allowHi : Fin 3 → Prop) (root : CBox6)
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hok : ∀ sig, ok sig = true →
      (sig % 4 = 1 → allowLo 0) ∧ (sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → allowHi 0) ∧
      ((sig / 4) % 4 = 1 → allowLo 1) ∧ ((sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → allowHi 1) ∧
      ((sig / 16) % 4 = 1 → allowLo 2) ∧ ((sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 → allowHi 2))
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    (∀ tags sqrts nd, nd ∈ gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy) tags sqrts → nd.op ≤ 7 ∨
      nd.op = 11) ∧
    (∀ tags sqrts, gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy) tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy) tags sqrts) [] =
        some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i =>
          (qrToQ (cy i) : ℝ)) x)) := by
  refine ⟨?_, ?_⟩
  · intro sig sqrts nd h; unfold gatedAdapter at h; split_ifs at h with hs
    · unfold mkEulerTaumAdapter at h
      match sqrts with
      | [s0, s1, s2, s3] =>
        unfold mkEulerTaumNodes at h
        repeat' (first | rcases List.mem_append.mp h with h | h)
        · exact vocab_lpPrelude nd h
        · exact vocab_lpDelta s0 s1 s2 s3 24 nd h
        · exact op_ok_of_all (by simp [mk2]) h
        · exact vocab_lpDih _ _ _ nd h
        · exact vocab_lpDih _ _ _ nd h
        · exact vocab_lpDih _ _ _ nd h
        · exact op_ok_of_all (by simp [mk2, mkc]) h
        · exact vocab_appendAffine cy 6 0 _ _ rfl nd h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    · simp at h
  · intro sig sqrts hne; unfold gatedAdapter at hne ⊢; split_ifs at hne ⊢ with hs
    · obtain ⟨h0l, h0h, h1l, h1h, h2l, h2h⟩ := hok sig hs
      match sqrts with
      | [s0, s1, s2, s3] =>
        exact fold_mkEulerTaumNodes_tagged hcond hu1 hu2 hu3 hea aDih c0 cy sig
          s0 s1 s2 s3 h0l h0h h1l h1h h2l h2h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp [mkEulerTaumAdapter] at hne
    · exact absurd rfl hne

theorem eulerTaum_pos_of_treeL2Plus_tagged (aDih c0 : QR) (cy : Fin 6 → QR)
    (ok : Nat → Bool) (allowLo allowHi : Fin 3 → Prop)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hok : ∀ sig, ok sig = true →
      (sig % 4 = 1 → allowLo 0) ∧ (sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → allowHi 0) ∧
      ((sig / 4) % 4 = 1 → allowLo 1) ∧ ((sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → allowHi 1) ∧
      ((sig / 16) % 4 = 1 → allowLo 2) ∧ ((sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 → allowHi 2))
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (htags : treeTagsOkAt 0 ok tree = true)
    (hchk : CheckLpTreeOK [mkEulerTaumAdapter aDih c0 cy] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  have hchk' : CheckLpTreeOK [gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy)] guard symPairs root
    tree :=
    checkLpTreeOK_gate_list_of 0 ok [mkEulerTaumAdapter aDih c0 cy] guard tree symPairs root htags
      hchk
  obtain ⟨hvoc, hev⟩ := spec_eulerTaum_tagged aDih c0 cy ok allowLo allowHi root hcond hok hu1 hu2
    hu3 hea
  exact checkLpTreeOK_single_sound (gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy)) _ guard root
    hvoc hev symPairs tree hchk'

theorem spec_cleanDerivLin (slot : Fin 3) (negate : Bool) (cLin aDih : QR) (hcne : cLin.n ≠ 0) (root
  : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkCleanDerivLinAdapter slot negate cLin aDih tags sqrts → nd.op ≤ 7 ∨
      nd.op = 11) ∧
    (∀ tags sqrts, mkCleanDerivLinAdapter slot negate cLin aDih tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkCleanDerivLinAdapter slot negate cLin aDih tags sqrts) [] = some
        (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = cleanDerivLinTarget slot negate (qrToQ cLin : ℝ) (qrToQ
          aDih : ℝ) x)) := by
  have hnz : (cLin.n == 0) = false := by simp [hcne]
  have hne0 : (cLin.n != 0) = true := by simp [bne, hcne]
  refine ⟨?_, ?_⟩
  · intro _ sqrts nd h; unfold mkCleanDerivLinAdapter at h
    match sqrts with
    | [s0, s1, s2, s3] =>
      simp only [hne0, ↓reduceIte] at h; unfold mkCleanDerivLinNodes at h; dsimp only at h
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with ((((((h | h) | h) | h) | h) | h) | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_mMpBlock slot aDih nd h
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · exact op_ok_of_all (by simp [mk2, mks]) h
      · exact vocab_scaleBlock _ _ _ nd h
      · exact op_ok_of_all (by simp [mk2]) h
      · cases negate <;> simp_all [mk2]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [hnz] at h
  · intro _ sqrts hne; unfold mkCleanDerivLinAdapter at hne ⊢
    match sqrts with
    | [s0, s1, s2, s3] =>
      simp only [hne0, ↓reduceIte]
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkCleanDerivLinNodes slot negate cLin aDih s0 s1 s2 s3 hcne
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [hnz] at hne

theorem spec_mu (slot : Fin 3) (cLin : QR) (hcne : cLin.n ≠ 0) (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkMuAdapter slot cLin tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkMuAdapter slot cLin tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkMuAdapter slot cLin tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = muTarget slot (qrToQ cLin : ℝ) x)) := by
  have hnz : (cLin.n == 0) = false := by simp [hcne]
  have hne0 : (cLin.n != 0) = true := by simp [bne, hcne]
  refine ⟨?_, ?_⟩
  · intro _ sqrts nd h; unfold mkMuAdapter at h; simp only [hnz, hne0, Bool.false_eq_true,
    ↓reduceIte] at h
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold mkMuNodes at h; dsimp only at h
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with ((((((h | h) | h) | h) | h) | h) | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
      · exact op_ok_of_all (by simp [mk2]) h
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · exact op_ok_of_all (by simp [mk2, mks]) h
      · exact vocab_scaleBlock _ _ _ nd h
      · exact op_ok_of_all (by simp [mk2]) h
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkMuAdapter at hne ⊢; simp only [hnz, hne0, Bool.false_eq_true,
    ↓reduceIte] at hne ⊢
    match sqrts with
    | [s0, s1, s2, s3] =>
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkMuNodes slot cLin s0 s1 s2 s3; exact ⟨ff, fs, hf, fun x _
        => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne

theorem spec_uy2 (slot : Fin 3) (cLin : QR) (hcne : cLin.n ≠ 0) (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkUy2Adapter slot cLin tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkUy2Adapter slot cLin tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkUy2Adapter slot cLin tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = uy2Target slot (qrToQ cLin : ℝ) x)) := by
  have hnz : (cLin.n == 0) = false := by simp [hcne]
  have hne0 : (cLin.n != 0) = true := by simp [bne, hcne]
  refine ⟨?_, ?_⟩
  · intro _ sqrts nd h; unfold mkUy2Adapter at h; simp only [hnz, hne0, Bool.false_eq_true,
    ↓reduceIte] at h
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold mkUy2Nodes at h; dsimp only at h
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · exact op_ok_of_all (by simp [mk2]) h
      · exact op_ok_of_all (by simp [mk2, mks]) h
      · exact vocab_scaleBlock _ _ _ nd h
      · exact op_ok_of_all (by simp [mk2]) h
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkUy2Adapter at hne ⊢; simp only [hnz, hne0, Bool.false_eq_true,
    ↓reduceIte] at hne ⊢
    match sqrts with
    | [s0, s1, s2, s3] =>
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkUy2Nodes slot cLin s0 s1 s2 s3; exact ⟨ff, fs, hf, fun x _
        => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne

/-! ## 6. 1D & 2D Fermat-Disjunction Bridges for `taum + affine` -/

theorem fermat_slot_branch {cLin y1 y2 y3 y4 y5 y6 : ℝ} (hcne : cLin ≠ 0)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hu : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hdisj : 0 < cleanDerivLinCore cLin (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 ∨
             0 < -cleanDerivLinCore cLin (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 ∨
             0 < muCore cLin y1 y2 y3 y4 y5 y6 ∨
             0 < uy2Core cLin y1 y2 y3 y4 y5 y6) :
    let g' : ℝ → ℝ := fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
        (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + cLin
    0 < g' y4 ∨ g' y4 < 0 ∨
      ∃ (W : ℝ → ℝ) (h' : ℝ), (∀ᶠ s in 𝓝 y4, 0 < W s) ∧ HasDerivAt (fun s => W s * g' s) h' y4 ∧ h'
        < 0 := by
  intro g'
  have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr hd
  have hden : 0 < y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 y5
    y6) := by positivity
  have hg'_eq : g' y4 * (y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * Real.sqrt (deltaY y1 y2 y3
    y4 y5 y6)) =
      cleanDerivLinCore cLin (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 := by
    simp only [g', cleanDerivLinCore, hcne, ↓reduceIte, add_mul, div_mul_cancel₀ _ (ne_of_gt hden)]
  rcases hdisj with hp | hn | hmu | huy
  · left; rw [← hg'_eq] at hp; nlinarith
  · right; left; rw [← hg'_eq] at hn; nlinarith
  · right; right
    refine ⟨fun q => y2 * y3 * Real.sqrt (deltaY y1 y2 y3 q y5 y6) / q,
            -(y4 / upsX (y2 * y2) (y3 * y3) (y4 * y4)) * muCore cLin y1 y2 y3 y4 y5 y6, ?_,
            by simpa [hcne, g'] using taum_weighted_deriv_mu (cLin := cLin) hy1 hy2 hy3 hy4 hd hu,
            by have := div_pos hy4 hu; nlinarith⟩
    filter_upwards [continuousAt_id.eventually (Ioi_mem_nhds hy4),
      (hasDerivAt_deltaY_y4 y1 y2 y3 y4 y5 y6).continuousAt.eventually (Ioi_mem_nhds hd)] with s hs1
        hs2
    have hsq : 0 < Real.sqrt (deltaY y1 y2 y3 s y5 y6) := Real.sqrt_pos.mpr hs2
    exact div_pos (mul_pos (mul_pos hy2 hy3) hsq) hs1
  · right; right
    refine ⟨fun q => y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) / (q * q),
            -(1 / (y4 * y4 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) * uy2Core cLin y1 y2 y3 y4 y5
                y6, ?_,
            taum_weighted_deriv_uy2 (cLin := cLin) hy1 hy2 hy3 hy4 hd hu,
            by
              have : 0 < 1 / (y4 * y4 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) :=
                div_pos one_pos (mul_pos (mul_pos hy4 hy4) hsd)
              nlinarith⟩
    filter_upwards [continuousAt_id.eventually (Ioi_mem_nhds hy4),
      (hasDerivAt_upsX_y4 y2 y3 y4).continuousAt.eventually (Ioi_mem_nhds hu)] with s hs1 hs2
    exact div_pos (mul_pos (mul_pos hy2 hy3) hs2) (mul_pos hs1 hs1)

theorem continuousOn_taum_y56 {y1 y2 y3 y4 c5 c6 C a5 b5 a6 b6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : ∀ p ∈ Set.Icc a5 b5 ×ˢ Set.Icc a6 b6, 0 < deltaY y1 y2 y3 y4 p.1 p.2) :
    ContinuousOn (fun p : ℝ × ℝ => taum y1 y2 y3 y4 p.1 p.2 + c5 * p.1 + c6 * p.2 + C)
      (Set.Icc a5 b5 ×ˢ Set.Icc a6 b6) := by
  have hd_cont : Continuous (fun p : ℝ × ℝ => deltaY y1 y2 y3 y4 p.1 p.2) := by
    unfold deltaY deltaX
    fun_prop
  have hdih : ∀ (cA : ℝ), 0 < cA → ∀ (f4 : ℝ × ℝ → ℝ), Continuous f4 →
      ContinuousOn (fun p : ℝ × ℝ => Real.pi / 2 + Real.arctan (-(f4 p) / Real.sqrt (4 * (cA * cA) *
        deltaY y1 y2 y3 y4 p.1 p.2)))
        (Set.Icc a5 b5 ×ˢ Set.Icc a6 b6) := fun cA hcA f4 hf4 =>
    continuousOn_const.add (Real.continuous_arctan.comp_continuousOn
      (hf4.neg.continuousOn.div ((continuous_const.mul hd_cont).sqrt).continuousOn
        fun p hp => ne_of_gt (Real.sqrt_pos.mpr (mul_pos (by positivity) (hd p hp)))))
  have hc1 := hdih y1 hy1 (fun p => deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (p.1*p.1) (p.2*p.2)) (by
    unfold deltaX4; fun_prop)
  have hc2 := hdih y2 hy2 (fun p => deltaX4 (y2*y2) (y3*y3) (y1*y1) (p.1*p.1) (p.2*p.2) (y4*y4)) (by
    unfold deltaX4; fun_prop)
  have hc3 := hdih y3 hy3 (fun p => deltaX4 (y3*y3) (y1*y1) (y2*y2) (p.2*p.2) (y4*y4) (p.1*p.1)) (by
    unfold deltaX4; fun_prop)
  refine ContinuousOn.congr (((((((hc1.const_mul (rho y1)).add (hc2.const_mul (rho y2))).add
      (hc3.const_mul (rho y3))).sub (continuousOn_const (c := Real.pi + sol0))).add
      (continuous_fst.continuousOn.const_mul c5)).add
      (continuous_snd.continuousOn.const_mul c6)).add (continuousOn_const (c := C))) fun p hp => ?_
  have hDp := hd p hp
  have hD2 : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (p.1 * p.1) (p.2 * p.2) (y4 * y4) =
      deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (p.1 * p.1) (p.2 * p.2) := by
    unfold deltaX
    ring
  have hD3 : deltaX (y3 * y3) (y1 * y1) (y2 * y2) (p.2 * p.2) (y4 * y4) (p.1 * p.1) =
      deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (p.1 * p.1) (p.2 * p.2) := by
    unfold deltaX
    ring
  unfold deltaY at hDp ⊢
  rw [taum_eq_rhoDih, Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1 hDp,
      Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy2 (hD2 ▸ hDp),
      Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy3 (hD3 ▸ hDp), hD2, hD3]
  simp only [div_eq_mul_inv, Pi.add_apply, Pi.sub_apply]

/-- 5-DAG `[cleanDerivLin(0,F), cleanDerivLin(0,T), mu(0), uy2(0), eulerTaum]` soundness helper. -/
theorem fermat5_slot0_disj_of_tree (cLin c0 : QR) (cy : Fin 6 → QR) (hcne : cLin.n ≠ 0)
    (ok : Nat → Bool) (allowLo allowHi : Fin 3 → Prop)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hok : ∀ sig, ok sig = true →
      (sig % 4 = 1 → allowLo 0) ∧ (sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → allowHi 0) ∧
      ((sig / 4) % 4 = 1 → allowLo 1) ∧ ((sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → allowHi 1) ∧
      ((sig / 16) % 4 = 1 → allowLo 2) ∧ ((sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 → allowHi 2))
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (htags : treeTagsOkAt 4 ok tree = true)
    (hchk : CheckLpTreeOK
      [mkCleanDerivLinAdapter 0 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 0 true cLin ⟨0, 0⟩,
       mkMuAdapter 0 cLin,
       mkUy2Adapter 0 cLin,
       mkEulerTaumAdapter ⟨0, 0⟩ c0 cy] none symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < cleanDerivLinTarget 0 false (qrToQ cLin : ℝ) 0 x ∨
      0 < cleanDerivLinTarget 0 true (qrToQ cLin : ℝ) 0 x ∨
      0 < muTarget 0 (qrToQ cLin : ℝ) x ∨
      0 < uy2Target 0 (qrToQ cLin : ℝ) x ∨
      0 < eulerTaumTarget 0 (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  have h0q : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  have hchk' : CheckLpTreeOK
      [mkCleanDerivLinAdapter 0 false cLin ⟨0, 0⟩, mkCleanDerivLinAdapter 0 true cLin ⟨0, 0⟩,
       mkMuAdapter 0 cLin, mkUy2Adapter 0 cLin, gatedAdapter ok (mkEulerTaumAdapter ⟨0, 0⟩ c0 cy)]
         none symPairs root tree :=
    checkLpTreeOK_gate_list_of 4 ok _ none tree symPairs root htags hchk
  set Fs : List ((Fin 6 → ℝ) → ℝ) :=
    [cleanDerivLinTarget 0 false (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget 0 true (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget 0 (qrToQ cLin : ℝ), uy2Target 0 (qrToQ cLin : ℝ),
     eulerTaumTarget (qrToQ ⟨0, 0⟩ : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))]
  have hres := checkLpTreeOK_sound
    [mkCleanDerivLinAdapter 0 false cLin ⟨0, 0⟩, mkCleanDerivLinAdapter 0 true cLin ⟨0, 0⟩,
     mkMuAdapter 0 cLin, mkUy2Adapter 0 cLin,
     gatedAdapter ok (mkEulerTaumAdapter ⟨0, 0⟩ c0 cy)] Fs none root rfl (by
    intro idx mk F hmk hF
    match idx with
    | 0 =>
      simp only [Fs, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_cleanDerivLin 0 false cLin ⟨0, 0⟩ hcne root
    | 1 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_cleanDerivLin 0 true cLin ⟨0, 0⟩ hcne root
    | 2 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_mu 0 cLin hcne root
    | 3 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_uy2 0 cLin hcne root
    | 4 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_eulerTaum_tagged ⟨0, 0⟩ c0 cy ok allowLo allowHi root hcond
        hok hu1 hu2 hu3 hea
    | _ + 5 => simp at hmk) tree symPairs root (fun _ h => h) hchk'
  intro x hx hsym; obtain ⟨F, hFm, hFx⟩ := hres x hx hsym trivial
  simp only [Fs, List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl | rfl | rfl <;> (try rw [h0q] at hFx) <;> tauto

/-- 4-DAG `[cleanDerivLin(slot,F), cleanDerivLin(slot,T), mu(slot), uy2(slot)]` soundness helper. -/
theorem fermat4_slot_disj_of_tree (slot : Fin 3) (cLin : QR) (hcne : cLin.n ≠ 0)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK
      [mkCleanDerivLinAdapter slot false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter slot true cLin ⟨0, 0⟩,
       mkMuAdapter slot cLin,
       mkUy2Adapter slot cLin] none symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < cleanDerivLinTarget slot false (qrToQ cLin : ℝ) 0 x ∨
      0 < cleanDerivLinTarget slot true (qrToQ cLin : ℝ) 0 x ∨
      0 < muTarget slot (qrToQ cLin : ℝ) x ∨
      0 < uy2Target slot (qrToQ cLin : ℝ) x := by
  have h0q : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  set Fs : List ((Fin 6 → ℝ) → ℝ) :=
    [cleanDerivLinTarget slot false (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget slot true (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget slot (qrToQ cLin : ℝ), uy2Target slot (qrToQ cLin : ℝ)]
  have hres := checkLpTreeOK_sound
    [mkCleanDerivLinAdapter slot false cLin ⟨0, 0⟩, mkCleanDerivLinAdapter slot true cLin ⟨0, 0⟩,
     mkMuAdapter slot cLin, mkUy2Adapter slot cLin] Fs none root rfl (by
    intro idx mk F hmk hF
    match idx with
    | 0 =>
      simp only [Fs, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_cleanDerivLin slot false cLin ⟨0, 0⟩ hcne root
    | 1 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_cleanDerivLin slot true cLin ⟨0, 0⟩ hcne root
    | 2 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_mu slot cLin hcne root
    | 3 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_uy2 slot cLin hcne root
    | _ + 4 => simp at hmk) tree symPairs root (fun _ h => h) hchk
  intro x hx hsym; obtain ⟨F, hFm, hFx⟩ := hres x hx hsym trivial
  simp only [Fs, List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl | rfl <;> (try rw [h0q] at hFx) <;> tauto

/-- 8-DAG `[cleanDerivLin/mu/uy2 for slot 1 & slot 2]` soundness helper (for `8248508703`
`fermat_5d_*`). -/
theorem fermat8_y56_disj_of_tree (cLin : QR) (hcne : cLin.n ≠ 0)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK
      [mkCleanDerivLinAdapter 1 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 1 true cLin ⟨0, 0⟩,
       mkMuAdapter 1 cLin,
       mkUy2Adapter 1 cLin,
       mkCleanDerivLinAdapter 2 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 2 true cLin ⟨0, 0⟩,
       mkMuAdapter 2 cLin,
       mkUy2Adapter 2 cLin] none symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      (0 < cleanDerivLinTarget 1 false (qrToQ cLin : ℝ) 0 x ∨
       0 < cleanDerivLinTarget 1 true (qrToQ cLin : ℝ) 0 x ∨
       0 < muTarget 1 (qrToQ cLin : ℝ) x ∨
       0 < uy2Target 1 (qrToQ cLin : ℝ) x) ∨
      (0 < cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) 0 x ∨
       0 < cleanDerivLinTarget 2 true (qrToQ cLin : ℝ) 0 x ∨
       0 < muTarget 2 (qrToQ cLin : ℝ) x ∨
       0 < uy2Target 2 (qrToQ cLin : ℝ) x) := by
  have h0q : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  set Fs : List ((Fin 6 → ℝ) → ℝ) :=
    [cleanDerivLinTarget 1 false (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget 1 true (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget 1 (qrToQ cLin : ℝ), uy2Target 1 (qrToQ cLin : ℝ),
     cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget 2 true (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget 2 (qrToQ cLin : ℝ), uy2Target 2 (qrToQ cLin : ℝ)]
  have hres := checkLpTreeOK_sound
    [mkCleanDerivLinAdapter 1 false cLin ⟨0, 0⟩, mkCleanDerivLinAdapter 1 true cLin ⟨0, 0⟩,
     mkMuAdapter 1 cLin, mkUy2Adapter 1 cLin,
     mkCleanDerivLinAdapter 2 false cLin ⟨0, 0⟩, mkCleanDerivLinAdapter 2 true cLin ⟨0, 0⟩,
     mkMuAdapter 2 cLin, mkUy2Adapter 2 cLin] Fs none root rfl (by
    intro idx mk F hmk hF
    match idx with
    | 0 =>
      simp only [Fs, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_cleanDerivLin 1 false cLin ⟨0, 0⟩ hcne root
    | 1 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_cleanDerivLin 1 true cLin ⟨0, 0⟩ hcne root
    | 2 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_mu 1 cLin hcne root
    | 3 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_uy2 1 cLin hcne root
    | 4 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_cleanDerivLin 2 false cLin ⟨0, 0⟩ hcne root
    | 5 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_cleanDerivLin 2 true cLin ⟨0, 0⟩ hcne root
    | 6 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_mu 2 cLin hcne root
    | 7 =>
      simp only [Fs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk hF
      exact spec_uy2 2 cLin hcne root
    | _ + 8 => simp at hmk) tree symPairs root (fun _ h => h) hchk
  intro x hx hsym; obtain ⟨F, hFm, hFx⟩ := hres x hx hsym trivial
  simp only [Fs, List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rw [h0q] at hFx) <;> tauto

end Kepler.Nli.LpCompact.W2
