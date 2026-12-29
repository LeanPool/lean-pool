/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.OxCompact.ShapeBank
public import LeanPool.Kepler.Nli.Engines.OxCompact.Core
public import LeanPool.Kepler.Text.Packing.Gamma4.Gamma4EnvNum

/-!
# Y4Mono Base

Kepler.Nli.Engines.OxCompact.Y4MonoBase — Analytic `y4`/`y1`/`y2` Derivative Soundness, MVT Pinning,
Parameter Dominance (`B`, `cBb`), and 7-Orbit V4 Wing-Slab Reduction Bridge on `OxCompact`.

Built directly on top of `OxCompact.ShapeBank` + zero-Mathlib `OxCompact.Y4MonoCore` +
`Gamma4Deriv6` (`volY_hasDerivAt_y*`, `dihY_hasDerivAt_y*`, `g4d_lmfun_hasDerivAt_*`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Engines.OxCompact

open Kepler.Text


namespace Y4MonoAux
end Y4MonoAux
open Y4MonoAux

/-! ## 1. Pure algebraic helpers, `upsX`/`deltaX4` positivity, and V4 symmetry -/

private theorem le_mul_self_of_le {a y : ℝ} (ha : 0 ≤ a) (h : a ≤ y) : a * a ≤ y * y :=
  mul_le_mul h h ha (le_trans ha h)

private theorem mul_self_le_of_le {y b : ℝ} (hy : 0 ≤ y) (h : y ≤ b) : y * y ≤ b * b :=
  mul_le_mul h h hy (le_trans hy h)

private theorem upsX_swap23 (a b c : ℝ) : upsX a c b = upsX a b c := by unfold upsX; ring

private theorem fin6_mk0 (h : 0 < 6) : (⟨0, h⟩ : Fin 6) = 0 := rfl
private theorem fin6_mk1 (h : 1 < 6) : (⟨1, h⟩ : Fin 6) = 1 := rfl
private theorem fin6_mk2 (h : 2 < 6) : (⟨2, h⟩ : Fin 6) = 2 := rfl
private theorem fin6_mk3 (h : 3 < 6) : (⟨3, h⟩ : Fin 6) = 3 := rfl
private theorem fin6_mk4 (h : 4 < 6) : (⟨4, h⟩ : Fin 6) = 4 := rfl
private theorem fin6_mk5 (h : 5 < 6) : (⟨5, h⟩ : Fin 6) = 5 := rfl

private theorem some_eq_some_of_fun {α β : Type} {f g : α → β} (h : ∀ x, f x = g x) :
    some f = some g := congrArg some (funext h)

/-- Heron identity for `upsX` at squared edge lengths. -/
theorem upsX_sq_heron (a b c : ℝ) :
    ((a + b + c) * (a + b - c)) * ((a + c - b) * (b + c - a)) =
      upsX (a * a) (b * b) (c * c) := by
  unfold upsX; ring

/-- `upsX` is strictly positive on any triple in `[2, 2.8284]`. -/
theorem upsX_pos_of_bounds {a b c : ℝ}
    (ha1 : (2 : ℝ) ≤ a) (ha2 : a ≤ 28284 / 10000)
    (hb1 : (2 : ℝ) ≤ b) (hb2 : b ≤ 28284 / 10000)
    (hc1 : (2 : ℝ) ≤ c) (hc2 : c ≤ 28284 / 10000) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [← upsX_sq_heron]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < a + b - c := by linarith
  have h3 : 0 < a + c - b := by linarith
  have h4 : 0 < b + c - a := by linarith
  positivity

/-- All 6 `deltaX` partial derivatives at `(x 0^2, ..., x 5^2)` expressed as permuted `deltaX4`. -/
noncomputable def dXPartY : Nat → (Fin 6 → ℝ) → ℝ
  | 0, x => g4dDX1 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  | 1, x => g4dDX2 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  | 2, x => g4dDX3 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  | 3, x => deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  | 4, x => deltaX5 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  | _, x => g4dDX6 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)

theorem dXPartY_eq_dX4_0 (x : Fin 6 → ℝ) :
    deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) =
      dXPartY 0 x := by
  simp only [dXPartY]; unfold deltaX4 g4dDX1; ring

theorem dXPartY_eq_dX4_1 (x : Fin 6 → ℝ) :
    deltaX4 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) =
      dXPartY 1 x := by
  simp only [dXPartY]; unfold deltaX4 g4dDX2; ring

theorem dXPartY_eq_dX4_2 (x : Fin 6 → ℝ) :
    deltaX4 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) =
      dXPartY 2 x := by
  simp only [dXPartY]; unfold deltaX4 g4dDX3; ring

theorem dXPartY_eq_dX4_3 (x : Fin 6 → ℝ) :
    deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      dXPartY 3 x := rfl

theorem dXPartY_eq_dX4_4 (x : Fin 6 → ℝ) :
    deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
      dXPartY 4 x := by
  simp only [dXPartY]; unfold deltaX4 deltaX5; ring

theorem dXPartY_eq_dX4_5 (x : Fin 6 → ℝ) :
    deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
      dXPartY 5 x := by
  simp only [dXPartY]; unfold deltaX4 g4dDX6; ring

/-- On any Ox box with `y0 ∈ [2.463, 2.6508]`, `y3 ∈ [2.52, 2.6508]`, wings `∈ [2, 2.464]`,
`dXPartY 4 x = deltaX4(perm 1) > 0` and `dXPartY 2 x = deltaX4(perm 2) > 0`. -/
theorem dXPartY4_pos {x : Fin 6 → ℝ}
    (h0l : (2463 : ℝ) / 1000 ≤ x 0) (h0h : x 0 ≤ 26508 / 10000)
    (h1l : (2 : ℝ) ≤ x 1) (h1h : x 1 ≤ 2464 / 1000)
    (h2l : (2 : ℝ) ≤ x 2) (h2h : x 2 ≤ 2464 / 1000)
    (h3l : (252 : ℝ) / 100 ≤ x 3) (h3h : x 3 ≤ 26508 / 10000)
    (h4l : (2 : ℝ) ≤ x 4) (h4h : x 4 ≤ 2464 / 1000)
    (h5l : (2 : ℝ) ≤ x 5) (h5h : x 5 ≤ 2464 / 1000) :
    0 < dXPartY 4 x := by
  rw [← dXPartY_eq_dX4_4]
  have hfac : deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
      (x 0 * x 0 - x 5 * x 5) * (x 3 * x 3 - x 2 * x 2) +
      (x 1 * x 1) * (x 2 * x 2 + x 0 * x 0 + x 5 * x 5 + x 3 * x 3 - x 1 * x 1 - 2 * (x 4 * x 4)) :=
        by
    unfold deltaX4; ring
  rw [hfac]
  have hx0l : (6066 / 1000 : ℝ) ≤ x 0 * x 0 := le_trans (by norm_num) (le_mul_self_of_le (by
    norm_num) h0l)
  have hx0h : x 0 * x 0 ≤ (7027 / 1000 : ℝ) := le_trans (mul_self_le_of_le (by linarith) h0h) (by
    norm_num)
  have hx1l : (4 : ℝ) ≤ x 1 * x 1 := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) h1l)
  have hx1h : x 1 * x 1 ≤ (6072 / 1000 : ℝ) := le_trans (mul_self_le_of_le (by linarith) h1h) (by
    norm_num)
  have hx2l : (4 : ℝ) ≤ x 2 * x 2 := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) h2l)
  have hx2h : x 2 * x 2 ≤ (6072 / 1000 : ℝ) := le_trans (mul_self_le_of_le (by linarith) h2h) (by
    norm_num)
  have hx3l : (6350 / 1000 : ℝ) ≤ x 3 * x 3 := le_trans (by norm_num) (le_mul_self_of_le (by
    norm_num) h3l)
  have hx3h : x 3 * x 3 ≤ (7027 / 1000 : ℝ) := le_trans (mul_self_le_of_le (by linarith) h3h) (by
    norm_num)
  have hx4h : x 4 * x 4 ≤ (6072 / 1000 : ℝ) := le_trans (mul_self_le_of_le (by linarith) h4h) (by
    norm_num)
  have hx5l : (4 : ℝ) ≤ x 5 * x 5 := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) h5l)
  have hx5h : x 5 * x 5 ≤ (6072 / 1000 : ℝ) := le_trans (mul_self_le_of_le (by linarith) h5h) (by
    norm_num)
  have hp1 : (-1 / 100 : ℝ) ≤ x 0 * x 0 - x 5 * x 5 := by linarith
  have hp2 : (0 : ℝ) ≤ x 3 * x 3 - x 2 * x 2 := by linarith
  have hp3 : x 3 * x 3 - x 2 * x 2 ≤ (31 / 10 : ℝ) := by linarith
  have hprod : (-4 / 100 : ℝ) ≤ (x 0 * x 0 - x 5 * x 5) * (x 3 * x 3 - x 2 * x 2) := by
    nlinarith only [hp1, hp2, hp3]
  have hlin : (21 / 10 : ℝ) ≤ x 2 * x 2 + x 0 * x 0 + x 5 * x 5 + x 3 * x 3 - x 1 * x 1 - 2 * (x 4 *
    x 4) := by linarith
  nlinarith only [hprod, hlin, hx1l]

theorem dXPartY2_pos {x : Fin 6 → ℝ}
    (h0l : (2463 : ℝ) / 1000 ≤ x 0) (h0h : x 0 ≤ 26508 / 10000)
    (h1l : (2 : ℝ) ≤ x 1) (h1h : x 1 ≤ 2464 / 1000)
    (h2l : (2 : ℝ) ≤ x 2) (h2h : x 2 ≤ 2464 / 1000)
    (h3l : (252 : ℝ) / 100 ≤ x 3) (h3h : x 3 ≤ 26508 / 10000)
    (h4l : (2 : ℝ) ≤ x 4) (h4h : x 4 ≤ 2464 / 1000)
    (h5l : (2 : ℝ) ≤ x 5) (h5h : x 5 ≤ 2464 / 1000) :
    0 < dXPartY 2 x := by
  -- Identical by swapping (x 1 ↔ x 2, x 4 ↔ x 5)!
  let x' : Fin 6 → ℝ := fun i => match i with
    | 0 => x 0 | 1 => x 5 | 2 => x 4 | 3 => x 3 | 4 => x 2 | 5 => x 1
  have hpos := dXPartY4_pos (x := x') h0l h0h h5l h5h h4l h4h h3l h3h h2l h2h h1l h1h
  have heq : dXPartY 4 x' = dXPartY 2 x := by
    simp only [dXPartY, x']; unfold deltaX5 g4dDX3; ring
  linarith

/-- V4 invariance of `oxGenFCfg` (public re-export via `oxGenF_perm1/2/3`). -/
theorem oxGenFCfg_perm_pub (cfg : OxDebtCfg) (p : Fin 3) (x : Fin 6 → ℝ) :
    oxGenFCfg cfg (fun i => x (oxIdxOf p i)) = oxGenFCfg cfg x := by
  unfold oxGenFCfg
  match p with
  | ⟨0, _⟩ =>
    have h : (fun i => x (oxIdxOf ⟨0, by decide⟩ i)) = oxPerm1 x := by
      rw [show oxIdxOf ⟨0, by decide⟩ = oxIdx1 from cOxIdx1_eq]; exact (oxPerm1_eq x).symm
    rw [h]; exact oxGenF_perm1 _ _ _ _ _ _ x
  | ⟨1, _⟩ =>
    have h : (fun i => x (oxIdxOf ⟨1, by decide⟩ i)) = oxPerm2 x := by
      rw [show oxIdxOf ⟨1, by decide⟩ = oxIdx2 from cOxIdx2_eq]; exact (oxPerm2_eq x).symm
    rw [h]; exact oxGenF_perm2 _ _ _ _ _ _ x
  | ⟨2, _⟩ =>
    have h : (fun i => x (oxIdxOf ⟨2, by decide⟩ i)) = oxPerm3 x := by
      rw [show oxIdxOf ⟨2, by decide⟩ = oxIdx3 from cOxIdx3_eq]; exact (oxPerm3_eq x).symm
    rw [h]; exact oxGenF_perm3 _ _ _ _ _ _ x

/-- Weight coefficient `c_k(x) = -g * w_k(x k) + [B if k=0]` matching `mkOxDerivNodes`. -/
noncomputable def oxDerivCoef (cfg : OxDebtCfg) (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  let wk : ℝ :=
    if cfg.lmMask k then (gchi0R + x k * gchi1R) * (-gR)
    else (4 * mm1 / Real.pi) * (-gR)
  if k = 0 then wk + (qrVal cfg.cB : ℝ) else wk

/-- Euclidean Schläfli algebraic part `sqrt(Delta) * ∂(γ4*g + B*dihY)/∂y_j` (0 `inv(y_j)`, 0
`inv(Ua*Ub)`). -/
noncomputable def oxDerivAlg4 (cfg : OxDebtCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  let Ua := upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2)
  let Ub := upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  let c0 := oxDerivCoef cfg 0 x; let c1 := oxDerivCoef cfg 1 x; let c2 := oxDerivCoef cfg 2 x
  let c3 := oxDerivCoef cfg 3 x; let c4 := oxDerivCoef cfg 4 x; let c5 := oxDerivCoef cfg 5 x
  let dsum :=
    (c0 * x 3 - c3 * x 0) * x 0
    - ((c1 * x 3 - c3 * x 1) * x 1 * dXPartY 5 x + (c2 * x 3 - c3 * x 2) * x 2 * dXPartY 4 x) * Ua⁻¹
    - ((c4 * x 3 - c3 * x 4) * x 4 * dXPartY 2 x + (c5 * x 3 - c3 * x 5) * x 5 * dXPartY 1 x) * Ub⁻¹
  (x 3 * dXPartY 3 x) * (gR / 12) + dsum * 2

/-- Algebraic part of the scaled Ox3q1h derivative in the first edge coordinate. -/
noncomputable def oxDerivAlg1 (cfg : OxDebtCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  let Ua := upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
  let Ub := upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
  let c0 := oxDerivCoef cfg 0 x; let c1 := oxDerivCoef cfg 1 x; let c2 := oxDerivCoef cfg 2 x
  let c3 := oxDerivCoef cfg 3 x; let c4 := oxDerivCoef cfg 4 x; let c5 := oxDerivCoef cfg 5 x
  let dsum :=
    (c3 * x 0 - c0 * x 3) * x 3
    - ((c1 * x 0 - c0 * x 1) * x 1 * dXPartY 2 x + (c5 * x 0 - c0 * x 5) * x 5 * dXPartY 4 x) * Ua⁻¹
    - ((c2 * x 0 - c0 * x 2) * x 2 * dXPartY 1 x + (c4 * x 0 - c0 * x 4) * x 4 * dXPartY 5 x) * Ub⁻¹
  (x 0 * dXPartY 0 x) * (gR / 12) + dsum * 2

/-- Algebraic part of the scaled Ox3q1h derivative in the second edge coordinate. -/
noncomputable def oxDerivAlg2 (cfg : OxDebtCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  let Ua := upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  let Ub := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  let c0 := oxDerivCoef cfg 0 x; let c1 := oxDerivCoef cfg 1 x; let c2 := oxDerivCoef cfg 2 x
  let c3 := oxDerivCoef cfg 3 x; let c4 := oxDerivCoef cfg 4 x; let c5 := oxDerivCoef cfg 5 x
  let dsum :=
    (c4 * x 1 - c1 * x 4) * x 4
    - ((c0 * x 1 - c1 * x 0) * x 0 * dXPartY 2 x + (c5 * x 1 - c1 * x 5) * x 5 * dXPartY 3 x) * Ua⁻¹
    - ((c2 * x 1 - c1 * x 2) * x 2 * dXPartY 0 x + (c3 * x 1 - c1 * x 3) * x 3 * dXPartY 5 x) * Ub⁻¹
  (x 1 * dXPartY 1 x) * (gR / 12) + dsum * 2

/-- Full scaled derivatives `sqrt(Delta) * ∂F/∂y_j` for all 4 `OxDerivMode`s. -/
noncomputable def oxDerivTarget (mode : OxDerivMode) (cfg : OxDebtCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  match mode with
  | .d4Alg => oxDerivAlg4 cfg x
  | .d4Full =>
      if cfg.hasBump then
        oxDerivAlg4 cfg x + ((x 3 * (1 / 2) - 63 / 50) * (125000 / 106929 : ℝ)) * Real.sqrt (deltaXY
          x)
      else oxDerivAlg4 cfg x
  | .d1 =>
      if cfg.hasBump then
        oxDerivAlg1 cfg x + ((qrVal cfg.cA : ℝ) - (x 0 * (1 / 2) - 63 / 50) * (125000 / 106929 : ℝ))
          * Real.sqrt (deltaXY x)
      else oxDerivAlg1 cfg x + (qrVal cfg.cA : ℝ) * Real.sqrt (deltaXY x)
  | .d2 =>
      oxDerivAlg2 cfg x + ((qrVal cfg.cBb : ℝ) - dihYPerm 1 x * (gchi1R * gR)) * Real.sqrt (deltaXY
        x)

/-- `oxDerivAlg4` is V4-invariant (all 3 non-trivial V4 permutations fix `x 0` and `x 3`). -/
theorem oxDerivAlg4_perm (cfg : OxDebtCfg)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask
      5)
    (p : Fin 3) (x : Fin 6 → ℝ) :
    oxDerivAlg4 cfg (fun i => x (oxIdxOf p i)) = oxDerivAlg4 cfg x := by
  have h12 : cfg.lmMask 2 = cfg.lmMask 1 := hlm_w.1.symm
  have h14 : cfg.lmMask 4 = cfg.lmMask 1 := hlm_w.2.1.symm
  have h15 : cfg.lmMask 5 = cfg.lmMask 1 := hlm_w.2.2.symm
  match p with
  | ⟨0, _⟩ =>
    unfold oxDerivAlg4 oxDerivCoef
    dsimp only [oxIdxOf, cOxIdx1, vec6]
    simp only [dXPartY, h12, h14, h15,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (5 : Fin 6) ≠ 0 by decide, ite_true, ite_false]
    rw [upsX_swap23 (x 3 * x 3) (x 1 * x 1) (x 2 * x 2),
        upsX_swap23 (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)]
    unfold deltaX4 deltaX5 g4dDX2 g4dDX3 g4dDX6
    ring
  | ⟨1, _⟩ =>
    unfold oxDerivAlg4 oxDerivCoef
    dsimp only [oxIdxOf, cOxIdx2, vec6]
    simp only [dXPartY, h12, h14, h15,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (5 : Fin 6) ≠ 0 by decide, ite_true, ite_false]
    unfold deltaX4 deltaX5 g4dDX2 g4dDX3 g4dDX6
    ring
  | ⟨2, _⟩ =>
    unfold oxDerivAlg4 oxDerivCoef
    dsimp only [oxIdxOf, cOxIdx3, vec6]
    simp only [dXPartY, h12, h14, h15,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (5 : Fin 6) ≠ 0 by decide, ite_true, ite_false]
    rw [upsX_swap23 (x 3 * x 3) (x 1 * x 1) (x 2 * x 2),
        upsX_swap23 (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)]
    unfold deltaX4 deltaX5 g4dDX2 g4dDX3 g4dDX6
    ring

theorem oxDerivTarget_d4_perm (mode : OxDerivMode) (hmode : mode = .d4Alg ∨ mode = .d4Full)
    (cfg : OxDebtCfg)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask
      5)
    (p : Fin 3) (x : Fin 6 → ℝ) :
    oxDerivTarget mode cfg (fun i => x (oxIdxOf p i)) = oxDerivTarget mode cfg x := by
  have hD : deltaXY (fun i => x (oxIdxOf p i)) = deltaXY x := by
    match p with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      unfold deltaXY deltaX; dsimp only [oxIdxOf, cOxIdx1, cOxIdx2, cOxIdx3, vec6]; ring
  have h3 : (fun i => x (oxIdxOf p i)) 3 = x 3 := by
    match p with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  rcases hmode with rfl | rfl
  · exact oxDerivAlg4_perm cfg hlm_w p x
  · unfold oxDerivTarget
    rw [oxDerivAlg4_perm cfg hlm_w p x, hD, h3]

theorem oxDerivAlg1_perm (cfg : OxDebtCfg)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask
      5)
    (p : Fin 3) (x : Fin 6 → ℝ) :
    oxDerivAlg1 cfg (fun i => x (oxIdxOf p i)) = oxDerivAlg1 cfg x := by
  have h12 : cfg.lmMask 2 = cfg.lmMask 1 := hlm_w.1.symm
  have h14 : cfg.lmMask 4 = cfg.lmMask 1 := hlm_w.2.1.symm
  have h15 : cfg.lmMask 5 = cfg.lmMask 1 := hlm_w.2.2.symm
  match p with
  | ⟨0, _⟩ =>
    unfold oxDerivAlg1 oxDerivCoef
    dsimp only [oxIdxOf, cOxIdx1, vec6]
    simp only [dXPartY, h12, h14, h15,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (5 : Fin 6) ≠ 0 by decide, ite_true, ite_false]
    unfold deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6
    ring
  | ⟨1, _⟩ =>
    unfold oxDerivAlg1 oxDerivCoef
    dsimp only [oxIdxOf, cOxIdx2, vec6]
    simp only [dXPartY, h12, h14, h15,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (5 : Fin 6) ≠ 0 by decide, ite_true, ite_false]
    rw [upsX_swap23 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5),
        upsX_swap23 (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)]
    unfold deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6
    ring
  | ⟨2, _⟩ =>
    unfold oxDerivAlg1 oxDerivCoef
    dsimp only [oxIdxOf, cOxIdx3, vec6]
    simp only [dXPartY, h12, h14, h15,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (5 : Fin 6) ≠ 0 by decide, ite_true, ite_false]
    rw [upsX_swap23 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5),
        upsX_swap23 (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)]
    unfold deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6
    ring

theorem oxDerivTarget_d1_perm (cfg : OxDebtCfg)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask
      5)
    (p : Fin 3) (x : Fin 6 → ℝ) :
    oxDerivTarget .d1 cfg (fun i => x (oxIdxOf p i)) = oxDerivTarget .d1 cfg x := by
  have hD : deltaXY (fun i => x (oxIdxOf p i)) = deltaXY x := by
    match p with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      unfold deltaXY deltaX; dsimp only [oxIdxOf, cOxIdx1, cOxIdx2, cOxIdx3, vec6]; ring
  have h0 : (fun i => x (oxIdxOf p i)) 0 = x 0 := by
    match p with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  unfold oxDerivTarget
  rw [oxDerivAlg1_perm cfg hlm_w p x, hD, h0]

/-! ## 2. Exact `HasDerivAt` & `ContinuousOn` for `oxGenFCfg` along `y4`, `y1`, `y2` -/

theorem Y4MonoAux.sqrt_4_sq_mul {y d : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  have h4y : (0 : ℝ) ≤ 4 * (y * y) := by positivity
  rw [Real.sqrt_mul h4y d, show (4 : ℝ) * (y * y) = (2 * y) ^ 2 by ring, Real.sqrt_sq (by linarith)]

private theorem oxGenFCfg_eq_sum (cfg : OxDebtCfg) (x : Fin 6 → ℝ) :
    oxGenFCfg cfg x =
      let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
      gR * volY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      + (8 * mm1) * gR
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) + (qrVal cfg.cB : ℝ)) *
        dihYPerm 0 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2))) * dihYPerm 1 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2))) * dihYPerm 2 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2))) * dihYPerm 3 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2))) * dihYPerm 4 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2))) * dihYPerm 5 x
      + (if cfg.hasBump then bump (x 0 / 2) - bump (x 3 / 2) else 0)
      + ((qrVal cfg.cA : ℝ) * x 0 + (qrVal cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5) + (qrVal cfg.cC :
        ℝ)) := by
  unfold oxGenFCfg oxGenF gamma4fgcy dihYPerm qrVal
  rw [vol4f_eq]
  cases cfg.gHalf <;> cases cfg.hasBump <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    ring

private theorem oxDerivCoef_eq_lm (cfg : OxDebtCfg) (x : Fin 6 → ℝ) (k : Fin 6)
    (hlm : if cfg.lmMask k then x k ≤ 2 * h0 else 2 * h0 ≤ x k) :
    oxDerivCoef cfg k x =
      let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
      (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x k / 2))) +
        if k = 0 then (qrVal cfg.cB : ℝ) else 0 := by
  unfold oxDerivCoef
  cases hm : cfg.lmMask k
  · simp only [hm, Bool.false_eq_true, ite_false] at hlm ⊢
    rw [lmfun_eq_zero' (by linarith)]
    split_ifs <;> ring
  · simp only [hm, ite_true] at hlm ⊢
    have hg := gchi_eq_lin (y := x k) (by linarith)
    rw [← hg]; unfold gchi gchi0R gchi1R
    split_ifs <;> ring

/-- Continuity of `lmfun` on `ℝ`. -/
theorem lmfun_continuous : Continuous lmfun := by
  unfold lmfun
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
  intro x hx; rw [hx]; simp

theorem Y4MonoAux.continuousAt_oxGenFCfg_coord (cfg : OxDebtCfg) (x : Fin 6 → ℝ) (j : Fin 6)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x) :
    ContinuousAt (fun t => oxGenFCfg cfg (Function.update x j t)) (x j) := by
  have heq : (fun t => oxGenFCfg cfg (Function.update x j t)) =
      fun t =>
        let y := Function.update x j t
        let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
        gR * volY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
        + (8 * mm1) * gR
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y 0 / 2)) + (qrVal cfg.cB : ℝ)) *
          dihYPerm 0 y
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y 1 / 2))) * dihYPerm 1 y
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y 2 / 2))) * dihYPerm 2 y
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y 3 / 2))) * dihYPerm 3 y
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y 4 / 2))) * dihYPerm 4 y
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y 5 / 2))) * dihYPerm 5 y
        + (if cfg.hasBump then bump (y 0 / 2) - bump (y 3 / 2) else 0)
        + ((qrVal cfg.cA : ℝ) * y 0 + (qrVal cfg.cBb : ℝ) * (y 1 + y 2 + y 4 + y 5) + (qrVal cfg.cC
          : ℝ)) := by
    funext t; exact oxGenFCfg_eq_sum cfg (Function.update x j t)
  rw [heq]
  have hc : ∀ i : Fin 6, ContinuousAt (fun t => Function.update x j t i) (x j) := by
    intro i; by_cases hij : i = j
    · subst hij; simp only [Function.update_self]; exact continuousAt_id
    · simp only [Function.update_of_ne hij]; exact continuousAt_const
  have hvol : ContinuousAt (fun t => volY (Function.update x j t 0) (Function.update x j t 1)
      (Function.update x j t 2) (Function.update x j t 3) (Function.update x j t 4)
      (Function.update x j t 5)) (x j) := by
    have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
    fin_cases j
    · simpa [Function.update] using (volY_hasDerivAt_y1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      hdY).continuousAt
  have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
  have hd_perm : ∀ k : Fin 6, ContinuousAt (fun t => dihYPerm k.val (Function.update x j t)) (x j)
    := by
    intro k
    fin_cases k <;> fin_cases j <;> dsimp only [dihYPerm] <;> simp only [Function.update]
    · exact (dihY_hasDerivAt_y1 _ _ _ _ _ _ (hpos 0) hdY).continuousAt
    · exact (dihY_hasDerivAt_y2 _ _ _ _ _ _ (hpos 0) hdY).continuousAt
    · exact (dihY_hasDerivAt_y3 _ _ _ _ _ _ (hpos 0) hdY).continuousAt
    · exact (dihY_hasDerivAt_y4 _ _ _ _ _ _ (hpos 0) hdY).continuousAt
    · exact (dihY_hasDerivAt_y5 _ _ _ _ _ _ (hpos 0) hdY).continuousAt
    · exact (dihY_hasDerivAt_y6 _ _ _ _ _ _ (hpos 0) hdY).continuousAt
    · exact (dihY_hasDerivAt_y3 _ _ _ _ _ _ (hpos 1) (by rw [g4d_deltaY_p231564]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y1 _ _ _ _ _ _ (hpos 1) (by rw [g4d_deltaY_p231564]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y2 _ _ _ _ _ _ (hpos 1) (by rw [g4d_deltaY_p231564]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y6 _ _ _ _ _ _ (hpos 1) (by rw [g4d_deltaY_p231564]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y4 _ _ _ _ _ _ (hpos 1) (by rw [g4d_deltaY_p231564]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y5 _ _ _ _ _ _ (hpos 1) (by rw [g4d_deltaY_p231564]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y2 _ _ _ _ _ _ (hpos 2) (by rw [g4d_deltaY_p312645]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y3 _ _ _ _ _ _ (hpos 2) (by rw [g4d_deltaY_p312645]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y1 _ _ _ _ _ _ (hpos 2) (by rw [g4d_deltaY_p312645]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y5 _ _ _ _ _ _ (hpos 2) (by rw [g4d_deltaY_p312645]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y6 _ _ _ _ _ _ (hpos 2) (by rw [g4d_deltaY_p312645]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y4 _ _ _ _ _ _ (hpos 2) (by rw [g4d_deltaY_p312645]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y4 _ _ _ _ _ _ (hpos 3) (by rw [g4d_deltaY_p435162]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y6 _ _ _ _ _ _ (hpos 3) (by rw [g4d_deltaY_p435162]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y2 _ _ _ _ _ _ (hpos 3) (by rw [g4d_deltaY_p435162]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y1 _ _ _ _ _ _ (hpos 3) (by rw [g4d_deltaY_p435162]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y3 _ _ _ _ _ _ (hpos 3) (by rw [g4d_deltaY_p435162]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y5 _ _ _ _ _ _ (hpos 3) (by rw [g4d_deltaY_p435162]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y2 _ _ _ _ _ _ (hpos 4) (by rw [g4d_deltaY_p516243]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y4 _ _ _ _ _ _ (hpos 4) (by rw [g4d_deltaY_p516243]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y6 _ _ _ _ _ _ (hpos 4) (by rw [g4d_deltaY_p516243]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y5 _ _ _ _ _ _ (hpos 4) (by rw [g4d_deltaY_p516243]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y1 _ _ _ _ _ _ (hpos 4) (by rw [g4d_deltaY_p516243]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y3 _ _ _ _ _ _ (hpos 4) (by rw [g4d_deltaY_p516243]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y2 _ _ _ _ _ _ (hpos 5) (by rw [g4d_deltaY_p615342]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y6 _ _ _ _ _ _ (hpos 5) (by rw [g4d_deltaY_p615342]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y4 _ _ _ _ _ _ (hpos 5) (by rw [g4d_deltaY_p615342]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y5 _ _ _ _ _ _ (hpos 5) (by rw [g4d_deltaY_p615342]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y3 _ _ _ _ _ _ (hpos 5) (by rw [g4d_deltaY_p615342]; exact
      hdY)).continuousAt
    · exact (dihY_hasDerivAt_y1 _ _ _ _ _ _ (hpos 5) (by rw [g4d_deltaY_p615342]; exact
      hdY)).continuousAt
  have hlmc : ∀ i : Fin 6, ContinuousAt (fun t => lmfun (Function.update x j t i / 2)) (x j) :=
    fun i => lmfun_continuous.continuousAt.comp ((hc i).div_const 2)
  have hbmp : ContinuousAt (fun t => if cfg.hasBump then
      bump (Function.update x j t 0 / 2) - bump (Function.update x j t 3 / 2) else 0) (x j) := by
    cases cfg.hasBump
    · simp only [Bool.false_eq_true, ite_false]; exact continuousAt_const
    · simp only [ite_true]; unfold bump
      exact (continuousAt_const.mul (continuousAt_const.sub ((((hc 0).div_const 2).sub
        continuousAt_const).pow 2 |>.div_const _))).sub
        (continuousAt_const.mul (continuousAt_const.sub ((((hc 3).div_const 2).sub
          continuousAt_const).pow 2 |>.div_const _)))
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hlin : ContinuousAt (fun t => (qrVal cfg.cA : ℝ) * Function.update x j t 0 +
      (qrVal cfg.cBb : ℝ) * (Function.update x j t 1 + Function.update x j t 2 + Function.update x j
        t 4 + Function.update x j t 5) +
      (qrVal cfg.cC : ℝ)) (x j) :=
    ((continuousAt_const.mul (hc 0)).add (continuousAt_const.mul ((((hc 1).add (hc 2)).add (hc
      4)).add (hc 5)))).add continuousAt_const
  have hw : ∀ k : Fin 6, ContinuousAt (fun t => -gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) *
    lmfun (Function.update x j t k / 2))) (x j) :=
    fun k => continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul (hlmc k)))
  exact (((((((((continuousAt_const.mul hvol).add continuousAt_const).add
    (((hw 0).add continuousAt_const).mul (hd_perm 0))).add
    ((hw 1).mul (hd_perm 1))).add
    ((hw 2).mul (hd_perm 2))).add
    ((hw 3).mul (hd_perm 3))).add
    ((hw 4).mul (hd_perm 4))).add
    ((hw 5).mul (hd_perm 5))).add hbmp).add hlin

/-- Exact `HasDerivAt` of `oxGenFCfg cfg` in `y4` (`j = 3`) when `2 * h0 < x 3` (`lmMask 3 =
false`). -/
theorem oxGenFCfg_hasDerivAt_y4 (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (_hmask3 : cfg.lmMask 3 = false)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (h3gt : 2 * h0 < x 3) :
    HasDerivAt (fun t => oxGenFCfg cfg (Function.update x 3 t))
      (oxDerivTarget .d4Full cfg x / Real.sqrt (deltaXY x)) (x 3) := by
  have heq : (fun t => oxGenFCfg cfg (Function.update x 3 t)) =
      fun t =>
        let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
        gR * volY (x 0) (x 1) (x 2) t (x 4) (x 5)
        + (8 * mm1) * gR
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) + (qrVal cfg.cB : ℝ)) *
          dihY (x 0) (x 1) (x 2) t (x 4) (x 5)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2))) * dihY (x 1) (x 2) (x
          0) (x 4) (x 5) t
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2))) * dihY (x 2) (x 0) (x
          1) (x 5) t (x 4)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2))) * dihY t (x 2) (x 4) (x
          0) (x 5) (x 1)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2))) * dihY (x 4) (x 0) (x
          5) (x 1) t (x 2)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2))) * dihY (x 5) (x 0) (x
          4) (x 2) t (x 1)
        + (if cfg.hasBump then bump (x 0 / 2) - bump (t / 2) else 0)
        + ((qrVal cfg.cA : ℝ) * x 0 + (qrVal cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5) + (qrVal cfg.cC
          : ℝ)) := by
    funext t
    rw [oxGenFCfg_eq_sum cfg (Function.update x 3 t)]
    unfold dihYPerm
    simp [Function.update]
  rw [heq]
  have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hv := (volY_hasDerivAt_y4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).const_mul gR
  have hd0 := (dihY_hasDerivAt_y4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hpos 0) hdY).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) + (qrVal cfg.cB : ℝ))
  have hd1 := (dihY_hasDerivAt_y6 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) (hpos 1) (by
      rw [g4d_deltaY_p231564]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2)))
  have hd2 := (dihY_hasDerivAt_y5 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) (hpos 2) (by
      rw [g4d_deltaY_p312645]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2)))
  have hlm3 : HasDerivAt (fun t => lmfun (t / 2)) 0 (x 3) := by
    have h := g4d_hasDerivAt_lmfun_div2 (x := x 3) (g4d_lmfun_hasDerivAt_of_gt (x := x 3 / 2) (by
      linarith))
    simpa using h
  have hw3 : HasDerivAt (fun t => -gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2))) 0
    (x 3) := by
    have h := ((hasDerivAt_const (x 3) (4 * mm1 / Real.pi)).sub (hlm3.const_mul (8 * mm2 /
      Real.pi))).const_mul (-gR)
    simpa using h
  have hd3 := hw3.mul (dihY_hasDerivAt_y1 (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) (hpos 3) (by
      rw [g4d_deltaY_p435162]
      exact hdY))
  have hd4 := (dihY_hasDerivAt_y5 (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) (hpos 4) (by
      rw [g4d_deltaY_p516243]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2)))
  have hd5 := (dihY_hasDerivAt_y5 (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) (hpos 5) (by
      rw [g4d_deltaY_p615342]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2)))
  have hbmp : HasDerivAt (fun t => if cfg.hasBump then bump (x 0 / 2) - bump (t / 2) else 0)
      (if cfg.hasBump then (x 3 * (1 / 2) - 63 / 50) * (125000 / 106929 : ℝ) else 0) (x 3) := by
    cases cfg.hasBump
    · exact hasDerivAt_const (x 3) 0
    · simp only [ite_true]
      have hbe : (fun t : ℝ => bump (x 0 / 2) - bump (t / 2)) =
          fun t => ((t * (1 / 2) - 63 / 50) * (t * (1 / 2) - 63 / 50) -
                    (x 0 * (1 / 2) - 63 / 50) * (x 0 * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ)
                      := by
        funext t; unfold bump h0 hplus; ring
      rw [hbe]
      have hlin : HasDerivAt (fun t : ℝ => t * (1 / 2) - 63 / 50) (1 / 2) (x 3) := by
        simpa using ((hasDerivAt_id (x 3)).mul_const (1 / 2 : ℝ)).sub_const (63 / 50 : ℝ)
      have hsq := ((hlin.mul hlin).sub_const ((x 0 * (1 / 2) - 63 / 50) * (x 0 * (1 / 2) - 63 /
        50))).mul_const (125000 / 106929 : ℝ)
      exact hsq.congr_deriv (by ring)
  have htot := (((((((((hv.add_const ((8 * mm1) * gR)).add hd0).add hd1).add hd2).add hd3).add
    hd4).add hd5).add hbmp).add_const ((qrVal cfg.cA : ℝ) * x 0 + (qrVal cfg.cBb : ℝ) * (x 1 + x 2 +
    x 4 + x 5) + (qrVal cfg.cC : ℝ)))
  refine htot.congr_deriv ?_
  have hsD_pos : 0 < Real.sqrt (deltaXY x) := Real.sqrt_pos.mpr hd
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt hsD_pos
  have hc0 := oxDerivCoef_eq_lm cfg x 0 (hlm 0)
  have hc1 := oxDerivCoef_eq_lm cfg x 1 (hlm 1)
  have hc2 := oxDerivCoef_eq_lm cfg x 2 (hlm 2)
  have hc3 := oxDerivCoef_eq_lm cfg x 3 (hlm 3)
  have hc4 := oxDerivCoef_eq_lm cfg x 4 (hlm 4)
  have hc5 := oxDerivCoef_eq_lm cfg x 5 (hlm 5)
  simp only [show (1 : Fin 6) ≠ 0 by decide,
    show (2 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 0 by decide,
    show (4 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 0 by decide,
    ite_true, ite_false, add_zero] at hc0 hc1 hc2 hc3 hc4 hc5
  rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hc5]
  unfold oxDerivTarget oxDerivAlg4
  unfold g4dDDihY1 g4dDDihY4 g4dDDihY5 g4dDDihY6 g4dDihX1 g4dDihX4 g4dDihX5 g4dDihX6
  rw [g4d_deltaX_p231564, g4d_deltaX_p312645, g4d_deltaX_p435162, g4d_deltaX_p516243,
    g4d_deltaX_p615342]
  rw [sqrt_4_sq_mul (hpos 0), sqrt_4_sq_mul (hpos 1), sqrt_4_sq_mul (hpos 2),
      sqrt_4_sq_mul (hpos 3), sqrt_4_sq_mul (hpos 4), sqrt_4_sq_mul (hpos 5)]
  have hdx1_p : deltaX5 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
    dXPartY 5 x := by
    simp only [dXPartY]; unfold deltaX5 g4dDX6; ring
  have hdx2_p : g4dDX6 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
    dXPartY 4 x := by
    simp only [dXPartY]; unfold deltaX5 g4dDX6; ring
  have hdx4_p : g4dDX6 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) =
    dXPartY 2 x := by
    simp only [dXPartY]; unfold g4dDX3 g4dDX6; ring
  have hdx5_p : g4dDX6 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) =
    dXPartY 1 x := by
    simp only [dXPartY]; unfold g4dDX2 g4dDX6; ring
  have hdx3_d4 : deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) =
    dXPartY 0 x :=
    dXPartY_eq_dX4_0 x
  have hdx3_d1 : g4dDX1 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) =
    dXPartY 3 x := by
    simp only [dXPartY]; unfold g4dDX1 deltaX4; ring
  have hu1 : upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) = upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) :=
    by
    unfold upsX; ring
  have hu2 : upsX (x 2 * x 2) (x 1 * x 1) (x 3 * x 3) = upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) :=
    by
    unfold upsX; ring
  have hu3a : upsX (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) = upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) :=
    by
    unfold upsX; ring
  have hu4 : upsX (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) :=
    by
    unfold upsX; ring
  have hu5 : upsX (x 5 * x 5) (x 4 * x 4) (x 3 * x 3) = upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) :=
    by
    unfold upsX; ring
  have hschlafli4 :
      dXPartY 0 x * deltaXY x + x 3 * x 3 * dXPartY 0 x * dXPartY 3 x -
        2 * (x 3 * x 3) * deltaXY x * (-2 * (x 3 * x 3) + x 2 * x 2 + x 4 * x 4 - 2 * (x 0 * x 0) +
          x 5 * x 5 + x 1 * x 1) =
      -((x 0 * x 0) * (upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) * upsX (x 3 * x 3) (x 4 * x 4) (x 5
        * x 5))
        - (x 1 * x 1 * dXPartY 5 x + x 2 * x 2 * dXPartY 4 x) * upsX (x 3 * x 3) (x 4 * x 4) (x 5 *
          x 5)
        - (x 4 * x 4 * dXPartY 2 x + x 5 * x 5 * dXPartY 1 x) * upsX (x 3 * x 3) (x 1 * x 1) (x 2 *
          x 2)) := by
    simp only [dXPartY]; unfold deltaXY upsX deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6;
      ring
  rw [hdx1_p, hdx2_p, hdx4_p, hdx5_p, hdx3_d4, hdx3_d1, hu1, hu2, hu3a, hu4, hu5]
  have hy0_ne : x 0 ≠ 0 := ne_of_gt (hpos 0)
  have hy1_ne : x 1 ≠ 0 := ne_of_gt (hpos 1)
  have hy2_ne : x 2 ≠ 0 := ne_of_gt (hpos 2)
  have hy3_ne : x 3 ≠ 0 := ne_of_gt (hpos 3)
  have hy4_ne : x 4 ≠ 0 := ne_of_gt (hpos 4)
  have hy5_ne : x 5 ≠ 0 := ne_of_gt (hpos 5)
  have hE := g4d_ups_delta (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1)
  have hEpos : 0 < upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) * upsX (x 3 * x 3) (x 2 * x 2) (x 1 * x
    1) := by
    have hd3p : 0 < deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1)
      := by
      rw [g4d_deltaX_p435162]; exact hd
    have hsq := sq_nonneg (deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1
      * x 1))
    have hx3sq : 0 < x 3 * x 3 := mul_pos (hpos 3) (hpos 3)
    nlinarith only [hE, hd3p, hsq, hx3sq]
  have hUb_ne : upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt
    hEpos)).1
  have hUa_ne : upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) ≠ 0 := by
    rw [← hu3a]; exact (mul_ne_zero_iff.mp (ne_of_gt hEpos)).2
  have hDp1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
    deltaXY x :=
    g4d_deltaX_p231564 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp2 : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
    deltaXY x :=
    g4d_deltaX_p312645 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp3 : deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) =
    deltaXY x :=
    g4d_deltaX_p435162 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp4 : deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) =
    deltaXY x :=
    g4d_deltaX_p516243 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp5 : deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) =
    deltaXY x :=
    g4d_deltaX_p615342 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  simp only [deltaY, dXPartY_eq_dX4_3, zero_mul, hDp1, hDp3, hDp4]
  rw [show deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = deltaXY
    x from rfl]
  rw [hschlafli4]
  cases cfg.hasBump <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    (field_simp [hsD_ne, hy0_ne, hy1_ne, hy2_ne, hy3_ne, hy4_ne, hy5_ne, hUa_ne, hUb_ne]
     simp only [← sq] at hUa_ne hUb_ne; field_simp [hUa_ne, hUb_ne]
     ring)

/-- Exact `HasDerivAt` of `oxGenFCfg cfg` in `y1` (`j = 0`) when `2 * h0 < x 0` (`lmMask 0 =
false`). -/
theorem oxGenFCfg_hasDerivAt_y1 (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (_hmask0 : cfg.lmMask 0 = false)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (h0gt : 2 * h0 < x 0) :
    HasDerivAt (fun t => oxGenFCfg cfg (Function.update x 0 t))
      (oxDerivTarget .d1 cfg x / Real.sqrt (deltaXY x)) (x 0) := by
  have heq : (fun t => oxGenFCfg cfg (Function.update x 0 t)) =
      fun t =>
        let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
        gR * volY t (x 1) (x 2) (x 3) (x 4) (x 5)
        + (8 * mm1) * gR
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2)) + (qrVal cfg.cB : ℝ)) *
          dihY t (x 1) (x 2) (x 3) (x 4) (x 5)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2))) * dihY (x 1) (x 2) t
          (x 4) (x 5) (x 3)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2))) * dihY (x 2) t (x 1)
          (x 5) (x 3) (x 4)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2))) * dihY (x 3) (x 2) (x
          4) t (x 5) (x 1)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2))) * dihY (x 4) t (x 5)
          (x 1) (x 3) (x 2)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2))) * dihY (x 5) t (x 4)
          (x 2) (x 3) (x 1)
        + (if cfg.hasBump then bump (t / 2) - bump (x 3 / 2) else 0)
        + ((qrVal cfg.cA : ℝ) * t + (qrVal cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5) + (qrVal cfg.cC :
          ℝ)) := by
    funext t
    rw [oxGenFCfg_eq_sum cfg (Function.update x 0 t)]
    unfold dihYPerm
    simp [Function.update]
  rw [heq]
  have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hv := (volY_hasDerivAt_y1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).const_mul gR
  have hlm0 : HasDerivAt (fun t => lmfun (t / 2)) 0 (x 0) := by
    have h := g4d_hasDerivAt_lmfun_div2 (x := x 0) (g4d_lmfun_hasDerivAt_of_gt (x := x 0 / 2) (by
      linarith))
    simpa using h
  have hw0 : HasDerivAt (fun t => -gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2)) +
    (qrVal cfg.cB : ℝ)) 0 (x 0) := by
    have h := (((hasDerivAt_const (x 0) (4 * mm1 / Real.pi)).sub (hlm0.const_mul (8 * mm2 /
      Real.pi))).const_mul (-gR)).add_const (qrVal cfg.cB : ℝ)
    simpa using h
  have hd0 := hw0.mul (dihY_hasDerivAt_y1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hpos 0) hdY)
  have hd1 := (dihY_hasDerivAt_y3 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) (hpos 1) (by
      rw [g4d_deltaY_p231564]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2)))
  have hd2 := (dihY_hasDerivAt_y2 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) (hpos 2) (by
      rw [g4d_deltaY_p312645]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2)))
  have hd3 := (dihY_hasDerivAt_y4 (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) (hpos 3) (by
      rw [g4d_deltaY_p435162]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2)))
  have hd4 := (dihY_hasDerivAt_y2 (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) (hpos 4) (by
      rw [g4d_deltaY_p516243]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2)))
  have hd5 := (dihY_hasDerivAt_y2 (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) (hpos 5) (by
      rw [g4d_deltaY_p615342]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2)))
  have hbmp : HasDerivAt (fun t => if cfg.hasBump then bump (t / 2) - bump (x 3 / 2) else 0)
      (if cfg.hasBump then -((x 0 * (1 / 2) - 63 / 50) * (125000 / 106929 : ℝ)) else 0) (x 0) := by
    cases cfg.hasBump
    · exact hasDerivAt_const (x 0) 0
    · simp only [ite_true]
      have hbe : (fun t : ℝ => bump (t / 2) - bump (x 3 / 2)) =
          fun t => ((x 3 * (1 / 2) - 63 / 50) * (x 3 * (1 / 2) - 63 / 50) -
                    (t * (1 / 2) - 63 / 50) * (t * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ) := by
        funext t; unfold bump h0 hplus; ring
      rw [hbe]
      have hlin : HasDerivAt (fun t : ℝ => t * (1 / 2) - 63 / 50) (1 / 2) (x 0) := by
        simpa using ((hasDerivAt_id (x 0)).mul_const (1 / 2 : ℝ)).sub_const (63 / 50 : ℝ)
      have hsq := ((hasDerivAt_const (x 0) ((x 3 * (1 / 2) - 63 / 50) * (x 3 * (1 / 2) - 63 /
        50))).sub (hlin.mul hlin)).mul_const (125000 / 106929 : ℝ)
      exact hsq.congr_deriv (by ring)
  have hlinA : HasDerivAt (fun t => (qrVal cfg.cA : ℝ) * t + (qrVal cfg.cBb : ℝ) * (x 1 + x 2 + x 4
    + x 5) + (qrVal cfg.cC : ℝ))
      (qrVal cfg.cA : ℝ) (x 0) := by
    simpa using (((hasDerivAt_id (x 0)).const_mul (qrVal cfg.cA : ℝ)).add_const ((qrVal cfg.cBb : ℝ)
      * (x 1 + x 2 + x 4 + x 5))).add_const (qrVal cfg.cC : ℝ)
  have htot := (((((((((hv.add_const ((8 * mm1) * gR)).add hd0).add hd1).add hd2).add hd3).add
    hd4).add hd5).add hbmp).add hlinA)
  refine htot.congr_deriv ?_
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hc0 := oxDerivCoef_eq_lm cfg x 0 (hlm 0)
  have hc1 := oxDerivCoef_eq_lm cfg x 1 (hlm 1)
  have hc2 := oxDerivCoef_eq_lm cfg x 2 (hlm 2)
  have hc3 := oxDerivCoef_eq_lm cfg x 3 (hlm 3)
  have hc4 := oxDerivCoef_eq_lm cfg x 4 (hlm 4)
  have hc5 := oxDerivCoef_eq_lm cfg x 5 (hlm 5)
  simp only [show (1 : Fin 6) ≠ 0 by decide,
    show (2 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 0 by decide,
    show (4 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 0 by decide,
    ite_true, ite_false, add_zero] at hc0 hc1 hc2 hc3 hc4 hc5
  rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hc5]
  unfold oxDerivTarget oxDerivAlg1
  unfold g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4
  rw [g4d_deltaX_p231564, g4d_deltaX_p312645, g4d_deltaX_p435162, g4d_deltaX_p516243,
    g4d_deltaX_p615342]
  rw [sqrt_4_sq_mul (hpos 0), sqrt_4_sq_mul (hpos 1), sqrt_4_sq_mul (hpos 2),
      sqrt_4_sq_mul (hpos 3), sqrt_4_sq_mul (hpos 4), sqrt_4_sq_mul (hpos 5)]
  have hdx1_p : g4dDX2 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
    dXPartY 2 x := by
    simp only [dXPartY]; unfold g4dDX2 g4dDX3; ring
  have hdx2_p : g4dDX3 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
    dXPartY 1 x := by
    simp only [dXPartY]; unfold g4dDX2 g4dDX3; ring
  have hdx4_p : g4dDX3 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) =
    dXPartY 5 x := by
    simp only [dXPartY]; unfold g4dDX3 g4dDX6; ring
  have hdx5_p : g4dDX3 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) =
    dXPartY 4 x := by
    simp only [dXPartY]; unfold g4dDX3 deltaX5; ring
  have hu1 : upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) :=
    by unfold upsX; ring
  have hu2 : upsX (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) = upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) :=
    by unfold upsX; ring
  have hu4 : upsX (x 4 * x 4) (x 0 * x 0) (x 2 * x 2) = upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) :=
    by unfold upsX; ring
  have hu5 : upsX (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) :=
    by unfold upsX; ring
  have hschlafli1 :
      dXPartY 3 x * deltaXY x + x 0 * x 0 * dXPartY 3 x * dXPartY 0 x -
        2 * (x 0 * x 0) * deltaXY x * (-2 * (x 0 * x 0) + x 1 * x 1 + x 2 * x 2 - 2 * (x 3 * x 3) +
          x 4 * x 4 + x 5 * x 5) =
      -((x 3 * x 3) * (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) * upsX (x 0 * x 0) (x 2 * x 2) (x 4
        * x 4))
        - (x 1 * x 1 * dXPartY 2 x + x 5 * x 5 * dXPartY 4 x) * upsX (x 0 * x 0) (x 2 * x 2) (x 4 *
          x 4)
        - (x 2 * x 2 * dXPartY 1 x + x 4 * x 4 * dXPartY 5 x) * upsX (x 0 * x 0) (x 1 * x 1) (x 5 *
          x 5)) := by
    simp only [dXPartY]; unfold deltaXY upsX deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6;
      ring
  rw [hdx1_p, hdx2_p, hdx4_p, hdx5_p, hu1, hu2, hu4, hu5]
  have hy0_ne : x 0 ≠ 0 := ne_of_gt (hpos 0)
  have hy1_ne : x 1 ≠ 0 := ne_of_gt (hpos 1)
  have hy2_ne : x 2 ≠ 0 := ne_of_gt (hpos 2)
  have hy3_ne : x 3 ≠ 0 := ne_of_gt (hpos 3)
  have hy4_ne : x 4 ≠ 0 := ne_of_gt (hpos 4)
  have hy5_ne : x 5 ≠ 0 := ne_of_gt (hpos 5)
  have hE := g4d_ups_delta (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hEpos : 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) * upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x
    5) := by
    have hsq := sq_nonneg (deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5
      * x 5))
    have hx0sq : 0 < x 0 * x 0 := mul_pos (hpos 0) (hpos 0)
    have hd0p : 0 < deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
      := hd
    nlinarith only [hE, hd0p, hsq, hx0sq]
  have hUb_ne : upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt
    hEpos)).1
  have hUa_ne : upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt
    hEpos)).2
  have hd0_eq : g4dDX1 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
    dXPartY 0 x := rfl
  have hDp1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
    deltaXY x :=
    g4d_deltaX_p231564 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp2 : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
    deltaXY x :=
    g4d_deltaX_p312645 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp3 : deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) =
    deltaXY x :=
    g4d_deltaX_p435162 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp4 : deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) =
    deltaXY x :=
    g4d_deltaX_p516243 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp5 : deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) =
    deltaXY x :=
    g4d_deltaX_p615342 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  simp only [deltaY, dXPartY_eq_dX4_3, hd0_eq, zero_mul, hDp1, hDp3, hDp4]
  rw [show deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = deltaXY
    x from rfl]
  rw [hschlafli1]
  cases cfg.hasBump <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    (field_simp [hsD_ne, hy0_ne, hy1_ne, hy2_ne, hy3_ne, hy4_ne, hy5_ne, hUa_ne, hUb_ne]
     simp only [← sq] at hUa_ne hUb_ne; field_simp [hUa_ne, hUb_ne]
     ring)

/-- Exact `HasDerivAt` of `oxGenFCfg cfg` in `y2` (`j = 1`) when `x 1 < 2 * h0` (`lmMask 1 = true`).
-/
theorem oxGenFCfg_hasDerivAt_y2 (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (_hmask1 : cfg.lmMask 1 = true)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (h1lt : x 1 < 2 * h0) :
    HasDerivAt (fun t => oxGenFCfg cfg (Function.update x 1 t))
      (oxDerivTarget .d2 cfg x / Real.sqrt (deltaXY x)) (x 1) := by
  have heq : (fun t => oxGenFCfg cfg (Function.update x 1 t)) =
      fun t =>
        let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
        gR * volY (x 0) t (x 2) (x 3) (x 4) (x 5)
        + (8 * mm1) * gR
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) + (qrVal cfg.cB : ℝ)) *
          dihY (x 0) t (x 2) (x 3) (x 4) (x 5)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2))) * dihY t (x 2) (x 0) (x
          4) (x 5) (x 3)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2))) * dihY (x 2) (x 0) t
          (x 5) (x 3) (x 4)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2))) * dihY (x 3) (x 2) (x
          4) (x 0) (x 5) t
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2))) * dihY (x 4) (x 0) (x
          5) t (x 3) (x 2)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2))) * dihY (x 5) (x 0) (x
          4) (x 2) (x 3) t
        + (if cfg.hasBump then bump (x 0 / 2) - bump (x 3 / 2) else 0)
        + ((qrVal cfg.cA : ℝ) * x 0 + (qrVal cfg.cBb : ℝ) * (t + x 2 + x 4 + x 5) + (qrVal cfg.cC :
          ℝ)) := by
    funext t
    rw [oxGenFCfg_eq_sum cfg (Function.update x 1 t)]
    unfold dihYPerm
    simp [Function.update]
  rw [heq]
  have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hv := (volY_hasDerivAt_y2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).const_mul gR
  have hd0 := (dihY_hasDerivAt_y2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hpos 0) hdY).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) + (qrVal cfg.cB : ℝ))
  have hlm1 : HasDerivAt (fun t => lmfun (t / 2)) ((-1 / (h0 - 1)) * (1 / 2)) (x 1) :=
    g4d_hasDerivAt_lmfun_div2 (x := x 1) (g4d_lmfun_hasDerivAt_of_lt (x := x 1 / 2) (by linarith))
  have hw1 : HasDerivAt (fun t => -gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2)))
      (-(gchi1R * gR)) (x 1) := by
    have h := ((hasDerivAt_const (x 1) (4 * mm1 / Real.pi)).sub (hlm1.const_mul (8 * mm2 /
      Real.pi))).const_mul (-gR)
    refine h.congr_deriv ?_
    unfold gchi1R h0; ring
  have hd1 := hw1.mul (dihY_hasDerivAt_y1 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) (hpos 1) (by
      rw [g4d_deltaY_p231564]
      exact hdY))
  have hd2 := (dihY_hasDerivAt_y3 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) (hpos 2) (by
      rw [g4d_deltaY_p312645]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2)))
  have hd3 := (dihY_hasDerivAt_y6 (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) (hpos 3) (by
      rw [g4d_deltaY_p435162]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2)))
  have hd4 := (dihY_hasDerivAt_y4 (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) (hpos 4) (by
      rw [g4d_deltaY_p516243]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2)))
  have hd5 := (dihY_hasDerivAt_y6 (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) (hpos 5) (by
      rw [g4d_deltaY_p615342]
      exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2)))
  have hlinB : HasDerivAt (fun t => (qrVal cfg.cA : ℝ) * x 0 + (qrVal cfg.cBb : ℝ) * (t + x 2 + x 4
    + x 5) + (qrVal cfg.cC : ℝ))
      (qrVal cfg.cBb : ℝ) (x 1) := by
    have hsum : HasDerivAt (fun t : ℝ => t + x 2 + x 4 + x 5) 1 (x 1) := by
      simpa using (((hasDerivAt_id (x 1)).add_const (x 2)).add_const (x 4)).add_const (x 5)
    have hm := (hasDerivAt_const (x 1) ((qrVal cfg.cA : ℝ) * x 0)).add (hsum.const_mul (qrVal
      cfg.cBb : ℝ))
    simpa using hm.add_const (qrVal cfg.cC : ℝ)
  have htot := (((((((((hv.add_const ((8 * mm1) * gR)).add hd0).add hd1).add hd2).add hd3).add
    hd4).add hd5).add_const (if cfg.hasBump then bump (x 0 / 2) - bump (x 3 / 2) else 0)).add hlinB)
  refine htot.congr_deriv ?_
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hc0 := oxDerivCoef_eq_lm cfg x 0 (hlm 0)
  have hc1 := oxDerivCoef_eq_lm cfg x 1 (hlm 1)
  have hc2 := oxDerivCoef_eq_lm cfg x 2 (hlm 2)
  have hc3 := oxDerivCoef_eq_lm cfg x 3 (hlm 3)
  have hc4 := oxDerivCoef_eq_lm cfg x 4 (hlm 4)
  have hc5 := oxDerivCoef_eq_lm cfg x 5 (hlm 5)
  simp only [show (1 : Fin 6) ≠ 0 by decide,
    show (2 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 0 by decide,
    show (4 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 0 by decide,
    ite_true, ite_false, add_zero] at hc0 hc1 hc2 hc3 hc4 hc5
  rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hc5]
  unfold oxDerivTarget oxDerivAlg2 dihYPerm
  unfold g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4 g4dDDihY6 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4
    g4dDihX6
  rw [g4d_deltaX_p231564, g4d_deltaX_p312645, g4d_deltaX_p435162, g4d_deltaX_p516243,
    g4d_deltaX_p615342]
  rw [sqrt_4_sq_mul (hpos 0), sqrt_4_sq_mul (hpos 1), sqrt_4_sq_mul (hpos 2),
      sqrt_4_sq_mul (hpos 3), sqrt_4_sq_mul (hpos 4), sqrt_4_sq_mul (hpos 5)]
  have hdx1_d4 : deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
    dXPartY 4 x :=
    dXPartY_eq_dX4_4 x
  have hdx1_d1 : g4dDX1 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
    dXPartY 1 x := by
    simp only [dXPartY]; unfold g4dDX1 g4dDX2; ring
  have hdx2_p : g4dDX2 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
    dXPartY 0 x := by
    simp only [dXPartY]; unfold g4dDX1 g4dDX2; ring
  have hdx3_p : deltaX5 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) =
    dXPartY 5 x := by
    simp only [dXPartY]; unfold deltaX5 g4dDX6; ring
  have hdx5_p : deltaX5 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) =
    dXPartY 3 x := by
    simp only [dXPartY]; unfold deltaX5 deltaX4; ring
  have hu0 : upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) = upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) :=
    by unfold upsX; ring
  have hu2 : upsX (x 2 * x 2) (x 1 * x 1) (x 3 * x 3) = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) :=
    by unfold upsX; ring
  have hu3 : upsX (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) :=
    by unfold upsX; ring
  have hu5 : upsX (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) = upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) :=
    by unfold upsX; ring
  have hschlafli2 :
      dXPartY 4 x * deltaXY x + x 1 * x 1 * dXPartY 4 x * dXPartY 1 x -
        2 * (x 1 * x 1) * deltaXY x * (-2 * (x 1 * x 1) + x 2 * x 2 + x 0 * x 0 - 2 * (x 4 * x 4) +
          x 5 * x 5 + x 3 * x 3) =
      -((x 4 * x 4) * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) * upsX (x 1 * x 1) (x 2 * x 2) (x 3
        * x 3))
        - (x 0 * x 0 * dXPartY 2 x + x 5 * x 5 * dXPartY 3 x) * upsX (x 1 * x 1) (x 2 * x 2) (x 3 *
          x 3)
        - (x 2 * x 2 * dXPartY 0 x + x 3 * x 3 * dXPartY 5 x) * upsX (x 1 * x 1) (x 0 * x 0) (x 5 *
          x 5)) := by
    simp only [dXPartY]; unfold deltaXY upsX deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6;
      ring
  rw [hdx1_d4, hdx1_d1, hdx2_p, hdx3_p, hdx5_p, hu0, hu2, hu3, hu5]
  have hy0_ne : x 0 ≠ 0 := ne_of_gt (hpos 0)
  have hy1_ne : x 1 ≠ 0 := ne_of_gt (hpos 1)
  have hy2_ne : x 2 ≠ 0 := ne_of_gt (hpos 2)
  have hy3_ne : x 3 ≠ 0 := ne_of_gt (hpos 3)
  have hy4_ne : x 4 ≠ 0 := ne_of_gt (hpos 4)
  have hy5_ne : x 5 ≠ 0 := ne_of_gt (hpos 5)
  have hE := g4d_ups_delta (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)
  have hEpos : 0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) * upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x
    3) := by
    have hd1p : 0 < deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)
      := by
      rw [g4d_deltaX_p231564]; exact hd
    have hsq := sq_nonneg (deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3
      * x 3))
    have hx1sq : 0 < x 1 * x 1 := mul_pos (hpos 1) (hpos 1)
    nlinarith only [hE, hd1p, hsq, hx1sq]
  have hUa_ne : upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt
    hEpos)).1
  have hUb_ne : upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt
    hEpos)).2
  have hd1_eq : g4dDX2 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
    dXPartY 1 x := rfl
  have hd2_eq : g4dDX3 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
    dXPartY 2 x := rfl
  have hDp1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
    deltaXY x :=
    g4d_deltaX_p231564 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp2 : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
    deltaXY x :=
    g4d_deltaX_p312645 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp3 : deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) =
    deltaXY x :=
    g4d_deltaX_p435162 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp4 : deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) =
    deltaXY x :=
    g4d_deltaX_p516243 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp5 : deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) =
    deltaXY x :=
    g4d_deltaX_p615342 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  simp only [deltaY, hd1_eq, hd2_eq, hDp1, hDp3, hDp4]
  rw [show deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = deltaXY
    x from rfl]
  rw [hschlafli2]
  field_simp [hsD_ne, hy0_ne, hy1_ne, hy2_ne, hy3_ne, hy4_ne, hy5_ne, hUa_ne, hUb_ne]
  simp only [← sq] at hUa_ne hUb_ne; field_simp [hUa_ne, hUb_ne]
  ring

/-! ## 3. Compositional `FoldI evalOxFun6I` soundness for `mkOxDerivNodes` -/

/-- Relate the accumulated derivative prelude nodes to their real expressions. -/
structure DerivPreludeInv (needSqrt : Bool) (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop where
  hlen : 49 ≤ acc.length
  hy : ∀ i : Fin 6, OxI.idxGetG acc i.val = some (fun x => x i)
  hx : ∀ i : Fin 6, OxI.idxGetG acc (6 + i.val) = some (fun x => x i * x i)
  hc2 : OxI.idxGetG acc 14 = some (fun _ => (2 : ℝ))
  hc3 : OxI.idxGetG acc 15 = some (fun _ => (3 : ℝ))
  hD : OxI.idxGetG acc 37 = some deltaXY
  hsqrtD : OxI.idxGetG acc 38 = some (if needSqrt then (fun x => Real.sqrt (deltaXY x)) else (fun _
    => (0 : ℝ)))
  hS : OxI.idxGetG acc 42 = some sumX
  hPi4 : OxI.idxGetG acc 44 = some (fun _ => Real.pi / 4)
  h4Mm1Pi : OxI.idxGetG acc 45 = some (fun _ => 4 * mm1 / Real.pi)
  hGchi0 : OxI.idxGetG acc 46 = some (fun _ => gchi0R)
  hGchi1 : OxI.idxGetG acc 47 = some (fun _ => gchi1R)
  h2SqrtD : OxI.idxGetG acc 48 = some (if needSqrt then (fun x => Real.sqrt (deltaXY x) * 2) else
    (fun _ => (0 : ℝ)))

theorem DerivPreludeInv.append {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (h : DerivPreludeInv ns acc) (more : List ((Fin 6 → ℝ) → ℝ)) :
    DerivPreludeInv ns (more ++ acc) := by
  have hl := h.hlen
  refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [idxGetI_append more acc i.val (by omega)]; exact h.hy i
  · intro i; rw [idxGetI_append more acc (6 + i.val) (by omega)]; exact h.hx i
  · rw [idxGetI_append more acc 14 (by omega)]; exact h.hc2
  · rw [idxGetI_append more acc 15 (by omega)]; exact h.hc3
  · rw [idxGetI_append more acc 37 (by omega)]; exact h.hD
  · rw [idxGetI_append more acc 38 (by omega)]; exact h.hsqrtD
  · rw [idxGetI_append more acc 42 (by omega)]; exact h.hS
  · rw [idxGetI_append more acc 44 (by omega)]; exact h.hPi4
  · rw [idxGetI_append more acc 45 (by omega)]; exact h.h4Mm1Pi
  · rw [idxGetI_append more acc 46 (by omega)]; exact h.hGchi0
  · rw [idxGetI_append more acc 47 (by omega)]; exact h.hGchi1
  · rw [idxGetI_append more acc 48 (by omega)]; exact h.h2SqrtD

theorem fold_derivPrelude (needSqrt : Bool) (s0 s1 s2 s3 : OxI.QR) :
    ∃ acc0 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFun6I (derivPreludeNodes needSqrt s0 s1 s2 s3) [] = some acc0 ∧
      acc0.length = 49 ∧ DerivPreludeInv needSqrt acc0 := by
  cases needSqrt
  · unfold derivPreludeNodes mk2 mkc mks mk7
    dsimp only [ite_false, Bool.false_eq_true, FoldI, evalOxFun6I, evalNodeFunI, oxLit7R,
      OxI.idxGetG, OxI.nthOptG, List.length_cons, List.length_nil]
    refine ⟨_, rfl, rfl, ?_⟩
    have hq0 : (qrVal (⟨0, 0⟩ : OxI.QR) : ℝ) = 0 := by norm_num [qrVal]
    have hq2 : (qrVal (⟨2, 0⟩ : OxI.QR) : ℝ) = 2 := by norm_num [qrVal]
    have hq3 : (qrVal (⟨3, 0⟩ : OxI.QR) : ℝ) = 3 := by norm_num [qrVal]
    have hq4 : (qrVal (⟨4, 0⟩ : OxI.QR) : ℝ) = 4 := by norm_num [qrVal]
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
    · simp [OxI.idxGetG, OxI.nthOptG, hq2]
    · simp [OxI.idxGetG, OxI.nthOptG, hq3]
    · refine some_eq_some_of_fun fun x => ?_; simp only [hq4]; exact euler_deltaX_eq _ _ _ _ _ _
    · refine some_eq_some_of_fun fun _ => ?_; simp only [Bool.false_eq_true, ite_false, hq0]
    · refine some_eq_some_of_fun fun x => ?_; unfold sumX
      simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5]; ring
    · rfl
    · rfl
    · rfl
    · rfl
    · refine some_eq_some_of_fun fun _ => ?_; simp only [Bool.false_eq_true, ite_false, hq0, hq2];
      ring
  · unfold derivPreludeNodes mk2 mkc mks mk7
    dsimp only [ite_true, FoldI, evalOxFun6I, evalNodeFunI, oxLit7R,
      OxI.idxGetG, OxI.nthOptG, List.length_cons, List.length_nil]
    refine ⟨_, rfl, rfl, ?_⟩
    have hq2 : (qrVal (⟨2, 0⟩ : OxI.QR) : ℝ) = 2 := by norm_num [qrVal]
    have hq3 : (qrVal (⟨3, 0⟩ : OxI.QR) : ℝ) = 3 := by norm_num [qrVal]
    have hq4 : (qrVal (⟨4, 0⟩ : OxI.QR) : ℝ) = 4 := by norm_num [qrVal]
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
    · simp [OxI.idxGetG, OxI.nthOptG, hq2]
    · simp [OxI.idxGetG, OxI.nthOptG, hq3]
    · refine some_eq_some_of_fun fun x => ?_; simp only [hq4]; exact euler_deltaX_eq _ _ _ _ _ _
    · refine some_eq_some_of_fun fun x => ?_
      simp only [hq4]
      congr 1
      exact euler_deltaX_eq _ _ _ _ _ _
    · refine some_eq_some_of_fun fun x => ?_; unfold sumX
      simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5]; ring
    · rfl
    · rfl
    · rfl
    · rfl
    · refine some_eq_some_of_fun fun x => ?_
      simp only [hq2, hq4]
      congr 2
      exact euler_deltaX_eq _ _ _ _ _ _

/-- Generic lookup inside a pushed prefix `m ++ acc`: if `m` has length `L` and `k < L`,
then `OxI.idxGetG (m ++ acc) (acc.length + k) = OxI.nthOptG m (L - 1 - k)`. -/
theorem Y4MonoAux.idxGetI_of_prefix {β : Type} (m acc : List β) (k : Nat) (hk : k < m.length) :
    OxI.idxGetG (m ++ acc) (acc.length + k) = OxI.nthOptG m (m.length - 1 - k) := by
  unfold OxI.idxGetG
  have h1 : (m ++ acc).length - 1 - (acc.length + k) = m.length - 1 - k := by
    simp only [List.length_append]; omega
  rw [h1]
  have hlt : m.length - 1 - k < m.length := by omega
  clear hk h1
  revert hlt
  generalize m.length - 1 - k = idx
  induction m generalizing idx with
  | nil => intro hlt; cases hlt
  | cons a t ih =>
    intro hlt
    cases idx with
    | zero => rfl
    | succ j =>
      simp only [List.cons_append, OxI.nthOptG]
      exact ih j (by simpa using hlt)

/-- Compositional fold of `dxOneNodes`. -/
private theorem fold_dxOne {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)} (hpre : DerivPreludeInv ns
  acc)
    (i1 i2 i3 i4 i5 i6 : Fin 6)
    (hsum : ∀ x, sumX x = x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5 + x i6
      * x i6) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFun6I (dxOneNodes i1.val i2.val i3.val i4.val i5.val i6.val acc.length) acc = some
        (more ++ acc) ∧
      more.length = 9 ∧
      OxI.idxGetG (more ++ acc) (acc.length + 8) =
        some (fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 * x i4) (x i5 * x i5)
          (x i6 * x i6)) := by
  have hl := hpre.hlen
  set b := acc.length
  have get_x : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
      OxI.idxGetG (m ++ acc) (6 + j.val) = some (fun x => x j * x j) := fun m j => by
    rw [idxGetI_append m acc (6 + j.val) (by have := j.isLt; omega)]; exact hpre.hx j
  have get_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 49 →
      OxI.idxGetG (m ++ acc) idx = OxI.idxGetG acc idx := fun m idx hi =>
    idxGetI_append m acc idx (by omega)
  let f0 : (Fin 6 → ℝ) → ℝ := fun x => x i5 * x i5 - x i3 * x i3
  let f1 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2 - x i6 * x i6
  let f2 : (Fin 6 → ℝ) → ℝ := fun x => f0 x * f1 x
  let f3 : (Fin 6 → ℝ) → ℝ := fun x => (x i4 * x i4) * 3
  let f4 : (Fin 6 → ℝ) → ℝ := fun x => (x i1 * x i1) * 2
  let f5 : (Fin 6 → ℝ) → ℝ := fun x => sumX x - f4 x
  let f6 : (Fin 6 → ℝ) → ℝ := fun x => f5 x - f3 x
  let f7 : (Fin 6 → ℝ) → ℝ := fun x => (x i1 * x i1) * f6 x
  let f8 : (Fin 6 → ℝ) → ℝ := fun x => f2 x + f7 x
  have s0 : evalOxFun6I acc (mk2 3 (6 + i5.val) (6 + i3.val)) = some f0 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hpre.hx i5, hpre.hx i3]; rfl
  have s1 : evalOxFun6I ([f0] ++ acc) (mk2 3 (6 + i2.val) (6 + i6.val)) = some f1 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_x [f0] i2, get_x [f0] i6]; rfl
  have s2 : evalOxFun6I ([f1, f0] ++ acc) (mk2 4 b (b + 1)) = some f2 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [show b = b + 0 from rfl, idxGetI_of_prefix [f1, f0] acc 0 (by simp),
        idxGetI_of_prefix [f1, f0] acc 1 (by simp)]; rfl
  have s3 : evalOxFun6I ([f2, f1, f0] ++ acc) (mk2 4 (6 + i4.val) 15) = some f3 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [get_x _ i4, get_old _ 15 (by decide), hpre.hc3]; rfl
  have s4 : evalOxFun6I ([f3, f2, f1, f0] ++ acc) (mk2 4 (6 + i1.val) 14) = some f4 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [get_x _ i1, get_old _ 14 (by decide), hpre.hc2]; rfl
  have s5 : evalOxFun6I ([f4, f3, f2, f1, f0] ++ acc) (mk2 3 42 (b + 4)) = some f5 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [get_old _ 42 (by decide), hpre.hS, idxGetI_of_prefix _ acc 4 (by simp)]; rfl
  have s6 : evalOxFun6I ([f5, f4, f3, f2, f1, f0] ++ acc) (mk2 3 (b + 5) (b + 3)) = some f6 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ acc 5 (by simp), idxGetI_of_prefix _ acc 3 (by simp)]; rfl
  have s7 : evalOxFun6I ([f6, f5, f4, f3, f2, f1, f0] ++ acc) (mk2 4 (6 + i1.val) (b + 6)) = some f7
    := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [get_x _ i1, idxGetI_of_prefix _ acc 6 (by simp)]; rfl
  have s8 : evalOxFun6I ([f7, f6, f5, f4, f3, f2, f1, f0] ++ acc) (mk2 2 (b + 2) (b + 7)) = some f8
    := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ acc 2 (by simp), idxGetI_of_prefix _ acc 7 (by simp)]; rfl
  refine ⟨[f8, f7, f6, f5, f4, f3, f2, f1, f0], ?_, rfl, ?_⟩
  · unfold dxOneNodes
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
      (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8
        rfl))))))))
  · rw [idxGetI_of_prefix _ acc 8 (by simp)]
    refine some_eq_some_of_fun fun x => ?_
    dsimp only [f8, f7, f6, f5, f4, f3, f2, f1, f0]
    rw [hsum x]; exact dX4_S_eq _ _ _ _ _ _

/-- Compositional fold of `dxAllNodes` on top of `derivPreludeNodes`: exposes all 6 `dXPartY`
at exact fixed indices `57, 66, 75, 84, 93, 102`. -/
structure DxAllInv (ns : Bool) (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop where
  pre : DerivPreludeInv ns acc
  hlen : 103 ≤ acc.length
  hdx0 : OxI.idxGetG acc 57 = some (dXPartY 0)
  hdx1 : OxI.idxGetG acc 66 = some (dXPartY 1)
  hdx2 : OxI.idxGetG acc 75 = some (dXPartY 2)
  hdx3 : OxI.idxGetG acc 84 = some (dXPartY 3)
  hdx4 : OxI.idxGetG acc 93 = some (dXPartY 4)
  hdx5 : OxI.idxGetG acc 102 = some (dXPartY 5)

theorem DxAllInv.append {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (h : DxAllInv ns acc) (more : List ((Fin 6 → ℝ) → ℝ)) : DxAllInv ns (more ++ acc) := by
  have hl := h.hlen
  refine ⟨h.pre.append more, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [idxGetI_append more acc 57 (by omega)]; exact h.hdx0
  · rw [idxGetI_append more acc 66 (by omega)]; exact h.hdx1
  · rw [idxGetI_append more acc 75 (by omega)]; exact h.hdx2
  · rw [idxGetI_append more acc 84 (by omega)]; exact h.hdx3
  · rw [idxGetI_append more acc 93 (by omega)]; exact h.hdx4
  · rw [idxGetI_append more acc 102 (by omega)]; exact h.hdx5

theorem fold_dxAll {ns : Bool} {acc0 : List ((Fin 6 → ℝ) → ℝ)}
    (hpre : DerivPreludeInv ns acc0) (hlen0 : acc0.length = 49) :
    ∃ acc1 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFun6I dxAllNodes acc0 = some acc1 ∧
      acc1.length = 103 ∧ DxAllInv ns acc1 := by
  obtain ⟨m0, hf0, hl0, hg0⟩ := fold_dxOne hpre 3 2 4 0 5 1 (fun x => by unfold sumX; ring)
  have hp1 : DerivPreludeInv ns (m0 ++ acc0) := hpre.append m0
  have hlen1 : (m0 ++ acc0).length = 58 := by simp [hl0, hlen0]
  obtain ⟨m1, hf1, hl1, hg1⟩ := fold_dxOne hp1 4 0 5 1 3 2 (fun x => by unfold sumX; ring)
  have hp2 : DerivPreludeInv ns (m1 ++ (m0 ++ acc0)) := hp1.append m1
  have hlen2 : (m1 ++ (m0 ++ acc0)).length = 67 := by simp [hl1, hlen1]
  obtain ⟨m2, hf2, hl2, hg2⟩ := fold_dxOne hp2 5 0 4 2 3 1 (fun x => by unfold sumX; ring)
  have hp3 : DerivPreludeInv ns (m2 ++ (m1 ++ (m0 ++ acc0))) := hp2.append m2
  have hlen3 : (m2 ++ (m1 ++ (m0 ++ acc0))).length = 76 := by simp [hl2, hlen2]
  obtain ⟨m3, hf3, hl3, hg3⟩ := fold_dxOne hp3 0 1 2 3 4 5 (fun x => by unfold sumX; ring)
  have hp4 : DerivPreludeInv ns (m3 ++ (m2 ++ (m1 ++ (m0 ++ acc0)))) := hp3.append m3
  have hlen4 : (m3 ++ (m2 ++ (m1 ++ (m0 ++ acc0)))).length = 85 := by simp [hl3, hlen3]
  obtain ⟨m4, hf4, hl4, hg4⟩ := fold_dxOne hp4 1 2 0 4 5 3 (fun x => by unfold sumX; ring)
  have hp5 : DerivPreludeInv ns (m4 ++ (m3 ++ (m2 ++ (m1 ++ (m0 ++ acc0))))) := hp4.append m4
  have hlen5 : (m4 ++ (m3 ++ (m2 ++ (m1 ++ (m0 ++ acc0))))).length = 94 := by simp [hl4, hlen4]
  obtain ⟨m5, hf5, hl5, hg5⟩ := fold_dxOne hp5 2 0 1 5 3 4 (fun x => by unfold sumX; ring)
  have hlen6 : (m5 ++ (m4 ++ (m3 ++ (m2 ++ (m1 ++ (m0 ++ acc0)))))).length = 103 := by simp [hl5,
    hlen5]
  rw [hlen0] at hf0 hg0; rw [hlen1] at hf1 hg1; rw [hlen2] at hf2 hg2
  rw [hlen3] at hf3 hg3; rw [hlen4] at hf4 hg4; rw [hlen5] at hf5 hg5
  have hfold : FoldI evalOxFun6I dxAllNodes acc0 = some (m5 ++ (m4 ++ (m3 ++ (m2 ++ (m1 ++ (m0 ++
    acc0)))))) := by
    unfold dxAllNodes
    exact fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain hf0 hf1) hf2) hf3) hf4) hf5
  refine ⟨_, hfold, hlen6, ⟨hp5.append m5, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [idxGetI_append m5 _ 57 (by omega), idxGetI_append m4 _ 57 (by omega),
        idxGetI_append m3 _ 57 (by omega), idxGetI_append m2 _ 57 (by omega),
        idxGetI_append m1 _ 57 (by omega), hg0]
    exact some_eq_some_of_fun dXPartY_eq_dX4_0
  · rw [idxGetI_append m5 _ 66 (by omega), idxGetI_append m4 _ 66 (by omega),
        idxGetI_append m3 _ 66 (by omega), idxGetI_append m2 _ 66 (by omega), hg1]
    exact some_eq_some_of_fun dXPartY_eq_dX4_1
  · rw [idxGetI_append m5 _ 75 (by omega), idxGetI_append m4 _ 75 (by omega),
        idxGetI_append m3 _ 75 (by omega), hg2]
    exact some_eq_some_of_fun dXPartY_eq_dX4_2
  · rw [idxGetI_append m5 _ 84 (by omega), idxGetI_append m4 _ 84 (by omega), hg3]
    exact some_eq_some_of_fun dXPartY_eq_dX4_3
  · rw [idxGetI_append m5 _ 93 (by omega), hg4]
    exact some_eq_some_of_fun dXPartY_eq_dX4_4
  · rw [hg5]
    exact some_eq_some_of_fun dXPartY_eq_dX4_5

/-- Compositional fold of `heronUpsNodes`. -/
private theorem fold_heronUps {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)} (hpre : DerivPreludeInv ns
  acc)
    (a b c : Fin 6) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFun6I (heronUpsNodes a.val b.val c.val acc.length) acc = some (more ++ acc) ∧
      more.length = 10 ∧
      OxI.idxGetG (more ++ acc) (acc.length + 9) = some (fun x => upsX (x a * x a) (x b * x b) (x c
        * x c)) := by
  have hl := hpre.hlen
  set base := acc.length
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
      OxI.idxGetG (m ++ acc) j.val = some (fun x => x j) := fun m j => by
    rw [idxGetI_append m acc j.val (by have := j.isLt; omega)]; exact hpre.hy j
  let u0 : (Fin 6 → ℝ) → ℝ := fun x => x a + x b
  let u1 : (Fin 6 → ℝ) → ℝ := fun x => u0 x + x c
  let u2 : (Fin 6 → ℝ) → ℝ := fun x => u0 x - x c
  let u3 : (Fin 6 → ℝ) → ℝ := fun x => x a + x c
  let u4 : (Fin 6 → ℝ) → ℝ := fun x => u3 x - x b
  let u5 : (Fin 6 → ℝ) → ℝ := fun x => x b + x c
  let u6 : (Fin 6 → ℝ) → ℝ := fun x => u5 x - x a
  let u7 : (Fin 6 → ℝ) → ℝ := fun x => u1 x * u2 x
  let u8 : (Fin 6 → ℝ) → ℝ := fun x => u4 x * u6 x
  let u9 : (Fin 6 → ℝ) → ℝ := fun x => u7 x * u8 x
  have s0 : evalOxFun6I acc (mk2 2 a.val b.val) = some u0 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hpre.hy a, hpre.hy b]; rfl
  have s1 : evalOxFun6I ([u0] ++ acc) (mk2 2 base c.val) = some u1 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [show base = base + 0 from rfl, idxGetI_of_prefix _ acc 0 (by simp), get_y _ c]; rfl
  have s2 : evalOxFun6I ([u1, u0] ++ acc) (mk2 3 base c.val) = some u2 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [show base = base + 0 from rfl, idxGetI_of_prefix _ acc 0 (by simp), get_y _ c]; rfl
  have s3 : evalOxFun6I ([u2, u1, u0] ++ acc) (mk2 2 a.val c.val) = some u3 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_y _ a, get_y _ c]; rfl
  have s4 : evalOxFun6I ([u3, u2, u1, u0] ++ acc) (mk2 3 (base + 3) b.val) = some u4 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ acc 3 (by simp), get_y _ b]; rfl
  have s5 : evalOxFun6I ([u4, u3, u2, u1, u0] ++ acc) (mk2 2 b.val c.val) = some u5 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_y _ b, get_y _ c]; rfl
  have s6 : evalOxFun6I ([u5, u4, u3, u2, u1, u0] ++ acc) (mk2 3 (base + 5) a.val) = some u6 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ acc 5 (by simp), get_y _ a]; rfl
  have s7 : evalOxFun6I ([u6, u5, u4, u3, u2, u1, u0] ++ acc) (mk2 4 (base + 1) (base + 2)) = some
    u7 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ acc 1 (by simp), idxGetI_of_prefix _ acc 2 (by simp)]; rfl
  have s8 : evalOxFun6I ([u7, u6, u5, u4, u3, u2, u1, u0] ++ acc) (mk2 4 (base + 4) (base + 6)) =
    some u8 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ acc 4 (by simp), idxGetI_of_prefix _ acc 6 (by simp)]; rfl
  have s9 : evalOxFun6I ([u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ acc) (mk2 4 (base + 7) (base + 8))
    = some u9 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ acc 7 (by simp), idxGetI_of_prefix _ acc 8 (by simp)]; rfl
  refine ⟨[u9, u8, u7, u6, u5, u4, u3, u2, u1, u0], ?_, rfl, ?_⟩
  · unfold heronUpsNodes
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
        rfl)))))))))
  · rw [idxGetI_of_prefix _ acc 9 (by simp)]
    exact some_eq_some_of_fun fun x => upsX_sq_heron (x a) (x b) (x c)

/-- Compositional fold of `derivCoefBlock`. -/
theorem Y4MonoAux.fold_derivCoefBlock {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (hpre : DerivPreludeInv ns acc) (cfg : OxDebtCfg) (k : Fin 6)
    (negGIdx bIdx : Nat)
    (hng : negGIdx < acc.length) (hb : bIdx < acc.length)
    (hfng : OxI.idxGetG acc negGIdx = some (fun _ => -(if cfg.gHalf then (1 : ℝ) / 2 else 1)))
    (hfb : OxI.idxGetG acc bIdx = some (fun _ => (qrVal cfg.cB : ℝ))) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFun6I (derivCoefBlock (cfg.lmMask k) (k == 0) k.val negGIdx bIdx acc.length) acc =
        some (more ++ acc) ∧
      more.length = (derivCoefBlock (cfg.lmMask k) (k == 0) k.val negGIdx bIdx acc.length).length ∧
      OxI.idxGetG (more ++ acc) (acc.length + more.length - 1) = some (oxDerivCoef cfg k) := by
  have hl := hpre.hlen
  set base := acc.length
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  cases hm : cfg.lmMask k
  · -- !isLin
    let w0 : (Fin 6 → ℝ) → ℝ := fun _ => (4 * mm1 / Real.pi) * (-gR)
    have sw0 : evalOxFun6I acc (mk2 4 45 negGIdx) = some w0 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hpre.h4Mm1Pi, hfng]; rfl
    by_cases hk0 : k = 0
    · subst hk0
      let w1 : (Fin 6 → ℝ) → ℝ := fun x => w0 x + (qrVal cfg.cB : ℝ)
      have sw1 : evalOxFun6I ([w0] ++ acc) (mk2 2 base bIdx) = some w1 := by
        dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
        rw [show base = base + 0 from rfl, idxGetI_of_prefix _ acc 0 (by simp),
            idxGetI_append [w0] acc bIdx hb, hfb]; rfl
      refine ⟨[w1, w0], ?_, rfl, ?_⟩
      · unfold derivCoefBlock; simp only [Bool.not_false, beq_self_eq_true, ite_true,
        List.length_singleton]
        simpa [base] using fold_cons_eq sw0 (fold_cons_eq sw1 rfl)
      · simp only [List.length_cons, List.length_nil]
        rw [show base + 2 - 1 = base + 1 by omega, idxGetI_of_prefix _ acc 1 (by simp)]
        refine some_eq_some_of_fun fun x => ?_
        unfold oxDerivCoef; simp [hm, w1, w0, gR]
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      refine ⟨[w0], ?_, by unfold derivCoefBlock; simp [hbeq], ?_⟩
      · unfold derivCoefBlock; simp only [Bool.not_false, hbeq, ite_true, List.length_singleton]
        exact fold_cons_eq sw0 rfl
      · simp only [List.length_cons, List.length_nil]
        rw [show base + 1 - 1 = base + 0 by omega, idxGetI_of_prefix _ acc 0 (by simp)]
        refine some_eq_some_of_fun fun x => ?_
        unfold oxDerivCoef; simp [hm, hk0, w0, gR]
  · -- isLin
    let t0 : (Fin 6 → ℝ) → ℝ := fun x => x k * gchi1R
    let t1 : (Fin 6 → ℝ) → ℝ := fun x => gchi0R + t0 x
    let w0 : (Fin 6 → ℝ) → ℝ := fun x => t1 x * (-gR)
    have st0 : evalOxFun6I acc (mk2 4 k.val 47) = some t0 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hpre.hy k, hpre.hGchi1]; rfl
    have st1 : evalOxFun6I ([t0] ++ acc) (mk2 2 46 base) = some t1 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_append [t0] acc 46 (by omega), hpre.hGchi0,
          show base = base + 0 from rfl, idxGetI_of_prefix _ acc 0 (by simp)]; rfl
    have sw0 : evalOxFun6I ([t1, t0] ++ acc) (mk2 4 (base + 1) negGIdx) = some w0 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_of_prefix _ acc 1 (by simp), idxGetI_append [t1, t0] acc negGIdx hng, hfng]; rfl
    by_cases hk0 : k = 0
    · subst hk0
      let w1 : (Fin 6 → ℝ) → ℝ := fun x => w0 x + (qrVal cfg.cB : ℝ)
      have sw1 : evalOxFun6I ([w0, t1, t0] ++ acc) (mk2 2 (base + 2) bIdx) = some w1 := by
        dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
        rw [idxGetI_of_prefix _ acc 2 (by simp), idxGetI_append _ acc bIdx hb, hfb]; rfl
      refine ⟨[w1, w0, t1, t0], ?_, rfl, ?_⟩
      · unfold derivCoefBlock; simp only [Bool.not_true, beq_self_eq_true, ite_true,
        Bool.false_eq_true, ite_false, List.length_cons, List.length_nil]
        simpa [base] using fold_cons_eq st0 (fold_cons_eq st1 (fold_cons_eq sw0 (fold_cons_eq sw1
          rfl)))
      · simp only [List.length_cons, List.length_nil]
        rw [show base + 4 - 1 = base + 3 by omega, idxGetI_of_prefix _ acc 3 (by simp)]
        refine some_eq_some_of_fun fun x => ?_
        unfold oxDerivCoef; simp [hm, w1, w0, t1, t0, gR]
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      refine ⟨[w0, t1, t0], ?_, by unfold derivCoefBlock; simp [hbeq], ?_⟩
      · unfold derivCoefBlock; simp only [Bool.not_true, hbeq, ite_false, Bool.false_eq_true,
        List.length_cons, List.length_nil]
        exact fold_cons_eq st0 (fold_cons_eq st1 (fold_cons_eq sw0 rfl))
      · simp only [List.length_cons, List.length_nil]
        rw [show base + 3 - 1 = base + 2 by omega, idxGetI_of_prefix _ acc 2 (by simp)]
        refine some_eq_some_of_fun fun x => ?_
        unfold oxDerivCoef; simp [hm, hk0, w0, t1, t0, gR]

private theorem fold_derivAlgInitial (acc acc2 : List ((Fin 6 → ℝ) → ℝ))
    (j opp a1 a2 b1 b2 : Fin 6) (cOpp cJ cA1 cA2 da1 da2 : ℕ)
    (fCOpp fCJ fCA1 fCA2 fDa1 fDa2 : (Fin 6 → ℝ) → ℝ)
    (hr : acc.length + 20 = acc2.length)
    (hgetUa : OxI.idxGetG acc2 (acc.length + 9) =
      some (fun x => upsX (x j * x j) (x a1 * x a1) (x a2 * x a2)))
    (hgetUb : OxI.idxGetG acc2 (acc.length + 19) =
      some (fun x => upsX (x j * x j) (x b1 * x b1) (x b2 * x b2)))
    (get_acc : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : ℕ) (f : (Fin 6 → ℝ) → ℝ),
      idx < acc.length ∧ OxI.idxGetG acc idx = some f → OxI.idxGetG (m ++ acc2) idx = some f)
    (get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (i : Fin 6),
      OxI.idxGetG (m ++ acc2) i.val = some (fun x => x i))
    (hCOpp : cOpp < acc.length ∧ OxI.idxGetG acc cOpp = some fCOpp)
    (hCJ : cJ < acc.length ∧ OxI.idxGetG acc cJ = some fCJ)
    (hCA1 : cA1 < acc.length ∧ OxI.idxGetG acc cA1 = some fCA1)
    (hCA2 : cA2 < acc.length ∧ OxI.idxGetG acc cA2 = some fCA2)
    (hDa1 : da1 < acc.length ∧ OxI.idxGetG acc da1 = some fDa1)
    (hDa2 : da2 < acc.length ∧ OxI.idxGetG acc da2 = some fDa2) :
    let r := acc.length + 20
    let Ua : (Fin 6 → ℝ) → ℝ := fun x => upsX (x j * x j) (x a1 * x a1) (x a2 * x a2)
    let Ub : (Fin 6 → ℝ) → ℝ := fun x => upsX (x j * x j) (x b1 * x b1) (x b2 * x b2)
    let t0 : (Fin 6 → ℝ) → ℝ := fun x => (Ua x)⁻¹
    let t1 : (Fin 6 → ℝ) → ℝ := fun x => (Ub x)⁻¹
    let t2 : (Fin 6 → ℝ) → ℝ := fun x => fCOpp x * x j
    let t3 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x opp
    let t4 : (Fin 6 → ℝ) → ℝ := fun x => t2 x - t3 x
    let t5 : (Fin 6 → ℝ) → ℝ := fun x => t4 x * x opp
    let t6 : (Fin 6 → ℝ) → ℝ := fun x => fCA1 x * x j
    let t7 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x a1
    let t8 : (Fin 6 → ℝ) → ℝ := fun x => t6 x - t7 x
    let t9 : (Fin 6 → ℝ) → ℝ := fun x => t8 x * x a1
    let t10 : (Fin 6 → ℝ) → ℝ := fun x => t9 x * fDa1 x
    let t11 : (Fin 6 → ℝ) → ℝ := fun x => fCA2 x * x j
    let t12 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x a2
    let t13 : (Fin 6 → ℝ) → ℝ := fun x => t11 x - t12 x
    let t14 : (Fin 6 → ℝ) → ℝ := fun x => t13 x * x a2
    let t15 : (Fin 6 → ℝ) → ℝ := fun x => t14 x * fDa2 x
    let t16 : (Fin 6 → ℝ) → ℝ := fun x => t10 x + t15 x
    let t17 : (Fin 6 → ℝ) → ℝ := fun x => t16 x * t0 x
    let t18 : (Fin 6 → ℝ) → ℝ := fun x => t5 x - t17 x
    FoldI evalOxFun6I [
        mk2 5 (acc.length + 9) 0, mk2 5 (acc.length + 19) 0,
        mk2 4 cOpp j.val, mk2 4 cJ opp.val, mk2 3 (r+2) (r+3), mk2 4 (r+4) opp.val,
        mk2 4 cA1 j.val, mk2 4 cJ a1.val, mk2 3 (r+6) (r+7), mk2 4 (r+8) a1.val, mk2 4 (r+9) da1,
        mk2 4 cA2 j.val, mk2 4 cJ a2.val, mk2 3 (r+11) (r+12), mk2 4 (r+13) a2.val, mk2 4 (r+14)
          da2,
        mk2 2 (r+10) (r+15), mk2 4 (r+16) r, mk2 3 (r+5) (r+17)] acc2 =
      some ([t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0]
        ++ acc2) := by
  intro r Ua Ub t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  change r = acc2.length at hr
  have s0 : evalOxFun6I acc2 (mk2 5 (acc.length + 9) 0) = some t0 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hgetUa]; rfl
  have s1 : evalOxFun6I ([t0] ++ acc2) (mk2 5 (acc.length + 19) 0) = some t1 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_append [t0] acc2 (acc.length + 19) (by omega), hgetUb]; rfl
  have s2 : evalOxFun6I ([t1, t0] ++ acc2) (mk2 4 cOpp j.val) = some t2 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_acc _ cOpp fCOpp hCOpp, get_y _
      j]; rfl
  have s3 : evalOxFun6I ([t2, t1, t0] ++ acc2) (mk2 4 cJ opp.val) = some t3 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_acc _ cJ fCJ hCJ, get_y _ opp];
      rfl
  have s4 : evalOxFun6I ([t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 2) (r + 3)) = some t4 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 2 (by simp), idxGetI_of_prefix _ acc2 3 (by simp)]; rfl
  have s5 : evalOxFun6I ([t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 4) opp.val) = some t5 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 4 (by simp), get_y _ opp]; rfl
  have s6 : evalOxFun6I ([t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cA1 j.val) = some t6 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_acc _ cA1 fCA1 hCA1, get_y _ j];
      rfl
  have s7 : evalOxFun6I ([t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cJ a1.val) = some t7 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_acc _ cJ fCJ hCJ, get_y _ a1]; rfl
  have s8 : evalOxFun6I ([t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 6) (r + 7)) = some t8
    := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 6 (by simp), idxGetI_of_prefix _ acc2 7 (by simp)]; rfl
  have s9 : evalOxFun6I ([t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 8) a1.val) = some
    t9 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 8 (by simp), get_y _ a1]; rfl
  have s10 : evalOxFun6I ([t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 9) da1) =
    some t10 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 9 (by simp), get_acc _ da1 fDa1 hDa1]; rfl
  have s11 : evalOxFun6I ([t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cA2 j.val) =
    some t11 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_acc _ cA2 fCA2 hCA2, get_y _ j];
      rfl
  have s12 : evalOxFun6I ([t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cJ
    a2.val) = some t12 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_acc _ cJ fCJ hCJ, get_y _ a2]; rfl
  have s13 : evalOxFun6I ([t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r
    + 11) (r + 12)) = some t13 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 11 (by simp), idxGetI_of_prefix _ acc2 12 (by simp)]; rfl
  have s14 : evalOxFun6I ([t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2
    4 (r + 13) a2.val) = some t14 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 13 (by simp), get_y _ a2]; rfl
  have s15 : evalOxFun6I ([t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2)
    (mk2 4 (r + 14) da2) = some t15 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 14 (by simp), get_acc _ da2 fDa2 hDa2]; rfl
  have s16 : evalOxFun6I ([t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++
    acc2) (mk2 2 (r + 10) (r + 15)) = some t16 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 10 (by simp), idxGetI_of_prefix _ acc2 15 (by simp)]; rfl
  have s17 : evalOxFun6I ([t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1,
    t0] ++ acc2) (mk2 4 (r + 16) r) = some t17 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 16 (by simp), show acc2.length = acc2.length + 0 from rfl,
        idxGetI_of_prefix _ acc2 0 (by simp)]; rfl
  have s18 : evalOxFun6I ([t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2,
    t1, t0] ++ acc2) (mk2 3 (r + 5) (r + 17)) = some t18 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 5 (by simp), idxGetI_of_prefix _ acc2 17 (by simp)]; rfl
  exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
    (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
    (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 (fold_cons_eq s13 (fold_cons_eq s14
    (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 rfl))))))))))))))))))

/-- The second face term of `derivAlgBody`: the nodes for the edges `b1` and `b2`, folded on top of
the nineteen values `t0`, …, `t18` which `fold_derivAlgInitial` leaves on the stack. -/
private theorem fold_derivAlgOpposite (acc acc2 : List ((Fin 6 → ℝ) → ℝ))
    (j b1 b2 : Fin 6) (cJ cB1 cB2 db1 db2 : ℕ) (fCJ fCB1 fCB2 fDb1 fDb2 : (Fin 6 → ℝ) → ℝ)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 : (Fin 6 → ℝ) → ℝ)
    (hr : acc.length + 20 = acc2.length)
    (get_acc : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : ℕ) (f : (Fin 6 → ℝ) → ℝ),
      idx < acc.length ∧ OxI.idxGetG acc idx = some f → OxI.idxGetG (m ++ acc2) idx = some f)
    (get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (i : Fin 6),
      OxI.idxGetG (m ++ acc2) i.val = some (fun x => x i))
    (hCJ : cJ < acc.length ∧ OxI.idxGetG acc cJ = some fCJ)
    (hCB1 : cB1 < acc.length ∧ OxI.idxGetG acc cB1 = some fCB1)
    (hCB2 : cB2 < acc.length ∧ OxI.idxGetG acc cB2 = some fCB2)
    (hDb1 : db1 < acc.length ∧ OxI.idxGetG acc db1 = some fDb1)
    (hDb2 : db2 < acc.length ∧ OxI.idxGetG acc db2 = some fDb2) :
    let r := acc.length + 20
    let t19 : (Fin 6 → ℝ) → ℝ := fun x => fCB1 x * x j
    let t20 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x b1
    let t21 : (Fin 6 → ℝ) → ℝ := fun x => t19 x - t20 x
    let t22 : (Fin 6 → ℝ) → ℝ := fun x => t21 x * x b1
    let t23 : (Fin 6 → ℝ) → ℝ := fun x => t22 x * fDb1 x
    let t24 : (Fin 6 → ℝ) → ℝ := fun x => fCB2 x * x j
    let t25 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x b2
    let t26 : (Fin 6 → ℝ) → ℝ := fun x => t24 x - t25 x
    let t27 : (Fin 6 → ℝ) → ℝ := fun x => t26 x * x b2
    let t28 : (Fin 6 → ℝ) → ℝ := fun x => t27 x * fDb2 x
    let t29 : (Fin 6 → ℝ) → ℝ := fun x => t23 x + t28 x
    let t30 : (Fin 6 → ℝ) → ℝ := fun x => t29 x * t1 x
    let t31 : (Fin 6 → ℝ) → ℝ := fun x => t18 x - t30 x
    FoldI evalOxFun6I [
        mk2 4 cB1 j.val, mk2 4 cJ b1.val, mk2 3 (r+19) (r+20), mk2 4 (r+21) b1.val, mk2 4 (r+22)
          db1,
        mk2 4 cB2 j.val, mk2 4 cJ b2.val, mk2 3 (r+24) (r+25), mk2 4 (r+26) b2.val, mk2 4 (r+27)
          db2,
        mk2 2 (r+23) (r+28), mk2 4 (r+29) (r+1), mk2 3 (r+18) (r+30)]
        ([t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0]
          ++ acc2) =
      some ([t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15,
        t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) := by
  intro r t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31
  change r = acc2.length at hr
  have s19 : evalOxFun6I ([t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3,
    t2, t1, t0] ++ acc2) (mk2 4 cB1 j.val) = some t19 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_acc _ cB1 fCB1 hCB1, get_y _ j];
      rfl
  have s20 : evalOxFun6I ([t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4,
    t3, t2, t1, t0] ++ acc2) (mk2 4 cJ b1.val) = some t20 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_acc _ cJ fCJ hCJ, get_y _ b1]; rfl
  have s21 : evalOxFun6I ([t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6,
    t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 19) (r + 20)) = some t21 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 19 (by simp), idxGetI_of_prefix _ acc2 20 (by simp)]; rfl
  have s22 : evalOxFun6I ([t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7,
    t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 21) b1.val) = some t22 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 21 (by simp), get_y _ b1]; rfl
  have s23 : evalOxFun6I ([t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8,
    t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 22) db1) = some t23 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 22 (by simp), get_acc _ db1 fDb1 hDb1]; rfl
  have s24 : evalOxFun6I ([t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9,
    t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cB2 j.val) = some t24 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_acc _ cB2 fCB2 hCB2, get_y _ j];
      rfl
  have s25 : evalOxFun6I ([t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11,
    t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cJ b2.val) = some t25 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_acc _ cJ fCJ hCJ, get_y _ b2]; rfl
  have s26 : evalOxFun6I ([t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12,
    t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 24) (r + 25)) = some t26
    := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 24 (by simp), idxGetI_of_prefix _ acc2 25 (by simp)]; rfl
  have s27 : evalOxFun6I ([t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13,
    t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 26) b2.val) = some
    t27 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 26 (by simp), get_y _ b2]; rfl
  have s28 : evalOxFun6I ([t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14,
    t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 27) db2) = some
    t28 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 27 (by simp), get_acc _ db2 fDb2 hDb2]; rfl
  have s29 : evalOxFun6I ([t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15,
    t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 2 (r + 23) (r +
    28)) = some t29 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 23 (by simp), idxGetI_of_prefix _ acc2 28 (by simp)]; rfl
  have s30 : evalOxFun6I ([t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16,
    t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 29)
    (r + 1)) = some t30 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 29 (by simp), idxGetI_of_prefix _ acc2 1 (by simp)]; rfl
  have s31 : evalOxFun6I ([t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17,
    t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r +
    18) (r + 30)) = some t31 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 18 (by simp), idxGetI_of_prefix _ acc2 30 (by simp)]; rfl
  exact fold_cons_eq s19 (fold_cons_eq s20 (fold_cons_eq s21 (fold_cons_eq s22 (fold_cons_eq s23
    (fold_cons_eq s24 (fold_cons_eq s25 (fold_cons_eq s26 (fold_cons_eq s27 (fold_cons_eq s28
    (fold_cons_eq s29 (fold_cons_eq s30 (fold_cons_eq s31 rfl))))))))))))

/-- Generic compositional fold of Euclidean Schläfli `derivAlgBody`: proves ONE theorem
covering ALL THREE algebraic cores (`oxDerivAlg4`, `oxDerivAlg1`, `oxDerivAlg2`)! -/
theorem Y4MonoAux.fold_derivAlgBody {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (hpre : DerivPreludeInv ns acc) (cfg : OxDebtCfg)
    (j opp a1 a2 b1 b2 : Fin 6)
    (dxJ da1 da2 db1 db2 cOpp cA1 cA2 cB1 cB2 cJ : Nat)
    (fDxJ fDa1 fDa2 fDb1 fDb2 fCOpp fCA1 fCA2 fCB1 fCB2 fCJ : (Fin 6 → ℝ) → ℝ)
    (hDxJ : dxJ < acc.length ∧ OxI.idxGetG acc dxJ = some fDxJ)
    (hDa1 : da1 < acc.length ∧ OxI.idxGetG acc da1 = some fDa1)
    (hDa2 : da2 < acc.length ∧ OxI.idxGetG acc da2 = some fDa2)
    (hDb1 : db1 < acc.length ∧ OxI.idxGetG acc db1 = some fDb1)
    (hDb2 : db2 < acc.length ∧ OxI.idxGetG acc db2 = some fDb2)
    (hCOpp : cOpp < acc.length ∧ OxI.idxGetG acc cOpp = some fCOpp)
    (hCA1 : cA1 < acc.length ∧ OxI.idxGetG acc cA1 = some fCA1)
    (hCA2 : cA2 < acc.length ∧ OxI.idxGetG acc cA2 = some fCA2)
    (hCB1 : cB1 < acc.length ∧ OxI.idxGetG acc cB1 = some fCB1)
    (hCB2 : cB2 < acc.length ∧ OxI.idxGetG acc cB2 = some fCB2)
    (hCJ : cJ < acc.length ∧ OxI.idxGetG acc cJ = some fCJ) :
    let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
    let res : (Fin 6 → ℝ) → ℝ := fun x =>
      let Ua := upsX (x j * x j) (x a1 * x a1) (x a2 * x a2)
      let Ub := upsX (x j * x j) (x b1 * x b1) (x b2 * x b2)
      let dsum :=
        (fCOpp x * x j - fCJ x * x opp) * x opp
        - ((fCA1 x * x j - fCJ x * x a1) * x a1 * fDa1 x + (fCA2 x * x j - fCJ x * x a2) * x a2 *
          fDa2 x) * Ua⁻¹
        - ((fCB1 x * x j - fCJ x * x b1) * x b1 * fDb1 x + (fCB2 x * x j - fCJ x * x b2) * x b2 *
          fDb2 x) * Ub⁻¹
      (x j * fDxJ x) * (gR / 12) + dsum * 2
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFun6I (derivAlgBody cfg j.val opp.val dxJ a1.val a2.val da1 da2 b1.val b2.val db1
        db2
        cOpp cA1 cA2 cB1 cB2 cJ acc.length) acc = some (res :: more ++ acc) ∧
      (res :: more).length = 57 := by
  have hl := hpre.hlen
  obtain ⟨mUa, hfUa, hlUa, hgUa⟩ := fold_heronUps hpre j a1 a2
  have hp1 := hpre.append mUa
  have hl1 : (mUa ++ acc).length = acc.length + 10 := by simp [hlUa]; omega
  obtain ⟨mUb, hfUb, hlUb, hgUb⟩ := fold_heronUps hp1 j b1 b2
  set acc2 := mUb ++ (mUa ++ acc)
  have hp2 : DerivPreludeInv ns acc2 := hp1.append mUb
  have hl2 : acc2.length = acc.length + 20 := by simp [acc2, hlUb, hl1]; omega
  rw [hl1] at hfUb hgUb
  have hgetUa : OxI.idxGetG acc2 (acc.length + 9) = some (fun x => upsX (x j * x j) (x a1 * x a1) (x
    a2 * x a2)) := by
    rw [show acc2 = mUb ++ (mUa ++ acc) from rfl, idxGetI_append mUb _ _ (by omega), hgUa]
  have hgetUb : OxI.idxGetG acc2 (acc.length + 19) = some (fun x => upsX (x j * x j) (x b1 * x b1)
    (x b2 * x b2)) := by
    simpa [acc2, Nat.add_assoc] using hgUb
  have get_acc : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat) (f : (Fin 6 → ℝ) → ℝ),
      idx < acc.length ∧ OxI.idxGetG acc idx = some f → OxI.idxGetG (m ++ acc2) idx = some f := by
    intro m idx f ⟨hlt, hf⟩
    rw [idxGetI_append m acc2 idx (by omega), show acc2 = (mUb ++ mUa) ++ acc by simp [acc2,
      List.append_assoc],
        idxGetI_append (mUb ++ mUa) acc idx hlt, hf]
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (i : Fin 6), OxI.idxGetG (m ++ acc2) i.val = some (fun
    x => x i) := fun m i => by
    rw [idxGetI_append m acc2 i.val (by have := i.isLt; omega)]; exact hp2.hy i
  have get_pre : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 49 → OxI.idxGetG (m ++ acc2) idx
    = OxI.idxGetG acc2 idx := fun m idx hi =>
    idxGetI_append m acc2 idx (by omega)
  set r := acc.length + 20
  have hr : r = acc2.length := hl2.symm
  let Ua : (Fin 6 → ℝ) → ℝ := fun x => upsX (x j * x j) (x a1 * x a1) (x a2 * x a2)
  let Ub : (Fin 6 → ℝ) → ℝ := fun x => upsX (x j * x j) (x b1 * x b1) (x b2 * x b2)
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hcVol : (qrVal (if cfg.gHalf then (⟨1, 23⟩ : OxI.QR) else ⟨1, 11⟩) : ℝ) = gR / 12 := by
    cases hg : cfg.gHalf <;>
      (dsimp only [gR]; simp only [hg, Bool.false_eq_true, ite_false, ite_true]; norm_num [qrVal])
  let t0 : (Fin 6 → ℝ) → ℝ := fun x => (Ua x)⁻¹
  let t1 : (Fin 6 → ℝ) → ℝ := fun x => (Ub x)⁻¹
  let t2 : (Fin 6 → ℝ) → ℝ := fun x => fCOpp x * x j
  let t3 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x opp
  let t4 : (Fin 6 → ℝ) → ℝ := fun x => t2 x - t3 x
  let t5 : (Fin 6 → ℝ) → ℝ := fun x => t4 x * x opp
  let t6 : (Fin 6 → ℝ) → ℝ := fun x => fCA1 x * x j
  let t7 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x a1
  let t8 : (Fin 6 → ℝ) → ℝ := fun x => t6 x - t7 x
  let t9 : (Fin 6 → ℝ) → ℝ := fun x => t8 x * x a1
  let t10 : (Fin 6 → ℝ) → ℝ := fun x => t9 x * fDa1 x
  let t11 : (Fin 6 → ℝ) → ℝ := fun x => fCA2 x * x j
  let t12 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x a2
  let t13 : (Fin 6 → ℝ) → ℝ := fun x => t11 x - t12 x
  let t14 : (Fin 6 → ℝ) → ℝ := fun x => t13 x * x a2
  let t15 : (Fin 6 → ℝ) → ℝ := fun x => t14 x * fDa2 x
  let t16 : (Fin 6 → ℝ) → ℝ := fun x => t10 x + t15 x
  let t17 : (Fin 6 → ℝ) → ℝ := fun x => t16 x * t0 x
  let t18 : (Fin 6 → ℝ) → ℝ := fun x => t5 x - t17 x
  let t19 : (Fin 6 → ℝ) → ℝ := fun x => fCB1 x * x j
  let t20 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x b1
  let t21 : (Fin 6 → ℝ) → ℝ := fun x => t19 x - t20 x
  let t22 : (Fin 6 → ℝ) → ℝ := fun x => t21 x * x b1
  let t23 : (Fin 6 → ℝ) → ℝ := fun x => t22 x * fDb1 x
  let t24 : (Fin 6 → ℝ) → ℝ := fun x => fCB2 x * x j
  let t25 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x b2
  let t26 : (Fin 6 → ℝ) → ℝ := fun x => t24 x - t25 x
  let t27 : (Fin 6 → ℝ) → ℝ := fun x => t26 x * x b2
  let t28 : (Fin 6 → ℝ) → ℝ := fun x => t27 x * fDb2 x
  let t29 : (Fin 6 → ℝ) → ℝ := fun x => t23 x + t28 x
  let t30 : (Fin 6 → ℝ) → ℝ := fun x => t29 x * t1 x
  let t31 : (Fin 6 → ℝ) → ℝ := fun x => t18 x - t30 x
  let t32 : (Fin 6 → ℝ) → ℝ := fun x => t31 x * 2
  let t33 : (Fin 6 → ℝ) → ℝ := fun _ => gR / 12
  let t34 : (Fin 6 → ℝ) → ℝ := fun x => x j * fDxJ x
  let t35 : (Fin 6 → ℝ) → ℝ := fun x => t34 x * t33 x
  let t36 : (Fin 6 → ℝ) → ℝ := fun x => t35 x + t32 x
  have hInitial := fold_derivAlgInitial acc acc2 j opp a1 a2 b1 b2 cOpp cJ cA1 cA2 da1 da2
    fCOpp fCJ fCA1 fCA2 fDa1 fDa2 hr hgetUa hgetUb get_acc get_y hCOpp hCJ hCA1 hCA2 hDa1 hDa2
  have hOpposite := fold_derivAlgOpposite acc acc2 j b1 b2 cJ cB1 cB2 db1 db2 fCJ fCB1 fCB2 fDb1
    fDb2 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 hr get_acc get_y
    hCJ hCB1 hCB2 hDb1 hDb2
  have s32 : evalOxFun6I ([t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18,
    t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4
    (r + 31) 14) = some t32 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 31 (by simp), get_pre _ 14 (by decide), hp2.hc2]; rfl
  have s33 : evalOxFun6I ([t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19,
    t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2)
      (mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩)) = some t33 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mkc]; rw [hcVol]; rfl
  have s34 : evalOxFun6I ([t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20,
    t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++
    acc2) (mk2 4 j.val dxJ) = some t34 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_y _ j, get_acc _ dxJ fDxJ hDxJ];
      rfl
  have s35 : evalOxFun6I ([t34, t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21,
    t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0]
    ++ acc2) (mk2 4 (r + 34) (r + 33)) = some t35 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 34 (by simp), idxGetI_of_prefix _ acc2 33 (by simp)]; rfl
  have s36 : evalOxFun6I ([t35, t34, t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22,
    t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1,
    t0] ++ acc2) (mk2 2 (r + 35) (r + 32)) = some t36 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hr, idxGetI_of_prefix _ acc2 35 (by simp), idxGetI_of_prefix _ acc2 32 (by simp)]; rfl
  let tailList : List ((Fin 6 → ℝ) → ℝ) :=
    [t35, t34, t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19,
     t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0]
  have htail : FoldI evalOxFun6I (derivAlgBody cfg j.val opp.val dxJ a1.val a2.val da1 da2 b1.val
    b2.val db1 db2
      cOpp cA1 cA2 cB1 cB2 cJ acc.length) acc = some (t36 :: (tailList ++ mUb ++ mUa) ++ acc) := by
    unfold derivAlgBody
    have h12 : FoldI evalOxFun6I (heronUpsNodes j.val a1.val a2.val acc.length ++
        heronUpsNodes j.val b1.val b2.val (acc.length + 10)) acc = some acc2 :=
      fold_append_chain hfUa hfUb
    have ht : FoldI evalOxFun6I [
        mk2 5 (acc.length + 9) 0, mk2 5 (acc.length + 19) 0,
        mk2 4 cOpp j.val, mk2 4 cJ opp.val, mk2 3 (r+2) (r+3), mk2 4 (r+4) opp.val,
        mk2 4 cA1 j.val, mk2 4 cJ a1.val, mk2 3 (r+6) (r+7), mk2 4 (r+8) a1.val, mk2 4 (r+9) da1,
        mk2 4 cA2 j.val, mk2 4 cJ a2.val, mk2 3 (r+11) (r+12), mk2 4 (r+13) a2.val, mk2 4 (r+14)
          da2,
        mk2 2 (r+10) (r+15), mk2 4 (r+16) r, mk2 3 (r+5) (r+17),
        mk2 4 cB1 j.val, mk2 4 cJ b1.val, mk2 3 (r+19) (r+20), mk2 4 (r+21) b1.val, mk2 4 (r+22)
          db1,
        mk2 4 cB2 j.val, mk2 4 cJ b2.val, mk2 3 (r+24) (r+25), mk2 4 (r+26) b2.val, mk2 4 (r+27)
          db2,
        mk2 2 (r+23) (r+28), mk2 4 (r+29) (r+1), mk2 3 (r+18) (r+30),
        mk2 4 (r+31) 14, mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩),
        mk2 4 j.val dxJ, mk2 4 (r+34) (r+33), mk2 2 (r+35) (r+32)] acc2 =
        some (t36 :: tailList ++ acc2) :=
      fold_append_chain hInitial (fold_append_chain hOpposite (fold_cons_eq s32 (fold_cons_eq s33
        (fold_cons_eq s34 (fold_cons_eq s35 (fold_cons_eq s36 rfl))))))
    have hc := fold_append_chain h12 ht
    simpa only [List.append_assoc, List.cons_append, acc2, r] using hc
  refine ⟨tailList ++ mUb ++ mUa, ?_, by simp [tailList, hlUa, hlUb]⟩
  exact htail

end Kepler.Nli.Engines.OxCompact
