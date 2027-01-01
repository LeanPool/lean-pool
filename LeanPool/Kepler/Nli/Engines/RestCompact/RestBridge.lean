/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.CoreSound
public import LeanPool.Kepler.Nli.Engines.OxCompact.Y4Mono
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusMath
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks3

/-!
# Rest Bridge

Kepler.Nli.Engines.RestCompact.RestBridge — Shared Analytic, Symmetry, Derivative, and
Tree-Consumer Bridge for `RestCompact` (W0 + reusable by W1–W3).

Provides:
1. Domain & constant helpers (`restCornerDom_of_bounds`, `restCornerDom_of_hminus`,
   `restBoxDom_of_bounds`, `rad2Gt2_downward`).
2. `restGamma4F` + `restGamma4F_eq_target` + `restGamma4F_continuousOn`.
3. Universal 6-axis left-derivative theorem `restGamma4F_hasDerivWithinAt_axis`
   (handles ALL 6 axes `0..5` and BOTH `lmMask axis = true` — including `y = 2*h0`! —
   and `lmMask axis = false` on `y > 2*h0`), proved once via `weightedTetraF_hasDerivWithinAt_0`
   + tetrahedral `restDihPerm` symmetries!
4. `pos_of_downward_fermat_left`: multi-variable downward-Fermat positivity using
   `HasDerivWithinAt ... (Set.Iic (y k))` + strict-interior `∀ k ∈ S, a k < y k`.
5. `V4` (`cOxIdx1/2/3`) and `S4` involutions (`(3,1,5,0,4,2)`, `(3,4,2,0,1,5)`, `(2,1,0,5,4,3)`)
   for `deltaX`, `rhoX`, `rad2X`, `gamma4fgcy`, `betaBumpForceY`, `dihY`.
6. Clean one-call tree-consumer wrappers (`gamma4_tree_sound`, `gamma3f_tree_sound`,
   `gamma4_cosDih_tree_sound`) and `norm2hh` ball helper.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ qrToQ_def FoldI evalOxFunI gchi0R gchi1R
  deltaXY dihYPerm dXPartY cOxIdx1 cOxIdx2 cOxIdx3
  dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2
  dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5)
open Kepler.NliBanks5 (dX_box_ge_wide)
open Kepler.NliBanks17 (nb17_two_hminus_bounds)


/-! ## 1. Standard Domain Helpers -/

/-! ### Hoisted `RestCompact` & `gamma3f` Target Definitions -/

/-- Weight coefficient `c_k(x) = -(gR * w_k(x k)) + [cB if k = 0]`. -/
noncomputable def restDerivCoef (cfg : RestFormulaCfg) (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrToQ cfg.gQ : ℝ)
  let wk : ℝ :=
    if cfg.lmMask k then (gchi0R + x k * gchi1R) * (-gR)
    else (4 * mm1 / Real.pi) * (-gR)
  if k = 0 then wk + (qrToQ cfg.cB : ℝ) else wk

/-- Exact real target of `mkRestGamma4Nodes cfg sig sqrts`. -/
noncomputable def restGamma4Target (cfg : RestFormulaCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrToQ cfg.gQ : ℝ)
  let sD := Real.sqrt (deltaXY x)
  sD * (gR / 12) + (8 * mm1) * gR
    + dihYPerm 0 x * restDerivCoef cfg 0 x
    + dihYPerm 1 x * restDerivCoef cfg 1 x
    + dihYPerm 2 x * restDerivCoef cfg 2 x
    + dihYPerm 3 x * restDerivCoef cfg 3 x
    + dihYPerm 4 x * restDerivCoef cfg 4 x
    + dihYPerm 5 x * restDerivCoef cfg 5 x
    + (if cfg.hasBump then
        ((x 3 * (1 / 2) - 63 / 50) * (x 3 * (1 / 2) - 63 / 50) -
         (x 0 * (1 / 2) - 63 / 50) * (x 0 * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ)
      else 0)
    + (qrToQ cfg.cC : ℝ)

/-- Collect six values into a function indexed by the six edge coordinates. -/
def fin6Of (k : Nat) : Fin 6 := ⟨k % 6, Nat.mod_lt k (by decide)⟩

/-- Exact real target `sqrt(Delta) * ∂F/∂y_axis` of `mkRestDerivNodes axis cfg dihShift sqrts`
for ALL 6 axes `axis : Fin 6`! -/
noncomputable def restDerivTarget (axis : Fin 6) (cfg : RestFormulaCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrToQ cfg.gQ : ℝ)
  let (opp, a1, a2, da1, da2, b1, b2, db1, db2) := schlafliAxisTable axis
  let fOpp := fin6Of opp
  let fA1 := fin6Of a1; let fA2 := fin6Of a2
  let fB1 := fin6Of b1; let fB2 := fin6Of b2
  let diffC (k : Fin 6) : ℝ := restDerivCoef cfg k x * x axis - restDerivCoef cfg axis x * x k
  let upsA := upsX (x axis * x axis) (x fA1 * x fA1) (x fA2 * x fA2)
  let upsB := upsX (x axis * x axis) (x fB1 * x fB1) (x fB2 * x fB2)
  let alg :=
    x axis * dXPartY axis.val x * (gR / 12)
    + diffC fOpp * x fOpp * 2
    - (diffC fA1 * x fA1 * dXPartY da1 x + diffC fA2 * x fA2 * dXPartY da2 x) * upsA⁻¹ * 2
    - (diffC fB1 * x fB1 * dXPartY db1 x + diffC fB2 * x fB2 * dXPartY db2 x) * upsB⁻¹ * 2
  let dihTerm :=
    if cfg.lmMask axis then
      Real.sqrt (deltaXY x) * dihYPerm axis.val x * (gchi1R * (-gR))
    else 0
  let bumpTerm :=
    if cfg.hasBump && (axis.val == 0 || axis.val == 3) then
      let coef : ℝ := if axis.val == 0 then -(125000 / 106929 : ℝ) else (125000 / 106929 : ℝ)
      Real.sqrt (deltaXY x) * ((x axis * (1 / 2) - 63 / 50) * coef)
    else 0
  alg + dihTerm + bumpTerm

/-- Exact real target of `mkGamma3fNodes lmY1 cSubDih cC sig3 sqrts`. -/
noncomputable def gamma3fTarget (lmY1 : Bool) (cSubDih cC : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let r := Real.sqrt 2
  let sD3 := Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
  let d0 := dihY r r r (x 0) (x 1) (x 5)
  let d1 := dihY r r r (x 1) (x 5) (x 0)
  let d2 := dihY r r r (x 5) (x 0) (x 1)
  let d3 := dihY (x 0) r (x 1) r (x 5) r
  let d4 := dihY (x 1) r (x 5) r (x 0) r
  let d5 := dihY (x 5) r (x 1) r (x 0) r
  let w3 := (if lmY1 then -(gchi0R + x 0 * gchi1R) else -(4 * mm1 / Real.pi)) - cSubDih
  let w4 := -(gchi0R + x 1 * gchi1R)
  let w5 := -(gchi0R + x 5 * gchi1R)
  sD3 * (1 / 12) + (8 * mm1) * (3 / 4) +
    (d0 + d1 + d2) * ((4 * mm1 / Real.pi) * (-1 / 2)) +
    d3 * w3 + d4 * w4 + d5 * w5 + cC

/-- Inline formula definitionally equal to `gamma3f y0 y1 y5 (Real.sqrt 2) f`. -/
noncomputable def gamma3fExpr (y0 y1 y5 : ℝ) (f : ℝ → ℝ) : ℝ :=
  let r := Real.sqrt 2
  volY r r r y0 y1 y5 -
    ((2 * mm1 / Real.pi) *
        (solY y0 y1 r r r y5 + solY y1 y5 r r r y0 + solY y5 y0 r r r y1) -
      (8 * mm2 / Real.pi) *
        (f (y0 / 2) * dihY y0 y1 r r r y5 +
          f (y1 / 2) * dihY y1 y5 r r r y0 +
          f (y5 / 2) * dihY y5 y0 r r r y1))

private theorem dihY_eq_of_dX {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ}
    (h1 : a1 * a1 = b1 * b1)
    (hd : deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
          deltaX (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6))
    (hd4 : deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
           deltaX4 (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6)) :
    dihY a1 a2 a3 a4 a5 a6 = dihY b1 b2 b3 b4 b5 b6 := by
  unfold dihY dihXf
  rw [hd, hd4, h1]

private theorem dihY_sym_23 (a1 a2 a3 a4 a5 a6 : ℝ) :
    dihY a1 a2 a3 a4 a5 a6 = dihY a1 a3 a2 a4 a6 a5 :=
  dihY_eq_of_dX rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)

private theorem dihY_sym_25 (a1 a2 a3 a4 a5 a6 : ℝ) :
    dihY a1 a2 a3 a4 a5 a6 = dihY a1 a5 a6 a4 a2 a3 :=
  dihY_eq_of_dX rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)

private theorem dihY_sym_26 (a1 a2 a3 a4 a5 a6 : ℝ) :
    dihY a1 a2 a3 a4 a5 a6 = dihY a1 a6 a5 a4 a3 a2 :=
  dihY_eq_of_dX rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)

private theorem deltaX_sym_23 (a1 a2 a3 a4 a5 a6 : ℝ) :
    deltaX a1 a2 a3 a4 a5 a6 = deltaX a1 a3 a2 a4 a6 a5 := by unfold deltaX; ring

private theorem deltaX_sym_rot (a1 a2 a3 a4 a5 a6 : ℝ) :
    deltaX a1 a2 a3 a4 a5 a6 = deltaX a2 a3 a1 a5 a6 a4 := by unfold deltaX; ring

private theorem deltaX_sym_14_25 (a1 a2 a3 a4 a5 a6 : ℝ) :
    deltaX a1 a2 a3 a4 a5 a6 = deltaX a4 a5 a3 a1 a2 a6 := by unfold deltaX; ring

private theorem deltaX_sym_14_36 (a1 a2 a3 a4 a5 a6 : ℝ) :
    deltaX a1 a2 a3 a4 a5 a6 = deltaX a4 a2 a6 a1 a5 a3 := by unfold deltaX; ring

private theorem deltaX_sym_13_46 (a1 a2 a3 a4 a5 a6 : ℝ) :
    deltaX a1 a2 a3 a4 a5 a6 = deltaX a3 a2 a1 a6 a5 a4 := by unfold deltaX; ring

private theorem deltaX_sym_25_36 (a1 a2 a3 a4 a5 a6 : ℝ) :
    deltaX a1 a2 a3 a4 a5 a6 = deltaX a1 a5 a6 a4 a2 a3 := by unfold deltaX; ring

private theorem deltaX_sym_26_35 (a1 a2 a3 a4 a5 a6 : ℝ) :
    deltaX a1 a2 a3 a4 a5 a6 = deltaX a1 a6 a5 a4 a3 a2 := by unfold deltaX; ring

private theorem deltaX_sym_rot2 (a1 a2 a3 a4 a5 a6 : ℝ) :
    deltaX a1 a2 a3 a4 a5 a6 = deltaX a3 a1 a2 a6 a4 a5 := by unfold deltaX; ring

private theorem rhoX_sym_23 (a1 a2 a3 a4 a5 a6 : ℝ) :
    rhoX a1 a2 a3 a4 a5 a6 = rhoX a1 a3 a2 a4 a6 a5 := by unfold rhoX; ring

private theorem rhoX_sym_14_25 (a1 a2 a3 a4 a5 a6 : ℝ) :
    rhoX a1 a2 a3 a4 a5 a6 = rhoX a4 a5 a3 a1 a2 a6 := by unfold rhoX; ring

private theorem rhoX_sym_14_36 (a1 a2 a3 a4 a5 a6 : ℝ) :
    rhoX a1 a2 a3 a4 a5 a6 = rhoX a4 a2 a6 a1 a5 a3 := by unfold rhoX; ring

private theorem rhoX_sym_13_46 (a1 a2 a3 a4 a5 a6 : ℝ) :
    rhoX a1 a2 a3 a4 a5 a6 = rhoX a3 a2 a1 a6 a5 a4 := by unfold rhoX; ring

private theorem rhoX_sym_25_36 (a1 a2 a3 a4 a5 a6 : ℝ) :
    rhoX a1 a2 a3 a4 a5 a6 = rhoX a1 a5 a6 a4 a2 a3 := by unfold rhoX; ring

private theorem rhoX_sym_26_35 (a1 a2 a3 a4 a5 a6 : ℝ) :
    rhoX a1 a2 a3 a4 a5 a6 = rhoX a1 a6 a5 a4 a3 a2 := by unfold rhoX; ring

private theorem lmfun_eq_lin_of_le {y : ℝ} (hy : y ≤ 2 * h0) :
    lmfun (y / 2) = (63 / 13 : ℝ) - (25 / 13 : ℝ) * y := by
  unfold lmfun
  have hle : y / 2 ≤ h0 := by linarith
  simp only [hle, ↓reduceIte]
  unfold h0; norm_num; ring

private theorem lmfun_eq_zero_of_ge {y : ℝ} (hy : 2 * h0 ≤ y) :
    lmfun (y / 2) = 0 := by
  unfold lmfun
  by_cases hlt : y / 2 ≤ h0
  · simp only [hlt, ↓reduceIte]; have heq : y / 2 = h0 := by linarith
    rw [heq]; ring
  · simp only [hlt, ↓reduceIte]

/-- Exact identity bridging `gamma3fExpr - cSubDih * dihY + cC` to `gamma3fTarget`. -/
theorem gamma3fExpr_eq_gamma3fTarget (lmY1 : Bool) (cSubDih cC : ℝ) (x : Fin 6 → ℝ)
    (hy0 : if lmY1 then x 0 ≤ 2 * h0 else 2 * h0 ≤ x 0)
    (h1 : x 1 ≤ 2 * h0) (h5 : x 5 ≤ 2 * h0) :
    gamma3fExpr (x 0) (x 1) (x 5) lmfun -
      cSubDih * dihY (x 0) (x 1) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 5) + cC =
      gamma3fTarget lmY1 cSubDih cC x := by
  set r := Real.sqrt 2
  have hr2 : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  have hvol : volY r r r (x 0) (x 1) (x 5) =
      Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) * (1 / 12) := by
    unfold volY volXf; rw [hr2]; ring
  have hd3a : dihY (x 0) (x 1) r r r (x 5) = dihY (x 0) r (x 1) r (x 5) r := dihY_sym_23 _ _ _ _ _ _
  have hd3b : dihY (x 0) r (x 5) r (x 1) r = dihY (x 0) r (x 1) r (x 5) r :=
    (dihY_sym_25 _ _ _ _ _ _).trans (dihY_sym_23 _ _ _ _ _ _)
  have hd4a : dihY (x 1) (x 5) r r r (x 0) = dihY (x 1) r (x 5) r (x 0) r := dihY_sym_23 _ _ _ _ _ _
  have hd4b : dihY (x 1) r (x 0) r (x 5) r = dihY (x 1) r (x 5) r (x 0) r :=
    (dihY_sym_25 _ _ _ _ _ _).trans (dihY_sym_23 _ _ _ _ _ _)
  have hd5a : dihY (x 5) (x 0) r r r (x 1) = dihY (x 5) r (x 1) r (x 0) r := dihY_sym_25 _ _ _ _ _ _
  have hd0' : dihY r (x 1) (x 5) (x 0) r r = dihY r r r (x 0) (x 1) (x 5) := dihY_sym_25 _ _ _ _ _ _
  have hd1' : dihY r (x 5) (x 0) (x 1) r r = dihY r r r (x 1) (x 5) (x 0) := dihY_sym_25 _ _ _ _ _ _
  have hd2' : dihY r (x 0) (x 1) (x 5) r r = dihY r r r (x 5) (x 0) (x 1) := dihY_sym_25 _ _ _ _ _ _
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hw1 := lmfun_eq_lin_of_le h1
  have hw5 := lmfun_eq_lin_of_le h5
  unfold gamma3fExpr gamma3fTarget solY
  dsimp only
  rw [hvol, hd3a, hd3b, hd4a, hd4b, hd5a, hd0', hd1', hd2']
  cases lmY1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hy0 ⊢
    rw [lmfun_eq_zero_of_ge hy0, hw1, hw5]
    unfold gchi0R gchi1R; field_simp [hpi_ne]; ring
  · simp only [↓reduceIte] at hy0 ⊢
    rw [lmfun_eq_lin_of_le hy0, hw1, hw5]
    unfold gchi0R gchi1R; field_simp [hpi_ne]; ring

/-- On `[2, 2.8284]^3`, `etaY y0 y1 y5 ≤ 1.34` (i.e. `eta2X ≤ 1.34^2`) implies
`0 < deltaX 2 2 2 (y0^2) (y1^2) (y5^2)`! -/
theorem gamma3f_delta3_pos_of_eta2_le {y0 y1 y5 : ℝ}
    (h0l : (2 : ℝ) ≤ y0) (h0h : y0 ≤ 28284 / 10000)
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ 28284 / 10000)
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ 28284 / 10000)
    (heta : (y0 * y0) * (y1 * y1) * (y5 * y5) ≤ (134 / 100 : ℝ) ^ 2 * upsX (y0 * y0) (y1 * y1) (y5 *
      y5)) :
    0 < deltaX 2 2 2 (y0 * y0) (y1 * y1) (y5 * y5) := by
  have hid : deltaX 2 2 2 (y0 * y0) (y1 * y1) (y5 * y5) =
      2 * upsX (y0 * y0) (y1 * y1) (y5 * y5) - (y0 * y0) * (y1 * y1) * (y5 * y5) := by
    unfold deltaX upsX; ring
  have hups : 0 < upsX (y0 * y0) (y1 * y1) (y5 * y5) := by
    have hheron : upsX (y0 * y0) (y1 * y1) (y5 * y5) =
        ((y0 + y1 + y5) * (y0 + y1 - y5)) * ((y0 + y5 - y1) * (y1 + y5 - y0)) := by
      unfold upsX; ring
    rw [hheron]
    have s1 : 0 < y0 + y1 + y5 := by linarith
    have s2 : 0 < y0 + y1 - y5 := by linarith
    have s3 : 0 < y0 + y5 - y1 := by linarith
    have s4 : 0 < y1 + y5 - y0 := by linarith
    positivity
  rw [hid]; nlinarith

theorem two_hplus_eq : 2 * hplus = (2.6508 : ℝ) := by unfold hplus; norm_num

theorem sqrt8_bounds : (2.8284 : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < 2.82843 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.8284)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.82843)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem two_hminus_le_two_h0 : 2 * hminus ≤ 2 * h0 := by
  have hb := nb17_two_hminus_bounds
  unfold h0; linarith

theorem two_hminus_le_sqrt8 : 2 * hminus ≤ Real.sqrt 8 := by
  have hb := nb17_two_hminus_bounds
  have hs := sqrt8_bounds
  linarith

theorem two_hplus_le_sqrt8 : 2 * hplus ≤ Real.sqrt 8 := by
  have hp := two_hplus_eq
  have hs := sqrt8_bounds
  linarith

theorem two_h0_eq : 2 * h0 = (2.52 : ℝ) := by unfold h0; norm_num

theorem restCornerDom_of_bounds {x : Fin 6 → ℝ}
    (h0l : (2.4635 : ℝ) ≤ x 0) (h0h : x 0 ≤ 2.6508)
    (hrng : ∀ i : Fin 6, (2 : ℝ) ≤ x i ∧ x i ≤ Real.sqrt 8) :
    RestCornerDom x := by
  have hs8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hsq : ∀ i : Fin 6, (4 : ℝ) ≤ x i * x i ∧ x i * x i ≤ 8 := fun i =>
    ⟨by nlinarith [(hrng i).1], by nlinarith [(hrng i).1, (hrng i).2, Real.sqrt_nonneg 8]⟩
  have hd50 := dX_box_ge_wide (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x
    5)
    (by nlinarith) (by nlinarith)
    (hsq 1).1 (hsq 1).2 (hsq 2).1 (hsq 2).2 (hsq 3).1 (hsq 3).2 (hsq 4).1 (hsq 4).2 (hsq 5).1 (hsq
      5).2
  exact ⟨h0l, h0h, hrng, by change 0 < deltaX _ _ _ _ _ _; linarith⟩

theorem restCornerDom_of_hminus {x : Fin 6 → ℝ}
    (h0l : 2 * hminus ≤ x 0) (h0h : x 0 ≤ 2 * hplus)
    (hrng : ∀ i : Fin 6, (2 : ℝ) ≤ x i ∧ x i ≤ Real.sqrt 8) :
    RestCornerDom x :=
  restCornerDom_of_bounds (by linarith [nb17_two_hminus_bounds.1]) (by linarith [two_hplus_eq]) hrng

private theorem deltaX_step_ge {a1 a2 a3 a4 a5 a6 d : ℝ}
    (h1 : 4 ≤ a1 ∧ a1 ≤ 8.01) (h2 : 4 ≤ a2 ∧ a2 ≤ 8.01) (h3 : 4 ≤ a3 ∧ a3 ≤ 8.01)
    (h4 : 4 ≤ a4 ∧ a4 ≤ 8.01) (h5 : 4 ≤ a5 ∧ a5 ≤ 8.01) (h6 : 4 ≤ a6 ∧ a6 ≤ 8.01)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 0.01) :
    deltaX a1 a2 a3 a4 a5 a6 - 500 * d ≤ deltaX a1 (a2 + d) a3 a4 a5 a6 := by
  have hid : deltaX a1 (a2 + d) a3 a4 a5 a6 - deltaX a1 a2 a3 a4 a5 a6 =
      d * (a5 * (a1 + a3 + a4 + a6 - a5 - 2 * a2 - d) + a1 * a4 + a3 * a6 - a1 * a6 - a3 * a4) := by
    unfold deltaX; ring
  have h14 : (16 : ℝ) ≤ a1 * a4 := by nlinarith only [h1.1, h4.1]
  have h36 : (16 : ℝ) ≤ a3 * a6 := by nlinarith only [h3.1, h6.1]
  have h16 : a1 * a6 ≤ (65 : ℝ) := by nlinarith only [h1.1, h1.2, h6.1, h6.2]
  have h34 : a3 * a4 ≤ (65 : ℝ) := by nlinarith only [h3.1, h3.2, h4.1, h4.2]
  have hlin : (-10 : ℝ) ≤ a1 + a3 + a4 + a6 - a5 - 2 * a2 - d := by linarith only [h1.1, h2.2, h3.1,
    h4.1, h5.2, h6.1, hd1]
  have h5l : (-100 : ℝ) ≤ a5 * (a1 + a3 + a4 + a6 - a5 - 2 * a2 - d) := by nlinarith only [h5.1,
    h5.2, hlin]
  have hcoef : (-500 : ℝ) ≤ a5 * (a1 + a3 + a4 + a6 - a5 - 2 * a2 - d) + a1 * a4 + a3 * a6 - a1 * a6
    - a3 * a4 := by
    linarith only [h5l, h14, h36, h16, h34]
  nlinarith only [hid, hd0, hcoef]

/-- Positive `deltaXY` on the slightly inflated rational outer box
`[2.4635, 2.6508] × [2, 22627417/8000000]^5` (covering `Real.sqrt 8 < 22627417/8000000`). -/
theorem dX_box_pos_wide8001 {x : Fin 6 → ℝ}
    (h0l : (2.4635 : ℝ) ≤ x 0) (h0h : x 0 ≤ 2.6508)
    (hrng : ∀ i : Fin 6, (2 : ℝ) ≤ x i ∧ x i ≤ 22627417 / 8000000) :
    0 < deltaXY x := by
  have hsq : ∀ i : Fin 6, (4 : ℝ) ≤ x i * x i ∧ x i * x i ≤ 8.001 := fun i =>
    ⟨by nlinarith only [(hrng i).1], by nlinarith only [(hrng i).1, (hrng i).2]⟩
  let a : Fin 6 → ℝ := fun i => min (x i * x i) 8
  let d : Fin 6 → ℝ := fun i => x i * x i - a i
  have ha : ∀ i : Fin 6, (4 : ℝ) ≤ a i ∧ a i ≤ 8 := fun i =>
    ⟨le_min (hsq i).1 (by norm_num), min_le_right _ _⟩
  have hd_rng : ∀ i : Fin 6, (0 : ℝ) ≤ d i ∧ d i ≤ 0.001 := fun i => by
    refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
    by_cases h : x i * x i ≤ 8
    · simp only [d, a, min_eq_left h]; linarith
    · simp only [d, a, min_eq_right (le_of_not_ge h)]; linarith [(hsq i).2]
  have hbase : (50 : ℝ) ≤ deltaX (x 0 * x 0) (a 1) (a 2) (a 3) (a 4) (a 5) :=
    dX_box_ge_wide _ _ _ _ _ _ (by nlinarith) (by nlinarith)
      (ha 1).1 (ha 1).2 (ha 2).1 (ha 2).2 (ha 3).1 (ha 3).2 (ha 4).1 (ha 4).2 (ha 5).1 (ha 5).2
  have h0b : (4 : ℝ) ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ 8.01 := ⟨by nlinarith, by nlinarith⟩
  have ha' : ∀ i : Fin 6, (4 : ℝ) ≤ a i ∧ a i ≤ 8.01 := fun i => ⟨(ha i).1, by linarith [(ha i).2]⟩
  have hx' : ∀ i : Fin 6, (4 : ℝ) ≤ x i * x i ∧ x i * x i ≤ 8.01 := fun i => ⟨(hsq i).1, by linarith
    [(hsq i).2]⟩
  have hadd : ∀ i : Fin 6, a i + d i = x i * x i := fun i => by simp only [d]; ring
  have s1 : deltaX (x 0 * x 0) (a 1) (a 2) (a 3) (a 4) (a 5) - 500 * d 1 ≤
      deltaX (x 0 * x 0) (x 1 * x 1) (a 2) (a 3) (a 4) (a 5) := by
    rw [← hadd 1]; exact deltaX_step_ge h0b (ha' 1) (ha' 2) (ha' 3) (ha' 4) (ha' 5) (hd_rng 1).1 (by
      linarith [(hd_rng 1).2])
  have s2 : deltaX (x 0 * x 0) (x 1 * x 1) (a 2) (a 3) (a 4) (a 5) - 500 * d 2 ≤
      deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (a 3) (a 4) (a 5) := by
    have h := deltaX_step_ge h0b (ha' 2) (hx' 1) (ha' 3) (ha' 5) (ha' 4) (hd_rng 2).1 (by linarith
      [(hd_rng 2).2])
    rw [hadd 2] at h
    rw [deltaX_sym_23 (x 0 * x 0) (x 1 * x 1) (a 2) (a 3) (a 4) (a 5),
        deltaX_sym_23 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (a 3) (a 4) (a 5)] at *
    linarith
  have s3 : deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (a 3) (a 4) (a 5) - 500 * d 3 ≤
      deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (a 4) (a 5) := by
    have h := deltaX_step_ge (hx' 1) (ha' 3) (ha' 5) (ha' 4) h0b (hx' 2) (hd_rng 3).1 (by linarith
      [(hd_rng 3).2])
    rw [hadd 3] at h
    have e1 := (deltaX_sym_rot (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (a 3) (a 4) (a 5)).trans
      (deltaX_sym_26_35 _ _ _ _ _ _)
    have e2 := (deltaX_sym_rot (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (a 4) (a 5)).trans
      (deltaX_sym_26_35 _ _ _ _ _ _)
    rw [e1, e2]; exact h
  have s4 : deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (a 4) (a 5) - 500 * d 4 ≤
      deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (a 5) := by
    have h := deltaX_step_ge h0b (ha' 4) (ha' 5) (hx' 3) (hx' 1) (hx' 2) (hd_rng 4).1 (by linarith
      [(hd_rng 4).2])
    rw [hadd 4] at h
    rw [deltaX_sym_25_36 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (a 4) (a 5),
        deltaX_sym_25_36 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (a 5)]
    exact h
  have s5 : deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (a 5) - 500 * d 5 ≤
      deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
    have h := deltaX_step_ge h0b (ha' 5) (hx' 4) (hx' 3) (hx' 2) (hx' 1) (hd_rng 5).1 (by linarith
      [(hd_rng 5).2])
    rw [hadd 5] at h
    rw [deltaX_sym_26_35 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (a 5),
        deltaX_sym_26_35 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)]
    exact h
  change 0 < deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  linarith [(hd_rng 1).2, (hd_rng 2).2, (hd_rng 3).2, (hd_rng 4).2, (hd_rng 5).2]

/-! ## 2. `restGamma4F`, Equality to `restGamma4Target`, and Continuity -/

/-- Real-valued 6D `gamma4` debt LHS corresponding to `cfg : RestFormulaCfg`. -/
noncomputable def restGamma4F (cfg : RestFormulaCfg) (x : Fin 6 → ℝ) : ℝ :=
  (qrToQ cfg.gQ : ℝ) * gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun
  + (if cfg.hasBump then betaBumpForceY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) else 0)
  + (qrToQ cfg.cB : ℝ) * dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  + (qrToQ cfg.cC : ℝ)

/-- Expansion of `gamma4fgcy` into `volY + 8*mm1 - ∑_k (4*mm1/π - (8*mm2/π)*lmfun(y_k/2))*dih_k`. -/
theorem gamma4fgcy_eq_sum (x : Fin 6 → ℝ) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun =
      volY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      + 8 * mm1
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) * dihYPerm 0 x
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2)) * dihYPerm 1 x
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2)) * dihYPerm 2 x
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2)) * dihYPerm 3 x
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2)) * dihYPerm 4 x
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2)) * dihYPerm 5 x := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hd_eq : ∀ {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ},
      a1 * a1 = b1 * b1 →
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        deltaX (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6) →
      deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        deltaX4 (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6) →
      dihY a1 a2 a3 a4 a5 a6 = dihY b1 b2 b3 b4 b5 b6 := by
    intro a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 h1 hd hd4
    unfold dihY dihXf; rw [hd, hd4, h1]
  have e0b : dihY (x 0) (x 4) (x 5) (x 3) (x 1) (x 2) = dihYPerm 0 x := dihY_sym_25 _ _ _ _ _ _
  have e1b : dihY (x 1) (x 5) (x 3) (x 4) (x 2) (x 0) = dihYPerm 1 x := dihY_sym_25 _ _ _ _ _ _
  have e2b : dihY (x 2) (x 3) (x 4) (x 5) (x 0) (x 1) = dihYPerm 2 x := dihY_sym_25 _ _ _ _ _ _
  have e3 : dihY (x 3) (x 4) (x 2) (x 0) (x 1) (x 5) = dihYPerm 3 x := dihY_sym_23 _ _ _ _ _ _
  have e3b : dihY (x 3) (x 1) (x 5) (x 0) (x 4) (x 2) = dihYPerm 3 x := dihY_sym_26 _ _ _ _ _ _
  have e4 : dihY (x 4) (x 2) (x 3) (x 1) (x 5) (x 0) = dihYPerm 4 x := dihY_sym_26 _ _ _ _ _ _
  have e4b : dihY (x 4) (x 5) (x 0) (x 1) (x 2) (x 3) = dihYPerm 4 x := dihY_sym_23 _ _ _ _ _ _
  have e5b : dihY (x 5) (x 3) (x 1) (x 2) (x 0) (x 4) = dihYPerm 5 x := dihY_sym_25 _ _ _ _ _ _
  unfold gamma4fgcy vol4f solY dihYPerm
  simp only [dihYPerm] at e0b e1b e2b e3 e3b e4 e4b e5b
  rw [e0b, e1b, e2b, e3, e3b, e4, e4b, e5b]
  field_simp [hpi_ne]; ring

theorem gamma4fgcy_eq_sum6 (y1 y2 y3 y4 y5 y6 : ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun =
      volY y1 y2 y3 y4 y5 y6
      + 8 * mm1
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y1 / 2)) * dihY y1 y2 y3 y4 y5 y6
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y2 / 2)) * dihY y2 y3 y1 y5 y6 y4
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y3 / 2)) * dihY y3 y1 y2 y6 y4 y5
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y4 / 2)) * dihY y4 y3 y5 y1 y6 y2
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y5 / 2)) * dihY y5 y1 y6 y2 y4 y3
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y6 / 2)) * dihY y6 y1 y5 y3 y4 y2 := by
  simpa [vec6, dihYPerm] using gamma4fgcy_eq_sum (vec6 y1 y2 y3 y4 y5 y6)

theorem restDerivCoef_eq_lm (cfg : RestFormulaCfg) (x : Fin 6 → ℝ) (k : Fin 6)
    (hlm : if cfg.lmMask k then x k ≤ 2 * h0 else 2 * h0 ≤ x k) :
    restDerivCoef cfg k x =
      -(qrToQ cfg.gQ : ℝ) * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x k / 2))
        + (if k = 0 then (qrToQ cfg.cB : ℝ) else 0) := by
  unfold restDerivCoef
  dsimp only
  cases hmk : cfg.lmMask k
  · simp only [hmk, Bool.false_eq_true, ↓reduceIte] at hlm ⊢
    have hzero : lmfun (x k / 2) = 0 := by
      unfold lmfun
      by_cases hle : x k / 2 ≤ h0
      · simp only [hle, ↓reduceIte]; have heq : x k / 2 = h0 := by linarith
        rw [heq]; ring
      · simp only [hle, ↓reduceIte]
    rw [hzero]; split_ifs <;> ring
  · simp only [hmk, ↓reduceIte] at hlm ⊢
    have hpos : 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x k / 2) = gchi0R + x k * gchi1R :=
      by
      unfold lmfun gchi0R gchi1R
      simp only [show x k / 2 ≤ h0 by linarith, ↓reduceIte]
      unfold h0; norm_num; ring
    rw [hpos]; split_ifs <;> ring

theorem restGamma4F_eq_target (cfg : RestFormulaCfg) (x : Fin 6 → ℝ)
    (hlm : ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i) :
    restGamma4F cfg x = restGamma4Target cfg x := by
  unfold restGamma4F restGamma4Target
  rw [gamma4fgcy_eq_sum]
  have hvol : volY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = Real.sqrt (deltaXY x) / 12 := by
    unfold volY volXf deltaXY; ring
  have hbmp : betaBumpForceY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      ((x 3 * (1 / 2) - 63 / 50) * (x 3 * (1 / 2) - 63 / 50) -
       (x 0 * (1 / 2) - 63 / 50) * (x 0 * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ) := by
    unfold betaBumpForceY bump h0 hplus; ring
  have hc0 := restDerivCoef_eq_lm cfg x 0 (hlm 0)
  have hc1 := restDerivCoef_eq_lm cfg x 1 (hlm 1)
  have hc2 := restDerivCoef_eq_lm cfg x 2 (hlm 2)
  have hc3 := restDerivCoef_eq_lm cfg x 3 (hlm 3)
  have hc4 := restDerivCoef_eq_lm cfg x 4 (hlm 4)
  have hc5 := restDerivCoef_eq_lm cfg x 5 (hlm 5)
  simp only [show (1 : Fin 6) ≠ 0 by decide,
    show (2 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 0 by decide,
    show (4 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 0 by decide,
    ↓reduceIte, add_zero] at hc0 hc1 hc2 hc3 hc4 hc5
  rw [hvol, hbmp, hc0, hc1, hc2, hc3, hc4, hc5]
  have hd0 : dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = dihYPerm 0 x := rfl
  rw [hd0]
  cases cfg.hasBump <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

private theorem dihY_continuousOn_set {S : Set (Fin 6 → ℝ)}
    (f0 f1 f2 f3 f4 f5 : (Fin 6 → ℝ) → ℝ)
    (hc0 : ContinuousOn f0 S) (hc1 : ContinuousOn f1 S) (hc2 : ContinuousOn f2 S)
    (hc3 : ContinuousOn f3 S) (hc4 : ContinuousOn f4 S) (hc5 : ContinuousOn f5 S)
    (hpos : ∀ x ∈ S, 0 < f0 x)
    (hdel : ∀ x ∈ S, 0 < deltaX (f0 x * f0 x) (f1 x * f1 x) (f2 x * f2 x) (f3 x * f3 x) (f4 x * f4
      x) (f5 x * f5 x)) :
    ContinuousOn (fun x => dihY (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)) S := by
  have heq : ∀ x ∈ S, dihY (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) =
      Real.pi / 2 + Real.arctan (-(deltaX4 (f0 x * f0 x) (f1 x * f1 x) (f2 x * f2 x) (f3 x * f3 x)
        (f4 x * f4 x) (f5 x * f5 x)) *
        (Real.sqrt (4 * (f0 x * f0 x) * deltaX (f0 x * f0 x) (f1 x * f1 x) (f2 x * f2 x) (f3 x * f3
          x) (f4 x * f4 x) (f5 x * f5 x)))⁻¹) :=
    fun x hx => Kepler.Nli.Engines.OxCompact.dihY_eq_atn (hpos x hx) (hdel x hx)
  refine ContinuousOn.congr ?_ heq
  have hsq0 := hc0.mul hc0; have hsq1 := hc1.mul hc1; have hsq2 := hc2.mul hc2
  have hsq3 := hc3.mul hc3; have hsq4 := hc4.mul hc4; have hsq5 := hc5.mul hc5
  have hdx : ContinuousOn (fun x => deltaX (f0 x * f0 x) (f1 x * f1 x) (f2 x * f2 x) (f3 x * f3 x)
    (f4 x * f4 x) (f5 x * f5 x)) S := by
    unfold deltaX
    exact (((((((hsq0.mul hsq3).mul ((((hsq0.neg.add hsq1).add hsq2).sub hsq3).add hsq4 |>.add
      hsq5)).add
      ((hsq1.mul hsq4).mul ((((hsq0.sub hsq1).add hsq2).add hsq3).sub hsq4 |>.add hsq5))).add
      ((hsq2.mul hsq5).mul ((((hsq0.add hsq1).sub hsq2).add hsq3).add hsq4 |>.sub hsq5))).sub
      ((hsq1.mul hsq2).mul hsq3)).sub ((hsq0.mul hsq2).mul hsq4)).sub
      ((hsq0.mul hsq1).mul hsq5)).sub ((hsq3.mul hsq4).mul hsq5)
  have hdx4 : ContinuousOn (fun x => deltaX4 (f0 x * f0 x) (f1 x * f1 x) (f2 x * f2 x) (f3 x * f3 x)
    (f4 x * f4 x) (f5 x * f5 x)) S := by
    unfold deltaX4
    exact (((((hsq1.neg.mul hsq2).sub (hsq0.mul hsq3)).add (hsq1.mul hsq4)).add (hsq2.mul hsq5)).sub
      (hsq4.mul hsq5)).add
      (hsq0.mul ((((hsq0.neg.add hsq1).add hsq2).sub hsq3).add hsq4 |>.add hsq5))
  have hden : ContinuousOn (fun x => Real.sqrt (4 * (f0 x * f0 x) * deltaX (f0 x * f0 x) (f1 x * f1
    x) (f2 x * f2 x) (f3 x * f3 x) (f4 x * f4 x) (f5 x * f5 x))) S :=
    ContinuousOn.sqrt ((((continuousOn_const.mul hsq0).mul hdx)))
  have hden_ne : ∀ x ∈ S, Real.sqrt (4 * (f0 x * f0 x) * deltaX (f0 x * f0 x) (f1 x * f1 x) (f2 x *
    f2 x) (f3 x * f3 x) (f4 x * f4 x) (f5 x * f5 x)) ≠ 0 := by
    intro x hx; exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (mul_pos (hpos x
      hx) (hpos x hx))) (hdel x hx)))
  exact continuousOn_const.add (Real.continuous_arctan.comp_continuousOn (hdx4.neg.mul (hden.inv₀
    hden_ne)))

private theorem lmfun_continuous_local : Continuous lmfun := by
  have heq : lmfun = fun h => max 0 ((h0 - h) / (h0 - 1)) := by
    funext h; unfold lmfun
    have hh0 : (0 : ℝ) < h0 - 1 := by unfold h0; norm_num
    by_cases hle : h ≤ h0
    · simp only [hle, ↓reduceIte]
      exact (max_eq_right (div_nonneg (sub_nonneg.mpr hle) hh0.le)).symm
    · simp only [hle, ↓reduceIte]
      exact (max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hle))
        hh0.le)).symm
  rw [heq]; exact continuous_const.max ((continuous_const.sub continuous_id).div_const _)

theorem restGamma4F_continuousOn (cfg : RestFormulaCfg) {S : Set (Fin 6 → ℝ)}
    (hpos : ∀ x ∈ S, ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x ∈ S, 0 < deltaXY x) :
    ContinuousOn (restGamma4F cfg) S := by
  have heq : restGamma4F cfg = fun x =>
      (qrToQ cfg.gQ : ℝ) * (Real.sqrt (deltaXY x) / 12 + 8 * mm1
        - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) * dihYPerm 0 x
        - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2)) * dihYPerm 1 x
        - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2)) * dihYPerm 2 x
        - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2)) * dihYPerm 3 x
        - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2)) * dihYPerm 4 x
        - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2)) * dihYPerm 5 x)
      + (if cfg.hasBump then betaBumpForceY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) else 0)
      + (qrToQ cfg.cB : ℝ) * dihYPerm 0 x
      + (qrToQ cfg.cC : ℝ) := by
    funext x; unfold restGamma4F; rw [gamma4fgcy_eq_sum]
    have hvol : volY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = Real.sqrt (deltaXY x) / 12 := by
      unfold volY volXf deltaXY; ring
    rw [hvol]; rfl
  rw [heq]
  have hpi : ∀ i : Fin 6, ContinuousOn (fun x : Fin 6 → ℝ => x i) S := fun i => (continuous_apply
    i).continuousOn
  have hlm : ∀ i : Fin 6, ContinuousOn (fun x : Fin 6 → ℝ => lmfun (x i / 2)) S := fun i =>
    lmfun_continuous_local.comp_continuousOn ((hpi i).div_const 2)
  have hd0 : ContinuousOn (dihYPerm 0) S := dihY_continuousOn_set _ _ _ _ _ _ (hpi 0) (hpi 1) (hpi
    2) (hpi 3) (hpi 4) (hpi 5)
    (fun x hx => hpos x hx 0) (fun x hx => hdel x hx)
  have hd1 : ContinuousOn (dihYPerm 1) S := dihY_continuousOn_set _ _ _ _ _ _ (hpi 1) (hpi 2) (hpi
    0) (hpi 4) (hpi 5) (hpi 3)
    (fun x hx => hpos x hx 1) (fun x hx => by
      have := hdel x hx
      unfold deltaXY at this
      unfold deltaX at this ⊢
      linarith)
  have hd2 : ContinuousOn (dihYPerm 2) S := dihY_continuousOn_set _ _ _ _ _ _ (hpi 2) (hpi 0) (hpi
    1) (hpi 5) (hpi 3) (hpi 4)
    (fun x hx => hpos x hx 2) (fun x hx => by
      have := hdel x hx
      unfold deltaXY at this
      unfold deltaX at this ⊢
      linarith)
  have hd3 : ContinuousOn (dihYPerm 3) S := dihY_continuousOn_set _ _ _ _ _ _ (hpi 3) (hpi 2) (hpi
    4) (hpi 0) (hpi 5) (hpi 1)
    (fun x hx => hpos x hx 3) (fun x hx => by
      have := hdel x hx
      unfold deltaXY at this
      unfold deltaX at this ⊢
      linarith)
  have hd4 : ContinuousOn (dihYPerm 4) S := dihY_continuousOn_set _ _ _ _ _ _ (hpi 4) (hpi 0) (hpi
    5) (hpi 1) (hpi 3) (hpi 2)
    (fun x hx => hpos x hx 4) (fun x hx => by
      have := hdel x hx
      unfold deltaXY at this
      unfold deltaX at this ⊢
      linarith)
  have hd5 : ContinuousOn (dihYPerm 5) S := dihY_continuousOn_set _ _ _ _ _ _ (hpi 5) (hpi 0) (hpi
    4) (hpi 2) (hpi 3) (hpi 1)
    (fun x hx => hpos x hx 5) (fun x hx => by
      have := hdel x hx
      unfold deltaXY at this
      unfold deltaX at this ⊢
      linarith)
  have hdelC : ContinuousOn deltaXY S := by
    unfold deltaXY deltaX
    have hs : ∀ i : Fin 6, ContinuousOn (fun x : Fin 6 → ℝ => x i * x i) S := fun i => (hpi i).mul
      (hpi i)
    have ht1 : ContinuousOn (fun x : Fin 6 → ℝ =>
        (x 0 * x 0) * (x 3 * x 3) * (-(x 0 * x 0) + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 + x 4 * x 4 +
          x 5 * x 5)) S :=
      ((hs 0).mul (hs 3)).mul ((((((hs 0).neg.add (hs 1)).add (hs 2)).sub (hs 3)).add (hs 4)).add
        (hs 5))
    have ht2 : ContinuousOn (fun x : Fin 6 → ℝ =>
        (x 1 * x 1) * (x 4 * x 4) * (x 0 * x 0 - x 1 * x 1 + x 2 * x 2 + x 3 * x 3 - x 4 * x 4 + x 5
          * x 5)) S :=
      ((hs 1).mul (hs 4)).mul ((((((hs 0).sub (hs 1)).add (hs 2)).add (hs 3)).sub (hs 4)).add (hs
        5))
    have ht3 : ContinuousOn (fun x : Fin 6 → ℝ =>
        (x 2 * x 2) * (x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 2 * x 2 + x 3 * x 3 + x 4 * x 4 - x 5
          * x 5)) S :=
      ((hs 2).mul (hs 5)).mul ((((((hs 0).add (hs 1)).sub (hs 2)).add (hs 3)).add (hs 4)).sub (hs
        5))
    exact (((((ht1.add ht2).add ht3).sub (((hs 1).mul (hs 2)).mul (hs 3))).sub
      (((hs 0).mul (hs 2)).mul (hs 4))).sub (((hs 0).mul (hs 1)).mul (hs 5))).sub (((hs 3).mul (hs
        4)).mul (hs 5))
  have hvolC : ContinuousOn (fun x => Real.sqrt (deltaXY x) / 12) S := (hdelC.sqrt).div_const 12
  have hbmpC : ContinuousOn (fun x => if cfg.hasBump then betaBumpForceY (x 0) (x 1) (x 2) (x 3) (x
    4) (x 5) else 0) S := by
    cases cfg.hasBump
    · exact continuousOn_const
    · simp only [↓reduceIte]; unfold betaBumpForceY bump h0 hplus
      have hb : ∀ i : Fin 6, ContinuousOn (fun x : Fin 6 → ℝ =>
          0.005 * (1 - (x i / 2 - 1.26) ^ 2 / (1.3254 - 1.26) ^ 2)) S := fun i =>
        continuousOn_const.mul (continuousOn_const.sub ((((hpi i).div_const 2).sub
          continuousOn_const).pow 2 |>.div_const _))
      exact (hb 0).sub (hb 3)
  have hwC : ∀ i : Fin 6, ContinuousOn (fun x => 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x
    i / 2)) S := fun i =>
    continuousOn_const.sub (continuousOn_const.mul (hlm i))
  exact (((continuousOn_const.mul
    (((((((hvolC.add continuousOn_const).sub ((hwC 0).mul hd0)).sub ((hwC 1).mul hd1)).sub ((hwC
      2).mul hd2)).sub ((hwC 3).mul hd3)).sub ((hwC 4).mul hd4)).sub ((hwC 5).mul hd5))).add
      hbmpC).add (continuousOn_const.mul hd0)).add continuousOn_const

/-! ## 3. Universal 6-Axis Left Derivative (`restGamma4F_hasDerivWithinAt_axis`) -/

/-- Generic weighted tetrahedral function for deriving ALL 6 axes from axis 0 via `restDihPerm`! -/
private noncomputable def weightedTetraF (gR : ℝ) (w : Fin 6 → ℝ → ℝ) (x : Fin 6 → ℝ) : ℝ :=
  gR * volY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  + (8 * mm1) * gR
  + w 0 (x 0) * dihYPerm 0 x
  + w 1 (x 1) * dihYPerm 1 x
  + w 2 (x 2) * dihYPerm 2 x
  + w 3 (x 3) * dihYPerm 3 x
  + w 4 (x 4) * dihYPerm 4 x
  + w 5 (x 5) * dihYPerm 5 x

private noncomputable def weightedAlg0 (gR : ℝ) (c : Fin 6 → ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let Ua := upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
  let Ub := upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
  x 0 * dXPartY 0 x * (gR / 12)
  + (c 3 * x 0 - c 0 * x 3) * x 3 * 2
  - ((c 1 * x 0 - c 0 * x 1) * x 1 * dXPartY 2 x + (c 5 * x 0 - c 0 * x 5) * x 5 * dXPartY 4 x) *
    Ua⁻¹ * 2
  - ((c 2 * x 0 - c 0 * x 2) * x 2 * dXPartY 1 x + (c 4 * x 0 - c 0 * x 4) * x 4 * dXPartY 5 x) *
    Ub⁻¹ * 2

private theorem weightedTetraF_hasDerivWithinAt_0 (gR : ℝ) (w : Fin 6 → ℝ → ℝ) (dw0 : ℝ) (x : Fin 6
  → ℝ)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hw0 : HasDerivWithinAt (w 0) dw0 (Set.Iic (x 0)) (x 0)) :
    HasDerivWithinAt (fun t => weightedTetraF gR w (Function.update x 0 t))
      ((weightedAlg0 gR (fun k => w k (x k)) x + dw0 * dihYPerm 0 x * Real.sqrt (deltaXY x)) /
        Real.sqrt (deltaXY x))
      (Set.Iic (x 0)) (x 0) := by
  have heq : (fun t => weightedTetraF gR w (Function.update x 0 t)) =
      fun t =>
        gR * volY t (x 1) (x 2) (x 3) (x 4) (x 5)
        + (8 * mm1) * gR
        + w 0 t * dihY t (x 1) (x 2) (x 3) (x 4) (x 5)
        + w 1 (x 1) * dihY (x 1) (x 2) t (x 4) (x 5) (x 3)
        + w 2 (x 2) * dihY (x 2) t (x 1) (x 5) (x 3) (x 4)
        + w 3 (x 3) * dihY (x 3) (x 2) (x 4) t (x 5) (x 1)
        + w 4 (x 4) * dihY (x 4) t (x 5) (x 1) (x 3) (x 2)
        + w 5 (x 5) * dihY (x 5) t (x 4) (x 2) (x 3) (x 1) := by
    funext t; unfold weightedTetraF dihYPerm; simp [Function.update]
  rw [heq]
  have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
  have hv := ((volY_hasDerivAt_y1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).const_mul
    gR).hasDerivWithinAt (s := Set.Iic (x 0))
  have hd0 := hw0.mul ((dihY_hasDerivAt_y1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hpos 0)
    hdY).hasDerivWithinAt (s := Set.Iic (x 0)))
  have hd1 := ((dihY_hasDerivAt_y3 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) (hpos 1) (by
    rw [g4d_deltaY_p231564]
    exact hdY)).const_mul (w 1 (x 1))).hasDerivWithinAt (s := Set.Iic (x 0))
  have hd2 := ((dihY_hasDerivAt_y2 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) (hpos 2) (by
    rw [g4d_deltaY_p312645]
    exact hdY)).const_mul (w 2 (x 2))).hasDerivWithinAt (s := Set.Iic (x 0))
  have hd3 := ((dihY_hasDerivAt_y4 (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) (hpos 3) (by
    rw [g4d_deltaY_p435162]
    exact hdY)).const_mul (w 3 (x 3))).hasDerivWithinAt (s := Set.Iic (x 0))
  have hd4 := ((dihY_hasDerivAt_y2 (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) (hpos 4) (by
    rw [g4d_deltaY_p516243]
    exact hdY)).const_mul (w 4 (x 4))).hasDerivWithinAt (s := Set.Iic (x 0))
  have hd5 := ((dihY_hasDerivAt_y2 (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) (hpos 5) (by
    rw [g4d_deltaY_p615342]
    exact hdY)).const_mul (w 5 (x 5))).hasDerivWithinAt (s := Set.Iic (x 0))
  have htot := ((((((hv.add_const ((8 * mm1) * gR)).add hd0).add hd1).add hd2).add hd3).add hd4).add
    hd5
  refine htot.congr_deriv ?_
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  unfold weightedAlg0 dihYPerm
  unfold g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4
  have hdp1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
    deltaXY x := (deltaX_sym_rot _ _ _ _ _ _).symm
  have hdp2 : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
    deltaXY x := (deltaX_sym_rot2 _ _ _ _ _ _).symm
  have hdp3 : deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) =
    deltaXY x := ((deltaX_sym_14_36 _ _ _ _ _ _).trans (deltaX_sym_26_35 _ _ _ _ _ _)).symm
  have hdp4 : deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) =
    deltaXY x := (((deltaX_sym_14_25 _ _ _ _ _ _).trans (deltaX_sym_rot _ _ _ _ _ _)).trans
    (deltaX_sym_26_35 _ _ _ _ _ _)).symm
  have hdp5 : deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) =
    deltaXY x := (((deltaX_sym_13_46 _ _ _ _ _ _).trans (deltaX_sym_14_36 _ _ _ _ _ _)).trans
    (deltaX_sym_26_35 _ _ _ _ _ _)).symm
  have hdp0 : deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
    deltaXY x := rfl
  rw [hdp1, hdp2, hdp3, hdp4, hdp5, hdp0]
  have hsq : ∀ i : Fin 6, Real.sqrt (4 * (x i * x i) * deltaXY x) = 2 * x i * Real.sqrt (deltaXY x)
    :=
    fun i => sqrt_4_mul_sq_mul (hpos i) (le_of_lt hd)
  rw [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4, hsq 5]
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
    have hsqd := sq_nonneg (deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5
      * x 5))
    have hx0sq : 0 < x 0 * x 0 := mul_pos (hpos 0) (hpos 0)
    have hd0p : 0 < deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
      := hd
    nlinarith only [hE, hsqd, hx0sq, hd0p]
  have hUb_ne : upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt
    hEpos)).1
  have hUa_ne : upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt
    hEpos)).2
  have hd0_eq : g4dDX1 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
    dXPartY 0 x := rfl
  simp only [deltaY, dXPartY_eq_dX4_3, hd0_eq]
  rw [show deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = deltaXY
    x from rfl]
  rw [hschlafli1]
  field_simp [hsD_ne, hy0_ne, hy1_ne, hy2_ne, hy3_ne, hy4_ne, hy5_ne, hUa_ne, hUb_ne]
  simp only [← sq] at hUa_ne hUb_ne; field_simp [hUa_ne, hUb_ne]
  ring

/-- Canonical tetrahedral symmetry `σ_k : Fin 6 → Fin 6` mapping `0 ↦ k` (`restDihPerm k`). -/
private def axisPerm (axis : Fin 6) : Fin 6 → Fin 6 :=
  match axis with
  | 0 => vec6 0 1 2 3 4 5
  | 1 => vec6 1 2 0 4 5 3
  | 2 => vec6 2 0 1 5 3 4
  | 3 => vec6 3 2 4 0 5 1
  | 4 => vec6 4 0 5 1 3 2
  | 5 => vec6 5 0 4 2 3 1

private theorem axisPerm_0 (axis : Fin 6) : axisPerm axis 0 = axis := by fin_cases axis <;> rfl
private theorem axisPerm_inj (axis : Fin 6) : Function.Injective (axisPerm axis) := by
  intro i j h; fin_cases axis <;> fin_cases i <;> fin_cases j <;> simp_all [axisPerm, vec6]

private theorem weightedTetraF_axisPerm (axis : Fin 6) (gR : ℝ) (w : Fin 6 → ℝ → ℝ) (x : Fin 6 → ℝ)
  :
    weightedTetraF gR (fun i => w (axisPerm axis i)) (fun i => x (axisPerm axis i)) =
      weightedTetraF gR w x := by
  have hd_eq : ∀ {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ},
      a1 * a1 = b1 * b1 →
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        deltaX (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6) →
      deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        deltaX4 (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6) →
      dihY a1 a2 a3 a4 a5 a6 = dihY b1 b2 b3 b4 b5 b6 := by
    intro a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 h1 hd hd4
    unfold dihY dihXf; rw [hd, hd4, h1]
  have hv_eq : ∀ {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ},
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        deltaX (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6) →
      volY a1 a2 a3 a4 a5 a6 = volY b1 b2 b3 b4 b5 b6 := by
    intro a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 hd; unfold volY volXf; rw [hd]
  fin_cases axis
  · rfl
  · unfold weightedTetraF dihYPerm axisPerm vec6; dsimp only
    rw [hv_eq (deltaX_sym_rot _ _ _ _ _ _).symm,
        dihY_sym_26 (x 5) (x 1) (x 3) (x 2) (x 4) (x 0),
        dihY_sym_26 (x 3) (x 1) (x 5) (x 0) (x 4) (x 2)]
    ring_nf
  · unfold weightedTetraF dihYPerm axisPerm vec6; dsimp only
    rw [hv_eq (deltaX_sym_rot2 _ _ _ _ _ _).symm,
        dihY_sym_26 (x 5) (x 1) (x 3) (x 2) (x 4) (x 0),
        dihY_sym_26 (x 4) (x 2) (x 3) (x 1) (x 5) (x 0)]
    ring_nf
  · unfold weightedTetraF dihYPerm axisPerm vec6; dsimp only
    rw [hv_eq ((deltaX_sym_14_36 _ _ _ _ _ _).trans (deltaX_sym_26_35 _ _ _ _ _ _)).symm,
        dihY_sym_26 (x 2) (x 4) (x 3) (x 5) (x 1) (x 0),
        dihY_sym_25 (x 4) (x 3) (x 2) (x 1) (x 0) (x 5),
        dihY_sym_25 (x 0) (x 4) (x 5) (x 3) (x 1) (x 2),
        dihY_sym_25 (x 5) (x 3) (x 1) (x 2) (x 0) (x 4),
        dihY_sym_26 (x 1) (x 3) (x 5) (x 4) (x 0) (x 2)]
    ring_nf
  · unfold weightedTetraF dihYPerm axisPerm vec6; dsimp only
    rw [hv_eq (((deltaX_sym_14_25 _ _ _ _ _ _).trans (deltaX_sym_rot _ _ _ _ _ _)).trans
      (deltaX_sym_26_35 _ _ _ _ _ _)).symm,
        dihY_sym_26 (x 0) (x 5) (x 4) (x 3) (x 2) (x 1),
        dihY_sym_23 (x 5) (x 4) (x 0) (x 2) (x 1) (x 3),
        dihY_sym_25 (x 1) (x 5) (x 3) (x 4) (x 2) (x 0),
        dihY_sym_23 (x 3) (x 4) (x 2) (x 0) (x 1) (x 5),
        dihY_sym_26 (x 2) (x 4) (x 3) (x 5) (x 1) (x 0)]
    ring_nf
  · unfold weightedTetraF dihYPerm axisPerm vec6; dsimp only
    rw [hv_eq (((deltaX_sym_13_46 _ _ _ _ _ _).trans (deltaX_sym_14_36 _ _ _ _ _ _)).trans
      (deltaX_sym_26_35 _ _ _ _ _ _)).symm,
        dihY_sym_25 (x 0) (x 4) (x 5) (x 3) (x 1) (x 2),
        dihY_sym_23 (x 4) (x 5) (x 0) (x 1) (x 2) (x 3),
        dihY_sym_26 (x 2) (x 4) (x 3) (x 5) (x 1) (x 0),
        dihY_sym_25 (x 3) (x 5) (x 1) (x 0) (x 2) (x 4),
        dihY_sym_25 (x 1) (x 5) (x 3) (x 4) (x 2) (x 0)]
    ring_nf

private theorem lmfun_div2_hasDerivWithinAt_le {y : ℝ} (hy : y ≤ 2 * h0) :
    HasDerivWithinAt (fun t => lmfun (t / 2)) (-(1 / (h0 - 1)) / 2) (Set.Iic y) y := by
  have heq : Set.EqOn (fun t => lmfun (t / 2)) (fun t => (h0 - t / 2) / (h0 - 1)) (Set.Iic y) := by
    intro t ht
    dsimp only
    unfold lmfun
    simp only [show t / 2 ≤ h0 by linarith [Set.mem_Iic.mp ht], ↓reduceIte]
  have hd : HasDerivAt (fun t : ℝ => (h0 - t / 2) / (h0 - 1)) (-(1 / (h0 - 1)) / 2) y := by
    have h1 : HasDerivAt (fun t : ℝ => h0 - t / 2) (-(1 / 2 : ℝ)) y :=
      ((hasDerivAt_const y h0).sub ((hasDerivAt_id y).div_const 2)).congr_deriv (by ring)
    exact (h1.div_const (h0 - 1)).congr_deriv (by ring)
  exact hd.hasDerivWithinAt.congr heq (heq Set.self_mem_Iic)

private theorem betaBumpForceY_hasDerivWithinAt_axis (axis : Fin 6)
    (cfg : RestFormulaCfg) (x : Fin 6 → ℝ) :
    HasDerivWithinAt
      (fun t => if cfg.hasBump then betaBumpForceY ((Function.update x axis t) 0) 0 0
        ((Function.update x axis t) 3) 0 0 else 0)
      (if cfg.hasBump && (axis.val == 0 || axis.val == 3) then
        (x axis * (1 / 2) - 63 / 50) * (if axis.val == 0 then -(125000 / 106929 : ℝ) else (125000 /
          106929 : ℝ))
      else 0) (Set.Iic (x axis)) (x axis) := by
  cases hhb : cfg.hasBump
  · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]; exact hasDerivWithinAt_const _ _ _
  · simp only [↓reduceIte, Bool.true_and]
    fin_cases axis
    · have hfn : (fun t : ℝ => betaBumpForceY (Function.update x 0 t 0) 0 0 (Function.update x 0 t
      3) 0 0) =
          fun t => ((x 3 * (1 / 2) - 63 / 50) * (x 3 * (1 / 2) - 63 / 50) -
                    (t * (1 / 2) - 63 / 50) * (t * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ) :=
                      by
        funext t
        simp only [Function.update_self, Function.update_of_ne (by decide : (3 : Fin 6) ≠ 0)]
        unfold betaBumpForceY bump h0 hplus
        ring
      change HasDerivWithinAt (fun t => betaBumpForceY (Function.update x 0 t 0) 0 0
        (Function.update x 0 t 3) 0 0)
        ((x 0 * (1 / 2) - 63 / 50) * -(125000 / 106929 : ℝ)) (Set.Iic (x 0)) (x 0)
      rw [hfn]
      have hlin : HasDerivAt (fun t : ℝ => t * (1 / 2) - 63 / 50) (1 / 2) (x 0) :=
        (((hasDerivAt_id (x 0)).mul_const (1 / 2 : ℝ)).sub_const (63 / 50 : ℝ)).congr_deriv (by
          ring)
      exact (((hasDerivAt_const (x 0) _).sub (hlin.mul hlin)).mul_const (125000 / 106929 : ℝ)
        |>.congr_deriv (by ring)).hasDerivWithinAt
    · have hfn : (fun t : ℝ => betaBumpForceY (Function.update x 1 t 0) 0 0 (Function.update x 1 t
      3) 0 0) =
          fun _ => betaBumpForceY (x 0) 0 0 (x 3) 0 0 := by
        funext t; simp [Function.update]
      change HasDerivWithinAt (fun t => betaBumpForceY (Function.update x 1 t 0) 0 0
        (Function.update x 1 t 3) 0 0)
        0 (Set.Iic (x 1)) (x 1)
      rw [hfn]; exact hasDerivWithinAt_const _ _ _
    · have hfn : (fun t : ℝ => betaBumpForceY (Function.update x 2 t 0) 0 0 (Function.update x 2 t
      3) 0 0) =
          fun _ => betaBumpForceY (x 0) 0 0 (x 3) 0 0 := by
        funext t; simp [Function.update]
      change HasDerivWithinAt (fun t => betaBumpForceY (Function.update x 2 t 0) 0 0
        (Function.update x 2 t 3) 0 0)
        0 (Set.Iic (x 2)) (x 2)
      rw [hfn]; exact hasDerivWithinAt_const _ _ _
    · have hfn : (fun t : ℝ => betaBumpForceY (Function.update x 3 t 0) 0 0 (Function.update x 3 t
      3) 0 0) =
          fun t => ((t * (1 / 2) - 63 / 50) * (t * (1 / 2) - 63 / 50) -
                    (x 0 * (1 / 2) - 63 / 50) * (x 0 * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ)
                      := by
        funext t
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 6) ≠ 3)]
        unfold betaBumpForceY bump h0 hplus
        ring
      change HasDerivWithinAt (fun t => betaBumpForceY (Function.update x 3 t 0) 0 0
        (Function.update x 3 t 3) 0 0)
        ((x 3 * (1 / 2) - 63 / 50) * (125000 / 106929 : ℝ)) (Set.Iic (x 3)) (x 3)
      rw [hfn]
      have hlin : HasDerivAt (fun t : ℝ => t * (1 / 2) - 63 / 50) (1 / 2) (x 3) :=
        (((hasDerivAt_id (x 3)).mul_const (1 / 2 : ℝ)).sub_const (63 / 50 : ℝ)).congr_deriv (by
          ring)
      exact (((hlin.mul hlin).sub_const _).mul_const (125000 / 106929 : ℝ)
        |>.congr_deriv (by ring)).hasDerivWithinAt
    · have hfn : (fun t : ℝ => betaBumpForceY (Function.update x 4 t 0) 0 0 (Function.update x 4 t
      3) 0 0) =
          fun _ => betaBumpForceY (x 0) 0 0 (x 3) 0 0 := by
        funext t; simp [Function.update]
      change HasDerivWithinAt (fun t => betaBumpForceY (Function.update x 4 t 0) 0 0
        (Function.update x 4 t 3) 0 0)
        0 (Set.Iic (x 4)) (x 4)
      rw [hfn]; exact hasDerivWithinAt_const _ _ _
    · have hfn : (fun t : ℝ => betaBumpForceY (Function.update x 5 t 0) 0 0 (Function.update x 5 t
      3) 0 0) =
          fun _ => betaBumpForceY (x 0) 0 0 (x 3) 0 0 := by
        funext t; simp [Function.update]
      change HasDerivWithinAt (fun t => betaBumpForceY (Function.update x 5 t 0) 0 0
        (Function.update x 5 t 3) 0 0)
        0 (Set.Iic (x 5)) (x 5)
      rw [hfn]; exact hasDerivWithinAt_const _ _ _

/-- **Universal 6-Axis Left Derivative of `restGamma4F`**:
Works for EVERY `axis : Fin 6`, arbitrary `cfg : RestFormulaCfg`, and BOTH `lmMask axis = true`
(even AT the boundary `x axis = 2 * h0`!) and `lmMask axis = false` (for `2 * h0 < x axis`)! -/
theorem restGamma4F_hasDerivWithinAt_axis (axis : Fin 6) (cfg : RestFormulaCfg) (x : Fin 6 → ℝ)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (hgt : cfg.lmMask axis = false → 2 * h0 < x axis) :
    HasDerivWithinAt (fun t => restGamma4F cfg (Function.update x axis t))
      (restDerivTarget axis cfg x / Real.sqrt (deltaXY x))
      (Set.Iic (x axis)) (x axis) := by
  set gR : ℝ := (qrToQ cfg.gQ : ℝ)
  let w : Fin 6 → ℝ → ℝ := fun k t =>
    -gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2))
    + (if k = 0 then (qrToQ cfg.cB : ℝ) else 0)
  have hsplit : (fun t => restGamma4F cfg (Function.update x axis t)) =
      fun t =>
        weightedTetraF gR w (Function.update x axis t)
        + (if cfg.hasBump then betaBumpForceY ((Function.update x axis t) 0) 0 0 ((Function.update x
          axis t) 3) 0 0 else 0)
        + (qrToQ cfg.cC : ℝ) := by
    funext t; unfold restGamma4F weightedTetraF w betaBumpForceY
    rw [gamma4fgcy_eq_sum]; unfold dihYPerm
    simp only [show (1 : Fin 6) ≠ 0 by decide,
      show (2 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 0 by decide,
      show (4 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 0 by decide, ↓reduceIte, add_zero]
    ring
  rw [hsplit]
  -- Derivative of `w axis` at `x axis` within `Iic (x axis)`:
  have hdw_ax : HasDerivWithinAt (w axis)
      (if cfg.lmMask axis then gchi1R * (-gR) else 0) (Set.Iic (x axis)) (x axis) := by
    cases hma : cfg.lmMask axis
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlm0 : HasDerivAt (fun t => lmfun (t / 2)) 0 (x axis) := by
        simpa using g4d_hasDerivAt_lmfun_div2 (x := x axis)
          (g4d_lmfun_hasDerivAt_of_gt (x := x axis / 2) (by linarith [hgt hma]))
      have hw : HasDerivAt (w axis) 0 (x axis) := by
        have h1 := ((((hasDerivAt_const (x axis) (4 * mm1 / Real.pi)).sub
          (hlm0.const_mul (8 * mm2 / Real.pi))).const_mul (-gR)).add_const
          (if axis = 0 then (qrToQ cfg.cB : ℝ) else 0))
        exact h1.congr_deriv (by ring)
      exact hw.hasDerivWithinAt
    · simp only [↓reduceIte]
      have hle : x axis ≤ 2 * h0 := by simpa [hma] using hlm axis
      have hlm1 := lmfun_div2_hasDerivWithinAt_le hle
      have hw : HasDerivWithinAt (w axis) (gchi1R * (-gR)) (Set.Iic (x axis)) (x axis) := by
        have h1 := ((((hasDerivWithinAt_const (x axis) (Set.Iic (x axis)) (4 * mm1 / Real.pi)).sub
          (hlm1.const_mul (8 * mm2 / Real.pi))).const_mul (-gR)).add_const
          (if axis = 0 then (qrToQ cfg.cB : ℝ) else 0))
        refine h1.congr_deriv ?_
        unfold gchi1R h0; ring
      exact hw
  -- Permute `weightedTetraF` via `axisPerm axis` to reduce to axis 0!
  set xp : Fin 6 → ℝ := fun i => x (axisPerm axis i)
  have hupd_eq : ∀ t, (fun i => Function.update x axis t (axisPerm axis i)) = Function.update xp 0 t
    := by
    intro t; funext i
    by_cases hi : i = 0
    · subst hi; simp [Function.update, axisPerm_0]
    · have hne : axisPerm axis i ≠ axis := by
        intro heq; exact hi (axisPerm_inj axis (heq.trans (axisPerm_0 axis).symm))
      simp [Function.update, hi, hne, xp]
  have hwt_eq : (fun t => weightedTetraF gR w (Function.update x axis t)) =
      fun t => weightedTetraF gR (fun i => w (axisPerm axis i)) (Function.update xp 0 t) := by
    funext t; rw [← weightedTetraF_axisPerm axis gR w (Function.update x axis t), hupd_eq]
  have hxp0 : xp 0 = x axis := by simp [xp, axisPerm_0]
  have hxp_pos : ∀ i : Fin 6, 0 < xp i := fun i => hpos (axisPerm axis i)
  have hxp_del : deltaXY xp = deltaXY x := by
    have hdel : deltaXY (fun i => x (axisPerm axis i)) = deltaXY x := by
      fin_cases axis
      · rfl
      · exact (deltaX_sym_rot _ _ _ _ _ _).symm
      · exact (deltaX_sym_rot2 _ _ _ _ _ _).symm
      · exact ((deltaX_sym_14_36 _ _ _ _ _ _).trans (deltaX_sym_26_35 _ _ _ _ _ _)).symm
      · exact (((deltaX_sym_14_25 _ _ _ _ _ _).trans (deltaX_sym_rot _ _ _ _ _ _)).trans
        (deltaX_sym_26_35 _ _ _ _ _ _)).symm
      · exact (((deltaX_sym_13_46 _ _ _ _ _ _).trans (deltaX_sym_14_36 _ _ _ _ _ _)).trans
        (deltaX_sym_26_35 _ _ _ _ _ _)).symm
    exact hdel
  have hwt_d := weightedTetraF_hasDerivWithinAt_0 gR (fun i => w (axisPerm axis i))
    (if cfg.lmMask axis then gchi1R * (-gR) else 0) xp hxp_pos (by rwa [hxp_del])
    (by rwa [hxp0, axisPerm_0])
  rw [hxp0, ← hwt_eq] at hwt_d
  -- Bump term derivative:
  have hbmp_d := betaBumpForceY_hasDerivWithinAt_axis axis cfg x
  have htot := (hwt_d.add hbmp_d).add_const (qrToQ cfg.cC : ℝ)
  refine htot.congr_deriv ?_
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hwc : ∀ k : Fin 6, w k (x k) = restDerivCoef cfg k x := fun k => (restDerivCoef_eq_lm cfg x k
    (hlm k)).symm
  have hd0p : dihYPerm 0 xp = dihYPerm axis.val x := by
    fin_cases axis <;> (unfold dihYPerm xp axisPerm vec6; rfl)
  rw [hxp_del, hd0p]
  have hu_s : ∀ a b c : ℝ, upsX a c b = upsX a b c := fun a b c => by unfold upsX; ring
  have hdx_ax : ∀ (a k : Fin 6), dXPartY k.val (fun i => x (axisPerm a i)) = dXPartY (axisPerm a
    k).val x := by
    intro a k
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 by fin_cases a <;> simp) with rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by fin_cases k <;> simp) with rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    (simp only [axisPerm, vec6, Fin.val_zero, show (1 : Fin 6).val = 1 from rfl, show (2 : Fin
        6).val = 2 from rfl,
       show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val =
         5 from rfl,
       dXPartY, deltaX4, deltaX5, g4dDX1, g4dDX2, g4dDX3, g4dDX6]
     first | done | ring)
  have hdx0 := hdx_ax axis 0; have hdx1 := hdx_ax axis 1; have hdx2 := hdx_ax axis 2
  have hdx4 := hdx_ax axis 4; have hdx5 := hdx_ax axis 5
  have hax_cases : axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 ∨ axis = 4 ∨ axis = 5 := by
    fin_cases axis <;> simp
  rcases hax_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> (
    dsimp only [axisPerm, vec6] at hdx0 hdx1 hdx2 hdx4 hdx5
    simp only [Fin.val_zero, show (1 : Fin 6).val = 1 from rfl, show (2 : Fin 6).val = 2 from rfl,
      show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl] at hdx0 hdx1 hdx2 hdx4 hdx5
    unfold weightedAlg0 restDerivTarget schlafliAxisTable
    simp only [xp, axisPerm, vec6, gR, Fin.val_zero,
      show (1 : Fin 6).val = 1 from rfl, show (2 : Fin 6).val = 2 from rfl,
      show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl,
      show fin6Of 0 = 0 from rfl, show fin6Of 1 = 1 from rfl, show fin6Of 2 = 2 from rfl,
      show fin6Of 3 = 3 from rfl, show fin6Of 4 = 4 from rfl, show fin6Of 5 = 5 from rfl]
    simp only [hdx0, hdx1, hdx2, hdx4, hdx5, hwc,
      show upsX (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) = upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) from
        hu_s _ _ _,
      show upsX (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = upsX (x 4 * x 4) (x 3 * x 3) (x 5 * x 5) from
        hu_s _ _ _,
      show upsX (x 5 * x 5) (x 4 * x 4) (x 3 * x 3) = upsX (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) from
        hu_s _ _ _]
    rw [add_div, add_div, add_div]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· / _) (by ring)) ?_) ?_
    · cases cfg.lmMask _
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_div]
      · simp only [↓reduceIte]; field_simp [hsD_ne]
    · cases cfg.hasBump
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_div]
      · simp only [Bool.true_and, Bool.false_or, Bool.true_or, beq_self_eq_true, ↓reduceIte,
          show ((1 : Nat) == 0) = false from rfl, show ((2 : Nat) == 0) = false from rfl,
          show ((3 : Nat) == 0) = false from rfl, show ((4 : Nat) == 0) = false from rfl,
          show ((5 : Nat) == 0) = false from rfl, show ((0 : Nat) == 3) = false from rfl,
          show ((1 : Nat) == 3) = false from rfl, show ((2 : Nat) == 3) = false from rfl,
          show ((4 : Nat) == 3) = false from rfl, show ((5 : Nat) == 3) = false from rfl,
          Bool.false_eq_true, zero_div, mul_div_cancel_left₀ _ hsD_ne])

/-! ## 4. Left-Derivative Multi-Variable Guarded Downward-Fermat Positivity -/

private theorem hasDerivWithinAt_nonpos_of_isMinOn_Icc {g : ℝ → ℝ} {a z d : ℝ}
    (haz : a < z) (hmin : ∀ t, a ≤ t → t ≤ z → g z ≤ g t)
    (hderiv : HasDerivWithinAt g d (Set.Iic z) z) : d ≤ 0 := by
  have htend : Filter.Tendsto (fun t => (t - z)⁻¹ * (g t - g z)) (nhdsWithin z (Set.Iio z)) (nhds d)
    := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
    have hsub : Set.Iio z ⊆ Set.Iic z \ {z} := fun t ht =>
      ⟨Set.mem_Iic.mpr (le_of_lt (Set.mem_Iio.mp ht)), ne_of_lt (Set.mem_Iio.mp ht)⟩
    exact (h1.mono_left (nhdsWithin_mono z hsub)).congr (fun t => by simp [slope_def_field,
      div_eq_inv_mul])
  have hev : ∀ᶠ t in nhdsWithin z (Set.Iio z), (t - z)⁻¹ * (g t - g z) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT haz] with t ht
    have hge : g z ≤ g t := hmin t (le_of_lt ht.1) (le_of_lt ht.2)
    have hneg : (t - z)⁻¹ < 0 := inv_lt_zero.mpr (by linarith [ht.2])
    nlinarith
  exact le_of_tendsto htend hev

/-- **Multi-Variable Guarded Downward-Fermat Positivity (Left-Derivative Form)**:
Handles `y_k = 2 * h0` boundary cleanly AND supplies `∀ k ∈ S, a k < y k` inside `hbulk`! -/
theorem pos_of_downward_fermat_left
    {F : (Fin 6 → ℝ) → ℝ} {G : (Fin 6 → ℝ) → Prop}
    {a b : Fin 6 → ℝ} {S : Finset (Fin 6)}
    (hF_cont : ContinuousOn F (Set.pi Set.univ fun i => Set.Icc (a i) (b i)))
    (hG_down : ∀ y z, (∀ i, a i ≤ z i ∧ z i ≤ y i) → (∀ i, y i ≤ b i) →
      (∀ i, i ∉ S → z i = y i) → G z → G y)
    (hfaces : ∀ k ∈ S, ∀ y, (∀ i, a i ≤ y i ∧ y i ≤ b i) → y k = a k → 0 < F y ∨ G y)
    (hbulk : ∀ y, (∀ i, a i ≤ y i ∧ y i ≤ b i) → (∀ k ∈ S, a k < y k) →
      0 < F y ∨ G y ∨ ∃ k ∈ S, ∃ d : ℝ,
        HasDerivWithinAt (fun t => F (Function.update y k t)) d (Set.Iic (y k)) (y k) ∧ 0 < d) :
    ∀ y, (∀ i, a i ≤ y i ∧ y i ≤ b i) → 0 < F y ∨ G y := by
  intro y hy
  by_cases hGy : G y
  · exact Or.inr hGy
  · left
    let K : Set (Fin 6 → ℝ) := Set.pi Set.univ fun i => Set.Icc (if i ∈ S then a i else y i) (y i)
    have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hyK : y ∈ K := by
      intro i _; dsimp only; split_ifs <;> exact ⟨by linarith [(hy i).1], le_rfl⟩
    have hK_sub : K ⊆ Set.pi Set.univ fun i => Set.Icc (a i) (b i) := by
      intro z hz i _
      have hzi := hz i (Set.mem_univ i); dsimp only at hzi
      split_ifs at hzi
      · exact ⟨hzi.1, le_trans hzi.2 (hy i).2⟩
      · exact ⟨by linarith [(hy i).1, hzi.1], le_trans hzi.2 (hy i).2⟩
    obtain ⟨z, hzK, hzMin⟩ := hK_comp.exists_isMinOn ⟨y, hyK⟩ (hF_cont.mono hK_sub)
    have hz_ab : ∀ i, a i ≤ z i ∧ z i ≤ b i := fun i => hK_sub hzK i (Set.mem_univ i)
    have hz_le_y : ∀ i, a i ≤ z i ∧ z i ≤ y i := fun i => ⟨(hz_ab i).1, (hzK i (Set.mem_univ i)).2⟩
    have hz_fix : ∀ i, i ∉ S → z i = y i := fun i hi => by
      have hzi := hzK i (Set.mem_univ i); simp only [hi, ↓reduceIte] at hzi; exact le_antisymm hzi.2
        hzi.1
    have hGz : ¬ G z := fun h => hGy (hG_down y z hz_le_y (fun i => (hy i).2) hz_fix h)
    have hFz_le : F z ≤ F y := hzMin hyK
    by_cases hface : ∃ k ∈ S, z k = a k
    · obtain ⟨k, hkS, hzk⟩ := hface
      rcases hfaces k hkS z hz_ab hzk with hpos | hG
      · linarith
      · exact absurd hG hGz
    · push Not at hface
      have hgtS : ∀ k ∈ S, a k < z k := fun k hk => lt_of_le_of_ne (hz_ab k).1 (Ne.symm (hface k
        hk))
      rcases hbulk z hz_ab hgtS with hpos | hG | ⟨k, hkS, d, hderiv, hd_pos⟩
      · linarith
      · exact absurd hG hGz
      · have hmin_k : ∀ t, a k ≤ t → t ≤ z k → F (Function.update z k (z k)) ≤ F (Function.update z
        k t) := by
          intro t hat htz
          simp only [Function.update_eq_self]
          refine hzMin ?_
          intro i _; dsimp only
          by_cases hik : i = k
          · subst hik; simp only [Function.update_self, hkS, ↓reduceIte]
            exact ⟨hat, le_trans htz (hz_le_y i).2⟩
          · simp only [Function.update_of_ne hik]; exact hzK i (Set.mem_univ i)
        have hd_nonpos := hasDerivWithinAt_nonpos_of_isMinOn_Icc (hgtS k hkS) hmin_k hderiv
        linarith

/-! ## 5. `V4` and `S4` Tetrahedral Symmetries -/

/-- `S4` involution `(3, 1, 5, 0, 4, 2)` swapping `y1 ↔ y4` and `y3 ↔ y6` (fixes `y2, y5`). -/
def s4Swap14 (x : Fin 6 → ℝ) : Fin 6 → ℝ := vec6 (x 3) (x 1) (x 5) (x 0) (x 4) (x 2)

/-- `S4` involution `(3, 4, 2, 0, 1, 5)` swapping `y1 ↔ y4` and `y2 ↔ y5` (fixes `y3, y6`). -/
def s4Swap14b (x : Fin 6 → ℝ) : Fin 6 → ℝ := vec6 (x 3) (x 4) (x 2) (x 0) (x 1) (x 5)

/-- `S4` involution `(2, 1, 0, 5, 4, 3)` swapping `y1 ↔ y3` and `y4 ↔ y6` (fixes `y2, y5`). -/
def s4Swap13 (x : Fin 6 → ℝ) : Fin 6 → ℝ := vec6 (x 2) (x 1) (x 0) (x 5) (x 4) (x 3)

private theorem dihY_sym_eq {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ}
    (h1 : a1 * a1 = b1 * b1)
    (hd : deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
          deltaX (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6))
    (hd4 : deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
           deltaX4 (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6)) :
    dihY a1 a2 a3 a4 a5 a6 = dihY b1 b2 b3 b4 b5 b6 := by
  unfold dihY dihXf; rw [hd, hd4, h1]

theorem deltaX_s4Swap14 (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX deltaX y4 y2 y6 y1 y5 y3 = yOfX deltaX y1 y2 y3 y4 y5 y6 :=
  (deltaX_sym_14_36 _ _ _ _ _ _).symm

theorem rad2X_s4Swap14 (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX rad2X y4 y2 y6 y1 y5 y3 = yOfX rad2X y1 y2 y3 y4 y5 y6 := by
  unfold yOfX rad2X
  rw [(deltaX_sym_14_36 _ _ _ _ _ _).symm, (rhoX_sym_14_36 _ _ _ _ _ _).symm]

theorem gamma4fgcy_s4Swap14 (y1 y2 y3 y4 y5 y6 : ℝ) :
    gamma4fgcy y4 y2 y6 y1 y5 y3 lmfun = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  rw [gamma4fgcy_eq_sum6, gamma4fgcy_eq_sum6]
  unfold volY volXf
  rw [(deltaX_sym_14_36 _ _ _ _ _ _).symm,
      dihY_sym_26 y4 y2 y6 y1 y5 y3,
      dihY_sym_25 y2 y6 y4 y5 y3 y1,
      dihY_sym_25 y6 y4 y2 y3 y1 y5,
      dihY_sym_26 y1 y6 y5 y4 y3 y2,
      dihY_sym_25 y5 y4 y3 y2 y1 y6,
      dihY_sym_25 y3 y4 y5 y6 y1 y2]
  ring

theorem betaBumpForceY_s4Swap14 (y1 y2 y3 y4 y5 y6 : ℝ) :
    betaBumpForceY y4 y2 y6 y1 y5 y3 = -betaBumpForceY y1 y2 y3 y4 y5 y6 := by
  unfold betaBumpForceY; ring

theorem rad2X_s4Swap14b (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX rad2X y4 y5 y3 y1 y2 y6 = yOfX rad2X y1 y2 y3 y4 y5 y6 := by
  unfold yOfX rad2X
  rw [(deltaX_sym_14_25 _ _ _ _ _ _).symm, (rhoX_sym_14_25 _ _ _ _ _ _).symm]

theorem gamma4fgcy_s4Swap14b (y1 y2 y3 y4 y5 y6 : ℝ) :
    gamma4fgcy y4 y5 y3 y1 y2 y6 lmfun = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  rw [gamma4fgcy_eq_sum6, gamma4fgcy_eq_sum6]
  unfold volY volXf
  rw [(deltaX_sym_14_25 _ _ _ _ _ _).symm,
      dihY_sym_23 y4 y5 y3 y1 y2 y6,
      dihY_sym_26 y5 y3 y4 y2 y6 y1,
      dihY_sym_25 y3 y4 y5 y6 y1 y2,
      dihY_sym_23 y1 y3 y2 y4 y6 y5,
      dihY_sym_26 y2 y4 y6 y5 y1 y3,
      dihY_sym_25 y6 y4 y2 y3 y1 y5]
  ring

theorem rad2X_s4Swap13 (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX rad2X y3 y2 y1 y6 y5 y4 = yOfX rad2X y1 y2 y3 y4 y5 y6 := by
  unfold yOfX rad2X
  rw [(deltaX_sym_13_46 _ _ _ _ _ _).symm, (rhoX_sym_13_46 _ _ _ _ _ _).symm]

theorem gamma4fgcy_s4Swap13 (y1 y2 y3 y4 y5 y6 : ℝ) :
    gamma4fgcy y3 y2 y1 y6 y5 y4 lmfun = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  rw [gamma4fgcy_eq_sum6, gamma4fgcy_eq_sum6]
  unfold volY volXf
  rw [(deltaX_sym_13_46 _ _ _ _ _ _).symm,
      dihY_sym_23 y3 y2 y1 y6 y5 y4,
      dihY_sym_23 y2 y1 y3 y5 y4 y6,
      dihY_sym_23 y1 y3 y2 y4 y6 y5,
      dihY_sym_26 y5 y3 y4 y2 y6 y1]
  ring

/-- `V4` invariance of `deltaX`, `rhoX`, `rad2X`, `dihY`, `gamma4fgcy`, `betaBumpForceY`,
`restGamma4F`. -/
theorem v4_perm_invariants (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (x : Fin 6 → ℝ) :
    yOfX deltaX (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3) (permAct p x 4)
      (permAct p x 5) =
      yOfX deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
    yOfX rad2X (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3) (permAct p x 4)
      (permAct p x 5) =
      yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
    dihY (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3) (permAct p x 4) (permAct p
      x 5) =
      dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
    gamma4fgcy (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3) (permAct p x 4)
      (permAct p x 5) lmfun =
      gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun ∧
    betaBumpForceY (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3) (permAct p x 4)
      (permAct p x 5) =
      betaBumpForceY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  rcases hp with rfl | rfl | rfl
  · refine ⟨(deltaX_sym_23 _ _ _ _ _ _).symm,
            by unfold yOfX rad2X permAct cOxIdx1 vec6; dsimp only; rw [(deltaX_sym_23 _ _ _ _ _
              _).symm, (rhoX_sym_23 _ _ _ _ _ _).symm],
            dihY_sym_23 _ _ _ _ _ _, ?_, rfl⟩
    unfold permAct cOxIdx1 vec6; dsimp only
    rw [gamma4fgcy_eq_sum6, gamma4fgcy_eq_sum6]
    unfold volY volXf
    rw [(deltaX_sym_23 _ _ _ _ _ _).symm,
        dihY_sym_23 (x 0) (x 2) (x 1) (x 3) (x 5) (x 4),
        dihY_sym_23 (x 2) (x 1) (x 0) (x 5) (x 4) (x 3),
        dihY_sym_23 (x 1) (x 0) (x 2) (x 4) (x 3) (x 5),
        dihY_sym_26 (x 3) (x 1) (x 5) (x 0) (x 4) (x 2)]
    ring
  · refine ⟨(deltaX_sym_25_36 _ _ _ _ _ _).symm,
            by unfold yOfX rad2X permAct cOxIdx2 vec6; dsimp only; rw [(deltaX_sym_25_36 _ _ _ _ _
              _).symm, (rhoX_sym_25_36 _ _ _ _ _ _).symm],
            dihY_sym_25 _ _ _ _ _ _, ?_, rfl⟩
    unfold permAct cOxIdx2 vec6; dsimp only
    rw [gamma4fgcy_eq_sum6, gamma4fgcy_eq_sum6]
    unfold volY volXf
    rw [(deltaX_sym_25_36 _ _ _ _ _ _).symm,
        dihY_sym_25 (x 0) (x 4) (x 5) (x 3) (x 1) (x 2),
        dihY_sym_23 (x 4) (x 5) (x 0) (x 1) (x 2) (x 3),
        dihY_sym_25 (x 3) (x 5) (x 1) (x 0) (x 2) (x 4),
        dihY_sym_23 (x 1) (x 0) (x 2) (x 4) (x 3) (x 5)]
    ring
  · refine ⟨(deltaX_sym_26_35 _ _ _ _ _ _).symm,
            by unfold yOfX rad2X permAct cOxIdx3 vec6; dsimp only; rw [(deltaX_sym_26_35 _ _ _ _ _
              _).symm, (rhoX_sym_26_35 _ _ _ _ _ _).symm],
            dihY_sym_26 _ _ _ _ _ _, ?_, rfl⟩
    unfold permAct cOxIdx3 vec6; dsimp only
    rw [gamma4fgcy_eq_sum6, gamma4fgcy_eq_sum6]
    unfold volY volXf
    rw [(deltaX_sym_26_35 _ _ _ _ _ _).symm,
        dihY_sym_26 (x 0) (x 5) (x 4) (x 3) (x 2) (x 1),
        (dihY_sym_26 (x 5) (x 4) (x 0) (x 2) (x 1) (x 3)).trans (dihY_sym_25 (x 5) (x 0) (x 4) (x 2)
            (x 3) (x 1)).symm,
        dihY_sym_23 (x 3) (x 4) (x 2) (x 0) (x 1) (x 5),
        dihY_sym_23 (x 1) (x 0) (x 2) (x 4) (x 3) (x 5)]
    ring

theorem restGamma4F_perm_V4 (cfg : RestFormulaCfg) (p : Fin 6 → Fin 6)
    (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) (x : Fin 6 → ℝ) :
    restGamma4F cfg (permAct p x) = restGamma4F cfg x := by
  have ⟨_, _, hd, hg, hb⟩ := v4_perm_invariants p hp x
  unfold restGamma4F; rw [hd, hg, hb]

theorem restCornerDom_perm_V4 (p : Fin 6 → Fin 6)
    (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) {x : Fin 6 → ℝ}
    (hdom : RestCornerDom x) : RestCornerDom (permAct p x) := by
  have h0 : permAct p x 0 = x 0 := by rcases hp with rfl | rfl | rfl <;> rfl
  have hdel := (v4_perm_invariants p hp x).1
  exact ⟨by rw [h0]; exact hdom.1, by rw [h0]; exact hdom.2.1,
         fun i => hdom.2.2.1 (p i), by rw [hdel]; exact hdom.2.2.2⟩

theorem restCornerDom_symInv_all (symGrp : SymGroupKind) :
    SymInvariant symGrp RestCornerDom := by
  have hinv1 : ∀ x : Fin 6 → ℝ, permAct cOxIdx1 (permAct cOxIdx1 x) = x := fun x => by
    funext i
    fin_cases i <;> rfl
  have hinv2 : ∀ x : Fin 6 → ℝ, permAct cOxIdx2 (permAct cOxIdx2 x) = x := fun x => by
    funext i
    fin_cases i <;> rfl
  have hinv3 : ∀ x : Fin 6 → ℝ, permAct cOxIdx3 (permAct cOxIdx3 x) = x := fun x => by
    funext i
    fin_cases i <;> rfl
  cases symGrp with
  | id => trivial
  | v4 =>
    exact ⟨fun x h => by rw [← hinv1 x]; exact restCornerDom_perm_V4 cOxIdx1 (Or.inl rfl) h,
      fun x h => by rw [← hinv2 x]; exact restCornerDom_perm_V4 cOxIdx2 (Or.inr (Or.inl rfl)) h,
      fun x h => by rw [← hinv3 x]; exact restCornerDom_perm_V4 cOxIdx3 (Or.inr (Or.inr rfl)) h⟩
  | z2_12_45 =>
    exact fun x h => by
      rw [← hinv1 x]
      exact restCornerDom_perm_V4 cOxIdx1 (Or.inl rfl) h
  | z2_14_25 =>
    exact fun x h => by
      rw [← hinv2 x]
      exact restCornerDom_perm_V4 cOxIdx2 (Or.inr (Or.inl rfl)) h
  | z2_15_24 =>
    exact fun x h => by
      rw [← hinv3 x]
      exact restCornerDom_perm_V4 cOxIdx3 (Or.inr (Or.inr rfl)) h

private theorem restDerivCoef_perm_V4 (cfg : RestFormulaCfg) (p : Fin 6 → Fin 6)
    (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (hlm : ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i)
    (k : Fin 6) (x : Fin 6 → ℝ) :
    restDerivCoef cfg k (permAct p x) = restDerivCoef cfg (p k) x := by
  have hp0 : (k = 0) ↔ (p k = 0) := by
    rcases hp with rfl | rfl | rfl <;> fin_cases k <;> decide
  unfold restDerivCoef permAct
  rw [← hlm k]
  by_cases hk : k = 0
  · subst hk; simp only [hp0.mp rfl, ↓reduceIte]
  · have hpk : p k ≠ 0 := fun h => hk (hp0.mpr h); simp only [hk, hpk, ↓reduceIte]

private theorem dXPartY_perm_V4 (p : Fin 6 → Fin 6)
    (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) (k : Fin 6) (x : Fin 6 → ℝ) :
    dXPartY k.val (permAct p x) = dXPartY (p k).val x := by
  rcases hp with rfl | rfl | rfl <;>
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by fin_cases k <;> simp) with rfl | rfl
    | rfl | rfl | rfl | rfl <;>
  (simp only [permAct, cOxIdx1, cOxIdx2, cOxIdx3, vec6, Fin.val_zero, show (1 : Fin 6).val = 1 from
      rfl,
     show (2 : Fin 6).val = 2 from rfl, show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4
       from rfl,
     show (5 : Fin 6).val = 5 from rfl, dXPartY, deltaX4, deltaX5, g4dDX1, g4dDX2, g4dDX3, g4dDX6];
       ring)

private theorem dihYPerm_perm_V4 (p : Fin 6 → Fin 6)
    (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) (k : Fin 6) (x : Fin 6 → ℝ) :
    dihYPerm k.val (permAct p x) = dihYPerm (p k).val x := by
  rcases hp with rfl | rfl | rfl
  · match k with
    | 0 => exact dihY_sym_23 _ _ _ _ _ _
    | 1 => exact dihY_sym_23 _ _ _ _ _ _
    | 2 => exact dihY_sym_23 _ _ _ _ _ _
    | 3 => exact dihY_sym_26 _ _ _ _ _ _
    | 4 => rfl
    | 5 => rfl
  · match k with
    | 0 => exact dihY_sym_25 _ _ _ _ _ _
    | 1 => exact dihY_sym_23 _ _ _ _ _ _
    | 2 => rfl
    | 3 => exact dihY_sym_25 _ _ _ _ _ _
    | 4 => exact dihY_sym_23 _ _ _ _ _ _
    | 5 => rfl
  · match k with
    | 0 => exact dihY_sym_26 _ _ _ _ _ _
    | 1 => exact (dihY_sym_26 _ _ _ _ _ _).trans (dihY_sym_25 _ _ _ _ _ _).symm
    | 2 => rfl
    | 3 => exact dihY_sym_23 _ _ _ _ _ _
    | 4 => rfl
    | 5 => exact dihY_sym_23 _ _ _ _ _ _

/-- **Universal 6-Axis `V4` Equivariance of `restDerivTarget`**:
For EVERY `p ∈ {cOxIdx1, cOxIdx2, cOxIdx3}` and EVERY `axis : Fin 6`,
`restDerivTarget axis cfg (permAct p x) = restDerivTarget (p axis) cfg x`! -/
theorem restDerivTarget_perm_V4_all (axis : Fin 6) (cfg : RestFormulaCfg)
    (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (hlm : ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i)
    (x : Fin 6 → ℝ) :
    restDerivTarget axis cfg (permAct p x) = restDerivTarget (p axis) cfg x := by
  have hc : ∀ k : Fin 6, restDerivCoef cfg k (permAct p x) = restDerivCoef cfg (p k) x :=
    fun k => restDerivCoef_perm_V4 cfg p hp hlm k x
  have hdx : ∀ k : Fin 6, dXPartY k.val (permAct p x) = dXPartY (p k).val x :=
    fun k => dXPartY_perm_V4 p hp k x
  have hdih : ∀ k : Fin 6, dihYPerm k.val (permAct p x) = dihYPerm (p k).val x :=
    fun k => dihYPerm_perm_V4 p hp k x
  have hdel : deltaXY (permAct p x) = deltaXY x := (v4_perm_invariants p hp x).1
  have hus : ∀ a b c : ℝ, upsX a c b = upsX a b c := fun a b c => by unfold upsX; ring
  have hlm_ax : cfg.lmMask (p axis) = cfg.lmMask axis := hlm axis
  have hax_cases : axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 ∨ axis = 4 ∨ axis = 5 := by
    fin_cases axis <;> simp
  rcases hp with rfl | rfl | rfl <;> rcases hax_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> (
    have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
    have hc3 := hc 3; have hc4 := hc 4; have hc5 := hc 5
    have hdx0 := hdx 0; have hdx1 := hdx 1; have hdx2 := hdx 2
    have hdx3 := hdx 3; have hdx4 := hdx 4; have hdx5 := hdx 5
    have hdih0 := hdih 0; have hdih1 := hdih 1; have hdih2 := hdih 2
    have hdih3 := hdih 3; have hdih4 := hdih 4; have hdih5 := hdih 5
    dsimp only [cOxIdx1, cOxIdx2, cOxIdx3, vec6] at hc0 hc1 hc2 hc3 hc4 hc5
    dsimp only [cOxIdx1, cOxIdx2, cOxIdx3, vec6] at hdx0 hdx1 hdx2 hdx3 hdx4 hdx5
    dsimp only [cOxIdx1, cOxIdx2, cOxIdx3, vec6] at hdih0 hdih1 hdih2 hdih3 hdih4 hdih5 hlm_ax hdel
    simp only [Fin.val_zero, show (1 : Fin 6).val = 1 from rfl, show (2 : Fin 6).val = 2 from rfl,
      show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl] at hdx0 hdx1 hdx2 hdx3 hdx4 hdx5
    simp only [Fin.val_zero, show (1 : Fin 6).val = 1 from rfl, show (2 : Fin 6).val = 2 from rfl,
      show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl] at hdih0 hdih1 hdih2 hdih3 hdih4 hdih5
    unfold restDerivTarget schlafliAxisTable
    simp only [cOxIdx1, cOxIdx2, cOxIdx3, vec6, Fin.val_zero,
      show (1 : Fin 6).val = 1 from rfl, show (2 : Fin 6).val = 2 from rfl,
      show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl,
      show fin6Of 0 = 0 from rfl, show fin6Of 1 = 1 from rfl, show fin6Of 2 = 2 from rfl,
      show fin6Of 3 = 3 from rfl, show fin6Of 4 = 4 from rfl, show fin6Of 5 = 5 from rfl]
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, hdx0, hdx1, hdx2, hdx3, hdx4, hdx5,
      hdih0, hdih1, hdih2, hdih3, hdih4, hdih5, hdel, hlm_ax, permAct, vec6,
      show ((0 : Nat) == 0) = true from rfl, show ((3 : Nat) == 3) = true from rfl,
      show ((1 : Nat) == 0) = false from rfl, show ((2 : Nat) == 0) = false from rfl,
      show ((3 : Nat) == 0) = false from rfl, show ((4 : Nat) == 0) = false from rfl,
      show ((5 : Nat) == 0) = false from rfl, show ((0 : Nat) == 3) = false from rfl,
      show ((1 : Nat) == 3) = false from rfl, show ((2 : Nat) == 3) = false from rfl,
      show ((4 : Nat) == 3) = false from rfl, show ((5 : Nat) == 3) = false from rfl,
      Bool.or_false, Bool.or_true,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
      show upsX (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) = upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) from
        hus _ _ _,
      show upsX (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) from
        hus _ _ _,
      show upsX (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) = upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) from
        hus _ _ _,
      show upsX (x 3 * x 3) (x 5 * x 5) (x 4 * x 4) = upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) from
        hus _ _ _,
      show upsX (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) from
        hus _ _ _,
      show upsX (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) = upsX (x 2 * x 2) (x 1 * x 1) (x 3 * x 3) from
        hus _ _ _,
      show upsX (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = upsX (x 4 * x 4) (x 3 * x 3) (x 5 * x 5) from
        hus _ _ _,
      show upsX (x 5 * x 5) (x 4 * x 4) (x 3 * x 3) = upsX (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) from
        hus _ _ _]
    first | done | (congr 1; first | done | (congr 1; first | done | ring)))

theorem restDerivTarget_perm_z2_12_45 (axis : Fin 6) (hax : axis = 0 ∨ axis = 3)
    (cfg : RestFormulaCfg)
    (hlm : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 4 = cfg.lmMask 5)
    (x : Fin 6 → ℝ) :
    restDerivTarget axis cfg (permAct cOxIdx1 x) = restDerivTarget axis cfg x := by
  have h1 : ∀ i : Fin 6, cfg.lmMask (cOxIdx1 i) = cfg.lmMask i := by
    intro i; fin_cases i <;> simp [cOxIdx1, vec6, hlm.1, hlm.2]
  have h := restDerivTarget_perm_V4_all axis cfg cOxIdx1 (Or.inl rfl) h1 x
  rcases hax with rfl | rfl <;> exact h

theorem restDerivTarget_perm_V4 (axis : Fin 6) (hax : axis = 0 ∨ axis = 3)
    (cfg : RestFormulaCfg)
    (hlm : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask 5)
    (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (x : Fin 6 → ℝ) :
    restDerivTarget axis cfg (permAct p x) = restDerivTarget axis cfg x := by
  have h2 : cfg.lmMask 2 = cfg.lmMask 1 := hlm.1.symm
  have h4 : cfg.lmMask 4 = cfg.lmMask 1 := hlm.2.1.symm
  have h5 : cfg.lmMask 5 = cfg.lmMask 1 := hlm.2.2.symm
  have h1 : ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i := by
    intro i; rcases hp with rfl | rfl | rfl <;> fin_cases i <;>
      simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6, h2, h4, h5]
  have h := restDerivTarget_perm_V4_all axis cfg p hp h1 x
  rcases hax with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> exact h

/-! ## 6. Shared DAG Specifications & `cos` / `norm2hh` Helpers -/

/-- Tagged DAG specification for arbitrary multi-formula `checkRestTreeAnalytic56` packs
(`gamma4`, `deriv`, `cosDih`). -/
inductive RestDagSpec where
  | gamma4 (cfg : RestFormulaCfg)
  | deriv (axis : Fin 6) (cfg : RestFormulaCfg)
  | cosDih (thr : OxI.QR) (isNeg : Bool)

/-- Interpret a scalar coordinate formula on the six edge values of a certificate input. -/
noncomputable def RestDagSpec.mkFn : RestDagSpec → Nat → List OxI.QR → List (OxI.NNode 6)
  | .gamma4 cfg => mkRestGamma4Nodes cfg
  | .deriv ax cfg => mkRestDerivNodes ax cfg
  | .cosDih thr isNeg => fun _ sqrts => mkCosDihCmpNodes thr isNeg sqrts

/-- Interpret a residual certificate DAG as the real function it bounds. -/
noncomputable def RestDagSpec.target : RestDagSpec → (Fin 6 → ℝ) → ℝ
  | .gamma4 cfg => restGamma4F cfg
  | .deriv ax cfg => restDerivTarget ax cfg
  | .cosDih thr isNeg => cosDihCmpTarget (qrToQ thr : ℝ) isNeg

/-- Ball-augmented `gamma4` target (`GLFVCVK4` Part E1). -/
noncomputable def restGamma4BallTarget (cfg : RestFormulaCfg) (cBall : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  restGamma4F cfg x +
    cBall * ((6627 / 2500 - x 0) * (x 0 - 15397 / 6250) -
      ((x 1 - 2) * (x 1 - 2) + (x 2 - 2) * (x 2 - 2) + (x 3 - 2) * (x 3 - 2) +
       (x 4 - 2) * (x 4 - 2) + (x 5 - 2) * (x 5 - 2)))

/-- Ball-augmented derivative target (`GLFVCVK4` Part E1). -/
noncomputable def restDerivBallTarget (axis : Fin 6) (cfg : RestFormulaCfg) (cBall : ℝ)
    (x : Fin 6 → ℝ) : ℝ :=
  restDerivTarget axis cfg x - Real.sqrt (deltaXY x) * ((x axis - 2) * (2 * cBall))

/-- Exact rational upper bound `Real.cos 2.3 ≤ -3331380106399 / 5000000000000`
via 3 angle-doublings of `cos(2.3 / 8)` and `LpCompact.cosPoly10_sinPoly9_bound`. -/
theorem cos_23_le_thr : Real.cos (2.3 : ℝ) ≤ (-3331380106399 : ℝ) / 5000000000000 := by
  have hb := (Kepler.Nli.Engines.LpCompact.cosPoly10_sinPoly9_bound (23 / 80 : ℝ)).1
  have habs : |(23 / 80 : ℝ)| = 23 / 80 := abs_of_pos (by norm_num)
  rw [habs, abs_le] at hb
  have hc0_lo : (95 / 100 : ℝ) ≤ Real.cos (23 / 80 : ℝ) := by
    have h1 := hb.1; unfold Kepler.Nli.Engines.LpCompact.cosPoly10 at h1; linarith
  have hc0_hi : Real.cos (23 / 80 : ℝ) ≤ (958955760820241 / 1000000000000000 : ℝ) := by
    have h2 := hb.2; unfold Kepler.Nli.Engines.LpCompact.cosPoly10 at h2; linarith
  have hc1_eq : Real.cos (23 / 40 : ℝ) = 2 * Real.cos (23 / 80 : ℝ) ^ 2 - 1 := by
    rw [show (23 / 40 : ℝ) = 2 * (23 / 80 : ℝ) by norm_num, Real.cos_two_mul]
  have hc1_lo : (8 / 10 : ℝ) ≤ Real.cos (23 / 40 : ℝ) := by
    have hsq : (95 / 100 : ℝ) ^ 2 ≤ Real.cos (23 / 80) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hc0_lo hc0_lo (by norm_num) (by linarith)
    norm_num at hsq; rw [hc1_eq]; linarith
  have hc1_hi : Real.cos (23 / 40 : ℝ) ≤ (8391923024206546 / 10000000000000000 : ℝ) := by
    have hsq : Real.cos (23 / 80) ^ 2 ≤ (958955760820241 / 1000000000000000 : ℝ) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hc0_hi hc0_hi (by linarith) (by norm_num)
    norm_num at hsq; rw [hc1_eq]; linarith
  have hc2_eq : Real.cos (23 / 20 : ℝ) = 2 * Real.cos (23 / 40 : ℝ) ^ 2 - 1 := by
    rw [show (23 / 20 : ℝ) = 2 * (23 / 40 : ℝ) by norm_num, Real.cos_two_mul]
  have hc2_lo : (2 / 10 : ℝ) ≤ Real.cos (23 / 20 : ℝ) := by
    have hsq : (8 / 10 : ℝ) ^ 2 ≤ Real.cos (23 / 40) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hc1_lo hc1_lo (by norm_num) (by linarith)
    norm_num at hsq; rw [hc2_eq]; linarith
  have hc2_hi : Real.cos (23 / 20 : ℝ) ≤ (408487440884160 / 1000000000000000 : ℝ) := by
    have hsq : Real.cos (23 / 40) ^ 2 ≤ (8391923024206546 / 10000000000000000 : ℝ) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hc1_hi hc1_hi (by linarith) (by norm_num)
    norm_num at hsq; rw [hc2_eq]; linarith
  have hc3_eq : Real.cos (2.3 : ℝ) = 2 * Real.cos (23 / 20 : ℝ) ^ 2 - 1 := by
    rw [show (2.3 : ℝ) = 2 * (23 / 20 : ℝ) by norm_num, Real.cos_two_mul]
  have hsq3 : Real.cos (23 / 20) ^ 2 ≤ (408487440884160 / 1000000000000000 : ℝ) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul hc2_hi hc2_hi (by linarith) (by norm_num)
  norm_num at hsq3; rw [hc3_eq]; linarith

/-- Bridge from `cosDihCmpTarget (-3331380106399 / 5000000000000) false x > 0` to `dihY x < 2.3`. -/
theorem dihY_lt_23_of_cosDih_pos {x : Fin 6 → ℝ}
    (h0 : 0 < x 0) (hd : 0 < deltaXY x)
    (hu1 : 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hpos : 0 < cosDihCmpTarget (qrToQ ⟨(-3331380106399 : Int), 4999999999999⟩ : ℝ) false x) :
    dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < 2.3 := by
  have hthr : (qrToQ ⟨(-3331380106399 : Int), 4999999999999⟩ : ℝ) = (-3331380106399 : ℝ) /
    5000000000000 := by
    simp only [qrToQ_def]; norm_num
  rw [hthr] at hpos
  exact dihY_lt_of_cosDihCmp_pos (by norm_num) (by linarith [Real.pi_gt_three]) cos_23_le_thr h0 hd
    hu1 hu2 hpos

/-- Reusable `norm2hh` ball-combo bridge (for `W1` `GLFVCVK4` / `BIXPCGW` reuse). -/
theorem norm2hh_ge_of_sq {y1 y2 y3 y4 y5 y6 c : ℝ}
    (h : c ≤ (y1 - hminus - hplus) ^ 2 + (y2 - 2) ^ 2 + (y3 - 2) ^ 2 +
             (y4 - 2) ^ 2 + (y5 - 2) ^ 2 + (y6 - 2) ^ 2) :
    c ≤ norm2hh y1 y2 y3 y4 y5 y6 := by
  unfold norm2hh; linarith

end Kepler.Nli.Engines.RestCompact
