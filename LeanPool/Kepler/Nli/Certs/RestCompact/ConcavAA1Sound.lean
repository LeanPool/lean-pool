/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.ConcavAA1Core
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingAA1Sound
public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56SoundBase
public import LeanPool.Kepler.Nli.Engines.RestCompact.RestBridge

/-!
# Concav AA1Sound

Kepler.Nli.RestCompact.ConcavAA1Sound — Soundness of `ConcavAA1Core` (`checkD2AxisAA1`,
`checkCornerG4`, and `checkConcavClose`).

Reuses `WingAA1Sound` (`aaMem_*`, `aaPosB_pos`, `box_split_mem`), `WingConcavSound`
(`min_le_of_second_deriv_nonpos`), `Y4MonoBase` (`dihY_hasDerivAt_y*`, `volY_hasDerivAt_y2`),
and `Analytic56SoundBase` (`siMem_*`, `aPi2_mem`, `a8Mm1_mem`, `a4Mm1Pi_mem`, `aGchi0_mem`,
`aGchi1_mem`).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.ConcavAA1

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.OxCompact.Masters
open Kepler.Nli.Engines.LpCompact (SI pSNat56 siAddK siSubK siNegK siDblK siMul56K
  siInvPos56K siPackQR56K siAtanValue56K siInvPos56 siAtanValue56 siInvPos56K_eq)
open Kepler.Nli.Engines.LpCompact.V2Sound (siMem siMem_invPos56 siMem_atanValue56)
open Kepler.Nli.Engines.RestCompact (RestFormulaCfg restGamma4Target restDerivCoef
  aPi2 a8Mm1 a4Mm1Pi aGchi0 aGchi1
  aPi2_mem a8Mm1_mem a4Mm1Pi_mem aGchi0_mem aGchi1_mem
  siMem_addK siMem_subK siMem_negK siMem_dblK siMem_mul56K siMem_packQR56K
  siAtanValue56K_eq_pub)


/-! ## 1. Generalized `gamma4` Target, First Derivative, and `-√Δ · ∂²F/∂y₁²` -/

noncomputable def caaCoef (gQ : QR) (lm : Fin 6 → Bool) (bIdx : Fin 6) (cB : QR)
    (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrVal gQ : ℝ)
  (if lm k then (gchi0R + x k * gchi1R) * (-gR) else (4 * mm1 / Real.pi) * (-gR))
    + (if k = bIdx then (qrVal cB : ℝ) else 0)

noncomputable def caaF (gQ : QR) (lm : Fin 6 → Bool) (bIdx : Fin 6) (cB cC : QR)
    (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrVal gQ : ℝ)
  Real.sqrt (deltaXY x) * (gR / 12) + 8 * mm1 * gR
    + dihYPerm 0 x * caaCoef gQ lm bIdx cB 0 x
    + dihYPerm 1 x * caaCoef gQ lm bIdx cB 1 x
    + dihYPerm 2 x * caaCoef gQ lm bIdx cB 2 x
    + dihYPerm 3 x * caaCoef gQ lm bIdx cB 3 x
    + dihYPerm 4 x * caaCoef gQ lm bIdx cB 4 x
    + dihYPerm 5 x * caaCoef gQ lm bIdx cB 5 x
    + (qrVal cC : ℝ)

theorem caaF_eq_restGamma4Target (gQ : QR) (lm : Fin 6 → Bool) (cB cC : QR) (x : Fin 6 → ℝ) :
    caaF gQ lm 0 cB cC x = restGamma4Target ⟨gQ, lm, cB, cC, false⟩ x := by
  have hc : ∀ k : Fin 6, caaCoef gQ lm 0 cB k x = restDerivCoef ⟨gQ, lm, cB, cC, false⟩ k x := fun k
    => by
    unfold caaCoef restDerivCoef
    have hq : (qrToQ gQ : ℝ) = (qrVal gQ : ℝ) := rfl
    have hb : (qrToQ cB : ℝ) = (qrVal cB : ℝ) := rfl
    by_cases hk : k = 0 <;> simp [hk, hq, hb]
  unfold caaF restGamma4Target
  rw [hc 0, hc 1, hc 2, hc 3, hc 4, hc 5]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; rfl

noncomputable def caaDerivAlg1 (gQ : QR) (lm : Fin 6 → Bool) (bIdx : Fin 6) (cB : QR)
    (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrVal gQ : ℝ)
  let Ua := upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  let Ub := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  let cd (k : Fin 6) : ℝ := caaCoef gQ lm bIdx cB k x * x 1 - caaCoef gQ lm bIdx cB 1 x * x k
  x 1 * dXPartY 1 x * (gR / 12)
    + ((cd 4 * x 4
        - (cd 0 * x 0 * dXPartY 2 x + cd 5 * x 5 * dXPartY 3 x) * Ua⁻¹)
        - (cd 2 * x 2 * dXPartY 0 x + cd 3 * x 3 * dXPartY 5 x) * Ub⁻¹) * 2

noncomputable def caaDeriv1 (gQ : QR) (lm : Fin 6 → Bool) (bIdx : Fin 6) (cB : QR)
    (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrVal gQ : ℝ)
  caaDerivAlg1 gQ lm bIdx cB x / Real.sqrt (deltaXY x)
    + (if lm 1 then gchi1R * (-gR) * dihYPerm 1 x else 0)

noncomputable def caaD2Target (gQ : QR) (lm : Fin 6 → Bool) (bIdx : Fin 6) (cB : QR)
    (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrVal gQ : ℝ)
  let dc1 : ℝ := if lm 1 then gchi1R * (-gR) else 0
  let Ua := upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  let Ub := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  let c0 := caaCoef gQ lm bIdx cB 0 x; let c1 := caaCoef gQ lm bIdx cB 1 x
  let c2 := caaCoef gQ lm bIdx cB 2 x; let c3 := caaCoef gQ lm bIdx cB 3 x
  let c4 := caaCoef gQ lm bIdx cB 4 x; let c5 := caaCoef gQ lm bIdx cB 5 x
  let cd0 := c0 * x 1 - c1 * x 0; let cd2 := c2 * x 1 - c1 * x 2
  let cd3 := c3 * x 1 - c1 * x 3; let cd5 := c5 * x 1 - c1 * x 5
  let termA := (cd0 * x 0 * dXPartY 2 x + cd5 * x 5 * dXPartY 3 x) * Ua⁻¹
  let termB := (cd2 * x 2 * dXPartY 0 x + cd3 * x 3 * dXPartY 5 x) * Ub⁻¹
  let ddX0 := (x 1 * 2) * (x 3 * x 3 + x 4 * x 4 - x 5 * x 5)
  let ddX1 := (x 1 * (x 4 * x 4)) * (-4)
  let ddX2 := (x 1 * 2) * (x 5 * x 5 + x 4 * x 4 - x 3 * x 3)
  let ddX3 := (x 1 * 2) * (x 0 * x 0 + x 4 * x 4 - x 2 * x 2)
  let ddX5 := (x 1 * 2) * (x 2 * x 2 + x 4 * x 4 - x 0 * x 0)
  let dUa := (x 1 * 4) * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1)
  let dUb := (x 1 * 4) * (x 2 * x 2 + x 3 * x 3 - x 1 * x 1)
  let cm2_0 := c0 - x 0 * (dc1 + dc1); let cm2_2 := c2 - x 2 * (dc1 + dc1)
  let cm2_3 := c3 - x 3 * (dc1 + dc1); let cm2_4 := c4 - x 4 * (dc1 + dc1)
  let cm2_5 := c5 - x 5 * (dc1 + dc1)
  let dnA := (cm2_0 * x 0 * dXPartY 2 x + cd0 * x 0 * ddX2) + (cm2_5 * x 5 * dXPartY 3 x + cd5 * x 5
    * ddX3)
  let dnB := (cm2_2 * x 2 * dXPartY 0 x + cd2 * x 2 * ddX0) + (cm2_3 * x 3 * dXPartY 5 x + cd3 * x 3
    * ddX5)
  let d_alg1 := (dXPartY 1 x + x 1 * ddX1) * (gR / 12) +
    ((cm2_4 * x 4 - (dnA - termA * dUa) * Ua⁻¹) - (dnB - termB * dUb) * Ub⁻¹) * 2
  caaDerivAlg1 gQ lm bIdx cB x * (x 1 * dXPartY 1 x * (deltaXY x)⁻¹) - d_alg1

/-! ## 2. First & Second Derivative Along `y₁` (General `lm`, `gQ`, `bIdx`) -/

private theorem sqrt_4_sq_mul_c {y D : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * D) = 2 * y * Real.sqrt D := by
  rw [show 4 * (y * y) * D = (2 * y) * (2 * y) * D by ring,
      Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (by linarith)]

private theorem poly_y1_delta (x : Fin 6 → ℝ) :
    HasDerivAt (fun t => deltaXY (Function.update x 1 t)) (2 * x 1 * dXPartY 1 x) (x 1) := by
  rw [show (fun t => deltaXY (Function.update x 1 t)) =
      fun t => -(x 4 * x 4) * (t * t) * (t * t) + (dXPartY 1 x + 2 * (x 4 * x 4) * (x 1 * x 1)) * (t
        * t) +
        (deltaXY x + (x 4 * x 4) * (x 1 * x 1) * (x 1 * x 1) - (dXPartY 1 x + 2 * (x 4 * x 4) * (x 1
          * x 1)) * (x 1 * x 1)) by
    funext t; unfold deltaXY dXPartY deltaX g4dDX2; simp [Function.update]; ring]
  have hsq : HasDerivAt (fun t : ℝ => t * t) (2 * x 1) (x 1) :=
    ((hasDerivAt_id (x 1)).mul (hasDerivAt_id (x 1))).congr_deriv (by dsimp [id]; ring)
  have hd := (((hsq.mul hsq).const_mul (-(x 4 * x 4))).add
    (hsq.const_mul (dXPartY 1 x + 2 * (x 4 * x 4) * (x 1 * x 1)))).add_const
      (deltaXY x + (x 4 * x 4) * (x 1 * x 1) * (x 1 * x 1) - (dXPartY 1 x + 2 * (x 4 * x 4) * (x 1 *
        x 1)) * (x 1 * x 1))
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    simp only [Pi.add_apply, Pi.mul_apply]; ring)).congr_deriv (by ring)

private theorem hasDerivAt_quad_y1 {f : ℝ → ℝ} (a c x1 : ℝ)
    (heq : ∀ t, f t = a * (t * t) + c) : HasDerivAt f (2 * x1 * a) x1 := by
  rw [show f = fun t => a * (t * t) + c from funext heq]
  have hsq : HasDerivAt (fun t : ℝ => t * t) (2 * x1) x1 :=
    ((hasDerivAt_id x1).mul (hasDerivAt_id x1)).congr_deriv (by dsimp [id]; ring)
  exact ((hsq.const_mul a).add_const c).congr_deriv (by ring)

private theorem poly_y1_ups (a b x1 : ℝ) :
    HasDerivAt (fun t => upsX (t * t) (a * a) (b * b)) (4 * x1 * (a * a + b * b - x1 * x1)) x1 := by
  rw [show (fun t => upsX (t * t) (a * a) (b * b)) =
      fun t => -(t * t) * (t * t) + 2 * (a * a + b * b) * (t * t) - (a * a - b * b) * (a * a - b *
        b) by
    funext t; unfold upsX; ring]
  have hsq : HasDerivAt (fun t : ℝ => t * t) (2 * x1) x1 :=
    ((hasDerivAt_id x1).mul (hasDerivAt_id x1)).congr_deriv (by dsimp [id]; ring)
  have hd := (((hsq.mul hsq).neg.add (hsq.const_mul (2 * (a * a + b * b)))).sub_const
    ((a * a - b * b) * (a * a - b * b)))
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; ring)).congr_deriv (by ring)

private theorem caaF_hasDerivAt_y1 (gQ : QR) (lm : Fin 6 → Bool) (bIdx : Fin 6) (cB cC : QR)
    (x : Fin 6 → ℝ) (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hUa : 0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))
    (hUb : 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) :
    HasDerivAt (fun t => caaF gQ lm bIdx cB cC (Function.update x 1 t))
      (caaDeriv1 gQ lm bIdx cB x) (x 1) := by
  set gR : ℝ := (qrVal gQ : ℝ)
  set dc1 : ℝ := if lm 1 then gchi1R * (-gR) else 0
  have heq : (fun t => caaF gQ lm bIdx cB cC (Function.update x 1 t)) =
      fun t =>
        gR * volY (x 0) t (x 2) (x 3) (x 4) (x 5)
        + 8 * mm1 * gR
        + dihY (x 0) t (x 2) (x 3) (x 4) (x 5) * caaCoef gQ lm bIdx cB 0 x
        + dihY t (x 2) (x 0) (x 4) (x 5) (x 3) * caaCoef gQ lm bIdx cB 1 (Function.update x 1 t)
        + dihY (x 2) (x 0) t (x 5) (x 3) (x 4) * caaCoef gQ lm bIdx cB 2 x
        + dihY (x 3) (x 2) (x 4) (x 0) (x 5) t * caaCoef gQ lm bIdx cB 3 x
        + dihY (x 4) (x 0) (x 5) t (x 3) (x 2) * caaCoef gQ lm bIdx cB 4 x
        + dihY (x 5) (x 0) (x 4) (x 2) (x 3) t * caaCoef gQ lm bIdx cB 5 x
        + (qrVal cC : ℝ) := by
    funext t
    unfold caaF dihYPerm volY; dsimp only
    have hvol : Real.sqrt (deltaXY (Function.update x 1 t)) * (gR / 12) =
        gR * (Real.sqrt (deltaY (x 0) t (x 2) (x 3) (x 4) (x 5)) / 12) := by
      simp only [deltaXY, deltaY, Function.update, show (0:Fin 6) ≠ 1 by decide,
        show (2:Fin 6) ≠ 1 by decide, show (3:Fin 6) ≠ 1 by decide,
        show (4:Fin 6) ≠ 1 by decide, show (5:Fin 6) ≠ 1 by decide, ↓reduceDIte]; ring
    rw [hvol]
    have hco : ∀ k : Fin 6, k ≠ 1 → caaCoef gQ lm bIdx cB k (Function.update x 1 t) = caaCoef gQ lm
      bIdx cB k x :=
      fun k hk => by unfold caaCoef; simp [Function.update_of_ne hk]
    rw [hco 0 (by decide), hco 2 (by decide), hco 3 (by decide), hco 4 (by decide), hco 5 (by
      decide)]
    simp only [Function.update, show (0:Fin 6) ≠ 1 by decide, show (2:Fin 6) ≠ 1 by decide,
      show (3:Fin 6) ≠ 1 by decide, show (4:Fin 6) ≠ 1 by decide, show (5:Fin 6) ≠ 1 by decide,
        ↓reduceDIte, gR]
    unfold volXf deltaY deltaX; rfl
  rw [heq]
  have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
  have hv := (volY_hasDerivAt_y2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).const_mul gR
  have hdih0 := (dihY_hasDerivAt_y2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hpos 0) hdY).mul_const
    (caaCoef gQ lm bIdx cB 0 x)
  have hcw1 : HasDerivAt (fun t => caaCoef gQ lm bIdx cB 1 (Function.update x 1 t)) dc1 (x 1) := by
    by_cases h1 : lm 1 = true
    · rw [show (fun t => caaCoef gQ lm bIdx cB 1 (Function.update x 1 t)) =
          fun t => (gchi0R + t * gchi1R) * (-gR) + (if (1 : Fin 6) = bIdx then (qrVal cB : ℝ) else
            0) by
        funext t; unfold caaCoef; simp [h1, Function.update_self, gR]]
      exact (((((hasDerivAt_id (x 1)).mul_const gchi1R).const_add gchi0R).mul_const (-gR)).add_const
        _).congr_deriv
        (by dsimp [dc1]; simp [h1])
    · have h1f : lm 1 = false := Bool.eq_false_iff.mpr h1
      rw [show (fun t => caaCoef gQ lm bIdx cB 1 (Function.update x 1 t)) =
          fun _ => (4 * mm1 / Real.pi) * (-gR) + (if (1 : Fin 6) = bIdx then (qrVal cB : ℝ) else 0)
            by
        funext t; unfold caaCoef; simp [h1f, gR]]
      exact (hasDerivAt_const (x 1) _).congr_deriv (by dsimp [dc1]; simp [h1f])
  have hdih1 := (dihY_hasDerivAt_y1 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) (hpos 1)
    (by rw [g4d_deltaY_p231564]; exact hdY)).mul hcw1
  have hdih2 := (dihY_hasDerivAt_y3 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) (hpos 2)
    (by rw [g4d_deltaY_p312645]; exact hdY)).mul_const (caaCoef gQ lm bIdx cB 2 x)
  have hdih3 := (dihY_hasDerivAt_y6 (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) (hpos 3)
    (by rw [g4d_deltaY_p435162]; exact hdY)).mul_const (caaCoef gQ lm bIdx cB 3 x)
  have hdih4 := (dihY_hasDerivAt_y4 (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) (hpos 4)
    (by rw [g4d_deltaY_p516243]; exact hdY)).mul_const (caaCoef gQ lm bIdx cB 4 x)
  have hdih5 := (dihY_hasDerivAt_y6 (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) (hpos 5)
    (by rw [g4d_deltaY_p615342]; exact hdY)).mul_const (caaCoef gQ lm bIdx cB 5 x)
  have htot := ((((((((hv.add_const (8 * mm1 * gR)).add hdih0).add hdih1).add hdih2).add hdih3).add
    hdih4).add hdih5).add_const (qrVal cC : ℝ))
  refine htot.congr_deriv ?_
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hUa_ne : upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) ≠ 0 := ne_of_gt hUa
  have hUb_ne : upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ≠ 0 := ne_of_gt hUb
  simp only [Function.update_eq_self]
  unfold caaDeriv1 caaDerivAlg1 dihYPerm
  unfold g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4 g4dDDihY6 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4
    g4dDihX6
  rw [g4d_deltaX_p231564, g4d_deltaX_p312645, g4d_deltaX_p435162, g4d_deltaX_p516243,
    g4d_deltaX_p615342]
  rw [sqrt_4_sq_mul_c (hpos 0), sqrt_4_sq_mul_c (hpos 1), sqrt_4_sq_mul_c (hpos 2),
      sqrt_4_sq_mul_c (hpos 3), sqrt_4_sq_mul_c (hpos 4), sqrt_4_sq_mul_c (hpos 5)]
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
  have hD_eq : deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
    deltaXY x := rfl
  have hd1_eq : g4dDX2 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
    dXPartY 1 x := rfl
  have hd2_eq : g4dDX3 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
    dXPartY 2 x := rfl
  have hd3_eq : deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
    dXPartY 3 x := rfl
  have hd5_eq : g4dDX6 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
    dXPartY 5 x := rfl
  have hd0_eq : g4dDX1 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
    dXPartY 0 x := rfl
  rw [hdx1_d4, hdx1_d1, hdx2_p, hdx3_p, hdx5_p, hu0, hu2, hu3, hu5]
  rw [show deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = deltaXY x from rfl]
  simp only [hD_eq, hd0_eq, hd1_eq, hd2_eq, hd3_eq, hd5_eq]
  have hy0_ne : x 0 ≠ 0 := ne_of_gt (hpos 0)
  have hy1_ne : x 1 ≠ 0 := ne_of_gt (hpos 1)
  have hy2_ne : x 2 ≠ 0 := ne_of_gt (hpos 2)
  have hy3_ne : x 3 ≠ 0 := ne_of_gt (hpos 3)
  have hy4_ne : x 4 ≠ 0 := ne_of_gt (hpos 4)
  have hy5_ne : x 5 ≠ 0 := ne_of_gt (hpos 5)
  have hD_ne : deltaXY x ≠ 0 := ne_of_gt hd
  have hsqD2 : Real.sqrt (deltaXY x) ^ 2 = deltaXY x := Real.sq_sqrt hd.le
  have hdc_eq : dc1 = if lm 1 then gchi1R * (-gR) else 0 := rfl
  simp only [hdc_eq,
      show deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = deltaXY
        x by unfold deltaXY deltaX; ring,
      show deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) = deltaXY
        x by unfold deltaXY deltaX; ring,
      show deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) = deltaXY
        x by unfold deltaXY deltaX; ring,
      show deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) = deltaXY
        x by unfold deltaXY deltaX; ring,
      show deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) = deltaXY
        x by unfold deltaXY deltaX; ring,
      hschlafli2]
  generalize upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) = Ua at hUa_ne ⊢
  generalize upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) = Ub at hUb_ne ⊢
  field_simp [hsD_ne, hD_ne, hUa_ne, hUb_ne, hy0_ne, hy1_ne, hy2_ne, hy3_ne, hy4_ne, hy5_ne]
  cases lm 1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem caaDeriv2_hasDerivAt_y1 (gQ : QR) (lm : Fin 6 → Bool) (bIdx : Fin 6) (cB : QR)
    (x : Fin 6 → ℝ) (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hUa : 0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))
    (hUb : 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) :
    HasDerivAt (fun t => caaDeriv1 gQ lm bIdx cB (Function.update x 1 t))
      (-caaD2Target gQ lm bIdx cB x / Real.sqrt (deltaXY x)) (x 1) := by
  set gR : ℝ := (qrVal gQ : ℝ)
  set dc1 : ℝ := if lm 1 then gchi1R * (-gR) else 0
  have hcw1 : HasDerivAt (fun t => caaCoef gQ lm bIdx cB 1 (Function.update x 1 t)) dc1 (x 1) := by
    by_cases h1 : lm 1 = true
    · rw [show (fun t => caaCoef gQ lm bIdx cB 1 (Function.update x 1 t)) =
          fun t => (gchi0R + t * gchi1R) * (-gR) + (if (1 : Fin 6) = bIdx then (qrVal cB : ℝ) else
            0) by
        funext t; unfold caaCoef; simp [h1, Function.update_self, gR]]
      exact (((((hasDerivAt_id (x 1)).mul_const gchi1R).const_add gchi0R).mul_const (-gR)).add_const
        _).congr_deriv
        (by dsimp [dc1]; simp [h1])
    · have h1f : lm 1 = false := Bool.eq_false_iff.mpr h1
      rw [show (fun t => caaCoef gQ lm bIdx cB 1 (Function.update x 1 t)) =
          fun _ => (4 * mm1 / Real.pi) * (-gR) + (if (1 : Fin 6) = bIdx then (qrVal cB : ℝ) else 0)
            by
        funext t; unfold caaCoef; simp [h1f, gR]]
      exact (hasDerivAt_const (x 1) _).congr_deriv (by dsimp [dc1]; simp [h1f])
  have hcd : ∀ (k : Fin 6), k ≠ 1 →
      HasDerivAt (fun t => caaCoef gQ lm bIdx cB k (Function.update x 1 t) * t -
          caaCoef gQ lm bIdx cB 1 (Function.update x 1 t) * x k)
        (caaCoef gQ lm bIdx cB k x - x k * dc1) (x 1) := fun k hk => by
    rw [show (fun t => caaCoef gQ lm bIdx cB k (Function.update x 1 t) * t -
          caaCoef gQ lm bIdx cB 1 (Function.update x 1 t) * x k) =
        fun t => caaCoef gQ lm bIdx cB k x * t - caaCoef gQ lm bIdx cB 1 (Function.update x 1 t) * x
          k by
      funext t; unfold caaCoef; simp [Function.update_of_ne hk]]
    exact (((hasDerivAt_id (x 1)).const_mul (caaCoef gQ lm bIdx cB k x)).sub (hcw1.mul_const (x
      k))).congr_deriv (by ring)
  have hdX0 := hasDerivAt_quad_y1 (f := fun t => dXPartY 0 (Function.update x 1 t)) (x 3 * x 3 + x 4
    * x 4 - x 5 * x 5) (dXPartY 0 (Function.update x 1 0)) (x 1)
    (fun t => by unfold dXPartY g4dDX1; simp [Function.update]; ring)
  have hdX1 := hasDerivAt_quad_y1 (f := fun t => dXPartY 1 (Function.update x 1 t)) (-2 * (x 4 * x
    4)) (dXPartY 1 (Function.update x 1 0)) (x 1)
    (fun t => by unfold dXPartY g4dDX2; simp [Function.update]; ring)
  have hdX2 := hasDerivAt_quad_y1 (f := fun t => dXPartY 2 (Function.update x 1 t)) (x 5 * x 5 + x 4
    * x 4 - x 3 * x 3) (dXPartY 2 (Function.update x 1 0)) (x 1)
    (fun t => by unfold dXPartY g4dDX3; simp [Function.update]; ring)
  have hdX3 := hasDerivAt_quad_y1 (f := fun t => dXPartY 3 (Function.update x 1 t)) (x 0 * x 0 + x 4
    * x 4 - x 2 * x 2) (dXPartY 3 (Function.update x 1 0)) (x 1)
    (fun t => by unfold dXPartY deltaX4; simp [Function.update]; ring)
  have hdX5 := hasDerivAt_quad_y1 (f := fun t => dXPartY 5 (Function.update x 1 t)) (x 2 * x 2 + x 4
    * x 4 - x 0 * x 0) (dXPartY 5 (Function.update x 1 0)) (x 1)
    (fun t => by unfold dXPartY g4dDX6; simp [Function.update]; ring)
  have hUa_ne : upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) ≠ 0 := ne_of_gt hUa
  have hUb_ne : upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ≠ 0 := ne_of_gt hUb
  have hd_alg_raw :=
    ((((hasDerivAt_id (x 1)).mul hdX1).mul_const (gR / 12)).add
      (((((hcd 4 (by decide)).mul_const (x 4)).sub
        (((((hcd 0 (by decide)).mul_const (x 0)).mul hdX2).add (((hcd 5 (by decide)).mul_const (x
          5)).mul hdX3)).mul
          ((poly_y1_ups (x 0) (x 5) (x 1)).inv hUa_ne))).sub
        (((((hcd 2 (by decide)).mul_const (x 2)).mul hdX0).add (((hcd 3 (by decide)).mul_const (x
          3)).mul hdX5)).mul
          ((poly_y1_ups (x 2) (x 3) (x 1)).inv hUb_ne))).mul_const 2))
  have hd_alg : HasDerivAt (fun t => caaDerivAlg1 gQ lm bIdx cB (Function.update x 1 t)) _ (x 1) :=
    hd_alg_raw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by
        unfold caaDerivAlg1; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.inv_apply,
          id_eq,
          Function.update, show (0:Fin 6) ≠ 1 by decide,
          show (2:Fin 6) ≠ 1 by decide, show (3:Fin 6) ≠ 1 by decide,
          show (4:Fin 6) ≠ 1 by decide, show (5:Fin 6) ≠ 1 by decide, ↓reduceDIte, gR])
  have hD_ne : deltaXY x ≠ 0 := ne_of_gt hd
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hd_sD : HasDerivAt (fun t => Real.sqrt (deltaXY (Function.update x 1 t)))
      (2 * x 1 * dXPartY 1 x / (2 * Real.sqrt (deltaXY x))) (x 1) := by
    simpa [Function.update_eq_self] using (poly_y1_delta x).sqrt (by simpa [Function.update_eq_self]
      using hD_ne)
  have hdih_part : HasDerivAt (fun t => if lm 1 then gchi1R * (-gR) * dihYPerm 1 (Function.update x
    1 t) else 0)
      (-(dc1 * (2 * ((x 4 * x 4) - (x 0 * x 0 * dXPartY 2 x + x 5 * x 5 * dXPartY 3 x) *
        (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))⁻¹ -
        (x 2 * x 2 * dXPartY 0 x + x 3 * x 3 * dXPartY 5 x) *
        (upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))⁻¹) / Real.sqrt (deltaXY x)))) (x 1) := by
    by_cases h1 : lm 1 = true
    · rw [show (fun t => if lm 1 then gchi1R * (-gR) * dihYPerm 1 (Function.update x 1 t) else 0) =
          fun t => gchi1R * (-gR) * dihY t (x 2) (x 0) (x 4) (x 5) (x 3) by
        funext t; simp [h1, dihYPerm, Function.update]]
      refine ((dihY_hasDerivAt_y1 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) (hpos 1)
        (by rw [g4d_deltaY_p231564]; exact hd)).const_mul (gchi1R * (-gR))).congr_deriv ?_
      dsimp only [dc1]; simp only [h1, ↓reduceIte]
      unfold g4dDDihY1 g4dDihX1
      rw [g4d_deltaX_p231564, sqrt_4_sq_mul_c (hpos 1), dXPartY_eq_dX4_4 x,
          show g4dDX1 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
            dXPartY 1 x by
            simp only [dXPartY]; unfold g4dDX1 g4dDX2; ring,
          show deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
            deltaXY x from rfl]
      have hschlafli2 :
          dXPartY 4 x * deltaXY x + x 1 * x 1 * dXPartY 4 x * dXPartY 1 x -
            2 * (x 1 * x 1) * deltaXY x * (-2 * (x 1 * x 1) + x 2 * x 2 + x 0 * x 0 - 2 * (x 4 * x
              4) + x 5 * x 5 + x 3 * x 3) =
          -((x 4 * x 4) * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) * upsX (x 1 * x 1) (x 2 * x 2)
            (x 3 * x 3))
            - (x 0 * x 0 * dXPartY 2 x + x 5 * x 5 * dXPartY 3 x) * upsX (x 1 * x 1) (x 2 * x 2) (x
              3 * x 3)
            - (x 2 * x 2 * dXPartY 0 x + x 3 * x 3 * dXPartY 5 x) * upsX (x 1 * x 1) (x 0 * x 0) (x
              5 * x 5)) := by
        simp only [dXPartY]; unfold deltaXY upsX deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6;
          ring
      have hy1_ne : x 1 ≠ 0 := ne_of_gt (hpos 1)
      rw [hschlafli2]
      generalize upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) = Ua at hUa_ne ⊢
      generalize upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) = Ub at hUb_ne ⊢
      field_simp [hsD_ne, hUa_ne, hUb_ne, hy1_ne]
    · have h1f : lm 1 = false := Bool.eq_false_iff.mpr h1
      rw [show (fun t => if lm 1 then gchi1R * (-gR) * dihYPerm 1 (Function.update x 1 t) else 0) =
        fun _ => 0 by
        funext t; simp [h1f]]
      exact (hasDerivAt_const (x 1) (0 : ℝ)).congr_deriv (by dsimp [dc1]; simp [h1f])
  have htot := (hd_alg.div hd_sD (by simpa [Function.update_eq_self] using hsD_ne)).add hdih_part
  refine htot.congr_deriv ?_
  have hsqD2 : Real.sqrt (deltaXY x) ^ 2 = deltaXY x := Real.sq_sqrt hd.le
  simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, id_eq, Function.update_eq_self]
  unfold caaD2Target caaDerivAlg1
  dsimp only [gR, dc1]
  generalize upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) = Ua at hUa_ne ⊢
  generalize upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) = Ub at hUb_ne ⊢
  generalize deltaXY x = D at hD_ne hsD_ne hsqD2 ⊢
  field_simp [hsD_ne, hD_ne, hUa_ne, hUb_ne]; rw [hsqD2]; ring

/-! ## 3. Soundness of `evalD2Slot1AA1` & `checkD2AxisAA1` -/

private theorem evalD2Slot1AA1Flat_sound (gQ : QR) (lmG lm : Fin 6 → Bool) (bIdx : Fin 6) (cB cC :
  QR)
    (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) (r : AA6)
    (heval : evalD2Slot1AA1Flat (packConcavAA1Cfg gQ lmG cB cC)
      (lm 0) (lm 1) (lm 2) (lm 3) (lm 4) (lm 5) bIdx.val
      l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 = some r)
    {x : Fin 6 → ℝ}
    (hx : (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem x) :
    0 < deltaXY x ∧
    0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) ∧
    0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
    aaMem (boxU ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩ x) r (caaD2Target gQ lm bIdx cB x)
      := by
  let b : CBox6 := ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩
  set u := boxU b x
  have hu : ∀ i : Fin 6, |u i| ≤ 1 := fun i => (boxU_spec hx i).1
  set p := packConcavAA1Cfg gQ lmG cB cC
  have hgQ : aaMem u (aaPackQR gQ) (qrVal gQ : ℝ) := aaMem_packQR u gQ
  have hnegG : aaMem u (aaPackQR ⟨-gQ.n, gQ.d⟩) (-(qrVal gQ : ℝ)) := by
    have h := aaMem_packQR u ⟨-gQ.n, gQ.d⟩
    have heq : (qrVal ⟨-gQ.n, gQ.d⟩ : ℝ) = -(qrVal gQ : ℝ) := by
      unfold qrVal; push_cast; ring
    rwa [heq] at h
  have hng0 : aaMem u p.ng0 (gchi0R * -(qrVal gQ : ℝ)) := aaMem_mul hu (aaMem_Gchi0 u) hnegG
  have hdc1 : aaMem u p.dc1 (gchi1R * -(qrVal gQ : ℝ)) := aaMem_mul hu (aaMem_Gchi1 u) hnegG
  have htwoDc1 : aaMem u p.twoDc1 (gchi1R * -(qrVal gQ : ℝ) + gchi1R * -(qrVal gQ : ℝ)) := aaMem_add
    hdc1 hdc1
  have hcm : aaMem u p.cm ((4 * mm1 / Real.pi) * -(qrVal gQ : ℝ)) := aaMem_mul hu (aaMem_4Mm1Pi u)
    hnegG
  have hcBa : aaMem u p.cBa (qrVal cB : ℝ) := aaMem_packQR u cB
  have hcVol : aaMem u p.cVol ((qrVal gQ : ℝ) / 12) := by
    have h := aaMem_mul hu hgQ (aaMem_packQR u ⟨1, 11⟩)
    rwa [show (qrVal gQ : ℝ) * (qrVal ⟨1, 11⟩ : ℝ) = (qrVal gQ : ℝ) / 12 by
      have : (qrVal ⟨1, 11⟩ : ℝ) = 1 / 12 := by unfold qrVal; norm_num
      rw [this]; ring] at h
  have hhasB_zero : p.hasB = false → (qrVal cB : ℝ) = 0 := fun hb => by
    dsimp only [p, packConcavAA1Cfg] at hb
    cases hn : cB.n with
    | negSucc _ => rw [hn] at hb; cases hb
    | ofNat n =>
      rw [hn] at hb
      have hn0 : n = 0 := by
        cases hq : Nat.beq n Nat.zero with
        | false => simp [hq] at hb
        | true => exact Nat.eq_of_beq_eq_true hq
      unfold qrVal; simp [hn, hn0]
  have aaEq : ∀ {a : AA6} {v w : ℝ}, aaMem u a v → v = w → aaMem u a w := fun h e => e ▸ h
  have hy := aaMem_var hx; have hsq := aaMem_sqrVar hx
  let y1 := aaVar 1 l1 h1
  have hy0 : aaMem u (aaVar 0 l0 h0) (x 0) := hy 0
  have hy1 : aaMem u y1 (x 1) := hy 1
  have hy2 : aaMem u (aaVar 2 l2 h2) (x 2) := hy 2
  have hy3 : aaMem u (aaVar 3 l3 h3) (x 3) := hy 3
  have hy4 : aaMem u (aaVar 4 l4 h4) (x 4) := hy 4
  have hy5 : aaMem u (aaVar 5 l5 h5) (x 5) := hy 5
  have hx0 : aaMem u (aaSqrVar 0 l0 h0) (x 0 * x 0) := hsq 0
  have hx1 : aaMem u (aaSqrVar 1 l1 h1) (x 1 * x 1) := hsq 1
  have hx2 : aaMem u (aaSqrVar 2 l2 h2) (x 2 * x 2) := hsq 2
  have hx3 : aaMem u (aaSqrVar 3 l3 h3) (x 3 * x 3) := hsq 3
  have hx4 : aaMem u (aaSqrVar 4 l4 h4) (x 4 * x 4) := hsq 4
  have hx5 : aaMem u (aaSqrVar 5 l5 h5) (x 5 * x 5) := hsq 5
  have ht18 := aaMem_sub (aaMem_add hx1 hx2) hx3
  have ht22 := aaMem_sub (aaMem_add hx0 hx2) hx4
  have ht25 := aaMem_add hx0 hx1
  have ht26 := aaMem_sub ht25 hx5
  have hd31 := aaMem_mul hu (aaMem_scale4 hx0) (aaMem_mul hu hx1 hx2)
  have hD0 := aaMem_add (aaMem_sub (aaMem_sub (aaMem_sub hd31 (aaMem_mul hu hx0 (aaMem_sqr hu
    ht18)))
    (aaMem_mul hu hx1 (aaMem_sqr hu ht22))) (aaMem_mul hu hx2 (aaMem_sqr hu ht26)))
    (aaMem_mul hu (aaMem_mul hu ht18 ht22) ht26)
  have hS := aaMem_add (aaMem_add ht25 hx2) (aaMem_add (aaMem_add hx3 hx4) hx5)
  have hdX0 := aaEq (aaMem_add (aaMem_mul hu (aaMem_sub hx5 hx4) (aaMem_sub hx2 hx1))
    (aaMem_mul hu hx3 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx3)) (aaMem_scale3 hx0))))
    (show _ = dXPartY 0 x by simp only [dXPartY]; unfold g4dDX1; ring)
  have hdX1 := aaEq (aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx5) (aaMem_sub hx0 hx2))
    (aaMem_mul hu hx4 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx4)) (aaMem_scale3 hx1))))
    (show _ = dXPartY 1 x by simp only [dXPartY]; unfold g4dDX2; ring)
  have hdX2 := aaEq (aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx4) (aaMem_sub hx0 hx1))
    (aaMem_mul hu hx5 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx5)) (aaMem_scale3 hx2))))
    (show _ = dXPartY 2 x by simp only [dXPartY]; unfold g4dDX3; ring)
  have hdX3 := aaEq (aaMem_add (aaMem_mul hu (aaMem_sub hx4 hx2) (aaMem_sub hx1 hx5))
    (aaMem_mul hu hx0 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx0)) (aaMem_scale3 hx3))))
    (show _ = dXPartY 3 x by simp only [dXPartY]; unfold deltaX4; ring)
  have hdX5 := aaEq (aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx1) (aaMem_sub hx0 hx4))
    (aaMem_mul hu hx2 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx2)) (aaMem_scale3 hx5))))
    (show _ = dXPartY 5 x by simp only [dXPartY]; unfold g4dDX6; ring)
  have habA := aaMem_add hy1 hy0; have hacA := aaMem_add hy1 hy5; have hbcA := aaMem_add hy0 hy5
  have hUa := aaEq (aaMem_mul hu (aaMem_mul hu (aaMem_add habA hy5) (aaMem_sub habA hy5))
    (aaMem_mul hu (aaMem_sub hacA hy0) (aaMem_sub hbcA hy1)))
    (show _ = upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) by unfold upsX; ring)
  have habB := aaMem_add hy1 hy2; have hacB := aaMem_add hy1 hy3; have hbcB := aaMem_add hy2 hy3
  have hUb := aaEq (aaMem_mul hu (aaMem_mul hu (aaMem_add habB hy3) (aaMem_sub habB hy3))
    (aaMem_mul hu (aaMem_sub hacB hy2) (aaMem_sub hbcB hy1)))
    (show _ = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) by unfold upsX; ring)
  unfold evalD2Slot1AA1Flat at heval; simp only [aaVarAndSqr_eq] at heval
  split at heval
  next invUa invUb invD hIUa hIUb hID =>
    obtain ⟨hUa_pos, hinvUa⟩ := aaMem_invPos hu hIUa hUa
    obtain ⟨hUb_pos, hinvUb⟩ := aaMem_invPos hu hIUb hUb
    obtain ⟨hD_pos, hinvD⟩ := aaMem_invPos hu hID (aaEq hD0 (show _ = deltaXY x by unfold deltaXY
      deltaX; ring))
    have hr_eq := Option.some.inj heval; subst hr_eq
    refine ⟨hD_pos, hUa_pos, hUb_pos, ?_⟩
    have haddB : ∀ (k : Fin 6) (a : AA6) (v : ℝ), aaMem u a v →
        aaMem u (Bool.casesOn p.hasB a (Bool.casesOn (Nat.beq k.val bIdx.val) a (aaAdd a p.cBa)))
          (v + if k = bIdx then (qrVal cB : ℝ) else 0) := fun k a v hav => by
      cases hb : p.hasB
      · simp only [hhasB_zero hb, ite_self, add_zero]; exact hav
      · by_cases hkb : k = bIdx
        · subst hkb; simp only [Nat.beq_refl, ↓reduceIte]; exact aaMem_add hav hcBa
        · have hne : Nat.beq k.val bIdx.val = false := by
            cases hq : Nat.beq k.val bIdx.val with
            | false => rfl
            | true => exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hq)) hkb
          simp only [hne, hkb, ↓reduceIte, add_zero]; exact hav
    have hmkC : ∀ (k : Fin 6) (yk : AA6), aaMem u yk (x k) →
        aaMem u (Bool.casesOn p.hasB (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1)))
          (Bool.casesOn (Nat.beq k.val bIdx.val)
            (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1)))
            (aaAdd (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1))) p.cBa)))
          (caaCoef gQ lm bIdx cB k x) := fun k yk hyk => by
      have hbase : aaMem u (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1)))
          (if lm k then (gchi0R + x k * gchi1R) * -(qrVal gQ : ℝ) else (4 * mm1 / Real.pi) * -(qrVal
            gQ : ℝ)) := by
        cases hlk : lm k <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hcm
        · convert aaMem_add hng0 (aaMem_mul hu hyk hdc1) using 1; ring
      exact haddB k _ _ hbase
    have hmkCd : ∀ (k : Fin 6) (yk : AA6), aaMem u yk (x k) →
        aaMem u (Bool.casesOn (lm 1 && lm k)
          (aaSub (aaMul (Bool.casesOn p.hasB (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk
            p.dc1)))
              (Bool.casesOn (Nat.beq k.val bIdx.val)
                (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1)))
                (aaAdd (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1))) p.cBa))) y1)
            (aaMul (Bool.casesOn p.hasB (Bool.casesOn (lm 1) p.cm (aaAdd p.ng0 (aaMul y1 p.dc1)))
              (Bool.casesOn (Nat.beq (1 : Fin 6).val bIdx.val)
                (Bool.casesOn (lm 1) p.cm (aaAdd p.ng0 (aaMul y1 p.dc1)))
                (aaAdd (Bool.casesOn (lm 1) p.cm (aaAdd p.ng0 (aaMul y1 p.dc1))) p.cBa))) yk))
          (Bool.casesOn p.hasB (aaMul p.ng0 (aaSub y1 yk))
            (Bool.casesOn (Nat.beq (1 : Fin 6).val bIdx.val)
              (Bool.casesOn (Nat.beq k.val bIdx.val) (aaMul p.ng0 (aaSub y1 yk))
                (aaAdd (aaMul p.ng0 (aaSub y1 yk)) (aaMul p.cBa y1)))
              (aaSub (Bool.casesOn (Nat.beq k.val bIdx.val) (aaMul p.ng0 (aaSub y1 yk))
                (aaAdd (aaMul p.ng0 (aaSub y1 yk)) (aaMul p.cBa y1))) (aaMul p.cBa yk)))))
          (caaCoef gQ lm bIdx cB k x * x 1 - caaCoef gQ lm bIdx cB 1 x * x k) := fun k yk hyk => by
      cases hand : (lm 1 && lm k)
      · exact aaMem_sub (aaMem_mul hu (hmkC k yk hyk) hy1) (aaMem_mul hu (hmkC 1 _ hy1) hyk)
      · simp only [Bool.and_eq_true] at hand
        have h0 := aaMem_mul hu hng0 (aaMem_sub hy1 hyk)
        cases hb : p.hasB
        · convert h0 using 1
          unfold caaCoef; simp only [hand.1, hand.2, hhasB_zero hb, ↓reduceIte, ite_self, add_zero];
            ring
        · have hA : aaMem u (Bool.casesOn (Nat.beq k.val bIdx.val) (aaMul p.ng0 (aaSub y1 yk))
              (aaAdd (aaMul p.ng0 (aaSub y1 yk)) (aaMul p.cBa y1)))
              (gchi0R * -(qrVal gQ : ℝ) * (x 1 - x k) + (if k = bIdx then (qrVal cB : ℝ) * x 1 else
                0)) := by
            by_cases hkb : k = bIdx
            · subst hkb; simp only [Nat.beq_refl, ↓reduceIte]; exact aaMem_add h0 (aaMem_mul hu hcBa
              hy1)
            · have hne : Nat.beq k.val bIdx.val = false := by
                cases hq : Nat.beq k.val bIdx.val with
                | false => rfl
                | true => exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hq)) hkb
              simp only [hne, hkb, ↓reduceIte, add_zero]; exact h0
          have hB : aaMem u (Bool.casesOn (Nat.beq (1 : Fin 6).val bIdx.val)
              (Bool.casesOn (Nat.beq k.val bIdx.val) (aaMul p.ng0 (aaSub y1 yk))
                (aaAdd (aaMul p.ng0 (aaSub y1 yk)) (aaMul p.cBa y1)))
              (aaSub (Bool.casesOn (Nat.beq k.val bIdx.val) (aaMul p.ng0 (aaSub y1 yk))
                (aaAdd (aaMul p.ng0 (aaSub y1 yk)) (aaMul p.cBa y1))) (aaMul p.cBa yk)))
              ((gchi0R * -(qrVal gQ : ℝ) * (x 1 - x k) + (if k = bIdx then (qrVal cB : ℝ) * x 1 else
                0)) -
                (if (1 : Fin 6) = bIdx then (qrVal cB : ℝ) * x k else 0)) := by
            by_cases h1b : (1 : Fin 6) = bIdx
            · subst h1b; simp only [Nat.beq_refl, ↓reduceIte]; exact aaMem_sub hA (aaMem_mul hu hcBa
              hyk)
            · have hne : Nat.beq (1 : Fin 6).val bIdx.val = false := by
                cases hq : Nat.beq (1 : Fin 6).val bIdx.val with
                | false => rfl
                | true => exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hq)) h1b
              simp only [hne, h1b, ↓reduceIte, sub_zero]; exact hA
          convert hB using 1
          unfold caaCoef; simp only [hand.1, hand.2, ↓reduceIte]
          by_cases hkb : k = bIdx <;> by_cases h1b : (1 : Fin 6) = bIdx <;> simp [hkb, h1b] <;> ring
    have hmkCm2 : ∀ (k : Fin 6) (yk : AA6), aaMem u yk (x k) →
        aaMem u (Bool.casesOn (lm 1 && lm k)
          (Bool.casesOn (lm 1)
            (Bool.casesOn p.hasB (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1)))
              (Bool.casesOn (Nat.beq k.val bIdx.val)
                (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1)))
                (aaAdd (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1))) p.cBa)))
            (aaSub (Bool.casesOn p.hasB (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1)))
              (Bool.casesOn (Nat.beq k.val bIdx.val)
                (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1)))
                (aaAdd (Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1))) p.cBa)))
              (aaMul yk p.twoDc1)))
          (Bool.casesOn p.hasB (aaSub p.ng0 (aaMul yk p.dc1))
            (Bool.casesOn (Nat.beq k.val bIdx.val) (aaSub p.ng0 (aaMul yk p.dc1))
              (aaAdd (aaSub p.ng0 (aaMul yk p.dc1)) p.cBa))))
          (caaCoef gQ lm bIdx cB k x - x k * ((if lm 1 then gchi1R * -(qrVal gQ : ℝ) else 0) +
            (if lm 1 then gchi1R * -(qrVal gQ : ℝ) else 0))) := fun k yk hyk => by
      cases hand : (lm 1 && lm k)
      · cases h1 : lm 1
        · convert hmkC k yk hyk using 1; simp [h1]
        · convert aaMem_sub (hmkC k yk hyk) (aaMem_mul hu hyk htwoDc1) using 1; simp [h1]
      · simp only [Bool.and_eq_true] at hand
        have hA := haddB k _ _ (aaMem_sub hng0 (aaMem_mul hu hyk hdc1))
        convert hA using 1
        unfold caaCoef; simp only [hand.1, hand.2, ↓reduceIte]; ring
    have hcd0 := hmkCd 0 _ hy0; have hcm0 := hmkCm2 0 _ hy0
    have hcd2 := hmkCd 2 _ hy2; have hcm2 := hmkCm2 2 _ hy2
    have hcd3 := hmkCd 3 _ hy3; have hcm3 := hmkCm2 3 _ hy3
    have hcd4 := hmkCd 4 _ hy4; have hcm4 := hmkCm2 4 _ hy4
    have hcd5 := hmkCd 5 _ hy5; have hcm5 := hmkCm2 5 _ hy5
    have hopp := aaMem_mul hu hcd4 hy4
    have htermA := aaMem_mul hu (aaMem_add (aaMem_mul hu (aaMem_mul hu hcd0 hy0) hdX2) (aaMem_mul hu
      (aaMem_mul hu hcd5 hy5) hdX3)) hinvUa
    have htermB := aaMem_mul hu (aaMem_add (aaMem_mul hu (aaMem_mul hu hcd2 hy2) hdX0) (aaMem_mul hu
      (aaMem_mul hu hcd3 hy3) hdX5)) hinvUb
    have hy1dX1 := aaMem_mul hu hy1 hdX1
    have halg1 := aaMem_add (aaMem_mul hu hy1dX1 hcVol) (aaMem_scale2 (aaMem_sub (aaMem_sub hopp
      htermA) htermB))
    have htwoY1 := aaMem_scale2 hy1
    have hddX0 := aaMem_mul hu htwoY1 (aaMem_sub (aaMem_add hx3 hx4) hx5)
    have hddX1 := aaMem_scaleNeg4 (aaMem_mul hu hy1 hx4)
    have hddX2 := aaMem_mul hu htwoY1 (aaMem_sub (aaMem_add hx5 hx4) hx3)
    have hddX3 := aaMem_mul hu htwoY1 (aaMem_sub (aaMem_add hx0 hx4) hx2)
    have hddX5 := aaMem_mul hu htwoY1 (aaMem_sub (aaMem_add hx2 hx4) hx0)
    have hfourY1 := aaMem_scale4 hy1
    have hdUa := aaMem_mul hu hfourY1 (aaMem_sub (aaMem_add hx0 hx5) hx1)
    have hdUb := aaMem_mul hu hfourY1 (aaMem_sub (aaMem_add hx2 hx3) hx1)
    have hmOpp := aaMem_mul hu hcm4 hy4
    have hmDnA := aaMem_add (aaMem_mul hu hy0 (aaMem_add (aaMem_mul hu hcm0 hdX2) (aaMem_mul hu hcd0
      hddX2)))
                            (aaMem_mul hu hy5 (aaMem_add (aaMem_mul hu hcm5 hdX3) (aaMem_mul hu hcd5
                              hddX3)))
    have hmDnB := aaMem_add (aaMem_mul hu hy2 (aaMem_add (aaMem_mul hu hcm2 hdX0) (aaMem_mul hu hcd2
      hddX0)))
                            (aaMem_mul hu hy3 (aaMem_add (aaMem_mul hu hcm3 hdX5) (aaMem_mul hu hcd3
                              hddX5)))
    have hmDTermA := aaMem_mul hu (aaMem_sub hmDnA (aaMem_mul hu htermA hdUa)) hinvUa
    have hmDTermB := aaMem_mul hu (aaMem_sub hmDnB (aaMem_mul hu htermB hdUb)) hinvUb
    have hmAlg1 := aaMem_add (aaMem_mul hu (aaMem_add hdX1 (aaMem_mul hu hy1 hddX1)) hcVol)
      (aaMem_scale2 (aaMem_sub (aaMem_sub hmOpp hmDTermA) hmDTermB))
    exact aaEq (aaMem_sub (aaMem_mul hu halg1 (aaMem_mul hu hy1dX1 hinvD)) hmAlg1)
      (by unfold caaD2Target caaDerivAlg1; ring)
  next => cases heval

private theorem evalD2Slot1AA1_sound (gQ : QR) (lmG lm : Fin 6 → Bool) (bIdx : Fin 6) (cB cC : QR)
    (b : CBox6) (r : AA6)
    (heval : evalD2Slot1AA1 (packConcavAA1Cfg gQ lmG cB cC) lm bIdx b = some r)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    0 < deltaXY x ∧
    0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) ∧
    0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
    aaMem (boxU b x) r (caaD2Target gQ lm bIdx cB x) := by
  have hb_eq : (⟨vec6 (b.lo 0) (b.lo 1) (b.lo 2) (b.lo 3) (b.lo 4) (b.lo 5),
                 vec6 (b.hi 0) (b.hi 1) (b.hi 2) (b.hi 3) (b.hi 4) (b.hi 5)⟩ : CBox6) = b := by
    cases b; congr 1 <;> (funext i; fin_cases i <;> rfl)
  rw [← hb_eq] at hx ⊢
  exact evalD2Slot1AA1Flat_sound gQ lmG lm bIdx cB cC
    (b.lo 0) (b.lo 1) (b.lo 2) (b.lo 3) (b.lo 4) (b.lo 5)
    (b.hi 0) (b.hi 1) (b.hi 2) (b.hi 3) (b.hi 4) (b.hi 5) r heval hx

theorem checkD2Slot1AA1Depth_sound (gQ : QR) (lmG lm : Fin 6 → Bool) (bIdx : Fin 6) (cB cC : QR) :
    ∀ (d : Nat) (b : CBox6),
      checkD2Slot1AA1Depth (packConcavAA1Cfg gQ lmG cB cC) lm bIdx d b = true →
      ∀ x, (tBox b).mem x →
        0 < deltaXY x ∧
        0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) ∧
        0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
        0 < caaD2Target gQ lm bIdx cB x
  | 0, b, hchk, x, hx => by
      unfold checkD2Slot1AA1Depth at hchk
      cases hv : boxValidB b.lo b.hi <;> simp only [hv] at hchk
      · cases hchk
      · cases he : evalD2Slot1AA1 (packConcavAA1Cfg gQ lmG cB cC) lm bIdx b with
        | none => rw [he] at hchk; cases hchk
        | some r =>
          rw [he] at hchk
          obtain ⟨hD, hUa, hUb, hmem⟩ := evalD2Slot1AA1_sound gQ lmG lm bIdx cB cC b r he hx
          exact ⟨hD, hUa, hUb, aaPosB_pos (fun i => (boxU_spec hx i).1) hmem hchk⟩
  | d + 1, b, hchk, x, hx => by
      unfold checkD2Slot1AA1Depth at hchk
      cases hv : boxValidB b.lo b.hi <;> simp only [hv] at hchk
      · cases hchk
      · cases he : evalD2Slot1AA1 (packConcavAA1Cfg gQ lmG cB cC) lm bIdx b with
        | none => simp only [he, Bool.and_eq_true] at hchk; rcases box_split_mem (pickSplitDimAA
          none b) (qrMidCompact (b.lo (pickSplitDimAA none b)) (b.hi (pickSplitDimAA none b))) hx
          with hl | hr; exact checkD2Slot1AA1Depth_sound gQ lmG lm bIdx cB cC d _ hchk.1 x hl; exact
          checkD2Slot1AA1Depth_sound gQ lmG lm bIdx cB cC d _ hchk.2 x hr
        | some r =>
          simp only [he] at hchk
          by_cases hp : aaPosB r = true
          · obtain ⟨hD, hUa, hUb, hmem⟩ := evalD2Slot1AA1_sound gQ lmG lm bIdx cB cC b r he hx
            exact ⟨hD, hUa, hUb, aaPosB_pos (fun i => (boxU_spec hx i).1) hmem hp⟩
          · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
            rcases box_split_mem (pickSplitDimAA (some r) b)
              (qrMidCompact (b.lo (pickSplitDimAA (some r) b)) (b.hi (pickSplitDimAA (some r) b)))
                hx with hl | hr
            · exact checkD2Slot1AA1Depth_sound gQ lmG lm bIdx cB cC d _ hchk.1 x hl
            · exact checkD2Slot1AA1Depth_sound gQ lmG lm bIdx cB cC d _ hchk.2 x hr

/-! ## 4. Tetrahedral Permutation Soundness (`checkD2AxisAA1_sound`) -/

private theorem tetInv_tetPerm (ax i : Fin 6) : tetInv ax (tetPerm ax i) = i := by
  fin_cases ax <;> fin_cases i <;> rfl

private theorem tetPerm_tetInv (ax i : Fin 6) : tetPerm ax (tetInv ax i) = i := by
  fin_cases ax <;> fin_cases i <;> rfl

private theorem tetInv_one (ax : Fin 6) : tetInv ax 1 = ax := by
  fin_cases ax <;> rfl

private theorem deltaXY_tetInv (ax : Fin 6) (x : Fin 6 → ℝ) :
    deltaXY (fun i => x (tetInv ax i)) = deltaXY x := by
  fin_cases ax <;> simp only [tetInv, deltaXY, deltaX, vec6] <;> ring

private theorem dihY_swap2356 (a b c d e f : ℝ) :
    dihY a b c d e f = dihY a c b d f e := by
  have hd : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) =
      deltaX (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX; ring
  have h4 : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) =
      deltaX4 (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX4; ring
  unfold dihY dihXf; simp only [hd, h4]

private theorem dihY_swap2635 (a b c d e f : ℝ) :
    dihY a b c d e f = dihY a f e d c b := by
  have hd : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) =
      deltaX (a*a) (f*f) (e*e) (d*d) (c*c) (b*b) := by unfold deltaX; ring
  have h4 : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) =
      deltaX4 (a*a) (f*f) (e*e) (d*d) (c*c) (b*b) := by unfold deltaX4; ring
  unfold dihY dihXf; simp only [hd, h4]

private theorem dihY_swap2536 (a b c d e f : ℝ) :
    dihY a b c d e f = dihY a e f d b c := by
  rw [dihY_swap2356, dihY_swap2635]

private theorem dihYPerm_tetInv (ax k : Fin 6) (x : Fin 6 → ℝ) :
    dihYPerm k.val (fun i => x (tetInv ax i)) = dihYPerm (tetInv ax k).val x := by
  fin_cases ax <;> fin_cases k <;> simp only [tetInv, dihYPerm, vec6]
  all_goals first
    | rfl
    | exact dihY_swap2356 _ _ _ _ _ _
    | exact dihY_swap2635 _ _ _ _ _ _
    | exact dihY_swap2536 _ _ _ _ _ _

private theorem caaF_tetInv (ax : Fin 6) (gQ : QR) (lm : Fin 6 → Bool) (cB cC : QR) (x : Fin 6 → ℝ)
  :
    caaF gQ (fun i => lm (tetInv ax i)) (tetPerm ax 0) cB cC (fun i => x (tetInv ax i)) =
      caaF gQ lm 0 cB cC x := by
  have hc : ∀ k : Fin 6, caaCoef gQ (fun i => lm (tetInv ax i)) (tetPerm ax 0) cB k (fun i => x
    (tetInv ax i)) =
      caaCoef gQ lm 0 cB (tetInv ax k) x := fun k => by
    unfold caaCoef
    have hiff : (k = tetPerm ax 0) ↔ (tetInv ax k = 0) := by
      constructor
      · intro h; rw [h, tetInv_tetPerm]
      · intro h; rw [← h, tetPerm_tetInv]
    simp only [hiff]
  unfold caaF
  rw [deltaXY_tetInv ax x]
  rw [hc 0, hc 1, hc 2, hc 3, hc 4, hc 5]
  have hd0 := dihYPerm_tetInv ax 0 x; have hd1 := dihYPerm_tetInv ax 1 x; have hd2 :=
    dihYPerm_tetInv ax 2 x
  have hd3 := dihYPerm_tetInv ax 3 x; have hd4 := dihYPerm_tetInv ax 4 x; have hd5 :=
    dihYPerm_tetInv ax 5 x
  change _ + dihYPerm (0 : Fin 6).val _ * _ + dihYPerm (1 : Fin 6).val _ * _ +
    dihYPerm (2 : Fin 6).val _ * _ + dihYPerm (3 : Fin 6).val _ * _ +
    dihYPerm (4 : Fin 6).val _ * _ + dihYPerm (5 : Fin 6).val _ * _ + _ = _
  rw [hd0, hd1, hd2, hd3, hd4, hd5]
  fin_cases ax <;> simp only [tetInv, vec6,
    show (0:Fin 6).val = 0 from rfl, show (1:Fin 6).val = 1 from rfl,
    show (2:Fin 6).val = 2 from rfl, show (3:Fin 6).val = 3 from rfl,
    show (4:Fin 6).val = 4 from rfl, show (5:Fin 6).val = 5 from rfl] <;> ring

private theorem checkD2AxisAA1_reduce (gQ : QR) (lm : Fin 6 → Bool) (cB cC : QR)
    (ax : Fin 6) (fuel : Nat) (b : CBox6)
    (hchk : checkD2AxisAA1 (packConcavAA1Cfg gQ lm cB cC) ax fuel b = true)
    (hpos : ∀ i : Fin 6, 0 < (qrVal (b.lo i) : ℝ))
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    min (caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.lo ax) : ℝ)))
        (caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.hi ax) : ℝ))) ≤
      caaF gQ lm 0 cB cC x := by
  let inv := tetInv ax
  let lm' : Fin 6 → Bool := fun i => lm (inv i)
  let bIdx' : Fin 6 := tetPerm ax 0
  let x' : Fin 6 → ℝ := fun i => x (inv i)
  let f : ℝ → ℝ := fun t => caaF gQ lm' bIdx' cB cC (Function.update x' 1 t)
  let f' : ℝ → ℝ := fun t => caaDeriv1 gQ lm' bIdx' cB (Function.update x' 1 t)
  have hab : (qrVal (b.lo ax) : ℝ) ≤ (qrVal (b.hi ax) : ℝ) := le_trans (hx ax).1 (hx ax).2
  have hmem_t : ∀ t ∈ Set.Icc (qrVal (b.lo ax) : ℝ) (qrVal (b.hi ax) : ℝ),
      (tBox (permBox inv b)).mem (Function.update x' 1 t) := fun t ht i => by
    by_cases hi : i = 1
    · subst hi; simp only [Function.update_self, tBox, permBox, inv, tetInv_one]; exact ht
    · simp only [Function.update_of_ne hi, tBox, permBox, x']; exact hx (inv i)
  have hpos_t : ∀ t ∈ Set.Icc (qrVal (b.lo ax) : ℝ) (qrVal (b.hi ax) : ℝ),
      ∀ i : Fin 6, 0 < Function.update x' 1 t i := fun t ht i =>
    lt_of_lt_of_le (hpos (inv i)) (hmem_t t ht i).1
  have hmin := min_le_of_second_deriv_nonpos (f := f) (f' := f') hab
    (fun t ht => by
      obtain ⟨hD, hUa, hUb, _⟩ := checkD2Slot1AA1Depth_sound gQ lm lm' bIdx' cB cC fuel (permBox inv
        b) hchk _ (hmem_t t ht)
      exact caaF_hasDerivAt_y1 gQ lm' bIdx' cB cC (Function.update x' 1 t) (hpos_t t ht) hD hUa hUb)
    (fun t ht => by
      obtain ⟨hD, hUa, hUb, hpos2⟩ := checkD2Slot1AA1Depth_sound gQ lm lm' bIdx' cB cC fuel (permBox
        inv b) hchk _ (hmem_t t ht)
      refine ⟨-caaD2Target gQ lm' bIdx' cB (Function.update x' 1 t) / Real.sqrt (deltaXY
        (Function.update x' 1 t)), ?_, ?_⟩
      · have hd2 := caaDeriv2_hasDerivAt_y1 gQ lm' bIdx' cB (Function.update x' 1 t) (hpos_t t ht)
        hD hUa hUb
        have heq_f : (fun s => caaDeriv1 gQ lm' bIdx' cB (Function.update (Function.update x' 1 t) 1
          s)) = f' := by
          funext s; simp only [f', Function.update_idem]
        simpa only [heq_f, Function.update_self] using hd2
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _))
    (x ax) (hx ax)
  have hupd : ∀ t : ℝ, Function.update x' 1 t = fun i => Function.update x ax t (inv i) := fun t =>
    funext fun i => by
    by_cases hi : i = 1
    · subst hi; simp only [Function.update_self, inv, tetInv_one]
    · have hne : inv i ≠ ax := fun heq => hi (by
        have := congrArg (tetPerm ax) heq
        simp only [inv, tetPerm_tetInv] at this
        have h1 : tetPerm ax ax = 1 := by fin_cases ax <;> rfl
        exact this.trans h1)
      simp only [Function.update_of_ne hi, Function.update_of_ne hne, x', inv]
  have hfx : f (x ax) = caaF gQ lm 0 cB cC x := by
    dsimp only [f]; rw [hupd (x ax), show Function.update x ax (x ax) = x from
      Function.update_eq_self ax x]
    exact caaF_tetInv ax gQ lm cB cC x
  have hfa : f (qrVal (b.lo ax) : ℝ) = caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.lo ax) :
    ℝ)) := by
    dsimp only [f]; rw [hupd]; exact caaF_tetInv ax gQ lm cB cC _
  have hfb : f (qrVal (b.hi ax) : ℝ) = caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.hi ax) :
    ℝ)) := by
    dsimp only [f]; rw [hupd]; exact caaF_tetInv ax gQ lm cB cC _
  rwa [hfx, hfa, hfb] at hmin

/-! ## 5. Soundness of `siSqrtAuto56`, `checkCornerG4`, and `checkConcavClose` -/

private theorem siSqrtAuto56_sound {I S : SI} {v : ℝ}
    (hok : siSqrtAuto56 I = some S) (hv : siMem I v) :
    0 < v ∧ siMem S (Real.sqrt v) := by
  cases I with
  | zero => cases hok
  | neg _ _ => cases hok
  | mix _ _ => cases hok
  | pos lo hi =>
    unfold siSqrtAuto56 at hok; dsimp only at hok
    split at hok
    next hc =>
      injection hok with hS; subst hS
      simp only [Bool.and_eq_true] at hc
      set kLo := natIsqrt (lo.shiftLeft 56)
      set kHi := natIsqrt (hi.shiftLeft 56) + 1
      have hlo_sq : kLo * kLo ≤ lo * 2 ^ 56 :=
        le_trans (Nat.le_of_ble_eq_true hc.1.1) (le_of_eq (Nat.shiftLeft_eq lo 56))
      have hhi_sq : hi * 2 ^ 56 ≤ kHi * kHi :=
        le_trans (le_of_eq (Nat.shiftLeft_eq hi 56).symm) (Nat.le_of_ble_eq_true hc.1.2)
      have hk_pos : 1 ≤ kLo := Nat.le_of_ble_eq_true hc.2
      have hP : (0 : ℝ) < (pSNat56 : ℝ) := by norm_num [pSNat56]
      have hP2 : (72057594037927936 : ℝ) = (pSNat56 : ℝ) := by norm_num [pSNat56]
      have hloR : (kLo : ℝ) ^ 2 ≤ (lo : ℝ) * (pSNat56 : ℝ) := by
        have h : ((kLo * kLo : Nat) : ℝ) ≤ ((lo * 2 ^ 56 : Nat) : ℝ) := Nat.cast_le.mpr hlo_sq
        push_cast at h; rw [hP2] at h; rw [sq]; exact h
      have hhiR : (hi : ℝ) * (pSNat56 : ℝ) ≤ (kHi : ℝ) ^ 2 := by
        have h : ((hi * 2 ^ 56 : Nat) : ℝ) ≤ ((kHi * kHi : Nat) : ℝ) := Nat.cast_le.mpr hhi_sq
        push_cast at h; rw [hP2] at h; rw [sq]; exact h
      have hv_lo : (lo : ℝ) ≤ v * (pSNat56 : ℝ) := (div_le_iff₀ hP).mp hv.1
      have hv_hi : v * (pSNat56 : ℝ) ≤ (hi : ℝ) := (le_div_iff₀ hP).mp hv.2
      have hlo_pos : (0 : ℝ) < (lo : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (kLo : ℝ) := by exact_mod_cast hk_pos
        have hsq_pos : (0 : ℝ) < (kLo : ℝ) ^ 2 := by positivity
        have hmul_pos : (0 : ℝ) < (lo : ℝ) * (pSNat56 : ℝ) := lt_of_lt_of_le hsq_pos hloR
        exact (mul_pos_iff_of_pos_right hP).mp hmul_pos
      have hv_pos : 0 < v := (mul_pos_iff_of_pos_right hP).mp (lt_of_lt_of_le hlo_pos hv_lo)
      refine ⟨hv_pos, ?_, ?_⟩
      · have hsq_le : ((kLo : ℝ) / (pSNat56 : ℝ)) ^ 2 ≤ v := by
          rw [div_pow, div_le_iff₀ (pow_pos hP 2)]
          calc (kLo : ℝ) ^ 2 ≤ (lo : ℝ) * (pSNat56 : ℝ) := hloR
            _ ≤ (v * (pSNat56 : ℝ)) * (pSNat56 : ℝ) := mul_le_mul_of_nonneg_right hv_lo hP.le
            _ = v * (pSNat56 : ℝ) ^ 2 := by ring
        exact (Real.le_sqrt (by positivity) hv_pos.le).mpr hsq_le
      · have hv_le : v ≤ ((kHi : ℝ) / (pSNat56 : ℝ)) ^ 2 := by
          rw [div_pow, le_div_iff₀ (pow_pos hP 2)]
          calc v * (pSNat56 : ℝ) ^ 2 = (v * (pSNat56 : ℝ)) * (pSNat56 : ℝ) := by ring
            _ ≤ (hi : ℝ) * (pSNat56 : ℝ) := mul_le_mul_of_nonneg_right hv_hi hP.le
            _ ≤ (kHi : ℝ) ^ 2 := hhiR
        exact (Real.sqrt_le_iff).mpr ⟨by positivity, hv_le⟩
    next => cases hok

private theorem siPosB_sound {I : SI} {v : ℝ} (hv : siMem I v) (hp : siPosB I = true) : 0 < v := by
  cases I with
  | zero => cases hp
  | neg _ _ => cases hp
  | mix _ _ => cases hp
  | pos lo hi =>
    have h1 : 1 ≤ lo := Nat.le_of_ble_eq_true hp
    have hP : (0 : ℝ) < (pSNat56 : ℝ) := by norm_num [pSNat56]
    have hv1 : (lo : ℝ) ≤ v * (pSNat56 : ℝ) := (div_le_iff₀ hP).mp hv.1
    have hlo1 : (1 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast h1
    nlinarith

private theorem siHullPos_sound {a b : SI} {l h : ℝ} {S : SI} {x : ℝ}
    (hok : siHullPos a b = some S) (ha : siMem a l) (hb : siMem b h)
    (hl : l ≤ x) (hh : x ≤ h) : siMem S x := by
  cases a <;> cases b <;> try cases hok
  case pos.pos l0 l1 h0 h1 =>
    unfold siHullPos at hok; dsimp only at hok
    split at hok
    next _ =>
      injection hok with hS; subst hS
      have hP : (0 : ℝ) < (pSNat56 : ℝ) := by norm_num [pSNat56]
      exact ⟨by nlinarith [ha.1, hl, hP], by nlinarith [hb.2, hh, hP]⟩
    next => cases hok

private theorem siDX4_mem {x0 x1 x2 x3 x4 x5 : SI} {v0 v1 v2 v3 v4 v5 : ℝ}
    (h0 : siMem x0 v0) (h1 : siMem x1 v1) (h2 : siMem x2 v2)
    (h3 : siMem x3 v3) (h4 : siMem x4 v4) (h5 : siMem x5 v5) :
    siMem (siDX4 x0 x1 x2 x3 x4 x5) (deltaX4 v0 v1 v2 v3 v4 v5) := by
  unfold siDX4
  have hs := siMem_addK (siMem_addK (siMem_addK h0 h1) h2) (siMem_addK (siMem_addK h3 h4) h5)
  have h := siMem_addK (siMem_mul56K (siMem_subK h4 h2) (siMem_subK h1 h5))
    (siMem_mul56K h0 (siMem_subK (siMem_subK hs (siMem_dblK h0)) (siMem_addK (siMem_dblK h3) h3)))
  convert h using 1; unfold deltaX4; ring

private theorem siDihPerm56_mem {d yk inv2sD res : SI} {dv yv D : ℝ}
    (hok : siDihPerm56 d yk inv2sD = some res)
    (hd : siMem d dv) (hy : siMem yk yv) (hinvD : siMem inv2sD (Real.sqrt D + Real.sqrt D)⁻¹)
    (hD : 0 < D) :
    siMem res (Real.pi / 2 + Real.arctan (-dv / Real.sqrt (4 * (yv * yv) * D))) := by
  unfold siDihPerm56 at hok
  cases hiy : siInvPos56K yk with
  | none => rw [hiy] at hok; cases hok
  | some invY =>
    rw [hiy] at hok; injection hok with hr; subst hr
    rw [siInvPos56K_eq] at hiy
    obtain ⟨hy_pos, hinvY⟩ := siMem_invPos56 hiy hy
    have hpi : siMem cPi2 (Real.pi / 2) := aPi2_mem
    have ht := siMem_mul56K (siMem_negK hd) (siMem_mul56K hinvD hinvY)
    have hat := siAtanValue56K_eq_pub _ ▸ siMem_atanValue56 ht
    have hfin := siMem_addK hpi hat
    convert hfin using 1
    rw [sqrt_4_sq_mul_c hy_pos]
    have h1 : (Real.sqrt D + Real.sqrt D)⁻¹ = (2 * Real.sqrt D)⁻¹ := by ring_nf
    rw [h1]; ring

private theorem checkCornerG4_sound (gQ : QR) (lm : Fin 6 → Bool) (cB cC : QR) (b : CBox6)
    (hchk : checkCornerG4 gQ lm cB cC b = true) {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (hxp : ∀ i : Fin 6, 0 < x i) :
    0 < caaF gQ lm 0 cB cC x := by
  unfold checkCornerG4 at hchk
  cases hv : boxValidB b.lo b.hi <;> simp only [hv] at hchk
  · cases hchk
  · have opt : ∀ {α : Type} {o : Option α} {f : α → Bool}, Option.casesOn o false f = true →
        ∃ a, o = some a ∧ f a = true := fun {α o f} h => by
      cases o with | none => cases h | some a => exact ⟨a, rfl, h⟩
    obtain ⟨y0, hy0e, h1⟩ := opt hchk
    obtain ⟨y1, hy1e, h2⟩ := opt h1
    obtain ⟨y2, hy2e, h3⟩ := opt h2
    obtain ⟨y3, hy3e, h4⟩ := opt h3
    obtain ⟨y4, hy4e, h5⟩ := opt h4
    obtain ⟨y5, hy5e, h6⟩ := opt h5
    obtain ⟨sD, hsDe, h7⟩ := opt h6
    obtain ⟨inv2sD, hinvDe, h8⟩ := opt h7
    obtain ⟨dih0, hd0e, h9⟩ := opt h8
    obtain ⟨dih1, hd1e, h10⟩ := opt h9
    obtain ⟨dih2, hd2e, h11⟩ := opt h10
    obtain ⟨dih3, hd3e, h12⟩ := opt h11
    obtain ⟨dih4, hd4e, h13⟩ := opt h12
    obtain ⟨dih5, hd5e, hpos⟩ := opt h13
    have hmy : ∀ i : Fin 6, ∀ yi : SI, siHullPos (siPackQR56K (b.lo i)) (siPackQR56K (b.hi i)) =
      some yi → siMem yi (x i) :=
      fun i yi he => siHullPos_sound he (siMem_packQR56K (b.lo i)) (siMem_packQR56K (b.hi i)) (hx
        i).1 (hx i).2
    have hy0 := hmy 0 y0 hy0e; have hy1 := hmy 1 y1 hy1e; have hy2 := hmy 2 y2 hy2e
    have hy3 := hmy 3 y3 hy3e; have hy4 := hmy 4 y4 hy4e; have hy5 := hmy 5 y5 hy5e
    have hx0 := siMem_mul56K hy0 hy0; have hx1 := siMem_mul56K hy1 hy1; have hx2 := siMem_mul56K hy2
      hy2
    have hx3 := siMem_mul56K hy3 hy3; have hx4 := siMem_mul56K hy4 hy4; have hx5 := siMem_mul56K hy5
      hy5
    have ha1 := siMem_subK (siMem_addK hx1 hx2) hx3
    have ha2 := siMem_subK (siMem_addK hx0 hx2) hx4
    have ha3 := siMem_subK (siMem_addK hx0 hx1) hx5
    have hDm0 := siMem_addK (siMem_subK (siMem_subK (siMem_subK
      (siMem_dblK (siMem_dblK (siMem_mul56K hx0 (siMem_mul56K hx1 hx2))))
      (siMem_mul56K hx0 (siMem_mul56K ha1 ha1)))
      (siMem_mul56K hx1 (siMem_mul56K ha2 ha2)))
      (siMem_mul56K hx2 (siMem_mul56K ha3 ha3)))
      (siMem_mul56K (siMem_mul56K ha1 ha2) ha3)
    let sx0 := siMul56K y0 y0; let sx1 := siMul56K y1 y1; let sx2 := siMul56K y2 y2
    let sx3 := siMul56K y3 y3; let sx4 := siMul56K y4 y4; let sx5 := siMul56K y5 y5
    let sa1 := siSubK (siAddK sx1 sx2) sx3
    let sa2 := siSubK (siAddK sx0 sx2) sx4
    let sa3 := siSubK (siAddK sx0 sx1) sx5
    let sD0 := siAddK (siSubK (siSubK (siSubK
      (siDblK (siDblK (siMul56K sx0 (siMul56K sx1 sx2))))
      (siMul56K sx0 (siMul56K sa1 sa1)))
      (siMul56K sx1 (siMul56K sa2 sa2)))
      (siMul56K sx2 (siMul56K sa3 sa3)))
      (siMul56K (siMul56K sa1 sa2) sa3)
    have siEq : ∀ {I : SI} {v w : ℝ}, siMem I v → v = w → siMem I w := fun h e => e ▸ h
    have hDm : siMem sD0 (deltaXY x) := siEq hDm0 (by unfold deltaXY deltaX; ring)
    obtain ⟨hD_pos, hsD⟩ := siSqrtAuto56_sound hsDe hDm
    rw [siInvPos56K_eq] at hinvDe
    obtain ⟨_, hinvD⟩ := siMem_invPos56 hinvDe (siMem_dblK hsD)
    have hdih0 := siDihPerm56_mem hd0e (siDX4_mem hx0 hx1 hx2 hx3 hx4 hx5) hy0 hinvD hD_pos
    have hdih1 := siDihPerm56_mem hd1e (siDX4_mem hx1 hx2 hx0 hx4 hx5 hx3) hy1 hinvD hD_pos
    have hdih2 := siDihPerm56_mem hd2e (siDX4_mem hx2 hx0 hx1 hx5 hx3 hx4) hy2 hinvD hD_pos
    have hdih3 := siDihPerm56_mem hd3e (siDX4_mem hx3 hx2 hx4 hx0 hx5 hx1) hy3 hinvD hD_pos
    have hdih4 := siDihPerm56_mem hd4e (siDX4_mem hx4 hx0 hx5 hx1 hx3 hx2) hy4 hinvD hD_pos
    have hdih5 := siDihPerm56_mem hd5e (siDX4_mem hx5 hx0 hx4 hx2 hx3 hx1) hy5 hinvD hD_pos
    have hgS : siMem (siPackQR56K gQ) (qrVal gQ : ℝ) := siMem_packQR56K gQ
    have hnegG := siMem_negK hgS
    have hcBS : siMem (siPackQR56K cB) (qrVal cB : ℝ) := siMem_packQR56K cB
    have hcCS : siMem (siPackQR56K cC) (qrVal cC : ℝ) := siMem_packQR56K cC
    have hc4m : siMem c4Mm1Pi (4 * mm1 / Real.pi) := a4Mm1Pi_mem
    have hcg0 : siMem cGchi0 gchi0R := aGchi0_mem
    have hcg1 : siMem cGchi1 gchi1R := aGchi1_mem
    have hc8m : siMem c8Mm1 (8 * mm1) := a8Mm1_mem
    have hcoef : ∀ (k : Fin 6) (yk : SI), siMem yk (x k) →
        siMem (Bool.casesOn (decide (k = 0))
          (Bool.casesOn (lm k) (siMul56K c4Mm1Pi (siNegK (siPackQR56K gQ)))
            (siMul56K (siAddK cGchi0 (siMul56K yk cGchi1)) (siNegK (siPackQR56K gQ))))
          (siAddK (Bool.casesOn (lm k) (siMul56K c4Mm1Pi (siNegK (siPackQR56K gQ)))
            (siMul56K (siAddK cGchi0 (siMul56K yk cGchi1)) (siNegK (siPackQR56K gQ)))) (siPackQR56K
              cB)))
          (caaCoef gQ lm 0 cB k x) := fun k yk hyk => by
      have hbase : siMem (Bool.casesOn (lm k) (siMul56K c4Mm1Pi (siNegK (siPackQR56K gQ)))
            (siMul56K (siAddK cGchi0 (siMul56K yk cGchi1)) (siNegK (siPackQR56K gQ))))
          (if lm k then (gchi0R + x k * gchi1R) * -(qrVal gQ : ℝ) else (4 * mm1 / Real.pi) * -(qrVal
            gQ : ℝ)) := by
        cases hlk : lm k <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact siMem_mul56K hc4m hnegG
        · exact siMem_mul56K (siMem_addK hcg0 (siMem_mul56K hyk hcg1)) hnegG
      unfold caaCoef
      by_cases hk0 : k = 0
      · subst hk0; simp only [decide_true, ↓reduceIte]; exact siMem_addK hbase hcBS
      · simp only [hk0, decide_false, ↓reduceIte, add_zero]; exact hbase
    have hvol : siMem (siMul56K sD (siMul56K (siPackQR56K gQ) (siPackQR56K ⟨1, 11⟩)))
        (Real.sqrt (deltaXY x) * ((qrVal gQ : ℝ) / 12)) :=
      siEq (siMem_mul56K hsD (siMem_mul56K hgS (siMem_packQR56K ⟨1, 11⟩))) (by
        have h12 : (qrToQ ⟨1, 11⟩ : ℝ) = 1 / 12 := by rw [qrToQ_def]; norm_num
        rw [h12]; ring)
    have hbase := siMem_addK (siMem_addK hvol (siMem_mul56K hc8m hgS)) hcCS
    have hatn : ∀ {a b : ℝ}, 0 < a → atn2 a b = Real.arctan (b / a) := fun {a b} ha => by
      rw [atn2]; split_ifs with h1 h2 h3
      · rfl
      · have hba : 0 < b / a := div_pos h2 ha
        rw [show a / b = (b / a)⁻¹ from by field_simp, Real.arctan_inv_of_pos hba]; ring
      · have hz : 0 < -(b / a) := by rw [neg_pos]; exact div_neg_of_neg_of_pos h3 ha
        rw [show a / b = -(-(b / a))⁻¹ from by field_simp, Real.arctan_neg, Real.arctan_inv_of_pos
          hz,
            show b / a = -(-(b / a)) by ring, Real.arctan_neg]; ring
      · have hb0 : b = 0 := by linarith
        rw [hb0] at h1; simp at h1; linarith
    have hd_eq : ∀ (p : Fin 6 → Fin 6) (d : ℝ),
        deltaX (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2))
          (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5)) = deltaXY x →
        deltaX4 (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2))
          (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5)) = d →
        Real.pi / 2 + Real.arctan (-d / Real.sqrt (4 * (x (p 0) * x (p 0)) * deltaXY x)) =
          dihY (x (p 0)) (x (p 1)) (x (p 2)) (x (p 3)) (x (p 4)) (x (p 5)) := fun p d hd1 hd2 => by
      have hr : 0 < Real.sqrt (4 * (x (p 0) * x (p 0)) * deltaXY x) :=
        Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (mul_pos (hxp (p 0)) (hxp (p 0)))) hD_pos)
      unfold dihY dihXf; rw [hd1, hd2, hatn hr]
    have e0 := hd_eq (vec6 0 1 2 3 4 5) (deltaX4 (x 0*x 0) (x 1*x 1) (x 2*x 2) (x 3*x 3) (x 4*x 4)
      (x 5*x 5)) (by simp [vec6, deltaXY]) rfl
    have e1 := hd_eq (vec6 1 2 0 4 5 3) (deltaX4 (x 1*x 1) (x 2*x 2) (x 0*x 0) (x 4*x 4) (x 5*x 5)
      (x 3*x 3)) (by simp [vec6, deltaXY, deltaX]; ring) rfl
    have e2 := hd_eq (vec6 2 0 1 5 3 4) (deltaX4 (x 2*x 2) (x 0*x 0) (x 1*x 1) (x 5*x 5) (x 3*x 3)
      (x 4*x 4)) (by simp [vec6, deltaXY, deltaX]; ring) rfl
    have e3 := hd_eq (vec6 3 2 4 0 5 1) (deltaX4 (x 3*x 3) (x 2*x 2) (x 4*x 4) (x 0*x 0) (x 5*x 5)
      (x 1*x 1)) (by simp [vec6, deltaXY, deltaX]; ring) rfl
    have e4 := hd_eq (vec6 4 0 5 1 3 2) (deltaX4 (x 4*x 4) (x 0*x 0) (x 5*x 5) (x 1*x 1) (x 3*x 3)
      (x 2*x 2)) (by simp [vec6, deltaXY, deltaX]; ring) rfl
    have e5 := hd_eq (vec6 5 0 4 2 3 1) (deltaX4 (x 5*x 5) (x 0*x 0) (x 4*x 4) (x 2*x 2) (x 3*x 3)
      (x 1*x 1)) (by simp [vec6, deltaXY, deltaX]; ring) rfl
    dsimp only [vec6] at e0 e1 e2 e3 e4 e5
    rw [e0] at hdih0; rw [e1] at hdih1; rw [e2] at hdih2; rw [e3] at hdih3; rw [e4] at hdih4; rw
      [e5] at hdih5
    have hfin := siMem_addK (siMem_addK (siMem_addK (siMem_addK (siMem_addK (siMem_addK hbase
      (siMem_mul56K hdih0 (hcoef 0 y0 hy0)))
      (siMem_mul56K hdih1 (hcoef 1 y1 hy1)))
      (siMem_mul56K hdih2 (hcoef 2 y2 hy2)))
      (siMem_mul56K hdih3 (hcoef 3 y3 hy3)))
      (siMem_mul56K hdih4 (hcoef 4 y4 hy4)))
      (siMem_mul56K hdih5 (hcoef 5 y5 hy5))
    have hposF := siPosB_sound hfin hpos
    unfold caaF; simp only [dihYPerm]; linarith

private theorem boxEqDim_sound {b : CBox6} {ax : Fin 6} (h : boxEqDim b ax = true) :
    b.lo ax = b.hi ax := by
  unfold boxEqDim at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  cases hl : b.lo ax; cases hh : b.hi ax
  simp only [hl, hh] at h; rw [h.1, h.2]

private theorem pinBox_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (ax : Fin 6) (toHi : Bool) :
    (tBox (pinBox b ax toHi)).mem
      (Function.update x ax (qrVal (if toHi then b.hi ax else b.lo ax) : ℝ)) := fun i => by
  by_cases hi : i = ax
  · subst hi; simp only [Function.update_self, tBox, pinBox, ↓reduceIte]; exact ⟨le_rfl, le_rfl⟩
  · simp only [Function.update_of_ne hi, tBox, pinBox, hi, ↓reduceIte]; exact hx i

private theorem pinBox_pos {b : CBox6} (hpos : ∀ i : Fin 6, 0 < (qrVal (b.lo i) : ℝ))
    (hv : ∀ i : Fin 6, (qrVal (b.lo i) : ℝ) ≤ (qrVal (b.hi i) : ℝ))
    (ax : Fin 6) (toHi : Bool) :
    ∀ i : Fin 6, 0 < (qrVal ((pinBox b ax toHi).lo i) : ℝ) := fun i => by
  by_cases hi : i = ax
  · subst hi; simp only [pinBox, ↓reduceIte]
    cases toHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hpos i
    · exact lt_of_lt_of_le (hpos i) (hv i)
  · simp only [pinBox, hi, ↓reduceIte]; exact hpos i

/-- Pointwise strict-concavity predicate along slot `1` on `tBox b`. -/
def D2Slot1OK (gQ : QR) (lm : Fin 6 → Bool) (bIdx : Fin 6) (cB : QR) (b : CBox6) : Prop :=
  ∀ x, (tBox b).mem x →
    0 < deltaXY x ∧
    0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) ∧
    0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
    0 < caaD2Target gQ lm bIdx cB x

theorem d2Slot1_of_depth {gQ : QR} {lmG lm : Fin 6 → Bool} {bIdx : Fin 6} {cB cC : QR}
    {d : Nat} {b : CBox6}
    (hchk : checkD2Slot1AA1Depth (packConcavAA1Cfg gQ lmG cB cC) lm bIdx d b = true) :
    D2Slot1OK gQ lm bIdx cB b :=
  checkD2Slot1AA1Depth_sound gQ lmG lm bIdx cB cC d b hchk

private theorem tBox_mem_mk6 {l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR} {y : Fin 6 → ℝ}
    (c0 : (qrVal l0 : ℝ) ≤ y 0 ∧ y 0 ≤ (qrVal h0 : ℝ))
    (c1 : (qrVal l1 : ℝ) ≤ y 1 ∧ y 1 ≤ (qrVal h1 : ℝ))
    (c2 : (qrVal l2 : ℝ) ≤ y 2 ∧ y 2 ≤ (qrVal h2 : ℝ))
    (c3 : (qrVal l3 : ℝ) ≤ y 3 ∧ y 3 ≤ (qrVal h3 : ℝ))
    (c4 : (qrVal l4 : ℝ) ≤ y 4 ∧ y 4 ≤ (qrVal h4 : ℝ))
    (c5 : (qrVal l5 : ℝ) ≤ y 5 ∧ y 5 ≤ (qrVal h5 : ℝ)) :
    (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem y := fun j =>
  match j with
  | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2
  | ⟨3, _⟩ => c3 | ⟨4, _⟩ => c4 | ⟨5, _⟩ => c5

private theorem checkD2Slot1TreeAux_sound (gQ : QR) (lmG lm : Fin 6 → Bool) (bIdx : Fin 6) (cB cC :
  QR) :
    ∀ (t : SplitTree) (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR),
      checkD2Slot1TreeAux (packConcavAA1Cfg gQ lmG cB cC)
        (lm 0) (lm 1) (lm 2) (lm 3) (lm 4) (lm 5) bIdx.val t
        l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 = true →
      D2Slot1OK gQ lm bIdx cB ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩
  | .leaf, l0, l1, l2, l3, l4, l5, h0, h1, h2, h3, h4, h5, hchk, x, hx => by
      unfold checkD2Slot1TreeAux at hchk
      cases he : evalD2Slot1AA1Flat (packConcavAA1Cfg gQ lmG cB cC)
          (lm 0) (lm 1) (lm 2) (lm 3) (lm 4) (lm 5) bIdx.val
          l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 with
      | none => rw [he] at hchk; cases hchk
      | some r =>
          rw [he] at hchk
          obtain ⟨hD, hUa, hUb, hmem⟩ := evalD2Slot1AA1Flat_sound gQ lmG lm bIdx cB cC
            l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 r he hx
          exact ⟨hD, hUa, hUb, aaPosB_pos (fun i => (boxU_spec hx i).1) hmem hchk⟩
  | .node dim mid tl tr, l0, l1, l2, l3, l4, l5, h0, h1, h2, h3, h4, h5, hchk, x, hx => by
      have c0 : (qrVal l0 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrVal h0 : ℝ) := hx 0
      have c1 : (qrVal l1 : ℝ) ≤ x 1 ∧ x 1 ≤ (qrVal h1 : ℝ) := hx 1
      have c2 : (qrVal l2 : ℝ) ≤ x 2 ∧ x 2 ≤ (qrVal h2 : ℝ) := hx 2
      have c3 : (qrVal l3 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrVal h3 : ℝ) := hx 3
      have c4 : (qrVal l4 : ℝ) ≤ x 4 ∧ x 4 ≤ (qrVal h4 : ℝ) := hx 4
      have c5 : (qrVal l5 : ℝ) ≤ x 5 ∧ x 5 ≤ (qrVal h5 : ℝ) := hx 5
      unfold checkD2Slot1TreeAux at hchk
      match dim with
      | 0 =>
          simp only [Bool.and_eq_true] at hchk
          exact (le_total (x 0) (qrVal mid : ℝ)).elim
            (fun hle => checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC tl _ _ _ _ _ _ _ _ _ _ _ _
              hchk.1 x
              (tBox_mem_mk6 ⟨c0.1, hle⟩ c1 c2 c3 c4 c5))
            (fun hge => checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC tr _ _ _ _ _ _ _ _ _ _ _ _
              hchk.2 x
              (tBox_mem_mk6 ⟨hge, c0.2⟩ c1 c2 c3 c4 c5))
      | 1 =>
          simp only [Bool.and_eq_true] at hchk
          exact (le_total (x 1) (qrVal mid : ℝ)).elim
            (fun hle => checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC tl _ _ _ _ _ _ _ _ _ _ _ _
              hchk.1 x
              (tBox_mem_mk6 c0 ⟨c1.1, hle⟩ c2 c3 c4 c5))
            (fun hge => checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC tr _ _ _ _ _ _ _ _ _ _ _ _
              hchk.2 x
              (tBox_mem_mk6 c0 ⟨hge, c1.2⟩ c2 c3 c4 c5))
      | 2 =>
          simp only [Bool.and_eq_true] at hchk
          exact (le_total (x 2) (qrVal mid : ℝ)).elim
            (fun hle => checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC tl _ _ _ _ _ _ _ _ _ _ _ _
              hchk.1 x
              (tBox_mem_mk6 c0 c1 ⟨c2.1, hle⟩ c3 c4 c5))
            (fun hge => checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC tr _ _ _ _ _ _ _ _ _ _ _ _
              hchk.2 x
              (tBox_mem_mk6 c0 c1 ⟨hge, c2.2⟩ c3 c4 c5))
      | 3 =>
          simp only [Bool.and_eq_true] at hchk
          exact (le_total (x 3) (qrVal mid : ℝ)).elim
            (fun hle => checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC tl _ _ _ _ _ _ _ _ _ _ _ _
              hchk.1 x
              (tBox_mem_mk6 c0 c1 c2 ⟨c3.1, hle⟩ c4 c5))
            (fun hge => checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC tr _ _ _ _ _ _ _ _ _ _ _ _
              hchk.2 x
              (tBox_mem_mk6 c0 c1 c2 ⟨hge, c3.2⟩ c4 c5))
      | 4 =>
          simp only [Bool.and_eq_true] at hchk
          exact (le_total (x 4) (qrVal mid : ℝ)).elim
            (fun hle => checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC tl _ _ _ _ _ _ _ _ _ _ _ _
              hchk.1 x
              (tBox_mem_mk6 c0 c1 c2 c3 ⟨c4.1, hle⟩ c5))
            (fun hge => checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC tr _ _ _ _ _ _ _ _ _ _ _ _
              hchk.2 x
              (tBox_mem_mk6 c0 c1 c2 c3 ⟨hge, c4.2⟩ c5))
      | _ + 5 =>
          simp only [Bool.and_eq_true] at hchk
          exact (le_total (x 5) (qrVal mid : ℝ)).elim
            (fun hle => checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC tl _ _ _ _ _ _ _ _ _ _ _ _
              hchk.1 x
              (tBox_mem_mk6 c0 c1 c2 c3 c4 ⟨c5.1, hle⟩))
            (fun hge => checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC tr _ _ _ _ _ _ _ _ _ _ _ _
              hchk.2 x
              (tBox_mem_mk6 c0 c1 c2 c3 c4 ⟨hge, c5.2⟩))

theorem d2Slot1_of_tree {gQ : QR} {lmG lm : Fin 6 → Bool} {bIdx : Fin 6} {cB cC : QR}
    {t : SplitTree} {b : CBox6}
    (hchk : checkD2Slot1Tree (packConcavAA1Cfg gQ lmG cB cC) lm bIdx t b = true) :
    D2Slot1OK gQ lm bIdx cB b := by
  have hb_eq : (⟨vec6 (b.lo 0) (b.lo 1) (b.lo 2) (b.lo 3) (b.lo 4) (b.lo 5),
                 vec6 (b.hi 0) (b.hi 1) (b.hi 2) (b.hi 3) (b.hi 4) (b.hi 5)⟩ : CBox6) = b := by
    cases b; congr 1 <;> (funext i; fin_cases i <;> rfl)
  rw [← hb_eq]
  exact checkD2Slot1TreeAux_sound gQ lmG lm bIdx cB cC t
    (b.lo 0) (b.lo 1) (b.lo 2) (b.lo 3) (b.lo 4) (b.lo 5)
    (b.hi 0) (b.hi 1) (b.hi 2) (b.hi 3) (b.hi 4) (b.hi 5) hchk

private theorem d2Slot1_pt_v4 {gQ : QR} {lm : Fin 6 → Bool} {bIdx : Fin 6} {cB : QR}
    (hlm : lm 0 = lm 2 ∧ lm 0 = lm 3 ∧ lm 0 = lm 5)
    (hb : (qrVal cB : ℝ) = 0 ∨ (bIdx = 1 ∨ bIdx = 4))
    (p : Fin 6 → Fin 6)
    (hp : p = vec6 5 1 3 2 4 0 ∨ p = vec6 2 1 0 5 4 3 ∨ p = vec6 3 1 5 0 4 2)
    {x : Fin 6 → ℝ}
    (h : 0 < deltaXY (fun i => x (p i)) ∧
         0 < upsX (x (p 1) * x (p 1)) (x (p 0) * x (p 0)) (x (p 5) * x (p 5)) ∧
         0 < upsX (x (p 1) * x (p 1)) (x (p 2) * x (p 2)) (x (p 3) * x (p 3)) ∧
         0 < caaD2Target gQ lm bIdx cB (fun i => x (p i))) :
    0 < deltaXY x ∧
    0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) ∧
    0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
    0 < caaD2Target gQ lm bIdx cB x := by
  have hc : ∀ k : Fin 6, caaCoef gQ lm bIdx cB k (fun i => x (p i)) = caaCoef gQ lm bIdx cB (p k) x
    := fun k => by
    unfold caaCoef
    have h1 : lm k = lm (p k) := by
      rcases hlm with ⟨h02, h03, h05⟩
      rcases hp with rfl | rfl | rfl <;> fin_cases k <;> simp [vec6, h02] <;>
        first | exact h02.symm.trans h03 | exact h03.symm.trans h02 | exact h02.symm.trans h05 |
          exact h05.symm.trans h02 | exact h03.symm.trans h05 | exact h05.symm.trans h03
    have h2 : (if k = bIdx then (qrVal cB : ℝ) else 0) = (if p k = bIdx then (qrVal cB : ℝ) else 0)
      := by
      rcases hb with h0 | h1b | h4b
      · simp [h0]
      · subst h1b; rcases hp with rfl | rfl | rfl <;> fin_cases k <;> simp [vec6]
      · subst h4b; rcases hp with rfl | rfl | rfl <;> fin_cases k <;> simp [vec6]
    rw [h1, h2]
  have hD : deltaXY (fun i => x (p i)) = deltaXY x := by
    rcases hp with rfl | rfl | rfl <;> simp only [deltaXY, deltaX, vec6] <;> ring
  have hswap : ∀ a b c : ℝ, upsX a b c = upsX a c b := fun a b c => by unfold upsX; ring
  have hdx0 : dXPartY 0 (fun i => x (p i)) = dXPartY (p 0).val x := by
    rcases hp with rfl | rfl | rfl
    · rw [show (vec6 (5 : Fin 6) 1 3 2 4 0 0).val = 5 from rfl]; simp only [vec6, dXPartY, g4dDX1,
      g4dDX6]; ring
    · rw [show (vec6 (2 : Fin 6) 1 0 5 4 3 0).val = 2 from rfl]; simp only [vec6, dXPartY, g4dDX1,
      g4dDX3]; ring
    · rw [show (vec6 (3 : Fin 6) 1 5 0 4 2 0).val = 3 from rfl]; simp only [vec6, dXPartY, g4dDX1,
      deltaX4]; ring
  have hdx1 : dXPartY 1 (fun i => x (p i)) = dXPartY 1 x := by
    rcases hp with rfl | rfl | rfl <;> simp only [vec6, dXPartY, g4dDX2] <;> ring
  have hdx2 : dXPartY 2 (fun i => x (p i)) = dXPartY (p 2).val x := by
    rcases hp with rfl | rfl | rfl
    · rw [show (vec6 (5 : Fin 6) 1 3 2 4 0 2).val = 3 from rfl]; simp only [vec6, dXPartY, g4dDX3,
      deltaX4]; ring
    · rw [show (vec6 (2 : Fin 6) 1 0 5 4 3 2).val = 0 from rfl]; simp only [vec6, dXPartY, g4dDX3,
      g4dDX1]; ring
    · rw [show (vec6 (3 : Fin 6) 1 5 0 4 2 2).val = 5 from rfl]; simp only [vec6, dXPartY, g4dDX3,
      g4dDX6]; ring
  have hdx3 : dXPartY 3 (fun i => x (p i)) = dXPartY (p 3).val x := by
    rcases hp with rfl | rfl | rfl
    · rw [show (vec6 (5 : Fin 6) 1 3 2 4 0 3).val = 2 from rfl]; simp only [vec6, dXPartY, deltaX4,
      g4dDX3]; ring
    · rw [show (vec6 (2 : Fin 6) 1 0 5 4 3 3).val = 5 from rfl]; simp only [vec6, dXPartY, deltaX4,
      g4dDX6]; ring
    · rw [show (vec6 (3 : Fin 6) 1 5 0 4 2 3).val = 0 from rfl]; simp only [vec6, dXPartY, deltaX4,
      g4dDX1]; ring
  have hdx5 : dXPartY 5 (fun i => x (p i)) = dXPartY (p 5).val x := by
    rcases hp with rfl | rfl | rfl
    · rw [show (vec6 (5 : Fin 6) 1 3 2 4 0 5).val = 0 from rfl]; simp only [vec6, dXPartY, g4dDX6,
      g4dDX1]; ring
    · rw [show (vec6 (2 : Fin 6) 1 0 5 4 3 5).val = 3 from rfl]; simp only [vec6, dXPartY, g4dDX6,
      deltaX4]; ring
    · rw [show (vec6 (3 : Fin 6) 1 5 0 4 2 5).val = 2 from rfl]; simp only [vec6, dXPartY, g4dDX6,
      g4dDX3]; ring
  have hT : caaD2Target gQ lm bIdx cB (fun i => x (p i)) = caaD2Target gQ lm bIdx cB x := by
    have hv0 : ((0 : Fin 6) : Nat) = 0 := rfl
    have hv2 : ((2 : Fin 6) : Nat) = 2 := rfl
    have hv3 : ((3 : Fin 6) : Nat) = 3 := rfl
    have hv5 : ((5 : Fin 6) : Nat) = 5 := rfl
    unfold caaD2Target caaDerivAlg1
    rw [hD]
    simp only [hc, hdx0, hdx1, hdx2, hdx3, hdx5]
    rcases hp with rfl | rfl | rfl
    · simp only [vec6, hv0, hv2, hv3, hv5,
                 hswap (x 1 * x 1) (x 5 * x 5) (x 0 * x 0), hswap (x 1 * x 1) (x 3 * x 3) (x 2 * x
                   2)]
      ring
    · simp only [vec6, hv0, hv2, hv3, hv5]
      ring
    · simp only [vec6, hv0, hv2, hv3, hv5,
                 hswap (x 1 * x 1) (x 3 * x 3) (x 2 * x 2), hswap (x 1 * x 1) (x 5 * x 5) (x 0 * x
                   0)]
      ring
  rcases h with ⟨hd, hu1, hu2, ht⟩
  refine ⟨hD ▸ hd, ?_, ?_, hT ▸ ht⟩
  · rcases hp with rfl | rfl | rfl
    · simp only [vec6] at hu1; rwa [hswap] at hu1
    · simpa only [vec6] using hu2
    · simp only [vec6] at hu2; rwa [hswap] at hu2
  · rcases hp with rfl | rfl | rfl
    · simp only [vec6] at hu2; rwa [hswap] at hu2
    · simpa only [vec6] using hu1
    · simp only [vec6] at hu1; rwa [hswap] at hu1

/-- Reduce `D2Slot1OK` on a `V4`-symmetric box (equal bounds on `{0, 2, 3, 5}`) to its 7
canonical midpoint-split orthants `(b0, b2, b3, b5) ∈ {0, 1}^4`. -/
theorem d2Slot1_of_v4_orbits {gQ : QR} {lm : Fin 6 → Bool} {bIdx : Fin 6} {cB : QR}
    (lo1 hi1 lo4 hi4 loW hiW midW : QR)
    (hlm : lm 0 = lm 2 ∧ lm 0 = lm 3 ∧ lm 0 = lm 5)
    (hb : (qrVal cB : ℝ) = 0 ∨ (bIdx = 1 ∨ bIdx = 4))
    (h0000 : D2Slot1OK gQ lm bIdx cB ⟨vec6 loW lo1 loW loW lo4 loW, vec6 midW hi1 midW midW hi4
      midW⟩)
    (h0001 : D2Slot1OK gQ lm bIdx cB ⟨vec6 loW lo1 loW loW lo4 midW, vec6 midW hi1 midW midW hi4
      hiW⟩)
    (h0011 : D2Slot1OK gQ lm bIdx cB ⟨vec6 loW lo1 loW midW lo4 midW, vec6 midW hi1 midW hiW hi4
      hiW⟩)
    (h0101 : D2Slot1OK gQ lm bIdx cB ⟨vec6 loW lo1 midW loW lo4 midW, vec6 midW hi1 hiW midW hi4
      hiW⟩)
    (h0110 : D2Slot1OK gQ lm bIdx cB ⟨vec6 loW lo1 midW midW lo4 loW, vec6 midW hi1 hiW hiW hi4
      midW⟩)
    (h0111 : D2Slot1OK gQ lm bIdx cB ⟨vec6 loW lo1 midW midW lo4 midW, vec6 midW hi1 hiW hiW hi4
      hiW⟩)
    (h1111 : D2Slot1OK gQ lm bIdx cB ⟨vec6 midW lo1 midW midW lo4 midW, vec6 hiW hi1 hiW hiW hi4
      hiW⟩) :
    D2Slot1OK gQ lm bIdx cB ⟨vec6 loW lo1 loW loW lo4 loW, vec6 hiW hi1 hiW hiW hi4 hiW⟩ := by
  intro x hx
  have hx0 : (qrVal loW : ℝ) ≤ x 0 ∧ x 0 ≤ (qrVal hiW : ℝ) := hx 0
  have hx1 : (qrVal lo1 : ℝ) ≤ x 1 ∧ x 1 ≤ (qrVal hi1 : ℝ) := hx 1
  have hx2 : (qrVal loW : ℝ) ≤ x 2 ∧ x 2 ≤ (qrVal hiW : ℝ) := hx 2
  have hx3 : (qrVal loW : ℝ) ≤ x 3 ∧ x 3 ≤ (qrVal hiW : ℝ) := hx 3
  have hx4 : (qrVal lo4 : ℝ) ≤ x 4 ∧ x 4 ≤ (qrVal hi4 : ℝ) := hx 4
  have hx5 : (qrVal loW : ℝ) ≤ x 5 ∧ x 5 ≤ (qrVal hiW : ℝ) := hx 5
  have mkMem : ∀ {l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR} {y : Fin 6 → ℝ},
      ((qrVal l0 : ℝ) ≤ y 0 ∧ y 0 ≤ (qrVal h0 : ℝ)) →
      ((qrVal l1 : ℝ) ≤ y 1 ∧ y 1 ≤ (qrVal h1 : ℝ)) →
      ((qrVal l2 : ℝ) ≤ y 2 ∧ y 2 ≤ (qrVal h2 : ℝ)) →
      ((qrVal l3 : ℝ) ≤ y 3 ∧ y 3 ≤ (qrVal h3 : ℝ)) →
      ((qrVal l4 : ℝ) ≤ y 4 ∧ y 4 ≤ (qrVal h4 : ℝ)) →
      ((qrVal l5 : ℝ) ≤ y 5 ∧ y 5 ≤ (qrVal h5 : ℝ)) →
      (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem y :=
    fun a0 a1 a2 a3 a4 a5 i => by
      match i with
      | ⟨0, _⟩ => exact a0 | ⟨1, _⟩ => exact a1 | ⟨2, _⟩ => exact a2
      | ⟨3, _⟩ => exact a3 | ⟨4, _⟩ => exact a4 | ⟨5, _⟩ => exact a5
  have hmem : ∀ {p : Fin 6 → Fin 6} {b : CBox6},
      (p = vec6 5 1 3 2 4 0 ∨ p = vec6 2 1 0 5 4 3 ∨ p = vec6 3 1 5 0 4 2) →
      D2Slot1OK gQ lm bIdx cB b → (tBox b).mem (fun i => x (p i)) → _ :=
    fun hp hok hm => d2Slot1_pt_v4 hlm hb _ hp (hok _ hm)
  by_cases c0 : x 0 ≤ (qrVal midW : ℝ) <;> by_cases c2 : x 2 ≤ (qrVal midW : ℝ) <;>
    by_cases c3 : x 3 ≤ (qrVal midW : ℝ) <;> by_cases c5 : x 5 ≤ (qrVal midW : ℝ)
  · exact h0000 x (mkMem ⟨hx0.1, c0⟩ hx1 ⟨hx2.1, c2⟩ ⟨hx3.1, c3⟩ hx4 ⟨hx5.1, c5⟩)
  · exact h0001 x (mkMem ⟨hx0.1, c0⟩ hx1 ⟨hx2.1, c2⟩ ⟨hx3.1, c3⟩ hx4 ⟨le_of_not_ge c5, hx5.2⟩)
  · exact hmem (Or.inr (Or.inl rfl)) h0001 (mkMem ⟨hx2.1, c2⟩ hx1 ⟨hx0.1, c0⟩ ⟨hx5.1, c5⟩ hx4
    ⟨le_of_not_ge c3, hx3.2⟩)
  · exact h0011 x (mkMem ⟨hx0.1, c0⟩ hx1 ⟨hx2.1, c2⟩ ⟨le_of_not_ge c3, hx3.2⟩ hx4 ⟨le_of_not_ge c5,
    hx5.2⟩)
  · exact hmem (Or.inr (Or.inr rfl)) h0001 (mkMem ⟨hx3.1, c3⟩ hx1 ⟨hx5.1, c5⟩ ⟨hx0.1, c0⟩ hx4
    ⟨le_of_not_ge c2, hx2.2⟩)
  · exact h0101 x (mkMem ⟨hx0.1, c0⟩ hx1 ⟨le_of_not_ge c2, hx2.2⟩ ⟨hx3.1, c3⟩ hx4 ⟨le_of_not_ge c5,
    hx5.2⟩)
  · exact h0110 x (mkMem ⟨hx0.1, c0⟩ hx1 ⟨le_of_not_ge c2, hx2.2⟩ ⟨le_of_not_ge c3, hx3.2⟩ hx4
    ⟨hx5.1, c5⟩)
  · exact h0111 x (mkMem ⟨hx0.1, c0⟩ hx1 ⟨le_of_not_ge c2, hx2.2⟩ ⟨le_of_not_ge c3, hx3.2⟩ hx4
    ⟨le_of_not_ge c5, hx5.2⟩)
  · exact hmem (Or.inl rfl) h0001 (mkMem ⟨hx5.1, c5⟩ hx1 ⟨hx3.1, c3⟩ ⟨hx2.1, c2⟩ hx4 ⟨le_of_not_ge
    c0, hx0.2⟩)
  · exact hmem (Or.inr (Or.inl rfl)) h0110 (mkMem ⟨hx2.1, c2⟩ hx1 ⟨le_of_not_ge c0, hx0.2⟩
    ⟨le_of_not_ge c5, hx5.2⟩ hx4 ⟨hx3.1, c3⟩)
  · exact hmem (Or.inl rfl) h0101 (mkMem ⟨hx5.1, c5⟩ hx1 ⟨le_of_not_ge c3, hx3.2⟩ ⟨hx2.1, c2⟩ hx4
    ⟨le_of_not_ge c0, hx0.2⟩)
  · exact hmem (Or.inr (Or.inl rfl)) h0111 (mkMem ⟨hx2.1, c2⟩ hx1 ⟨le_of_not_ge c0, hx0.2⟩
    ⟨le_of_not_ge c5, hx5.2⟩ hx4 ⟨le_of_not_ge c3, hx3.2⟩)
  · exact hmem (Or.inl rfl) h0011 (mkMem ⟨hx5.1, c5⟩ hx1 ⟨hx3.1, c3⟩ ⟨le_of_not_ge c2, hx2.2⟩ hx4
    ⟨le_of_not_ge c0, hx0.2⟩)
  · exact hmem (Or.inr (Or.inr rfl)) h0111 (mkMem ⟨hx3.1, c3⟩ hx1 ⟨le_of_not_ge c5, hx5.2⟩
    ⟨le_of_not_ge c0, hx0.2⟩ hx4 ⟨le_of_not_ge c2, hx2.2⟩)
  · exact hmem (Or.inl rfl) h0111 (mkMem ⟨hx5.1, c5⟩ hx1 ⟨le_of_not_ge c3, hx3.2⟩ ⟨le_of_not_ge c2,
    hx2.2⟩ hx4 ⟨le_of_not_ge c0, hx0.2⟩)
  · exact h1111 x (mkMem ⟨le_of_not_ge c0, hx0.2⟩ hx1 ⟨le_of_not_ge c2, hx2.2⟩ ⟨le_of_not_ge c3,
    hx3.2⟩ hx4 ⟨le_of_not_ge c5, hx5.2⟩)

theorem d2Slot1_of_split {gQ : QR} {lm : Fin 6 → Bool} {bIdx : Fin 6} {cB : QR} {b : CBox6}
    (dim : Fin 6) (mid : QR)
    (hl : D2Slot1OK gQ lm bIdx cB (boxSplitLeft b dim mid))
    (hr : D2Slot1OK gQ lm bIdx cB (boxSplitRight b dim mid)) :
    D2Slot1OK gQ lm bIdx cB b := fun x hx =>
  (box_split_mem dim mid hx).elim (hl x) (hr x)

theorem d2Slot1_of_sub {gQ : QR} {lm : Fin 6 → Bool} {bIdx : Fin 6} {cB : QR} {b sup : CBox6}
    (hsub : ∀ i : Fin 6, (qrVal (sup.lo i) : ℝ) ≤ (qrVal (b.lo i) : ℝ) ∧
      (qrVal (b.hi i) : ℝ) ≤ (qrVal (sup.hi i) : ℝ))
    (hsup : D2Slot1OK gQ lm bIdx cB sup) :
    D2Slot1OK gQ lm bIdx cB b := fun x hx =>
  hsup x fun i => ⟨le_trans (hsub i).1 (hx i).1, le_trans (hx i).2 (hsub i).2⟩

theorem d2Slot1_of_eq_bIdx_zero {gQ : QR} {lm : Fin 6 → Bool} {bIdx1 bIdx2 : Fin 6} {b : CBox6}
    (h : D2Slot1OK gQ lm bIdx1 ⟨0, 0⟩ b) :
    D2Slot1OK gQ lm bIdx2 ⟨0, 0⟩ b := by
  have hc : ∀ (k : Fin 6) (x : Fin 6 → ℝ),
      caaCoef gQ lm bIdx1 ⟨0, 0⟩ k x = caaCoef gQ lm bIdx2 ⟨0, 0⟩ k x := fun k x => by
    unfold caaCoef
    have h0 : (qrVal ⟨0, 0⟩ : ℝ) = 0 := by unfold qrVal; norm_num
    simp [h0]
  intro x hx
  obtain ⟨hD, hUa, hUb, h2⟩ := h x hx
  refine ⟨hD, hUa, hUb, ?_⟩
  have heq : caaD2Target gQ lm bIdx1 ⟨0, 0⟩ x = caaD2Target gQ lm bIdx2 ⟨0, 0⟩ x := by
    simp only [caaD2Target, caaDerivAlg1, hc]
  rwa [← heq]

theorem d2Axis_reduce_of_ok {gQ : QR} {lm : Fin 6 → Bool} {cB cC : QR}
    {ax : Fin 6} {b : CBox6}
    (hd2 : D2Slot1OK gQ (fun i => lm (tetInv ax i)) (tetPerm ax 0) cB (permBox (tetInv ax) b))
    (hpos : ∀ i : Fin 6, 0 < (qrVal (b.lo i) : ℝ))
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    min (caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.lo ax) : ℝ)))
        (caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.hi ax) : ℝ))) ≤
      caaF gQ lm 0 cB cC x := by
  let inv := tetInv ax
  let lm' : Fin 6 → Bool := fun i => lm (inv i)
  let bIdx' : Fin 6 := tetPerm ax 0
  let x' : Fin 6 → ℝ := fun i => x (inv i)
  let f : ℝ → ℝ := fun t => caaF gQ lm' bIdx' cB cC (Function.update x' 1 t)
  let f' : ℝ → ℝ := fun t => caaDeriv1 gQ lm' bIdx' cB (Function.update x' 1 t)
  have hab : (qrVal (b.lo ax) : ℝ) ≤ (qrVal (b.hi ax) : ℝ) := le_trans (hx ax).1 (hx ax).2
  have hmem_t : ∀ t ∈ Set.Icc (qrVal (b.lo ax) : ℝ) (qrVal (b.hi ax) : ℝ),
      (tBox (permBox inv b)).mem (Function.update x' 1 t) := fun t ht i => by
    by_cases hi : i = 1
    · subst hi; simp only [Function.update_self, tBox, permBox, inv, tetInv_one]; exact ht
    · simp only [Function.update_of_ne hi, tBox, permBox, x']; exact hx (inv i)
  have hpos_t : ∀ t ∈ Set.Icc (qrVal (b.lo ax) : ℝ) (qrVal (b.hi ax) : ℝ),
      ∀ i : Fin 6, 0 < Function.update x' 1 t i := fun t ht i =>
    lt_of_lt_of_le (hpos (inv i)) (hmem_t t ht i).1
  have hmin := min_le_of_second_deriv_nonpos (f := f) (f' := f') hab
    (fun t ht => by
      obtain ⟨hD, hUa, hUb, _⟩ := hd2 _ (hmem_t t ht)
      exact caaF_hasDerivAt_y1 gQ lm' bIdx' cB cC (Function.update x' 1 t) (hpos_t t ht) hD hUa hUb)
    (fun t ht => by
      obtain ⟨hD, hUa, hUb, hpos2⟩ := hd2 _ (hmem_t t ht)
      refine ⟨-caaD2Target gQ lm' bIdx' cB (Function.update x' 1 t) / Real.sqrt (deltaXY
        (Function.update x' 1 t)), ?_, ?_⟩
      · have hd2' := caaDeriv2_hasDerivAt_y1 gQ lm' bIdx' cB (Function.update x' 1 t) (hpos_t t ht)
        hD hUa hUb
        have heq_f : (fun s => caaDeriv1 gQ lm' bIdx' cB (Function.update (Function.update x' 1 t) 1
          s)) = f' := by
          funext s; simp only [f', Function.update_idem]
        simpa only [heq_f, Function.update_self] using hd2'
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _))
    (x ax) (hx ax)
  have hupd : ∀ t : ℝ, Function.update x' 1 t = fun i => Function.update x ax t (inv i) := fun t =>
    funext fun i => by
    by_cases hi : i = 1
    · subst hi; simp only [Function.update_self, inv, tetInv_one]
    · have hne : inv i ≠ ax := fun heq => hi (by
        have := congrArg (tetPerm ax) heq
        simp only [inv, tetPerm_tetInv] at this
        have h1 : tetPerm ax ax = 1 := by fin_cases ax <;> rfl
        exact this.trans h1)
      simp only [Function.update_of_ne hi, Function.update_of_ne hne, x', inv]
  have hfx : f (x ax) = caaF gQ lm 0 cB cC x := by
    dsimp only [f]; rw [hupd (x ax), show Function.update x ax (x ax) = x from
      Function.update_eq_self ax x]
    exact caaF_tetInv ax gQ lm cB cC x
  have hfa : f (qrVal (b.lo ax) : ℝ) = caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.lo ax) :
    ℝ)) := by
    dsimp only [f]; rw [hupd]; exact caaF_tetInv ax gQ lm cB cC _
  have hfb : f (qrVal (b.hi ax) : ℝ) = caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.hi ax) :
    ℝ)) := by
    dsimp only [f]; rw [hupd]; exact caaF_tetInv ax gQ lm cB cC _
  rwa [hfx, hfa, hfb] at hmin

theorem concav_step_of_ok {gQ : QR} {lm : Fin 6 → Bool} {cB cC : QR} {ax : Fin 6} {b : CBox6}
    (hpos : ∀ i : Fin 6, 0 < (qrVal (b.lo i) : ℝ))
    (hd2 : D2Slot1OK gQ (fun i => lm (tetInv ax i)) (tetPerm ax 0) cB (permBox (tetInv ax) b))
    (hlo : ∀ x, (tBox (pinBox b ax false)).mem x → 0 < restGamma4Target ⟨gQ, lm, cB, cC, false⟩ x)
    (hhi : ∀ x, (tBox (pinBox b ax true)).mem x → 0 < restGamma4Target ⟨gQ, lm, cB, cC, false⟩ x) :
    ∀ x, (tBox b).mem x → 0 < restGamma4Target ⟨gQ, lm, cB, cC, false⟩ x := fun x hx => by
  have hv : ∀ i : Fin 6, (qrVal (b.lo i) : ℝ) ≤ (qrVal (b.hi i) : ℝ) := fun i => le_trans (hx i).1
    (hx i).2
  rw [← caaF_eq_restGamma4Target]
  have hpL : 0 < caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.lo ax) : ℝ)) := by
    rw [caaF_eq_restGamma4Target]; exact hlo _ (pinBox_mem hx ax false)
  have hpH : 0 < caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.hi ax) : ℝ)) := by
    rw [caaF_eq_restGamma4Target]; exact hhi _ (pinBox_mem hx ax true)
  exact lt_of_lt_of_le (lt_min hpL hpH) (d2Axis_reduce_of_ok hd2 hpos hx)

theorem checkCornersOnly_sound (gQ : QR) (lm : Fin 6 → Bool) (cB cC : QR) :
    ∀ (axes : List (Fin 6)) (b : CBox6),
      checkCornersOnly gQ lm cB cC axes b = true →
      (∀ i : Fin 6, 0 < (qrVal (b.lo i) : ℝ)) →
      (∀ ax ∈ axes, ∀ y, (tBox b).mem y →
        min (caaF gQ lm 0 cB cC (Function.update y ax (qrVal (b.lo ax) : ℝ)))
            (caaF gQ lm 0 cB cC (Function.update y ax (qrVal (b.hi ax) : ℝ))) ≤
          caaF gQ lm 0 cB cC y) →
      ∀ x, (tBox b).mem x → 0 < restGamma4Target ⟨gQ, lm, cB, cC, false⟩ x
  | [], b, hchk, hpos, _, x, hx => by
      rw [← caaF_eq_restGamma4Target]
      exact checkCornerG4_sound gQ lm cB cC b hchk hx (fun i => lt_of_lt_of_le (hpos i) (hx i).1)
  | ax :: rest, b, hchk, hpos, hconc, x, hx => by
      unfold checkCornersOnly at hchk
      have hv : ∀ i : Fin 6, (qrVal (b.lo i) : ℝ) ≤ (qrVal (b.hi i) : ℝ) := fun i => le_trans (hx
        i).1 (hx i).2
      have hsub_conc : ∀ (toHi : Bool), ∀ ax' ∈ rest, ∀ y, (tBox (pinBox b ax toHi)).mem y →
          min (caaF gQ lm 0 cB cC (Function.update y ax' (qrVal ((pinBox b ax toHi).lo ax') : ℝ)))
              (caaF gQ lm 0 cB cC (Function.update y ax' (qrVal ((pinBox b ax toHi).hi ax') : ℝ))) ≤
            caaF gQ lm 0 cB cC y := fun toHi ax' hmem y hy => by
        have hy_b : (tBox b).mem y := fun i => by
          have hi := hy i
          by_cases he : i = ax
          · subst he; simp only [tBox, pinBox, ↓reduceIte] at hi
            cases toHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi
            · exact ⟨hi.1, le_trans hi.2 (hv i)⟩
            · exact ⟨le_trans (hv i) hi.1, hi.2⟩
          · simp only [tBox, pinBox, he, ↓reduceIte] at hi; exact hi
        by_cases he : ax' = ax
        · subst he
          simp only [pinBox, ↓reduceIte]
          have hyeq : y ax' = (qrVal (if toHi then b.hi ax' else b.lo ax') : ℝ) := by
            have := hy ax'; simp only [tBox, pinBox, ↓reduceIte] at this; exact le_antisymm this.2
              this.1
          change min (caaF gQ lm 0 cB cC (Function.update y ax' _)) (caaF gQ lm 0 cB cC
            (Function.update y ax' _)) ≤ caaF gQ lm 0 cB cC y
          rw [← hyeq, Function.update_eq_self, min_self]
        · have hc := hconc ax' (List.mem_cons_of_mem ax hmem) y hy_b
          simpa only [pinBox, he, ↓reduceIte] using hc
      cases heq : boxEqDim b ax with
      | true =>
        rw [heq] at hchk; dsimp only at hchk
        exact checkCornersOnly_sound gQ lm cB cC rest b hchk hpos
          (fun ax' hm y hy => hconc ax' (List.mem_cons_of_mem ax hm) y hy) x hx
      | false =>
        rw [heq] at hchk; simp only [Bool.and_eq_true] at hchk
        rw [← caaF_eq_restGamma4Target]
        have hpL : 0 < caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.lo ax) : ℝ)) := by
          rw [caaF_eq_restGamma4Target]
          exact checkCornersOnly_sound gQ lm cB cC rest (pinBox b ax false) hchk.1
            (pinBox_pos hpos hv ax false) (hsub_conc false) _ (pinBox_mem hx ax false)
        have hpH : 0 < caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.hi ax) : ℝ)) := by
          rw [caaF_eq_restGamma4Target]
          exact checkCornersOnly_sound gQ lm cB cC rest (pinBox b ax true) hchk.2
            (pinBox_pos hpos hv ax true) (hsub_conc true) _ (pinBox_mem hx ax true)
        exact lt_of_lt_of_le (lt_min hpL hpH) (hconc ax (List.mem_cons_self ..) x hx)

/-- **Master Theorem**: certifies `0 < restGamma4Target ⟨gQ, lm, cB, cC, false⟩ x` on `tBox b`. -/
theorem checkConcavClose_sound (gQ : QR) (lm : Fin 6 → Bool) (cB cC : QR) (fuel : Nat) :
    ∀ (axes : List (Fin 6)) (b : CBox6),
      checkConcavClose (packConcavAA1Cfg gQ lm cB cC) fuel axes b = true →
      (∀ i : Fin 6, 0 < (qrVal (b.lo i) : ℝ)) →
      ∀ x, (tBox b).mem x → 0 < restGamma4Target ⟨gQ, lm, cB, cC, false⟩ x
  | [], b, hchk, hpos, x, hx => by
      rw [← caaF_eq_restGamma4Target]
      exact checkCornerG4_sound gQ lm cB cC b hchk hx (fun i => lt_of_lt_of_le (hpos i) (hx i).1)
  | ax :: rest, b, hchk, hpos, x, hx => by
      rw [← caaF_eq_restGamma4Target]
      unfold checkConcavClose at hchk
      have hv : ∀ i : Fin 6, (qrVal (b.lo i) : ℝ) ≤ (qrVal (b.hi i) : ℝ) := fun i => le_trans (hx
        i).1 (hx i).2
      cases heq : boxEqDim b ax with
      | true =>
        rw [heq] at hchk; dsimp only at hchk
        exact caaF_eq_restGamma4Target gQ lm cB cC x ▸
          checkConcavClose_sound gQ lm cB cC fuel rest b hchk hpos x hx
      | false =>
        rw [heq] at hchk; simp only [Bool.and_eq_true] at hchk
        obtain ⟨⟨hd2, hlo⟩, hhi⟩ := hchk
        have hlo_pos : 0 < caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.lo ax) : ℝ)) :=
          (caaF_eq_restGamma4Target gQ lm cB cC _) ▸
            checkConcavClose_sound gQ lm cB cC fuel rest (pinBox b ax false) hlo
              (pinBox_pos hpos hv ax false) _ (pinBox_mem hx ax false)
        have hhi_pos : 0 < caaF gQ lm 0 cB cC (Function.update x ax (qrVal (b.hi ax) : ℝ)) :=
          (caaF_eq_restGamma4Target gQ lm cB cC _) ▸
            checkConcavClose_sound gQ lm cB cC fuel rest (pinBox b ax true) hhi
              (pinBox_pos hpos hv ax true) _ (pinBox_mem hx ax true)
        exact lt_of_lt_of_le (lt_min hlo_pos hhi_pos) (checkD2AxisAA1_reduce gQ lm cB cC ax fuel b
          hd2 hpos hx)

end Kepler.Nli.RestCompact.ConcavAA1
