/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.Gamma3fAnalytic56Core
public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Bridge

/-!
# Gamma3f Analytic56Sound

Kepler.Nli.Engines.RestCompact.Gamma3fAnalytic56Sound — Soundness of `Gamma3fAnalytic56Core`.

Proves (True Standard Three, 0 `sorryAx`, 0 `native_decide`):
1. Exact 56-bit constant enclosures for `g3Sqrt2`, `g3Inv2s2`, `g3C1_12`, `g3C6Mm1`, `g3C2Mm1Pi`,
etc.
2. Exact 3-var Schläfli-collapsed `partial1` identity for `gamma3fTarget` via ONE symmetric
   `hasDerivAt_g3_axis` lemma (1 `field_simp; ring` closes all 6 `atan` cancellations!).
3. Exact `G1` 3-variable 1-jet soundness (`g1Add`, `g1Sub`, `g1Mul`, `g1InvWith`, `g3AlgG1_encl`).
4. `evalGamma3fAJ_encl` and `checkGamma3fTree_sound` (exact drop-in matching
`gamma3f_tree_sound_flat56`!).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def boxValidB boxSplitLeft boxSplitRight
  gchi0R gchi1R)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound


/-! ## 1. Constant `SI` Enclosures -/

private theorem g3Sqrt2_mem : siMem g3Sqrt2 (Real.sqrt 2) := by
  unfold g3Sqrt2 siMem
  have hlo : ((101904826760412361 : ℝ) / (pSNat56 : ℝ)) ^ 2 ≤ 2 := by norm_num [pSNat56]
  have hhi : (2 : ℝ) ≤ ((101904826760412362 : ℝ) / (pSNat56 : ℝ)) ^ 2 := by norm_num [pSNat56]
  constructor
  · have h := Real.sqrt_le_sqrt hlo
    rw [Real.sqrt_sq (by positivity)] at h
    push_cast
    exact h
  · have h := Real.sqrt_le_sqrt hhi
    rw [Real.sqrt_sq (by positivity)] at h
    push_cast
    exact h

private theorem g3Inv2s2_mem : siMem g3Inv2s2 ((2 * Real.sqrt 2)⁻¹) := by
  unfold g3Inv2s2 siMem
  rw [show (2 * Real.sqrt 2)⁻¹ = Real.sqrt 2 / 4 by
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]; linarith]
  have hlo : ((25476206690103090 : ℝ) / (pSNat56 : ℝ) * 4) ^ 2 ≤ 2 := by norm_num [pSNat56]
  have hhi : (2 : ℝ) ≤ ((25476206690103091 : ℝ) / (pSNat56 : ℝ) * 4) ^ 2 := by norm_num [pSNat56]
  exact ⟨by have h := Real.sqrt_le_sqrt hlo; rw [Real.sqrt_sq (by positivity)] at h; linarith,
         by have h := Real.sqrt_le_sqrt hhi; rw [Real.sqrt_sq (by positivity)] at h; linarith⟩

private theorem g3C1_12_mem : siMem g3C1At12 (1 / 12 : ℝ) := by
  unfold g3C1At12 siMem
  constructor <;> norm_num [pSNat56]
private theorem g3C6Mm1_mem : siMem g3C6Mm1 ((8 * mm1) * (3 / 4 : ℝ)) := by
  have hm := a8Mm1_mem; simp only [a8Mm1, AnalyticBase56.si8Mm1, g3C6Mm1, siMem] at hm ⊢;
    constructor <;> (norm_num [pSNat56] at hm ⊢; linarith)
private theorem g3C2Mm1Pi_mem : siMem g3C2Mm1Pi ((4 * mm1 / Real.pi) / 2) := by
  have hm := a4Mm1Pi_mem; unfold a4Mm1Pi AnalyticBase56.si4Mm1Pi siMem at hm; unfold g3C2Mm1Pi
    siMem; constructor <;> (norm_num [pSNat56] at hm ⊢; linarith)
private theorem g3CEight_mem : siMem g3CEight 8 := by unfold g3CEight siMem; constructor <;>
  norm_num [pSNat56]
private theorem g3CHalf_mem : siMem g3CHalf (1 / 2 : ℝ) := by unfold g3CHalf siMem; constructor <;>
  norm_num [pSNat56]
private theorem g3CThree_mem : siMem g3CThree 3 := by unfold g3CThree siMem; constructor <;>
  norm_num [pSNat56]

/-! ## 2. Exact 3-Variable Algebra & Simplified `dihY` / `HasDerivAt` -/

private noncomputable def g3D (a b c : ℝ) : ℝ :=
  2 * upsX (a * a) (b * b) (c * c) - (a * a) * (b * b) * (c * c)

private noncomputable def g3DD (a b c : ℝ) : ℝ :=
  4 * (b * b + c * c - a * a) - (b * b) * (c * c)

private noncomputable def g3D0 (a b c : ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan (-g3DD a b c / (2 * Real.sqrt 2 * Real.sqrt (g3D a b c)))

private noncomputable def g3D3 (a b c : ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan (-(a * (b * b + c * c - a * a)) / (2 * Real.sqrt (g3D a b c)))

private theorem g3_delta_eq (a b c : ℝ) :
    deltaX 2 2 2 (a * a) (b * b) (c * c) = g3D a b c := by
  unfold deltaX g3D upsX; ring

private theorem hd_update_fn (x : Fin 6 → ℝ) (i : Fin 6) :
    HasDerivAt (Function.update x i) (Pi.single i (1 : ℝ)) (x i) := by
  have heq : Function.update x i = fun s => x + (s - x i) • Pi.single i (1 : ℝ) := by
    funext s j; by_cases h : j = i
    · subst h; simp [Pi.single_eq_same]
    · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
  rw [heq]
  have h1 := ((hasDerivAt_id (x i)).sub_const (x i)).smul_const (Pi.single i (1 : ℝ)) |>.const_add x
  refine h1.congr_deriv ?_; simp

private theorem g3_atn2_xpos (a b : ℝ) (ha : 0 < a) : atn2 a b = Real.arctan (b / a) := by
  rw [atn2]; split_ifs with h1 h2 h3
  · rfl
  · rw [show a / b = (b / a)⁻¹ from by field_simp, Real.arctan_inv_of_pos (div_pos h2 ha)]; ring
  · have hz : 0 < -(b / a) := by rw [neg_pos]; exact div_neg_of_neg_of_pos h3 ha
    have h1' : a / b = -(-(b / a))⁻¹ := by field_simp
    have h2' : Real.arctan (b / a) = -Real.arctan (-(b / a)) := by rw [← Real.arctan_neg, neg_neg]
    rw [h1', Real.arctan_neg, Real.arctan_inv_of_pos hz, h2']; ring
  · have hb0 : b = 0 := by linarith
    rw [hb0, abs_zero] at h1; linarith

private theorem partial1_neg_g3 {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ} {i : Fin 6}
    (hf : ContDiffAt ℝ 1 f x) : partial1 i (fun z => -f z) x = -partial1 i f x := by
  rw [show (fun z => -f z) = fun z => (-1 : ℝ) * f z from by funext z; ring]
  rw [partial1_mul contDiffAt_const hf, partial1EqOfHd contDiffAt_const i (hasDerivAt_const _
    (-1))]; ring

private theorem g3_d0_eq {a b c : ℝ} (hD : 0 < g3D a b c) :
    dihY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) a b c = g3D0 a b c := by
  unfold dihY dihXf g3D0 g3DD
  have hr2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hr2, g3_delta_eq a b c]
  have hd4 : deltaX4 2 2 2 (a * a) (b * b) (c * c) =
      4 * (b * b + c * c - a * a) - b * b * (c * c) := by unfold deltaX4; ring
  have hsq : Real.sqrt (4 * 2 * g3D a b c) = 2 * Real.sqrt 2 * Real.sqrt (g3D a b c) := by
    rw [show 4 * 2 * g3D a b c = (2 * Real.sqrt 2) ^ 2 * g3D a b c by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hd4, hsq, g3_atn2_xpos _ _ (by positivity)]

private theorem g3_d3_eq {a b c : ℝ} (ha : 0 < a) (hD : 0 < g3D a b c) :
    dihY a (Real.sqrt 2) b (Real.sqrt 2) c (Real.sqrt 2) = g3D3 a b c := by
  unfold dihY dihXf g3D3
  have hr2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hr2]
  have hd : deltaX (a * a) 2 (b * b) 2 (c * c) 2 = g3D a b c := by unfold deltaX g3D upsX; ring
  have hd4 : deltaX4 (a * a) 2 (b * b) 2 (c * c) 2 =
      a * a * (b * b + c * c - a * a) := by unfold deltaX4; ring
  have hsq : Real.sqrt (4 * (a * a) * g3D a b c) = 2 * a * Real.sqrt (g3D a b c) := by
    rw [show 4 * (a * a) * g3D a b c = (2 * a) ^ 2 * g3D a b c by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hd, hd4, hsq, g3_atn2_xpos _ _ (by positivity)]
  have ha_ne : a ≠ 0 := ne_of_gt ha
  congr 2; field_simp [ha_ne]

private theorem g3_D_swap (a b c : ℝ) : g3D a c b = g3D a b c := by
  unfold g3D upsX
  ring

private theorem g3_d0_sym (a b c : ℝ) : g3D0 a c b = g3D0 a b c := by
  have hdd : g3DD a c b = g3DD a b c := by
    unfold g3DD
    ring
  simp only [g3D0, hdd, g3_D_swap a b c]

private theorem g3_d3_sym (a b c : ℝ) : g3D3 a c b = g3D3 a b c := by
  simp only [g3D3, g3_D_swap a b c, add_comm (c * c) (b * b)]

private theorem g3_D_sym (a b c : ℝ) : g3D b a c = g3D a b c ∧ g3D c a b = g3D a b c := by
  unfold g3D upsX; constructor <;> ring

private theorem g3_ups_sym (a b c : ℝ) :
    upsX (b * b) (a * a) (c * c) = upsX (a * a) (b * b) (c * c) ∧
    upsX (c * c) (a * a) (b * b) = upsX (a * a) (b * b) (c * c) := by
  unfold upsX; constructor <;> ring

private theorem g3_id3 (a b c : ℝ) :
    4 * g3D a b c + (a * a) * (b * b + c * c - a * a) ^ 2 =
      (8 - a * a) * upsX (a * a) (b * b) (c * c) := by
  unfold g3D upsX; ring

private theorem g3_id0 (a b c : ℝ) :
    8 * g3D a b c + (g3DD a b c) ^ 2 =
      (b * b) * (8 - b * b) * (c * c) * (8 - c * c) := by
  unfold g3D g3DD upsX; ring

/-- Exact simplified algebraic part `alg_a` of `√Δ * ∂(gamma3fTarget)/∂y_a`. -/
private noncomputable def g3AlgR (wa wb wc a b c : ℝ) : ℝ :=
  let xa := a * a; let xb := b * b; let xc := c * c
  let c0 := -((4 * mm1 / Real.pi) / 2)
  let r := Real.sqrt 2
  a * g3DD a b c * (1 / 12) +
    (2 * r) * (c0 * a - wa * r) * (xb + xc - xa) * (8 - xa)⁻¹ -
    2 * ((wb * a - wa * b) * b * (xc * (xa + xb - xc)) +
         (wc * a - wa * c) * c * (xb * (xa + xc - xb))) * (upsX xa xb xc)⁻¹

private theorem hd_sq_id (a : ℝ) : HasDerivAt (fun t : ℝ => t * t) (2 * a) a := by
  rw [show (fun t : ℝ => t * t) = fun t : ℝ => t ^ 2 from funext fun t => (sq t).symm]
  exact (hasDerivAt_pow 2 a).congr_deriv (by ring)

/-- `HasDerivAt` for `t ↦ g3D t b c`. -/
private theorem hd_g3D (a b c : ℝ) :
    HasDerivAt (fun t => g3D t b c) (2 * a * g3DD a b c) a := by
  have heq : (fun t => g3D t b c) = fun t =>
      2 * (-(t ^ 2) ^ 2 - (b * b) ^ 2 - (c * c) ^ 2 + 2 * (t ^ 2) * (b * b) +
           2 * (t ^ 2) * (c * c) + 2 * (b * b) * (c * c)) - (t ^ 2) * (b * b) * (c * c) := by
    funext t; unfold g3D upsX; ring
  rw [heq]
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * a) a := (hasDerivAt_pow 2 a).congr_deriv (by ring)
  have h4 : HasDerivAt (fun t : ℝ => (t ^ 2) ^ 2) (2 * (a ^ 2) * (2 * a)) a := by
    have hc := (hasDerivAt_pow 2 (a ^ 2)).comp a ht2
    simpa [Function.comp_def] using hc.congr_deriv (by ring)
  have h := (((h4.neg.sub_const ((b * b) ^ 2)).sub_const ((c * c) ^ 2)).add ((ht2.mul_const (b *
    b)).const_mul 2)
    |>.add ((ht2.mul_const (c * c)).const_mul 2) |>.add_const (2 * (b * b) * (c * c)) |>.const_mul
      2)
    |>.sub ((ht2.mul_const (b * b)).mul_const (c * c))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · dsimp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
  · change _ = 2 * a * (4 * (b * b + c * c - a * a) - b * b * (c * c)); ring

/-- `HasDerivAt` for `t ↦ g3D3 t b c` (self). -/
private theorem hd_g3D3_self {a b c : ℝ} (hD : 0 < g3D a b c)
    (hu : 0 < upsX (a * a) (b * b) (c * c)) (h8 : 0 < 8 - a * a) :
    HasDerivAt (fun t => g3D3 t b c)
      (-(2 * ((b * b + c * c - 3 * (a * a)) * g3D a b c -
              (a * a) * (b * b + c * c - a * a) * g3DD a b c) *
          ((8 - a * a)⁻¹ * (upsX (a * a) (b * b) (c * c))⁻¹)) * (Real.sqrt (g3D a b c))⁻¹) a := by
  have hds := (hd_g3D a b c).sqrt (ne_of_gt hD)
  have ht2 := hd_sq_id a
  have hnum : HasDerivAt (fun t => -(t * (b * b + c * c - t * t)))
      (-(b * b + c * c - 3 * (a * a))) a :=
    (((hasDerivAt_id a).mul (ht2.neg.const_add (b * b + c * c))).neg).congr_deriv (by simp; ring)
  have hat := ((Real.hasDerivAt_arctan _).comp a (hnum.div (hds.const_mul 2) (by
    positivity))).const_add (Real.pi / 2)
  refine hat.congr_deriv ?_
  dsimp only [Pi.div_apply]
  have hsD_ne : Real.sqrt (g3D a b c) ≠ 0 := by positivity
  have hsD_sq : Real.sqrt (g3D a b c) ^ 2 = g3D a b c := Real.sq_sqrt hD.le
  have hD_ne : g3D a b c ≠ 0 := ne_of_gt hD
  have h8_ne : 8 - a * a ≠ 0 := ne_of_gt h8
  have hu_ne : upsX (a * a) (b * b) (c * c) ≠ 0 := ne_of_gt hu
  have hden1 : 1 + (-(a * (b * b + c * c - a * a)) / (2 * Real.sqrt (g3D a b c))) ^ 2 =
      (8 - a * a) * upsX (a * a) (b * b) (c * c) / (4 * g3D a b c) := by
    rw [div_pow, mul_pow, hsD_sq, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hsq : (-(a * (b * b + c * c - a * a))) ^ 2 = (a * a) * (b * b + c * c - a * a) ^ 2 := by
      ring
    rw [hsq]; field_simp [hD_ne]; have := g3_id3 a b c; ring_nf at this ⊢; linarith
  rw [hden1]; field_simp [hsD_ne, hD_ne, h8_ne, hu_ne]
  rw [hsD_sq]; ring

/-- `HasDerivAt` for `t ↦ g3D3 a t c` (other variable). -/
private theorem hd_g3D3_other {a b c : ℝ} (hD : 0 < g3D a b c)
    (hu : 0 < upsX (a * a) (b * b) (c * c)) (h8 : 0 < 8 - a * a) :
    HasDerivAt (fun t => g3D3 a t c)
      (-(2 * (a * b * (2 * g3D a b c - (b * b + c * c - a * a) * g3DD b a c)) *
          ((8 - a * a)⁻¹ * (upsX (a * a) (b * b) (c * c))⁻¹)) * (Real.sqrt (g3D a b c))⁻¹) b := by
  have hdD : HasDerivAt (fun t => g3D a t c) (2 * b * g3DD b a c) b := by
    rw [show (fun t => g3D a t c) = fun t => g3D t a c from funext fun t => (g3_D_sym a t c).1.symm]
    exact hd_g3D b a c
  have hds := hdD.sqrt (ne_of_gt hD)
  have ht2 := hd_sq_id b
  have hnum : HasDerivAt (fun t => -(a * (t * t + c * c - a * a))) (-(2 * a * b)) b :=
    ((((ht2.add_const (c * c)).sub_const (a * a)).const_mul a).neg).congr_deriv (by ring)
  have hat := ((Real.hasDerivAt_arctan _).comp b (hnum.div (hds.const_mul 2) (by
    positivity))).const_add (Real.pi / 2)
  refine hat.congr_deriv ?_
  dsimp only [Pi.div_apply]
  have hsD_ne : Real.sqrt (g3D a b c) ≠ 0 := by positivity
  have hsD_sq : Real.sqrt (g3D a b c) ^ 2 = g3D a b c := Real.sq_sqrt hD.le
  have hD_ne : g3D a b c ≠ 0 := ne_of_gt hD
  have h8_ne : 8 - a * a ≠ 0 := ne_of_gt h8
  have hu_ne : upsX (a * a) (b * b) (c * c) ≠ 0 := ne_of_gt hu
  have hden1 : 1 + (-(a * (b * b + c * c - a * a)) / (2 * Real.sqrt (g3D a b c))) ^ 2 =
      (8 - a * a) * upsX (a * a) (b * b) (c * c) / (4 * g3D a b c) := by
    rw [div_pow, mul_pow, hsD_sq, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hsq : (-(a * (b * b + c * c - a * a))) ^ 2 = (a * a) * (b * b + c * c - a * a) ^ 2 := by
      ring
    rw [hsq]; field_simp [hD_ne]; have := g3_id3 a b c; ring_nf at this ⊢; linarith
  rw [hden1]; field_simp [hsD_ne, hD_ne, h8_ne, hu_ne]
  rw [hsD_sq]; ring

/-- `HasDerivAt` for `t ↦ g3D0 t b c` (self) — exact Schläfli cancellation! -/
private theorem hd_g3D0_self {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hD : 0 < g3D a b c) (h8b : 0 < 8 - b * b) (h8c : 0 < 8 - c * c) :
    HasDerivAt (fun t => g3D0 t b c)
      (2 * Real.sqrt 2 * a / Real.sqrt (g3D a b c)) a := by
  have hds := (hd_g3D a b c).sqrt (ne_of_gt hD)
  have ht2 := hd_sq_id a
  have hnum : HasDerivAt (fun t => -g3DD t b c) (8 * a) a := by
    unfold g3DD
    exact ((((ht2.neg.const_add (b * b + c * c)).const_mul 4).sub_const _).neg).congr_deriv (by
      ring)
  have hat := ((Real.hasDerivAt_arctan _).comp a (hnum.div (hds.const_mul (2 * Real.sqrt 2)) (by
    positivity))).const_add (Real.pi / 2)
  refine hat.congr_deriv ?_
  dsimp only [Pi.div_apply]
  have hsD_ne : Real.sqrt (g3D a b c) ≠ 0 := by positivity
  have hsD_sq : Real.sqrt (g3D a b c) ^ 2 = g3D a b c := Real.sq_sqrt hD.le
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hD_ne : g3D a b c ≠ 0 := ne_of_gt hD
  have hbd_ne : b * b * (8 - b * b) * (c * c) * (8 - c * c) ≠ 0 := by positivity
  have hid := g3_id0 a b c
  have h8b' : 8 - b ^ 2 ≠ 0 := by nlinarith
  have h8c' : 8 - c ^ 2 ≠ 0 := by nlinarith
  have hden1 : 1 + (-g3DD a b c / (2 * Real.sqrt 2 * Real.sqrt (g3D a b c))) ^ 2 =
      b * b * (8 - b * b) * (c * c) * (8 - c * c) / (8 * g3D a b c) := by
    rw [div_pow, mul_pow, mul_pow, hs2_sq, hsD_sq, neg_sq]
    field_simp [hD_ne]; linarith [g3_id0 a b c]
  rw [hden1]; field_simp [hsD_ne, hD_ne, hbd_ne, h8b', h8c', hb.ne', hc.ne']
  rw [hsD_sq, hs2_sq]
  rw [show 8 * g3D a b c - -g3DD a b c ^ 2 = b * b * (8 - b * b) * (c * c) * (8 - c * c) by linarith
    [hid]]
  ring

/-- `HasDerivAt` for `t ↦ g3D0 a t c` (other variable) — exact Schläfli cancellation! -/
private theorem hd_g3D0_other {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hD : 0 < g3D a b c) (h8b : 0 < 8 - b * b) (h8c : 0 < 8 - c * c) :
    HasDerivAt (fun t => g3D0 a t c)
      (-(2 * Real.sqrt 2 * b * g3DD c a b) / (b * b * (8 - b * b) * Real.sqrt (g3D a b c))) b := by
  have hdD : HasDerivAt (fun t => g3D a t c) (2 * b * g3DD b a c) b := by
    rw [show (fun t => g3D a t c) = fun t => g3D t a c from funext fun t => (g3_D_sym a t c).1.symm]
    exact hd_g3D b a c
  have hds := hdD.sqrt (ne_of_gt hD)
  have ht2 := hd_sq_id b
  have hnum : HasDerivAt (fun t => -g3DD a t c) (-(2 * b * (4 - c * c))) b := by
    unfold g3DD
    exact ((((ht2.add_const (c * c)).sub_const (a * a)).const_mul 4).sub (ht2.mul_const (c *
      c))).neg.congr_deriv (by ring)
  have hat := ((Real.hasDerivAt_arctan _).comp b (hnum.div (hds.const_mul (2 * Real.sqrt 2)) (by
    positivity))).const_add (Real.pi / 2)
  refine hat.congr_deriv ?_
  dsimp only [Pi.div_apply]
  have hsD_ne : Real.sqrt (g3D a b c) ≠ 0 := by positivity
  have hsD_sq : Real.sqrt (g3D a b c) ^ 2 = g3D a b c := Real.sq_sqrt hD.le
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hD_ne : g3D a b c ≠ 0 := ne_of_gt hD
  have h8b' : 8 - b ^ 2 ≠ 0 := by nlinarith
  have h8c' : 8 - c ^ 2 ≠ 0 := by nlinarith
  have hb_ne : b * b * (8 - b * b) ≠ 0 := by positivity
  have hc_ne : c * c * (8 - c * c) ≠ 0 := by positivity
  have hden1 : 1 + (-g3DD a b c / (2 * Real.sqrt 2 * Real.sqrt (g3D a b c))) ^ 2 =
      b * b * (8 - b * b) * (c * c) * (8 - c * c) / (8 * g3D a b c) := by
    rw [div_pow, mul_pow, mul_pow, hs2_sq, hsD_sq, neg_sq]
    field_simp [hD_ne]; linarith [g3_id0 a b c]
  rw [hden1]; field_simp [hsD_ne, hD_ne, hb_ne, hc_ne, h8b', h8c', hb.ne', hc.ne']
  rw [hsD_sq, hs2_sq]; unfold g3D g3DD upsX; ring

/-- Master 1-variable Schläfli collapse theorem for `gamma3f` along ANY of its 3 axes!
(One single `field_simp; ring` verifies all 6 `atan` cancellations simultaneously!) -/
private theorem hd_g3_axis (lmA : Bool) (cSubA cC wb wc : ℝ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hD : 0 < g3D a b c) (hu : 0 < upsX (a * a) (b * b) (c * c))
    (h8a : 0 < 8 - a * a) (h8b : 0 < 8 - b * b) (h8c : 0 < 8 - c * c) :
    let waFn (t : ℝ) := (if lmA then -(gchi0R + t * gchi1R) else -(4 * mm1 / Real.pi)) - cSubA
    let c0 := -((4 * mm1 / Real.pi) / 2)
    let f (t : ℝ) := Real.sqrt (g3D t b c) * (1 / 12) + (8 * mm1) * (3 / 4) +
      (g3D0 t b c + g3D0 b c t + g3D0 c t b) * c0 +
      g3D3 t b c * waFn t + g3D3 b c t * wb + g3D3 c b t * wc + cC
    HasDerivAt f (g3AlgR (waFn a) wb wc a b c * (Real.sqrt (g3D a b c))⁻¹ +
      if lmA then g3D3 a b c * (-gchi1R) else 0) a := by
  intro waFn c0 f
  have hDs1 : ∀ t, g3D b c t = g3D t b c := fun t => by unfold g3D upsX; ring
  have hDs2 : ∀ t, g3D c t b = g3D t b c := fun t => by unfold g3D upsX; ring
  have hDs3 : ∀ t, g3D c b t = g3D t b c := fun t => by unfold g3D upsX; ring
  have hd_sD := ((hd_g3D a b c).sqrt (ne_of_gt hD)).mul_const (1 / 12 : ℝ)
  have hd_d0 := hd_g3D0_self hb hc hD h8b h8c
  have hd_d1 := hd_g3D0_other ha hc (by rw [(g3_D_sym a b c).1]; exact hD) h8a h8c
  have hd_d1' := hd_d1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => g3_d0_sym b t c)
  have hd_d2 := hd_g3D0_other (a := c) (b := a) (c := b) ha hb (by rw [(g3_D_sym a b c).2]; exact
    hD) h8a h8b
  have hd_d3 := hd_g3D3_self hD hu h8a
  have hd_d4 := hd_g3D3_other (by rw [(g3_D_sym a b c).1]; exact hD)
    (by rw [(g3_ups_sym a b c).1]; exact hu) h8b
  have hd_d4' := hd_d4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => g3_d3_sym b t c)
  have hd_d5 := hd_g3D3_other (a := c) (b := a) (c := b) (by rw [(g3_D_sym a b c).2]; exact hD)
    (by rw [(g3_ups_sym a b c).2]; exact hu) h8c
  have hd_wa : HasDerivAt waFn (if lmA then -gchi1R else 0) a := by
    cases lmA
    · simp only [waFn, Bool.false_eq_true, ↓reduceIte]
      exact hasDerivAt_const a _
    · simp only [waFn, ↓reduceIte]
      have h := (((hasDerivAt_id a).mul_const gchi1R).const_add gchi0R).neg.sub_const cSubA
      exact h.congr_deriv (by ring)
  have htot := (((hd_sD.add_const ((8 * mm1) * (3 / 4))).add (((hd_d0.add hd_d1').add
    hd_d2).mul_const c0)).add
    (hd_d3.mul hd_wa) |>.add (hd_d4'.mul_const wb) |>.add (hd_d5.mul_const wc)).add_const cC
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    dsimp only [f, Pi.add_apply, Pi.mul_apply]; rw [g3_d3_sym c b t])).congr_deriv ?_
  have hsD_ne : Real.sqrt (g3D a b c) ≠ 0 := by positivity
  have hsD_sq : Real.sqrt (g3D a b c) ^ 2 = g3D a b c := Real.sq_sqrt hD.le
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hD_ne : g3D a b c ≠ 0 := ne_of_gt hD
  have hu_ne : upsX (a * a) (b * b) (c * c) ≠ 0 := ne_of_gt hu
  have h8a_ne : 8 - a * a ≠ 0 := ne_of_gt h8a
  have h8b_ne : 8 - b * b ≠ 0 := ne_of_gt h8b
  have h8c_ne : 8 - c * c ≠ 0 := ne_of_gt h8c
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hDeq1 : g3D b a c = g3D a b c := (g3_D_sym a b c).1
  have hDeq2 : g3D c a b = g3D a b c := (g3_D_sym a b c).2
  have hueq1 : upsX (b * b) (a * a) (c * c) = upsX (a * a) (b * b) (c * c) := (g3_ups_sym a b c).1
  have hueq2 : upsX (c * c) (a * a) (b * b) = upsX (a * a) (b * b) (c * c) := (g3_ups_sym a b c).2
  rw [hDeq1, hDeq2, hueq1, hueq2]
  unfold g3AlgR
  dsimp only [waFn, c0]
  have h8a' : 8 - a ^ 2 ≠ 0 := by nlinarith
  have h8b' : 8 - b ^ 2 ≠ 0 := by nlinarith
  have h8c' : 8 - c ^ 2 ≠ 0 := by nlinarith
  have hcoef_c0 : 2 * Real.sqrt 2 * a - 2 * Real.sqrt 2 * a * g3DD c b a / (a * a * (8 - a * a)) -
      2 * Real.sqrt 2 * a * g3DD b c a / (a * a * (8 - a * a)) =
      2 * Real.sqrt 2 * a * (b * b + c * c - a * a) * (8 - a * a)⁻¹ := by
    field_simp [ha_ne, h8a_ne]; unfold g3DD; ring
  have hcoef_wa : -(2 * ((b * b + c * c - 3 * (a * a)) * g3D a b c -
        a * a * (b * b + c * c - a * a) * g3DD a b c) * ((8 - a * a)⁻¹ * (upsX (a * a) (b * b) (c *
          c))⁻¹)) =
      -(2 * Real.sqrt 2) * Real.sqrt 2 * (b * b + c * c - a * a) * (8 - a * a)⁻¹ +
        2 * (b * b * (c * c * (a * a + b * b - c * c)) + c * c * (b * b * (a * a + c * c - b * b)))
          *
          (upsX (a * a) (b * b) (c * c))⁻¹ := by
    have h4s : -(2 * Real.sqrt 2) * Real.sqrt 2 = -4 := by
      rw [show -(2 * Real.sqrt 2) * Real.sqrt 2 = -(2 * (Real.sqrt 2 ^ 2)) by ring, hs2_sq];
        norm_num
    rw [h4s]
    apply mul_right_cancel₀ (mul_ne_zero h8a_ne hu_ne)
    have hu_sq : upsX (a ^ 2) (b ^ 2) (c ^ 2) ≠ 0 := by rwa [← sq, ← sq, ← sq] at hu_ne
    have hL : -(2 * ((b * b + c * c - 3 * (a * a)) * g3D a b c -
        a * a * (b * b + c * c - a * a) * g3DD a b c) * ((8 - a * a)⁻¹ * (upsX (a * a) (b * b) (c *
          c))⁻¹)) *
        ((8 - a * a) * upsX (a * a) (b * b) (c * c)) =
        -(2 * ((b * b + c * c - 3 * (a * a)) * g3D a b c -
          a * a * (b * b + c * c - a * a) * g3DD a b c)) := by
      field_simp [h8a_ne, hu_ne, hu_sq]
    have hR : (-4 * (b * b + c * c - a * a) * (8 - a * a)⁻¹ +
        2 * (b * b * (c * c * (a * a + b * b - c * c)) + c * c * (b * b * (a * a + c * c - b * b)))
          *
          (upsX (a * a) (b * b) (c * c))⁻¹) *
        ((8 - a * a) * upsX (a * a) (b * b) (c * c)) =
        -4 * (b * b + c * c - a * a) * upsX (a * a) (b * b) (c * c) +
          2 * (b * b * (c * c * (a * a + b * b - c * c)) + c * c * (b * b * (a * a + c * c - b *
            b))) *
            (8 - a * a) := by
      field_simp [h8a_ne, hu_ne, hu_sq]
    rw [hL, hR]; unfold g3D g3DD upsX; ring
  have hcoef_wb : -(2 * (b * a * (2 * g3D a b c - (a * a + c * c - b * b) * g3DD a b c)) *
        ((8 - b * b)⁻¹ * (upsX (a * a) (b * b) (c * c))⁻¹)) =
      -2 * a * b * (c * c * (a * a + b * b - c * c)) * (upsX (a * a) (b * b) (c * c))⁻¹ := by
    field_simp [h8b_ne, hu_ne, h8b']; unfold g3D g3DD upsX; ring
  have hcoef_wc : -(2 * (c * a * (2 * g3D a b c - (a * a + b * b - c * c) * g3DD a c b)) *
        ((8 - c * c)⁻¹ * (upsX (a * a) (b * b) (c * c))⁻¹)) =
      -2 * a * c * (b * b * (a * a + c * c - b * b)) * (upsX (a * a) (b * b) (c * c))⁻¹ := by
    field_simp [h8c_ne, hu_ne, h8c']; unfold g3D g3DD upsX; ring
  have hsd_term : 2 * a * g3DD a b c / (2 * Real.sqrt (g3D a b c)) * (1 / 12) =
      a * g3DD a b c * (1 / 12) * (Real.sqrt (g3D a b c))⁻¹ := by
    field_simp [hsD_ne]
  have hd0_term : (2 * Real.sqrt 2 * a / Real.sqrt (g3D a b c) +
      -(2 * Real.sqrt 2 * a * g3DD c b a) / (a * a * (8 - a * a) * Real.sqrt (g3D a b c)) +
      -(2 * Real.sqrt 2 * a * g3DD b c a) / (a * a * (8 - a * a) * Real.sqrt (g3D a b c))) * c0 =
      (2 * Real.sqrt 2) * (c0 * a) * (b * b + c * c - a * a) * (8 - a * a)⁻¹ * (Real.sqrt (g3D a b
        c))⁻¹ := by
    have := congrArg (fun t => t * c0 * (Real.sqrt (g3D a b c))⁻¹) hcoef_c0
    field_simp [hsD_ne, ha_ne, h8a_ne] at this ⊢; linarith
  rw [hsd_term, hd0_term]
  have hwa_t : -(2 * ((b * b + c * c - 3 * (a * a)) * g3D a b c -
        a * a * (b * b + c * c - a * a) * g3DD a b c) * ((8 - a * a)⁻¹ * (upsX (a * a) (b * b) (c *
          c))⁻¹)) *
        (Real.sqrt (g3D a b c))⁻¹ * waFn a =
      (-(2 * Real.sqrt 2) * Real.sqrt 2 * (b * b + c * c - a * a) * (8 - a * a)⁻¹ +
        2 * (b * b * (c * c * (a * a + b * b - c * c)) + c * c * (b * b * (a * a + c * c - b * b)))
          *
          (upsX (a * a) (b * b) (c * c))⁻¹) * (Real.sqrt (g3D a b c))⁻¹ * waFn a := by
    rw [hcoef_wa]
  have hwb_t : -(2 * (b * a * (2 * g3D a b c - (a * a + c * c - b * b) * g3DD a b c)) *
        ((8 - b * b)⁻¹ * (upsX (a * a) (b * b) (c * c))⁻¹)) * (Real.sqrt (g3D a b c))⁻¹ * wb =
      (-2 * a * b * (c * c * (a * a + b * b - c * c)) * (upsX (a * a) (b * b) (c * c))⁻¹) *
        (Real.sqrt (g3D a b c))⁻¹ * wb := by rw [hcoef_wb]
  have hwc_t : -(2 * (c * a * (2 * g3D a b c - (a * a + b * b - c * c) * g3DD a c b)) *
        ((8 - c * c)⁻¹ * (upsX (a * a) (b * b) (c * c))⁻¹)) * (Real.sqrt (g3D a b c))⁻¹ * wc =
      (-2 * a * c * (b * b * (a * a + c * c - b * b)) * (upsX (a * a) (b * b) (c * c))⁻¹) *
        (Real.sqrt (g3D a b c))⁻¹ * wc := by rw [hcoef_wc]
  rw [hwa_t, hwb_t, hwc_t]
  cases lmA <;> simp only [waFn, c0, Bool.false_eq_true, ↓reduceIte, mul_zero] <;> ring

/-! ## 3. Tiny 3-Var 1-Jet `G1` Soundness -/

private abbrev G3Dom (b : CBox6) (ξ : Fin 6 → ℝ) : Prop := boxMemV2 b ξ

private structure G1Encl (b : CBox6) (f : (Fin 6 → ℝ) → ℝ) (A : G1) : Prop where
  diff1 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 1 f x
  v_mem : ∀ x, boxMemV2 b x → siMem A.v (f x)
  p0_mem : ∀ x, boxMemV2 b x → siMem A.p0 (partial1 0 f x)
  p1_mem : ∀ x, boxMemV2 b x → siMem A.p1 (partial1 1 f x)
  p2_mem : ∀ x, boxMemV2 b x → siMem A.p2 (partial1 5 f x)

private theorem g1Const_encl {b : CBox6} {c : ℝ} {C : SI} (hc : siMem C c) :
    G1Encl b (fun _ => c) (g1Const C) :=
  ⟨fun _ _ => contDiffAt_const, fun _ _ => hc,
   fun _ _ => by rw [partial1EqOfHd contDiffAt_const 0 (hasDerivAt_const _ c)]; exact siMem_zero,
   fun _ _ => by rw [partial1EqOfHd contDiffAt_const 1 (hasDerivAt_const _ c)]; exact siMem_zero,
   fun _ _ => by rw [partial1EqOfHd contDiffAt_const 5 (hasDerivAt_const _ c)]; exact siMem_zero⟩

private theorem g1Coord_encl {b : CBox6} (k : Fin 6) (hk : k = 0 ∨ k = 1 ∨ k = 5) {Y : SI}
    (hY : ∀ x, boxMemV2 b x → siMem Y (x k)) :
    G1Encl b (fun x => x k) ⟨Y, if k = 0 then aOne else .zero, if k = 1 then aOne else .zero, if k =
      5 then aOne else .zero⟩ :=
  ⟨fun _ _ => (contDiffCoord6 k).contDiffAt.of_le (by norm_num), hY,
   fun x _ => by rw [partial1EqOfHd ((contDiffCoord6 k).contDiffAt.of_le (by norm_num)) 0
     (hdUpdY x 0 k)]; rcases hk with rfl | rfl | rfl <;> simp [aOne_mem, siMem_zero],
   fun x _ => by rw [partial1EqOfHd ((contDiffCoord6 k).contDiffAt.of_le (by norm_num)) 1
     (hdUpdY x 1 k)]; rcases hk with rfl | rfl | rfl <;> simp [aOne_mem, siMem_zero],
   fun x _ => by rw [partial1EqOfHd ((contDiffCoord6 k).contDiffAt.of_le (by norm_num)) 5
     (hdUpdY x 5 k)]; rcases hk with rfl | rfl | rfl <;> simp [aOne_mem, siMem_zero]⟩

private theorem g1CoordSq_encl {b : CBox6} (k : Fin 6) (hk : k = 0 ∨ k = 1 ∨ k = 5) {Y : SI}
    (hY : ∀ x, boxMemV2 b x → siMem Y (x k)) :
    G1Encl b (fun x => x k * x k) ⟨siMul56K Y Y, if k = 0 then siDblK Y else .zero, if k = 1 then
      siDblK Y else .zero, if k = 5 then siDblK Y else .zero⟩ :=
  ⟨fun _ _ => ((contDiffCoord6 k).mul (contDiffCoord6 k)).contDiffAt.of_le (by norm_num),
   fun x hx => siMemMul56K (hY x hx) (hY x hx),
   fun x hx => by rw [partial1EqOfHd (((contDiffCoord6 k).mul (contDiffCoord6
     k)).contDiffAt.of_le (by norm_num)) 0 ((hdUpdY x 0 k).mul (hdUpdY x 0 k))]; rcases hk with
     rfl | rfl | rfl <;> simp [siMemDblK (hY x hx), siMem_zero],
   fun x hx => by rw [partial1EqOfHd (((contDiffCoord6 k).mul (contDiffCoord6
     k)).contDiffAt.of_le (by norm_num)) 1 ((hdUpdY x 1 k).mul (hdUpdY x 1 k))]; rcases hk with
     rfl | rfl | rfl <;> simp [siMemDblK (hY x hx), siMem_zero],
   fun x hx => by rw [partial1EqOfHd (((contDiffCoord6 k).mul (contDiffCoord6
     k)).contDiffAt.of_le (by norm_num)) 5 ((hdUpdY x 5 k).mul (hdUpdY x 5 k))]; rcases hk with
     rfl | rfl | rfl <;> simp [siMemDblK (hY x hx), siMem_zero]⟩

private theorem g1Neg_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : G1} (hA : G1Encl b f A) :
    G1Encl b (fun x => -f x) (g1Neg A) :=
  ⟨fun x hx => (hA.diff1 x hx).neg, fun x hx => siMemNegK (hA.v_mem x hx),
   fun x hx => by rw [partial1_neg_g3 (hA.diff1 x hx)]; exact siMemNegK (hA.p0_mem x hx),
   fun x hx => by rw [partial1_neg_g3 (hA.diff1 x hx)]; exact siMemNegK (hA.p1_mem x hx),
   fun x hx => by rw [partial1_neg_g3 (hA.diff1 x hx)]; exact siMemNegK (hA.p2_mem x hx)⟩

private theorem g1Dbl_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : G1} (hA : G1Encl b f A) :
    G1Encl b (fun x => f x + f x) (g1Dbl A) :=
  ⟨fun x hx => (hA.diff1 x hx).add (hA.diff1 x hx), fun x hx => siMemDblK (hA.v_mem x hx),
   fun x hx => by rw [partial1_add (hA.diff1 x hx) (hA.diff1 x hx)]; exact siMemDblK (hA.p0_mem x
     hx),
   fun x hx => by rw [partial1_add (hA.diff1 x hx) (hA.diff1 x hx)]; exact siMemDblK (hA.p1_mem x
     hx),
   fun x hx => by rw [partial1_add (hA.diff1 x hx) (hA.diff1 x hx)]; exact siMemDblK (hA.p2_mem x
     hx)⟩

private theorem g1Add_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : G1} (hA : G1Encl b f A) (hB :
  G1Encl b g B) :
    G1Encl b (fun x => f x + g x) (g1Add A B) :=
  ⟨fun x hx => (hA.diff1 x hx).add (hB.diff1 x hx), fun x hx => siMemAddK (hA.v_mem x hx) (hB.v_mem
      x hx),
   fun x hx => by
     rw [partial1_add (hA.diff1 x hx) (hB.diff1 x hx)]
     exact siMemAddK (hA.p0_mem x hx) (hB.p0_mem x hx),
   fun x hx => by
     rw [partial1_add (hA.diff1 x hx) (hB.diff1 x hx)]
     exact siMemAddK (hA.p1_mem x hx) (hB.p1_mem x hx),
   fun x hx => by
     rw [partial1_add (hA.diff1 x hx) (hB.diff1 x hx)]
     exact siMemAddK (hA.p2_mem x hx) (hB.p2_mem x hx)⟩

private theorem g1Sub_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : G1} (hA : G1Encl b f A) (hB :
  G1Encl b g B) :
    G1Encl b (fun x => f x - g x) (g1Sub A B) :=
  ⟨fun x hx => (hA.diff1 x hx).sub (hB.diff1 x hx), fun x hx => siMemSubK (hA.v_mem x hx) (hB.v_mem
      x hx),
   fun x hx => by
     rw [partial1_sub (hA.diff1 x hx) (hB.diff1 x hx)]
     exact siMemSubK (hA.p0_mem x hx) (hB.p0_mem x hx),
   fun x hx => by
     rw [partial1_sub (hA.diff1 x hx) (hB.diff1 x hx)]
     exact siMemSubK (hA.p1_mem x hx) (hB.p1_mem x hx),
   fun x hx => by
     rw [partial1_sub (hA.diff1 x hx) (hB.diff1 x hx)]
     exact siMemSubK (hA.p2_mem x hx) (hB.p2_mem x hx)⟩

private theorem g1MulK_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : G1} {k : ℝ} {K : SI} (hA : G1Encl
  b f A) (hK : siMem K k) :
    G1Encl b (fun x => f x * k) (g1MulK A K) :=
  ⟨fun x hx => (hA.diff1 x hx).mul contDiffAt_const, fun x hx => siMemMul56K (hA.v_mem x hx) hK,
   fun x hx => by
     rw [partial1_mul (hA.diff1 x hx) contDiffAt_const,
       partial1EqOfHd contDiffAt_const 0 (hasDerivAt_const _ k), mul_zero, zero_add, mul_comm]
     exact siMemMul56K (hA.p0_mem x hx) hK,
   fun x hx => by
     rw [partial1_mul (hA.diff1 x hx) contDiffAt_const,
       partial1EqOfHd contDiffAt_const 1 (hasDerivAt_const _ k), mul_zero, zero_add, mul_comm]
     exact siMemMul56K (hA.p1_mem x hx) hK,
   fun x hx => by
     rw [partial1_mul (hA.diff1 x hx) contDiffAt_const,
       partial1EqOfHd contDiffAt_const 5 (hasDerivAt_const _ k), mul_zero, zero_add, mul_comm]
     exact siMemMul56K (hA.p2_mem x hx) hK⟩

private theorem g1Mul_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : G1}
    (hA : G1Encl b f A) (hB : G1Encl b g B) :
    G1Encl b (fun x => f x * g x) (g1Mul A B) where
  diff1 := fun x hx => (hA.diff1 x hx).mul (hB.diff1 x hx)
  v_mem := fun x hx => siMemMul56K (hA.v_mem x hx) (hB.v_mem x hx)
  p0_mem := fun x hx => by
    rw [partial1_mul (hA.diff1 x hx) (hB.diff1 x hx), add_comm, mul_comm (g x)]
    exact siMemAddK (siMemMul56K (hA.p0_mem x hx) (hB.v_mem x hx)) (siMemMul56K (hA.v_mem x hx)
      (hB.p0_mem x hx))
  p1_mem := fun x hx => by
    rw [partial1_mul (hA.diff1 x hx) (hB.diff1 x hx), add_comm, mul_comm (g x)]
    exact siMemAddK (siMemMul56K (hA.p1_mem x hx) (hB.v_mem x hx)) (siMemMul56K (hA.v_mem x hx)
      (hB.p1_mem x hx))
  p2_mem := fun x hx => by
    rw [partial1_mul (hA.diff1 x hx) (hB.diff1 x hx), add_comm, mul_comm (g x)]
    exact siMemAddK (siMemMul56K (hA.p2_mem x hx) (hB.v_mem x hx)) (siMemMul56K (hA.v_mem x hx)
      (hB.p2_mem x hx))

private theorem g1InvWith_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A G : G1} {vB : SI}
    (hA : G1Encl b f A) (hvB : ∀ x, boxMemV2 b x → siMem vB (f x))
    (hok : g1InvWith A vB = some G) :
    (∀ x, boxMemV2 b x → 0 < f x) ∧ G1Encl b (fun x => (f x)⁻¹) G := by
  unfold g1InvWith at hok
  cases hinv : siInvPos56K vB with
  | none => rw [hinv] at hok; cases hok
  | some iv =>
    rw [hinv] at hok; simp only [Option.some.injEq] at hok; subst hok
    rw [siInvPos56K_eq] at hinv
    have hpos : ∀ x, boxMemV2 b x → 0 < f x := fun x hx => (siMem_invPos56 hinv (hvB x hx)).1
    refine ⟨hpos, ⟨fun x hx => (hA.diff1 x hx).inv (ne_of_gt (hpos x hx)),
      fun x hx => (siMem_invPos56 hinv (hvB x hx)).2,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩⟩
    · have hp := hpos x hx; have hm := (siMem_invPos56 hinv (hvB x hx)).2
      change siMem _ (partial1 0 ((fun t : ℝ => t⁻¹) ∘ f) x)
      rw [partial1_comp (contDiffAt_inv ℝ (ne_of_gt hp)) (hA.diff1 x hx) 0,
          (hasDerivAt_inv (ne_of_gt hp)).deriv, mul_comm]
      have heq : -(f x ^ 2)⁻¹ = -((f x)⁻¹ * (f x)⁻¹) := by field_simp [ne_of_gt hp]
      rw [heq]; exact siMemMul56K (hA.p0_mem x hx) (siMemNegK (siMemMul56K hm hm))
    · have hp := hpos x hx; have hm := (siMem_invPos56 hinv (hvB x hx)).2
      change siMem _ (partial1 1 ((fun t : ℝ => t⁻¹) ∘ f) x)
      rw [partial1_comp (contDiffAt_inv ℝ (ne_of_gt hp)) (hA.diff1 x hx) 1,
          (hasDerivAt_inv (ne_of_gt hp)).deriv, mul_comm]
      have heq : -(f x ^ 2)⁻¹ = -((f x)⁻¹ * (f x)⁻¹) := by field_simp [ne_of_gt hp]
      rw [heq]; exact siMemMul56K (hA.p1_mem x hx) (siMemNegK (siMemMul56K hm hm))
    · have hp := hpos x hx; have hm := (siMem_invPos56 hinv (hvB x hx)).2
      change siMem _ (partial1 5 ((fun t : ℝ => t⁻¹) ∘ f) x)
      rw [partial1_comp (contDiffAt_inv ℝ (ne_of_gt hp)) (hA.diff1 x hx) 5,
          (hasDerivAt_inv (ne_of_gt hp)).deriv, mul_comm]
      have heq : -(f x ^ 2)⁻¹ = -((f x)⁻¹ * (f x)⁻¹) := by field_simp [ne_of_gt hp]
      rw [heq]; exact siMemMul56K (hA.p2_mem x hx) (siMemNegK (siMemMul56K hm hm))

/-- Centered-form box value enclosure for a 3-var function depending only on `(x 0, x 1, x 5)`. -/
private theorem g1BoxOf_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {vm p0 p1 p2 : SI}
    (hdf : ∀ x, boxMemV2 b x → ContDiffAt ℝ 1 f x)
    (hdep : ∀ x, boxMemV2 b x → ∀ k : Fin 6, k ≠ 0 → k ≠ 1 → k ≠ 5 → partial1 k f x = 0)
    (hvm : siMem vm (f (boxMidV2 b)))
    (hp0 : ∀ x, boxMemV2 b x → siMem p0 (partial1 0 f x))
    (hp1 : ∀ x, boxMemV2 b x → siMem p1 (partial1 1 f x))
    (hp2 : ∀ x, boxMemV2 b x → siMem p2 (partial1 5 f x))
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    siMem (g1BoxOf vm p0 p1 p2 (mkSBox56 b).w.w0 (mkSBox56 b).w.w1 (mkSBox56 b).w.w5) (f x) := by
  have hbOk := mkSBox56_ok hv
  have hc_mem : boxMemV2 b (boxMidV2 b) := sBoxOk_mid_mem hbOk
  let c := boxMidV2 b
  let δ : Fin 6 → ℝ := x - c
  let γ : ℝ → (Fin 6 → ℝ) := fun s => fun k => c k + s * δ k
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, boxMemV2 b (γ s) := fun s hs k => by
    have hck := hc_mem k; have hxk := hx k
    exact ⟨by dsimp [γ, δ]; nlinarith [hs.1, hs.2], by dsimp [γ, δ]; nlinarith [hs.1, hs.2]⟩
  have hφ_hd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => f (γ t)) (∑ k : Fin 6, partial1 k f (γ s) * δ k) s := fun s hs => by
    have hfd : HasFDerivAt f (fderiv ℝ f (γ s)) (γ s) :=
      ((hdf (γ s) (hγ_mem s hs)).differentiableAt (by norm_num)).hasFDerivAt
    have hγd : HasDerivAt γ δ s := by
      have : γ = fun t => c + t • δ := by funext t k; simp [γ, Pi.add_apply, Pi.smul_apply]
      rw [this]; exact ((hasDerivAt_id s).smul_const δ |>.const_add c).congr_deriv (by simp)
    refine (hfd.comp_hasDerivAt s hγd).congr_deriv ?_
    have hlin : fderiv ℝ f (γ s) δ = ∑ k : Fin 6, δ k * fderiv ℝ f (γ s) (Pi.single k 1) := by
      conv_lhs => rw [show δ = ∑ k : Fin 6, δ k • Pi.single k 1 by
        funext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    rw [hlin]; refine Finset.sum_congr rfl fun k _ => by
      have : partial1 k f (γ s) = fderiv ℝ f (γ s) (Pi.single k 1) := by
        unfold partial1
        have h := ((by simpa [Function.update_eq_self] using hfd : HasFDerivAt f _ (Function.update
          (γ s) k (γ s k))).comp_hasDerivAt (γ s k) (hd_update_fn (γ s) k)).deriv
        have hcoord : coord k = Pi.single k (1 : ℝ) := by
          funext j; by_cases hj : j = k <;> simp [coord, hj]
        rw [← hcoord]
      rw [this, mul_comm]
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun t => f (γ t)) _ (by norm_num : (0 : ℝ) < 1)
    (fun s hs => (hφ_hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hφ_hd s ⟨hs.1.le, hs.2.le⟩)
  have hγ0 : γ 0 = c := by funext k; simp [γ]
  have hγ1 : γ 1 = x := by funext k; simp [γ, δ]
  have hdiff : f x - f c = partial1 0 f (γ ξ) * δ 0 + partial1 1 f (γ ξ) * δ 1 + partial1 5 f (γ ξ)
    * δ 5 := by
    rw [hγ0, hγ1, sub_zero, div_one] at hmv
    rw [← hmv, Fin.sum_univ_six]
    have hξm := hγ_mem ξ ⟨hξ.1.le, hξ.2.le⟩
    rw [hdep _ hξm 2 (by decide) (by decide) (by decide),
        hdep _ hξm 3 (by decide) (by decide) (by decide),
        hdep _ hξm 4 (by decide) (by decide) (by decide)]
    ring
  have hξm := hγ_mem ξ ⟨hξ.1.le, hξ.2.le⟩
  have hbound : ∀ (k : Fin 6) (P : SI) (w : Nat),
      siMem P (partial1 k f (γ ξ)) → |δ k| ≤ (w : ℝ) / (pSNat56 : ℝ) →
      |partial1 k f (γ ξ) * δ k| ≤ (ztMulA (ziAbsA P) w : ℝ) / (pSNat56 : ℝ) :=
    fun k P w hP hw => by
      have habs : |partial1 k f (γ ξ)| ≤ (ziAbsA P : ℝ) / (pSNat56 : ℝ) := by
        rw [ziAbsA_eq]; exact siMem_abs hP
      have hm := mul_le_mul habs hw (abs_nonneg _) (by positivity)
      have h3 := div_le_div_of_nonneg_right (ztMulAGe (ziAbsA P) w) pSNat56_pos_R.le
      rw [abs_mul]; linarith [show (ziAbsA P : ℝ) / (pSNat56 : ℝ) * ((w : ℝ) / (pSNat56 : ℝ)) =
        (ziAbsA P : ℝ) * (w : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) by ring]
  have hw0 : |δ 0| ≤ ((mkSBox56 b).w.w0 : ℝ) / (pSNat56 : ℝ) := by
    have := sBoxOk_delta_bound hbOk hx 0; simpa [δ, c, SBoxW.get] using this
  have hw1 : |δ 1| ≤ ((mkSBox56 b).w.w1 : ℝ) / (pSNat56 : ℝ) := by
    have := sBoxOk_delta_bound hbOk hx 1; simpa [δ, c, SBoxW.get] using this
  have hw5 : |δ 5| ≤ ((mkSBox56 b).w.w5 : ℝ) / (pSNat56 : ℝ) := by
    have := sBoxOk_delta_bound hbOk hx 5; simpa [δ, c, SBoxW.get] using this
  refine siMemZiInfA hvm ?_
  rw [hdiff]
  have hb0 := hbound 0 p0 _ (hp0 _ hξm) hw0
  have hb1 := hbound 1 p1 _ (hp1 _ hξm) hw1
  have hb5 := hbound 5 p2 _ (hp2 _ hξm) hw5
  have ht1 := abs_add_le (partial1 0 f (γ ξ) * δ 0 + partial1 1 f (γ ξ) * δ 1) (partial1 5 f (γ ξ) *
    δ 5)
  have ht2 := abs_add_le (partial1 0 f (γ ξ) * δ 0) (partial1 1 f (γ ξ) * δ 1)
  simp only [Nat.add_eq, Nat.cast_add, add_div]; linarith

/-! ## 4. Soundness of `g3AlgPt`, `g3AlgG1`, and `evalGamma3fAJ` -/

private theorem g3AlgPt_mem (lmY1 : Bool) (cSub : ℝ) {cSubI : SI} (hcS : siMem cSubI cSub)
    {y0 y1 y2 x0 x1 x2 dD0 dD1 dD2 uInv i80 i81 i82 : ℝ}
    {Y0 Y1 Y2 X0 X1 X2 DD0 DD1 DD2 UI I80 I81 I82 : SI}
    (hY0 : siMem Y0 y0) (hY1 : siMem Y1 y1) (hY2 : siMem Y2 y2)
    (hX0 : siMem X0 x0) (hX1 : siMem X1 x1) (hX2 : siMem X2 x2)
    (hx0 : x0 = y0 * y0) (hx1 : x1 = y1 * y1) (hx2 : x2 = y2 * y2)
    (hD0 : siMem DD0 dD0) (hD1 : siMem DD1 dD1) (hD2 : siMem DD2 dD2)
    (hd0 : dD0 = g3DD y0 y1 y2) (hd1 : dD1 = g3DD y1 y0 y2) (hd2 : dD2 = g3DD y2 y0 y1)
    (hUI : siMem UI uInv) (hu : uInv = (upsX x0 x1 x2)⁻¹)
    (hI0 : siMem I80 i80) (hI1 : siMem I81 i81) (hI2 : siMem I82 i82)
    (hi0 : i80 = (8 - x0)⁻¹) (hi1 : i81 = (8 - x1)⁻¹) (hi2 : i82 = (8 - x2)⁻¹)
    (a : Nat) (ha : a = 0 ∨ a = 1 ∨ a = 2) :
    let w0 := (if lmY1 then -(gchi0R + y0 * gchi1R) else -(4 * mm1 / Real.pi)) - cSub
    let w1 := -(gchi0R + y1 * gchi1R)
    let w2 := -(gchi0R + y2 * gchi1R)
    siMem (g3AlgPt lmY1 cSubI a Y0 Y1 Y2 X0 X1 X2 DD0 DD1 DD2 UI I80 I81 I82)
      (match a with
       | 0 => g3AlgR w0 w1 w2 y0 y1 y2
       | 1 => g3AlgR w1 w0 w2 y1 y0 y2
       | _ => g3AlgR w2 w0 w1 y2 y0 y1) := by
  intro w0 w1 w2
  have hw0 : siMem (if lmY1 then siSubK (siNegK (siAddK aGchi0 (siMul56K Y0 aGchi1))) cSubI
      else siSubK (siNegK a4Mm1Pi) cSubI) w0 := by
    cases lmY1 <;> simp only [w0, Bool.false_eq_true, ↓reduceIte]
    · exact siMemSubK (siMemNegK a4Mm1Pi_mem) hcS
    · exact siMemSubK (siMemNegK (siMemAddK aGchi0_mem (siMemMul56K hY0 aGchi1_mem))) hcS
  have hw1 : siMem (siNegK (siAddK aGchi0 (siMul56K Y1 aGchi1))) w1 :=
    siMemNegK (siMemAddK aGchi0_mem (siMemMul56K hY1 aGchi1_mem))
  have hw2 : siMem (siNegK (siAddK aGchi0 (siMul56K Y2 aGchi1))) w2 :=
    siMemNegK (siMemAddK aGchi0_mem (siMemMul56K hY2 aGchi1_mem))
  have dc_mem : ∀ {lma lmb : Bool} {wa wb cb ca ya yb : ℝ} {WA WB CB CA YA YB : SI},
      siMem WA wa → siMem WB wb → siMem CB cb → siMem CA ca → siMem YA ya → siMem YB yb →
      (lma = true → wa = -(gchi0R + ya * gchi1R) - ca) →
      (lmb = true → wb = -(gchi0R + yb * gchi1R) - cb) →
      siMem (if lma && lmb then siAddK (siMul56K (siSubK (siNegK aGchi0) CB) YA) (siMul56K (siAddK
        aGchi0 CA) YB)
             else siSubK (siMul56K WB YA) (siMul56K WA YB))
        (wb * ya - wa * yb) := by
    intro lma lmb wa wb cb ca ya yb WA WB CB CA YA YB hwa hwb hcb hca hya hyb ha_eq hb_eq
    cases h : lma && lmb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact siMemSubK (siMemMul56K hwb hya) (siMemMul56K hwa hyb)
    · simp only [Bool.and_eq_true] at h
      simp only [↓reduceIte]
      have h1 := siMemAddK (siMemMul56K (siMemSubK (siMemNegK aGchi0_mem) hcb) hya)
        (siMemMul56K (siMemAddK aGchi0_mem hca) hyb)
      rw [show (-gchi0R - cb) * ya + (gchi0R + ca) * yb = wb * ya - wa * yb by
        rw [ha_eq h.1, hb_eq h.2]; ring] at h1
      exact h1
  have mk_step : ∀ {wa wb wc ya yb yc xa xb xc dDa : ℝ} {WA YA YB YC XA XB XC DDA DCB DCC I8A : SI},
      siMem WA wa → siMem YA ya → siMem YB yb → siMem YC yc →
      siMem XA xa → siMem XB xb → siMem XC xc → siMem DDA dDa →
      siMem DCB (wb * ya - wa * yb) → siMem DCC (wc * ya - wa * yc) →
      siMem I8A (8 - xa)⁻¹ → xa = ya * ya → xb = yb * yb → xc = yc * yc →
      dDa = g3DD ya yb yc → upsX xa xb xc = upsX x0 x1 x2 →
      siMem (siAddK (siAddK (siMul56K (siMul56K YA DDA) g3C1At12)
          (siMul56K (siDblK g3Sqrt2) (siMul56K (siMul56K (siSubK (siMul56K (siNegK g3C2Mm1Pi) YA)
            (siMul56K WA g3Sqrt2)) (siSubK (siAddK XB XC) XA)) I8A)))
        (siNegK (siDblK (siMul56K (siAddK (siMul56K (siMul56K DCB YB) (siMul56K XC (siSubK (siAddK
          XA XB) XC)))
          (siMul56K (siMul56K DCC YC) (siMul56K XB (siSubK (siAddK XA XC) XB)))) UI))))
        (g3AlgR wa wb wc ya yb yc) := by
    intro wa wb wc ya yb yc xa xb xc dDa WA YA YB YC XA XB XC DDA DCB DCC I8A
      hwa hya hyb hyc hxa hxb hxc hdda hdcb hdcc hi8 hax hbx hcx hdd hueq
    have ht1 := siMemMul56K (siMemMul56K hya hdda) g3C1_12_mem
    have hdcR := siMemSubK (siMemMul56K (siMemNegK g3C2Mm1Pi_mem) hya) (siMemMul56K hwa
      g3Sqrt2_mem)
    have ht2 := siMemMul56K (siMemDblK g3Sqrt2_mem)
      (siMemMul56K (siMemMul56K hdcR (siMemSubK (siMemAddK hxb hxc) hxa)) hi8)
    have hfB := siMemMul56K (siMemMul56K hdcb hyb) (siMemMul56K hxc (siMemSubK (siMemAddK hxa
      hxb) hxc))
    have hfC := siMemMul56K (siMemMul56K hdcc hyc) (siMemMul56K hxb (siMemSubK (siMemAddK hxa
      hxc) hxb))
    have ht3 := siMemNegK (siMemDblK (siMemMul56K (siMemAddK hfB hfC) hUI))
    have htot := siMemAddK (siMemAddK ht1 ht2) ht3
    rw [hax, hbx, hcx, hdd, hu, ← hueq, hax, hbx, hcx] at htot
    unfold g3AlgR; convert htot using 1; ring
  rcases ha with rfl | rfl | rfl
  · change siMem _ (g3AlgR w0 w1 w2 y0 y1 y2)
    unfold g3AlgPt; simp only
    exact mk_step hw0 hY0 hY1 hY2 hX0 hX1 hX2 hD0
      (dc_mem hw0 hw1 siMem_zero hcS hY0 hY1 (fun h => by simp [w0, h]) (fun _ => by simp [w1]))
      (dc_mem hw0 hw2 siMem_zero hcS hY0 hY2 (fun h => by simp [w0, h]) (fun _ => by simp [w2]))
      (hi0 ▸ hI0) hx0 hx1 hx2 hd0 rfl
  · change siMem _ (g3AlgR w1 w0 w2 y1 y0 y2)
    unfold g3AlgPt; simp only
    exact mk_step hw1 hY1 hY0 hY2 hX1 hX0 hX2 hD1
      (dc_mem hw1 hw0 hcS siMem_zero hY1 hY0 (fun _ => by simp [w1]) (fun h => by simp [w0, h]))
      (dc_mem hw1 hw2 siMem_zero siMem_zero hY1 hY2 (fun _ => by simp [w1]) (fun _ => by simp [w2]))
      (hi1 ▸ hI1) hx1 hx0 hx2 hd1 (by unfold upsX; ring)
  · change siMem _ (g3AlgR w2 w0 w1 y2 y0 y1)
    unfold g3AlgPt; simp only
    exact mk_step hw2 hY2 hY0 hY1 hX2 hX0 hX1 hD2
      (dc_mem hw2 hw0 hcS siMem_zero hY2 hY0 (fun _ => by simp [w2]) (fun h => by simp [w0, h]))
      (dc_mem hw2 hw1 siMem_zero siMem_zero hY2 hY1 (fun _ => by simp [w2]) (fun _ => by simp [w1]))
      (hi2 ▸ hI2) hx2 hx0 hx1 hd2 (by unfold upsX; ring)

private theorem g3AlgG1_encl {b : CBox6} (lmY1 : Bool) (cSub : ℝ) {cSubI : SI} (hcS : siMem cSubI
  cSub)
    {Y0 Y1 Y2 X0 X1 X2 DD0 DD1 DD2 UIG I80G I81G I82G : G1}
    (hY0 : G1Encl b (fun x => x 0) Y0) (hY1 : G1Encl b (fun x => x 1) Y1) (hY2 : G1Encl b (fun x =>
      x 5) Y2)
    (hX0 : G1Encl b (fun x => x 0 * x 0) X0) (hX1 : G1Encl b (fun x => x 1 * x 1) X1) (hX2 : G1Encl
      b (fun x => x 5 * x 5) X2)
    (hD0 : G1Encl b (fun x => g3DD (x 0) (x 1) (x 5)) DD0)
    (hD1 : G1Encl b (fun x => g3DD (x 1) (x 0) (x 5)) DD1)
    (hD2 : G1Encl b (fun x => g3DD (x 5) (x 0) (x 1)) DD2)
    (hUIG : G1Encl b (fun x => (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹) UIG)
    (hI0G : G1Encl b (fun x => (8 - x 0 * x 0)⁻¹) I80G)
    (hI1G : G1Encl b (fun x => (8 - x 1 * x 1)⁻¹) I81G)
    (hI2G : G1Encl b (fun x => (8 - x 5 * x 5)⁻¹) I82G)
    (a : Nat) (ha : a = 0 ∨ a = 1 ∨ a = 2) :
    let w0 (x : Fin 6 → ℝ) := (if lmY1 then -(gchi0R + x 0 * gchi1R) else -(4 * mm1 / Real.pi)) -
      cSub
    let w1 (x : Fin 6 → ℝ) := -(gchi0R + x 1 * gchi1R)
    let w2 (x : Fin 6 → ℝ) := -(gchi0R + x 5 * gchi1R)
    G1Encl b (fun x => match a with
       | 0 => g3AlgR (w0 x) (w1 x) (w2 x) (x 0) (x 1) (x 5)
       | 1 => g3AlgR (w1 x) (w0 x) (w2 x) (x 1) (x 0) (x 5)
       | _ => g3AlgR (w2 x) (w0 x) (w1 x) (x 5) (x 0) (x 1))
      (g3AlgG1 lmY1 cSubI a Y0 Y1 Y2 X0 X1 X2 DD0 DD1 DD2 UIG I80G I81G I82G) := by
  intro w0 w1 w2
  have hw0 : G1Encl b w0 (if lmY1 then g1Sub (g1Neg (g1Add (g1Const aGchi0) (g1MulK Y0 aGchi1)))
    (g1Const cSubI)
      else g1Const (siSubK (siNegK a4Mm1Pi) cSubI)) := by
    cases lmY1 <;> simp only [w0, Bool.false_eq_true, ↓reduceIte]
    · exact g1Const_encl (siMemSubK (siMemNegK a4Mm1Pi_mem) hcS)
    · exact g1Sub_encl (g1Neg_encl (g1Add_encl (g1Const_encl aGchi0_mem) (g1MulK_encl hY0
      aGchi1_mem))) (g1Const_encl hcS)
  have hw1 : G1Encl b w1 (g1Neg (g1Add (g1Const aGchi0) (g1MulK Y1 aGchi1))) :=
    g1Neg_encl (g1Add_encl (g1Const_encl aGchi0_mem) (g1MulK_encl hY1 aGchi1_mem))
  have hw2 : G1Encl b w2 (g1Neg (g1Add (g1Const aGchi0) (g1MulK Y2 aGchi1))) :=
    g1Neg_encl (g1Add_encl (g1Const_encl aGchi0_mem) (g1MulK_encl hY2 aGchi1_mem))
  have dc_g1 : ∀ {lma lmb : Bool} {wa wb ya yb : (Fin 6 → ℝ) → ℝ} {cb ca : ℝ}
      {WA WB YA YB : G1} {CB CA : SI},
      G1Encl b wa WA → G1Encl b wb WB → siMem CB cb → siMem CA ca →
      G1Encl b ya YA → G1Encl b yb YB →
      (lma = true → ∀ x, wa x = -(gchi0R + ya x * gchi1R) - ca) →
      (lmb = true → ∀ x, wb x = -(gchi0R + yb x * gchi1R) - cb) →
      G1Encl b (fun x => wb x * ya x - wa x * yb x)
        (if lma && lmb then g1Add (g1MulK YA (siSubK (siNegK aGchi0) CB)) (g1MulK YB (siAddK aGchi0
          CA))
         else g1Sub (g1Mul WB YA) (g1Mul WA YB)) := by
    intro lma lmb wa wb ya yb cb ca WA WB YA YB CB CA hwa hwb hcb hca hya hyb ha_eq hb_eq
    cases h : lma && lmb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact g1Sub_encl (g1Mul_encl hwb hya) (g1Mul_encl hwa hyb)
    · simp only [Bool.and_eq_true] at h
      simp only [↓reduceIte]
      have h1 := g1Add_encl (g1MulK_encl hya (siMemSubK (siMemNegK aGchi0_mem) hcb))
        (g1MulK_encl hyb (siMemAddK aGchi0_mem hca))
      have heq : (fun x => ya x * (-gchi0R - cb) + yb x * (gchi0R + ca)) =
          fun x => wb x * ya x - wa x * yb x := by
        funext x; rw [ha_eq h.1 x, hb_eq h.2 x]; ring
      rwa [heq] at h1
  have mk : ∀ {wa wb wc ya yb yc : (Fin 6 → ℝ) → ℝ}
      {WA YA YB YC XA XB XC DDA DCB DCC I8A : G1},
      G1Encl b wa WA → G1Encl b ya YA → G1Encl b yb YB → G1Encl b yc YC →
      G1Encl b (fun x => ya x * ya x) XA → G1Encl b (fun x => yb x * yb x) XB →
      G1Encl b (fun x => yc x * yc x) XC →
      G1Encl b (fun x => g3DD (ya x) (yb x) (yc x)) DDA →
      G1Encl b (fun x => wb x * ya x - wa x * yb x) DCB →
      G1Encl b (fun x => wc x * ya x - wa x * yc x) DCC →
      G1Encl b (fun x => (8 - ya x * ya x)⁻¹) I8A →
      (∀ x, upsX (ya x * ya x) (yb x * yb x) (yc x * yc x) = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x
        5)) →
      G1Encl b (fun x => g3AlgR (wa x) (wb x) (wc x) (ya x) (yb x) (yc x))
        (g1Add (g1Add (g1MulK (g1Mul YA DDA) g3C1At12)
            (g1MulK (g1Mul (g1Mul (g1Sub (g1Mul (g1Const (siNegK g3C2Mm1Pi)) YA) (g1MulK WA
              g3Sqrt2))
              (g1Sub (g1Add XB XC) XA)) I8A) (siDblK g3Sqrt2)))
          (g1Neg (g1Dbl (g1Mul (g1Add (g1Mul (g1Mul DCB YB) (g1Mul XC (g1Sub (g1Add XA XB) XC)))
            (g1Mul (g1Mul DCC YC) (g1Mul XB (g1Sub (g1Add XA XC) XB)))) UIG)))) := by
    intro wa wb wc ya yb yc WA YA YB YC XA XB XC DDA DCB DCC I8A
      hwa hya hyb hyc hxa hxb hxc hdda hdcb hdcc hi8 hueq
    have ht1 := g1MulK_encl (g1Mul_encl hya hdda) g3C1_12_mem
    have hdcR := g1Sub_encl (g1Mul_encl (g1Const_encl (siMemNegK g3C2Mm1Pi_mem)) hya) (g1MulK_encl
      hwa g3Sqrt2_mem)
    have ht2 := g1MulK_encl (g1Mul_encl (g1Mul_encl hdcR (g1Sub_encl (g1Add_encl hxb hxc) hxa)) hi8)
      (siMemDblK g3Sqrt2_mem)
    have hfB := g1Mul_encl (g1Mul_encl hdcb hyb) (g1Mul_encl hxc (g1Sub_encl (g1Add_encl hxa hxb)
      hxc))
    have hfC := g1Mul_encl (g1Mul_encl hdcc hyc) (g1Mul_encl hxb (g1Sub_encl (g1Add_encl hxa hxc)
      hxb))
    have ht3 := g1Neg_encl (g1Dbl_encl (g1Mul_encl (g1Add_encl hfB hfC) hUIG))
    have htot := g1Add_encl (g1Add_encl ht1 ht2) ht3
    have heq : (fun x => ((ya x * g3DD (ya x) (yb x) (yc x)) * (1 / 12) +
          (((-((4 * mm1 / Real.pi) / 2)) * ya x - wa x * Real.sqrt 2) * (yb x * yb x + yc x * yc x -
            ya x * ya x) * (8 - ya x * ya x)⁻¹) * (Real.sqrt 2 + Real.sqrt 2)) +
        -((((wb x * ya x - wa x * yb x) * yb x) * (yc x * yc x * (ya x * ya x + yb x * yb x - yc x *
          yc x)) +
           ((wc x * ya x - wa x * yc x) * yc x) * (yb x * yb x * (ya x * ya x + yc x * yc x - yb x *
             yb x))) * (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹ +
          (((wb x * ya x - wa x * yb x) * yb x) * (yc x * yc x * (ya x * ya x + yb x * yb x - yc x *
            yc x)) +
           ((wc x * ya x - wa x * yc x) * yc x) * (yb x * yb x * (ya x * ya x + yc x * yc x - yb x *
             yb x))) * (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹)) =
        fun x => g3AlgR (wa x) (wb x) (wc x) (ya x) (yb x) (yc x) := by
      funext x; unfold g3AlgR; rw [← hueq x]; ring
    rwa [heq] at htot
  rcases ha with rfl | rfl | rfl
  · change G1Encl b (fun x => g3AlgR (w0 x) (w1 x) (w2 x) (x 0) (x 1) (x 5)) _
    unfold g3AlgG1; simp only
    exact mk hw0 hY0 hY1 hY2 hX0 hX1 hX2 hD0
      (dc_g1 hw0 hw1 siMem_zero hcS hY0 hY1 (fun h x => by simp [w0, h]) (fun _ x => by simp [w1]))
      (dc_g1 hw0 hw2 siMem_zero hcS hY0 hY2 (fun h x => by simp [w0, h]) (fun _ x => by simp [w2]))
      hI0G (fun _ => rfl)
  · change G1Encl b (fun x => g3AlgR (w1 x) (w0 x) (w2 x) (x 1) (x 0) (x 5)) _
    unfold g3AlgG1; simp only
    exact mk hw1 hY1 hY0 hY2 hX1 hX0 hX2 hD1
      (dc_g1 hw1 hw0 hcS siMem_zero hY1 hY0 (fun _ x => by simp [w1]) (fun h x => by simp [w0, h]))
      (dc_g1 hw1 hw2 siMem_zero siMem_zero hY1 hY2 (fun _ x => by simp [w1]) (fun _ x => by simp
        [w2]))
      hI1G (fun _ => by unfold upsX; ring)
  · change G1Encl b (fun x => g3AlgR (w2 x) (w0 x) (w1 x) (x 5) (x 0) (x 1)) _
    unfold g3AlgG1; simp only
    exact mk hw2 hY2 hY0 hY1 hX2 hX0 hX1 hD2
      (dc_g1 hw2 hw0 hcS siMem_zero hY2 hY0 (fun _ x => by simp [w2]) (fun h x => by simp [w0, h]))
      (dc_g1 hw2 hw1 siMem_zero siMem_zero hY2 hY1 (fun _ x => by simp [w2]) (fun _ x => by simp
        [w1]))
      hI2G (fun _ => by unfold upsX; ring)

/-- Helper: `partial1` of a function independent of coordinate `k` is `0`. -/
private theorem partial1_indep {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ} {k : Fin 6}
    (hf : ContDiffAt ℝ 1 f x) (hind : ∀ t : ℝ, f (Function.update x k t) = f x) :
    partial1 k f x = 0 := by
  apply partial1EqOfHd hf k
  rw [show (fun t => f (Function.update x k t)) = fun _ => f x from funext hind]
  exact hasDerivAt_const (x k) (f x)

private theorem mk_sactive_g3 {b : CBox6} {f : (Fin 6 → ℝ) → ℝ}
    {val g0 g1 g5 h00 h10 h11 h20 h21 h22 : SI}
    (hv : boxValidB b.lo b.hi = true)
    (hc2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f x)
    (hv_m : siMem val (f (boxMidV2 b)))
    (hg0 : siMem g0 (partial1 0 f (boxMidV2 b))) (hg1 : siMem g1 (partial1 1 f (boxMidV2 b)))
    (hg2 : partial1 2 f (boxMidV2 b) = 0) (hg3 : partial1 3 f (boxMidV2 b) = 0)
    (hg4 : partial1 4 f (boxMidV2 b) = 0) (hg5 : siMem g5 (partial1 5 f (boxMidV2 b)))
    (hh00 : ∀ ξ, boxMemV2 b ξ → siMem h00 (partial2 0 0 f ξ))
    (hh10 : ∀ ξ, boxMemV2 b ξ → siMem h10 (partial2 0 1 f ξ))
    (hh11 : ∀ ξ, boxMemV2 b ξ → siMem h11 (partial2 1 1 f ξ))
    (hh20 : ∀ ξ, boxMemV2 b ξ → siMem h20 (partial2 0 5 f ξ))
    (hh21 : ∀ ξ, boxMemV2 b ξ → siMem h21 (partial2 1 5 f ξ))
    (hh22 : ∀ ξ, boxMemV2 b ξ → siMem h22 (partial2 5 5 f ξ))
    (hzero : ∀ (i j : Fin 6) (ξ : Fin 6 → ℝ), boxMemV2 b ξ →
      (i = 2 ∨ i = 3 ∨ i = 4 ∨ j = 2 ∨ j = 3 ∨ j = 4) → partial2 j i f ξ = 0) :
    SActiveEncl (mkSBox56 b) b f
      (ajToSJet (mkSBox56 b) ⟨val, ⟨g0, g1, .zero, .zero, .zero, g5⟩,
        ⟨h00, h10, h11, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
         .zero, .zero, .zero, .zero, .zero, h20, h21, .zero, .zero, .zero, h22⟩⟩) :=
  AEncl.toSActiveEncl (aEncl_of_lower hv hc2 hv_m hg0 hg1
    (hg2 ▸ siMem_zero) (hg3 ▸ siMem_zero) (hg4 ▸ siMem_zero) hg5
    hh00 hh10 hh11
    (fun ξ hξ => (hzero 2 0 ξ hξ (Or.inl rfl)) ▸ siMem_zero)
    (fun ξ hξ => (hzero 2 1 ξ hξ (Or.inl rfl)) ▸ siMem_zero)
    (fun ξ hξ => (hzero 2 2 ξ hξ (Or.inl rfl)) ▸ siMem_zero)
    (fun ξ hξ => (hzero 3 0 ξ hξ (Or.inr (Or.inl rfl))) ▸ siMem_zero)
    (fun ξ hξ => (hzero 3 1 ξ hξ (Or.inr (Or.inl rfl))) ▸ siMem_zero)
    (fun ξ hξ => (hzero 3 2 ξ hξ (Or.inr (Or.inl rfl))) ▸ siMem_zero)
    (fun ξ hξ => (hzero 3 3 ξ hξ (Or.inr (Or.inl rfl))) ▸ siMem_zero)
    (fun ξ hξ => (hzero 4 0 ξ hξ (Or.inr (Or.inr (Or.inl rfl)))) ▸ siMem_zero)
    (fun ξ hξ => (hzero 4 1 ξ hξ (Or.inr (Or.inr (Or.inl rfl)))) ▸ siMem_zero)
    (fun ξ hξ => (hzero 4 2 ξ hξ (Or.inr (Or.inr (Or.inl rfl)))) ▸ siMem_zero)
    (fun ξ hξ => (hzero 4 3 ξ hξ (Or.inr (Or.inr (Or.inl rfl)))) ▸ siMem_zero)
    (fun ξ hξ => (hzero 4 4 ξ hξ (Or.inr (Or.inr (Or.inl rfl)))) ▸ siMem_zero)
    hh20 hh21
    (fun ξ hξ => (hzero 5 2 ξ hξ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ▸ siMem_zero)
    (fun ξ hξ => (hzero 5 3 ξ hξ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) ▸ siMem_zero)
    (fun ξ hξ => (hzero 5 4 ξ hξ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) ▸ siMem_zero)
    hh22)

/-- Simplified algebraic form of `gamma3fTarget`. -/
private noncomputable def g3fSimp (lmY1 : Bool) (cSubR cCR : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let w0x := (if lmY1 then -(gchi0R + x 0 * gchi1R) else -(4 * mm1 / Real.pi)) - cSubR
  let w1x := -(gchi0R + x 1 * gchi1R)
  let w2x := -(gchi0R + x 5 * gchi1R)
  Real.sqrt (g3D (x 0) (x 1) (x 5)) * (1 / 12) + (8 * mm1) * (3 / 4) +
    (g3D0 (x 0) (x 1) (x 5) + g3D0 (x 1) (x 5) (x 0) + g3D0 (x 5) (x 0) (x 1)) * (-((4 * mm1 /
      Real.pi) / 2)) +
    g3D3 (x 0) (x 1) (x 5) * w0x + g3D3 (x 1) (x 5) (x 0) * w1x + g3D3 (x 5) (x 1) (x 0) * w2x + cCR

private theorem g3f_eq_simp (lmY1 : Bool) (cSubR cCR : ℝ) (x : Fin 6 → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h5 : 0 < x 5) (hD : 0 < g3D (x 0) (x 1) (x 5)) :
    gamma3fTarget lmY1 cSubR cCR x = g3fSimp lmY1 cSubR cCR x := by
  unfold gamma3fTarget g3fSimp; dsimp only
  rw [g3_delta_eq, g3_d0_eq hD,
      g3_d0_eq (by
        rw [show g3D (x 1) (x 5) (x 0) = g3D (x 0) (x 1) (x 5) by unfold g3D upsX; ring]
        exact hD),
      g3_d0_eq (by
        rw [show g3D (x 5) (x 0) (x 1) = g3D (x 0) (x 1) (x 5) by unfold g3D upsX; ring]
        exact hD),
      g3_d3_eq h0 hD,
      g3_d3_eq h1 (by
        rw [show g3D (x 1) (x 5) (x 0) = g3D (x 0) (x 1) (x 5) by unfold g3D upsX; ring]
        exact hD),
      g3_d3_eq h5 (by
        rw [show g3D (x 5) (x 1) (x 0) = g3D (x 0) (x 1) (x 5) by unfold g3D upsX; ring]
        exact hD)]
  ring

private theorem g3fSimp_cn (lmY1 : Bool) (cSubR cCR : ℝ) (n : ℕ) (z : Fin 6 → ℝ)
    (hD : 0 < g3D (z 0) (z 1) (z 5)) : ContDiffAt ℝ n (g3fSimp lmY1 cSubR cCR) z := by
  unfold g3fSimp
  have hdp : ∀ (p q s : Fin 6), g3D (z p) (z q) (z s) = g3D (z 0) (z 1) (z 5) →
      ContDiffAt ℝ n (fun w : Fin 6 → ℝ => Real.sqrt (g3D (w p) (w q) (w s))) z := fun p q s hE =>
    (Real.contDiffAt_sqrt (by rw [hE]; exact ne_of_gt hD)).comp z
      (by unfold g3D upsX; have := contDiffCoord6 p; have := contDiffCoord6 q; have :=
        contDiffCoord6 s; fun_prop)
  have h0d : ∀ (p q s : Fin 6), g3D (z p) (z q) (z s) = g3D (z 0) (z 1) (z 5) →
      ContDiffAt ℝ n (fun w : Fin 6 → ℝ => g3D0 (w p) (w q) (w s)) z := fun p q s hE => by
    unfold g3D0 g3DD
    have hnum : ContDiffAt ℝ n (fun w : Fin 6 → ℝ => -(4 * (w q * w q + w s * w s - w p * w p) - w q
      * w q * (w s * w s))) z := by
      have := contDiffCoord6 p; have := contDiffCoord6 q; have := contDiffCoord6 s; fun_prop
    exact contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp z (hnum.div
      (contDiffAt_const.mul (hdp p q s hE)) (by rw [hE]; positivity)))
  have h3d : ∀ (p q s : Fin 6), g3D (z p) (z q) (z s) = g3D (z 0) (z 1) (z 5) →
      ContDiffAt ℝ n (fun w : Fin 6 → ℝ => g3D3 (w p) (w q) (w s)) z := fun p q s hE => by
    unfold g3D3
    have hnum : ContDiffAt ℝ n (fun w : Fin 6 → ℝ => -(w p * (w q * w q + w s * w s - w p * w p))) z
      := by
      have := contDiffCoord6 p; have := contDiffCoord6 q; have := contDiffCoord6 s; fun_prop
    exact contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp z (hnum.div
      (contDiffAt_const.mul (hdp p q s hE)) (by rw [hE]; positivity)))
  have hw0c : ContDiffAt ℝ n (fun w : Fin 6 → ℝ => (if lmY1 then -(gchi0R + w 0 * gchi1R) else -(4 *
    mm1 / Real.pi)) - cSubR) z := by
    cases lmY1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact contDiffAt_const
    · have := contDiffCoord6 0; fun_prop
  exact (((((hdp 0 1 5 rfl).mul contDiffAt_const).add contDiffAt_const).add
    ((((h0d 0 1 5 rfl).add (h0d 1 5 0 (by unfold g3D upsX; ring))).add (h0d 5 0 1 (by
      unfold g3D upsX
      ring))).mul contDiffAt_const)).add
    ((h3d 0 1 5 rfl).mul hw0c) |>.add ((h3d 1 5 0 (by unfold g3D upsX; ring)).mul (by
      have := contDiffCoord6 1
      fun_prop))
    |>.add ((h3d 5 1 0 (by unfold g3D upsX; ring)).mul (by
      have := contDiffCoord6 5
      fun_prop))).add contDiffAt_const

private theorem g3D3_mul_c1 (p q s : Fin 6) (ξ : Fin 6 → ℝ) (hD : 0 < g3D (ξ 0) (ξ 1) (ξ 5))
    (hE : g3D (ξ p) (ξ q) (ξ s) = g3D (ξ 0) (ξ 1) (ξ 5)) :
    ContDiffAt ℝ 1 (fun z : Fin 6 → ℝ => g3D3 (z p) (z q) (z s) * (-gchi1R)) ξ := by
  unfold g3D3
  have hDp : ContDiffAt ℝ 1 (fun z : Fin 6 → ℝ => g3D (z p) (z q) (z s)) ξ := by
    unfold g3D upsX; have := contDiffCoord6 p; have := contDiffCoord6 q; have := contDiffCoord6
      s; fun_prop
  have hsp : ContDiffAt ℝ 1 (fun z : Fin 6 → ℝ => Real.sqrt (g3D (z p) (z q) (z s))) ξ :=
    (Real.contDiffAt_sqrt (by rw [hE]; exact ne_of_gt hD)).comp ξ hDp
  have hnum : ContDiffAt ℝ 1 (fun z : Fin 6 → ℝ => -(z p * (z q * z q + z s * z s - z p * z p))) ξ
    := by
    have := contDiffCoord6 p; have := contDiffCoord6 q; have := contDiffCoord6 s; fun_prop
  exact (contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp ξ
    (hnum.div (contDiffAt_const.mul hsp) (by rw [hE]; positivity)))).mul contDiffAt_const

private theorem g3f_ev_open (lmY1 : Bool) (cSubR cCR : ℝ) (z : Fin 6 → ℝ)
    (hz : 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5) (hDz : 0 < g3D (z 0) (z 1) (z 5)) :
    gamma3fTarget lmY1 cSubR cCR =ᶠ[nhds z] g3fSimp lmY1 cSubR cCR := by
  have hcD : Continuous (fun w : Fin 6 → ℝ => g3D (w 0) (w 1) (w 5)) := by unfold g3D upsX; fun_prop
  have hO : IsOpen {w : Fin 6 → ℝ | (0 < w 0 ∧ 0 < w 1 ∧ 0 < w 5) ∧ 0 < g3D (w 0) (w 1) (w 5)} :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt continuous_const
        (continuous_apply 5)))).inter
      (isOpen_lt continuous_const hcD)
  filter_upwards [hO.mem_nhds ⟨hz, hDz⟩] with w hw
  exact g3f_eq_simp lmY1 cSubR cCR w hw.1.1 hw.1.2.1 hw.1.2.2 hw.2

private theorem g3f_p1_ev_nbhd (lmY1 : Bool) (cSubR cCR : ℝ) (i : Fin 6) (x : Fin 6 → ℝ)
    (hx : 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 5) (hDx : 0 < g3D (x 0) (x 1) (x 5)) :
    partial1 i (gamma3fTarget lmY1 cSubR cCR) =ᶠ[nhds x] partial1 i (g3fSimp lmY1 cSubR cCR) := by
  have hcD : Continuous (fun w : Fin 6 → ℝ => g3D (w 0) (w 1) (w 5)) := by unfold g3D upsX; fun_prop
  have hO : IsOpen {z : Fin 6 → ℝ | (0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5) ∧ 0 < g3D (z 0) (z 1) (z 5)} :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt continuous_const
        (continuous_apply 5)))).inter
      (isOpen_lt continuous_const hcD)
  filter_upwards [hO.mem_nhds ⟨hx, hDx⟩] with z hz
  unfold partial1
  rw [(g3f_ev_open lmY1 cSubR cCR z hz.1 hz.2).fderiv_eq]

private theorem g3_dd_diag_mem {b : CBox6} {dBox iUv iSDB : SI}
    (hdB : ∀ x, boxMemV2 b x → siMem dBox (g3D (x 0) (x 1) (x 5)))
    (hiU : ∀ x, boxMemV2 b x → siMem iUv (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹)
    (hiS : ∀ x, boxMemV2 b x → siMem iSDB (Real.sqrt (g3D (x 0) (x 1) (x 5)))⁻¹)
    (a b1 c1 : Fin 6) (ξ : Fin 6 → ℝ) (hξ : boxMemV2 b ξ)
    {XA XB XC SA DDA I8A : SI}
    (hxa : siMem XA (ξ a * ξ a)) (hxb : siMem XB (ξ b1 * ξ b1)) (hxc : siMem XC (ξ c1 * ξ c1))
    (hsa : siMem SA (ξ b1 * ξ b1 + ξ c1 * ξ c1 - ξ a * ξ a)) (hdda : siMem DDA (g3DD (ξ a) (ξ b1) (ξ
      c1)))
    (hi8a : siMem I8A (8 - ξ a * ξ a)⁻¹)
    (hDeq : g3D (ξ a) (ξ b1) (ξ c1) = g3D (ξ 0) (ξ 1) (ξ 5))
    (huEq : upsX (ξ a * ξ a) (ξ b1 * ξ b1) (ξ c1 * ξ c1) = upsX (ξ 0 * ξ 0) (ξ 1 * ξ 1) (ξ 5 * ξ 5))
      :
    siMem (siMul56K (siNegK (siDblK (siMul56K
        (siSubK (siMul56K (siSubK (siSubK (siAddK XB XC) (siDblK XA)) XA) dBox)
                (siMul56K (siMul56K XA SA) DDA))
        (siMul56K I8A iUv)))) iSDB)
      (-(2 * ((ξ b1 * ξ b1 + ξ c1 * ξ c1 - 3 * (ξ a * ξ a)) * g3D (ξ a) (ξ b1) (ξ c1) -
            (ξ a * ξ a) * (ξ b1 * ξ b1 + ξ c1 * ξ c1 - ξ a * ξ a) * g3DD (ξ a) (ξ b1) (ξ c1)) *
        ((8 - ξ a * ξ a)⁻¹ * (upsX (ξ a * ξ a) (ξ b1 * ξ b1) (ξ c1 * ξ c1))⁻¹)) *
        (Real.sqrt (g3D (ξ a) (ξ b1) (ξ c1)))⁻¹) := by
  have h1 := siMemSubK (siMemMul56K (siMemSubK (siMemSubK (siMemAddK hxb hxc) (siMemDblK hxa))
    hxa) (hdB ξ hξ))
    (siMemMul56K (siMemMul56K hxa hsa) hdda)
  have h2 := siMemMul56K hi8a (hiU ξ hξ)
  have h3 := siMemMul56K (siMemNegK (siMemDblK (siMemMul56K h1 h2))) (hiS ξ hξ)
  rw [← hDeq, ← huEq] at h3
  convert h3 using 1; ring

private theorem g3_dd_off_mem {b : CBox6} {dBox iUv iSDB : SI}
    (hdB : ∀ x, boxMemV2 b x → siMem dBox (g3D (x 0) (x 1) (x 5)))
    (hiU : ∀ x, boxMemV2 b x → siMem iUv (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹)
    (hiS : ∀ x, boxMemV2 b x → siMem iSDB (Real.sqrt (g3D (x 0) (x 1) (x 5)))⁻¹)
    (a j b1 c1 : Fin 6) (ξ : Fin 6 → ℝ) (hξ : boxMemV2 b ξ)
    {YA YJ SA DDJ I8A : SI}
    (hya : siMem YA (ξ a)) (hyj : siMem YJ (ξ j))
    (hsa : siMem SA (ξ b1 * ξ b1 + ξ c1 * ξ c1 - ξ a * ξ a)) (hddj : siMem DDJ (g3DD (ξ j) (ξ a) (ξ
      c1)))
    (hi8a : siMem I8A (8 - ξ a * ξ a)⁻¹)
    (hDeq : g3D (ξ a) (ξ b1) (ξ c1) = g3D (ξ 0) (ξ 1) (ξ 5))
    (huEq : upsX (ξ a * ξ a) (ξ b1 * ξ b1) (ξ c1 * ξ c1) = upsX (ξ 0 * ξ 0) (ξ 1 * ξ 1) (ξ 5 * ξ 5))
      :
    siMem (siMul56K (siNegK (siDblK (siMul56K (siMul56K (siMul56K YA YJ)
        (siSubK (siDblK dBox) (siMul56K SA DDJ)))
        (siMul56K I8A iUv)))) iSDB)
      (-(2 * (ξ a * ξ j * (2 * g3D (ξ a) (ξ b1) (ξ c1) - (ξ b1 * ξ b1 + ξ c1 * ξ c1 - ξ a * ξ a) *
        g3DD (ξ j) (ξ a) (ξ c1))) *
        ((8 - ξ a * ξ a)⁻¹ * (upsX (ξ a * ξ a) (ξ b1 * ξ b1) (ξ c1 * ξ c1))⁻¹)) *
        (Real.sqrt (g3D (ξ a) (ξ b1) (ξ c1)))⁻¹) := by
  have h1 := siMemSubK (siMemDblK (hdB ξ hξ)) (siMemMul56K hsa hddj)
  have h2 := siMemMul56K hi8a (hiU ξ hξ)
  have h3 := siMemMul56K (siMemNegK (siMemDblK (siMemMul56K (siMemMul56K (siMemMul56K hya hyj)
    h1) h2))) (hiS ξ hξ)
  rw [← hDeq, ← huEq] at h3
  convert h3 using 1; ring

private theorem g3_ups_diff1 (x : Fin 6 → ℝ) :
    ContDiffAt ℝ 1 (fun z : Fin 6 → ℝ => upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5)) x := by
  unfold upsX; have := contDiffCoord6 0; have := contDiffCoord6 1; have := contDiffCoord6 5;
    fun_prop

private theorem g3_D_diff1 (x : Fin 6 → ℝ) :
    ContDiffAt ℝ 1 (fun z : Fin 6 → ℝ => g3D (z 0) (z 1) (z 5)) x := by
  unfold g3D upsX; have := contDiffCoord6 0; have := contDiffCoord6 1; have := contDiffCoord6 5;
    fun_prop

private theorem g3_ups_p1 (j b1 c1 : Fin 6) (x : Fin 6 → ℝ)
    (heq : (fun z : Fin 6 → ℝ => upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5)) =
      fun z => upsX (z j * z j) (z b1 * z b1) (z c1 * z c1))
    (hjb : j ≠ b1) (hjc : j ≠ c1) :
    partial1 j (fun z => upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5)) x =
      4 * x j * (x b1 * x b1 + x c1 * x c1 - x j * x j) := by
  rw [heq]; apply partial1EqOfHd (by rw [← heq]; exact g3_ups_diff1 x) j
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x j) (x j) := (hasDerivAt_pow 2 (x j)).congr_deriv
    (by ring)
  have h4 : HasDerivAt (fun t : ℝ => (t ^ 2) ^ 2) (2 * (x j ^ 2) * (2 * x j)) (x j) := by
    have hc := (hasDerivAt_pow 2 (x j ^ 2)).comp (x j) ht2
    simpa [Function.comp_def] using hc.congr_deriv (by ring)
  have hd := (((h4.neg.sub_const ((x b1 * x b1) ^ 2)).sub_const ((x c1 * x c1) ^ 2)).add
    ((ht2.mul_const (x b1 * x b1)).const_mul 2) |>.add ((ht2.mul_const (x c1 * x c1)).const_mul 2)
    |>.add_const (2 * (x b1 * x b1) * (x c1 * x c1))).congr_deriv
    (show _ = 4 * x j * (x b1 * x b1 + x c1 * x c1 - x j * x j) by ring)
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    simp only [Function.update_self, Function.update_of_ne hjb.symm, Function.update_of_ne hjc.symm,
      upsX]; ring)

private theorem g3_inv_sqrt_encl {b : CBox6} {Y0 Y1 Y2 : SI} {dD0G dD1G dD2G : G1}
    {iDB iSDB : SI}
    (hY0m : ∀ x, boxMemV2 b x → siMem Y0 (x 0))
    (hY1m : ∀ x, boxMemV2 b x → siMem Y1 (x 1))
    (hY2m : ∀ x, boxMemV2 b x → siMem Y2 (x 5))
    (hdD0G : G1Encl b (fun x => g3DD (x 0) (x 1) (x 5)) dD0G)
    (hdD1G : G1Encl b (fun x => g3DD (x 1) (x 0) (x 5)) dD1G)
    (hdD2G : G1Encl b (fun x => g3DD (x 5) (x 0) (x 1)) dD2G)
    (hdel3 : ∀ x, boxMemV2 b x → 0 < g3D (x 0) (x 1) (x 5))
    (hiDB_mem : ∀ x, boxMemV2 b x → siMem iDB (g3D (x 0) (x 1) (x 5))⁻¹)
    (hiSDB_mem : ∀ x, boxMemV2 b x → siMem iSDB (Real.sqrt (g3D (x 0) (x 1) (x 5)))⁻¹) :
    let Dp0B := siDblK (siMul56K Y0 dD0G.v)
    let Dp1B := siDblK (siMul56K Y1 dD1G.v)
    let Dp2B := siDblK (siMul56K Y2 dD2G.v)
    let kInv := siNegK (siMul56K (siMul56K g3CHalf iDB) iSDB)
    G1Encl b (fun x => (Real.sqrt (g3D (x 0) (x 1) (x 5)))⁻¹)
      ⟨iSDB, siMul56K Dp0B kInv, siMul56K Dp1B kInv, siMul56K Dp2B kInv⟩ := by
  intro Dp0B Dp1B Dp2B kInv
  have hk_mem : ∀ x, boxMemV2 b x →
      siMem kInv (-(1 / 2 * (g3D (x 0) (x 1) (x 5))⁻¹ * (Real.sqrt (g3D (x 0) (x 1) (x 5)))⁻¹)) :=
    fun x hx => siMemNegK (siMemMul56K (siMemMul56K g3CHalf_mem (hiDB_mem x hx)) (hiSDB_mem x
      hx))
  have hc1 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 1 (fun z : Fin 6 → ℝ => (Real.sqrt (g3D (z 0) (z 1) (z
    5)))⁻¹) x :=
    fun x hx => ((Real.contDiffAt_sqrt (ne_of_gt (hdel3 x hx))).comp x (g3_D_diff1 x)).inv
      (Real.sqrt_ne_zero'.mpr (hdel3 x hx))
  have hpd : ∀ (j : Fin 6) (x : Fin 6 → ℝ), boxMemV2 b x → ∀ (dd : ℝ),
      HasDerivAt (fun t => g3D (Function.update x j t 0) (Function.update x j t 1) (Function.update
        x j t 5)) dd (x j) →
      partial1 j (fun z => (Real.sqrt (g3D (z 0) (z 1) (z 5)))⁻¹) x =
        dd * (-(1 / 2 * (g3D (x 0) (x 1) (x 5))⁻¹ * (Real.sqrt (g3D (x 0) (x 1) (x 5)))⁻¹)) :=
    fun j x hx dd hdg => by
      apply partial1EqOfHd (hc1 x hx) j
      have hDpos := hdel3 x hx
      have hDu : 0 < g3D (Function.update x j (x j) 0) (Function.update x j (x j) 1)
        (Function.update x j (x j) 5) := by
        simpa [Function.update_eq_self] using hDpos
      refine ((hdg.sqrt (ne_of_gt hDu)).inv (Real.sqrt_ne_zero'.mpr hDu)).congr_deriv ?_
      have hs_eq : Real.sqrt (g3D (Function.update x j (x j) 0) (Function.update x j (x j) 1)
        (Function.update x j (x j) 5)) =
          Real.sqrt (g3D (x 0) (x 1) (x 5)) := by simp
      rw [hs_eq]
      have hne : Real.sqrt (g3D (x 0) (x 1) (x 5)) ≠ 0 := by positivity
      have hsq : Real.sqrt (g3D (x 0) (x 1) (x 5)) ^ 2 = g3D (x 0) (x 1) (x 5) := Real.sq_sqrt
        hDpos.le
      field_simp [hne, ne_of_gt hDpos]; rw [hsq]
  refine ⟨hc1, hiSDB_mem, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hpd 0 x hx (2 * x 0 * g3DD (x 0) (x 1) (x 5))
      (by simpa [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 6) ≠ 0),
        Function.update_of_ne (by decide : (5 : Fin 6) ≠ 0)] using hd_g3D (x 0) (x 1) (x 5))]
    exact siMemMul56K (by
      convert siMemDblK (siMemMul56K (hY0m x hx) (hdD0G.v_mem x hx)) using 1
      ring) (hk_mem x hx)
  · rw [hpd 1 x hx (2 * x 1 * g3DD (x 1) (x 0) (x 5))
      ((hd_g3D (x 1) (x 0) (x 5)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 6) ≠ 1),
          Function.update_of_ne (by decide : (5 : Fin 6) ≠ 1)]
        exact (g3_D_sym _ _ _).1.symm))]
    exact siMemMul56K (by
      convert siMemDblK (siMemMul56K (hY1m x hx) (hdD1G.v_mem x hx)) using 1
      ring) (hk_mem x hx)
  · rw [hpd 5 x hx (2 * x 5 * g3DD (x 5) (x 0) (x 1))
      ((hd_g3D (x 5) (x 0) (x 1)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5),
          Function.update_of_ne (by decide : (1 : Fin 6) ≠ 5)]
        unfold g3D upsX; ring))]
    exact siMemMul56K (by
      convert siMemDblK (siMemMul56K (hY2m x hx) (hdD2G.v_mem x hx)) using 1
      ring) (hk_mem x hx)

/-- Fully opaque-variable body proof for `evalGamma3fAJ_encl` (ZERO `whnf` blowup!). -/
private theorem g3_hw0_mem (lmY1 : Bool) {y0 cSubI : SI} {cy0 cSubR : ℝ}
    (hy0 : siMem y0 cy0) (hcS : siMem cSubI cSubR) :
    siMem (if lmY1 then siSubK (siNegK (siAddK aGchi0 (siMul56K y0 aGchi1))) cSubI else siSubK
      (siNegK a4Mm1Pi) cSubI)
      ((if lmY1 then -(gchi0R + cy0 * gchi1R) else -(4 * mm1 / Real.pi)) - cSubR) := by
  cases lmY1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact siMemSubK (siMemNegK a4Mm1Pi_mem) hcS
  · exact siMemSubK (siMemNegK (siMemAddK aGchi0_mem (siMemMul56K hy0 aGchi1_mem))) hcS

private theorem g3_first_partials (lmY1 : Bool) (cSubR cCR : ℝ) :
    let fSimp := g3fSimp lmY1 cSubR cCR
    let w0f (z : Fin 6 → ℝ) := (if lmY1 then -(gchi0R + z 0 * gchi1R) else -(4 * mm1 / Real.pi)) -
      cSubR
    let w1f (z : Fin 6 → ℝ) := -(gchi0R + z 1 * gchi1R)
    let w2f (z : Fin 6 → ℝ) := -(gchi0R + z 5 * gchi1R)
    let g0f (z : Fin 6 → ℝ) := g3AlgR (w0f z) (w1f z) (w2f z) (z 0) (z 1) (z 5) * (Real.sqrt (g3D (z
      0) (z 1) (z 5)))⁻¹ +
      if lmY1 then g3D3 (z 0) (z 1) (z 5) * (-gchi1R) else 0
    let g1f (z : Fin 6 → ℝ) := g3AlgR (w1f z) (w0f z) (w2f z) (z 1) (z 0) (z 5) * (Real.sqrt (g3D (z
      0) (z 1) (z 5)))⁻¹ +
      g3D3 (z 1) (z 0) (z 5) * (-gchi1R)
    let g2f (z : Fin 6 → ℝ) := g3AlgR (w2f z) (w0f z) (w1f z) (z 5) (z 0) (z 1) * (Real.sqrt (g3D (z
      0) (z 1) (z 5)))⁻¹ +
      g3D3 (z 5) (z 0) (z 1) * (-gchi1R)
    ∀ z, (0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5) → 0 < g3D (z 0) (z 1) (z 5) →
      0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) →
      0 < 8 - z 0 * z 0 → 0 < 8 - z 1 * z 1 → 0 < 8 - z 5 * z 5 →
      partial1 0 fSimp z = g0f z ∧ partial1 1 fSimp z = g1f z ∧ partial1 5 fSimp z = g2f z := by
  intro fSimp w0f w1f w2f g0f g1f g2f
  have hP1_0_pt : ∀ z, (0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5) → 0 < g3D (z 0) (z 1) (z 5) →
      0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) → 0 < 8 - z 0 * z 0 → 0 < 8 - z 1 * z 1 → 0 < 8 -
        z 5 * z 5 →
      partial1 0 fSimp z = g0f z := fun z hz hD hu h80 h81 h82 => by
    apply partial1EqOfHd (g3fSimp_cn lmY1 cSubR cCR 1 z hD) 0
    exact (hd_g3_axis lmY1 cSubR cCR (w1f z) (w2f z) hz.1 hz.2.1 hz.2.2 hD hu h80 h81
      h82).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by
        dsimp only [fSimp, g3fSimp, w1f, w2f]
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 6) ≠ 0),
          Function.update_of_ne (by decide : (5 : Fin 6) ≠ 0), g3_d3_sym (z 5) t (z 1)])
  have hP1_1_pt : ∀ z, (0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5) → 0 < g3D (z 0) (z 1) (z 5) →
      0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) → 0 < 8 - z 0 * z 0 → 0 < 8 - z 1 * z 1 → 0 < 8 -
        z 5 * z 5 →
      partial1 1 fSimp z = g1f z := fun z hz hD hu h80 h81 h82 => by
    apply partial1EqOfHd (g3fSimp_cn lmY1 cSubR cCR 1 z hD) 1
    exact ((hd_g3_axis true 0 cCR (w0f z) (w2f z) hz.2.1 hz.1 hz.2.2
      (by rw [(g3_D_sym _ _ _).1]; exact hD) (by rw [(g3_ups_sym _ _ _).1]; exact hu) h81 h80
        h82).congr_deriv
      (by simp only [g1f, w1f, (g3_D_sym (z 0) (z 1) (z 5)).1, ↓reduceIte,
        sub_zero])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by
        dsimp only [fSimp, g3fSimp, w0f, w2f]
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 6) ≠ 1),
          Function.update_of_ne (by decide : (5 : Fin 6) ≠ 1), ↓reduceIte, sub_zero]
        rw [(g3_D_sym (z 0) t (z 5)).1, g3_d0_sym (z 0) (z 5) t, g3_d0_sym t (z 0) (z 5), g3_d0_sym
          (z 5) t (z 0),
            g3_d3_sym (z 0) (z 5) t, g3_d3_sym t (z 0) (z 5), g3_d3_sym (z 5) (z 0) t]
        ring)
  have hP1_5_pt : ∀ z, (0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5) → 0 < g3D (z 0) (z 1) (z 5) →
      0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) → 0 < 8 - z 0 * z 0 → 0 < 8 - z 1 * z 1 → 0 < 8 -
        z 5 * z 5 →
      partial1 5 fSimp z = g2f z := fun z hz hD hu h80 h81 h82 => by
    apply partial1EqOfHd (g3fSimp_cn lmY1 cSubR cCR 1 z hD) 5
    exact ((hd_g3_axis true 0 cCR (w0f z) (w1f z) hz.2.2 hz.1 hz.2.1
      (by rw [(g3_D_sym _ _ _).2]; exact hD) (by rw [(g3_ups_sym _ _ _).2]; exact hu) h82 h80
        h81).congr_deriv
      (by simp only [g2f, w2f, (g3_D_sym (z 0) (z 1) (z 5)).2, ↓reduceIte,
        sub_zero])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by
        dsimp only [fSimp, g3fSimp, w0f, w1f]
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5),
          Function.update_of_ne (by decide : (1 : Fin 6) ≠ 5), ↓reduceIte, sub_zero]
        rw [(g3_D_sym (z 0) (z 1) t).2, g3_d3_sym (z 1) (z 0) t, g3_d3_sym t (z 0) (z 1)]
        ring)
  intro z hp hD hu h80 h81 h82
  exact ⟨hP1_0_pt z hp hD hu h80 h81 h82, hP1_1_pt z hp hD hu h80 h81 h82,
    hP1_5_pt z hp hD hu h80 h81 h82⟩

private theorem g3_second_from_first {b : CBox6} (lmY1 : Bool) (cSubR cCR : ℝ)
    (hpos : ∀ x, boxMemV2 b x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 5)
    (hdel3 : ∀ x, boxMemV2 b x → 0 < g3D (x 0) (x 1) (x 5))
    (hu_pos : ∀ x, boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (h80_pos : ∀ x, boxMemV2 b x → 0 < 8 - x 0 * x 0)
    (h81_pos : ∀ x, boxMemV2 b x → 0 < 8 - x 1 * x 1)
    (h82_pos : ∀ x, boxMemV2 b x → 0 < 8 - x 5 * x 5) :
    let F := gamma3fTarget lmY1 cSubR cCR
    let fSimp := g3fSimp lmY1 cSubR cCR
    ∀ (i j : Fin 6) (gf : (Fin 6 → ℝ) → ℝ) (ξ : Fin 6 → ℝ), boxMemV2 b ξ →
      (∀ z, (0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5) → 0 < g3D (z 0) (z 1) (z 5) →
        0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) → 0 < 8 - z 0 * z 0 → 0 < 8 - z 1 * z 1 →
        0 < 8 - z 5 * z 5 → partial1 i fSimp z = gf z) →
      partial2 j i F ξ = partial1 j gf ξ := by
  intro F fSimp i j gf ξ hξ hglob
  unfold partial2
  rw [(g3f_p1_ev_nbhd lmY1 cSubR cCR i ξ (hpos ξ hξ) (hdel3 ξ hξ)).fderiv_eq]
  have hO : IsOpen {z : Fin 6 → ℝ | (0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5) ∧ 0 < g3D (z 0) (z 1) (z 5) ∧
      0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) ∧ 0 < 8 - z 0 * z 0 ∧ 0 < 8 - z 1 * z 1 ∧ 0 < 8
        - z 5 * z 5} := by
    have c0 := continuous_apply (0 : Fin 6) (A := fun _ : Fin 6 => ℝ)
    have c1 := continuous_apply (1 : Fin 6) (A := fun _ : Fin 6 => ℝ)
    have c5 := continuous_apply (5 : Fin 6) (A := fun _ : Fin 6 => ℝ)
    have hcD : Continuous (fun z : Fin 6 → ℝ => g3D (z 0) (z 1) (z 5)) := by
      unfold g3D upsX
      fun_prop
    have hcU : Continuous (fun z : Fin 6 → ℝ => upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5)) := by
      unfold upsX; fun_prop
    have hc80 : Continuous (fun z : Fin 6 → ℝ => 8 - z 0 * z 0) := by fun_prop
    have hc81 : Continuous (fun z : Fin 6 → ℝ => 8 - z 1 * z 1) := by fun_prop
    have hc82 : Continuous (fun z : Fin 6 → ℝ => 8 - z 5 * z 5) := by fun_prop
    exact ((isOpen_lt continuous_const c0).inter ((isOpen_lt continuous_const c1).inter (isOpen_lt
      continuous_const c5))).inter
      ((isOpen_lt continuous_const hcD).inter
        ((isOpen_lt continuous_const hcU).inter
          ((isOpen_lt continuous_const hc80).inter ((isOpen_lt continuous_const hc81).inter
            (isOpen_lt continuous_const hc82)))))
  have hev : partial1 i fSimp =ᶠ[nhds ξ] gf := by
    filter_upwards [hO.mem_nhds ⟨hpos ξ hξ, hdel3 ξ hξ, hu_pos ξ hξ, h80_pos ξ hξ, h81_pos ξ hξ,
      h82_pos ξ hξ⟩] with z hz
    exact hglob z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2
  unfold partial1 at hev ⊢
  exact congrArg (fun L : (Fin 6 → ℝ) →L[ℝ] ℝ => L (coord j)) hev.fderiv_eq

private theorem g3_center_mem (lmY1 : Bool) {c : Fin 6 → ℝ} {cSubR cCR : ℝ}
    {cSubI ccI y0 y1 y2 s01 s12 s23 dD0m dD1m dD2m sD iSD : SI}
    (hcS : siMem cSubI cSubR) (hcc : siMem ccI cCR)
    (hpos : 0 < c 0 ∧ 0 < c 1 ∧ 0 < c 5) (hdel3 : 0 < g3D (c 0) (c 1) (c 5))
    (hy0c : siMem y0 (c 0)) (hy1c : siMem y1 (c 1)) (hy2c : siMem y2 (c 5))
    (hs01c : siMem s01 (c 1 * c 1 + c 5 * c 5 - c 0 * c 0))
    (hs12c : siMem s12 (c 0 * c 0 + c 5 * c 5 - c 1 * c 1))
    (hs23c : siMem s23 (c 0 * c 0 + c 1 * c 1 - c 5 * c 5))
    (hdD0c : siMem dD0m (g3DD (c 0) (c 1) (c 5)))
    (hdD1c : siMem dD1m (g3DD (c 1) (c 0) (c 5)))
    (hdD2c : siMem dD2m (g3DD (c 5) (c 0) (c 1)))
    (hsD_mem : siMem sD (Real.sqrt (g3D (c 0) (c 1) (c 5))))
    (hiSD_mem : siMem iSD (Real.sqrt (g3D (c 0) (c 1) (c 5)))⁻¹) :
    let i2sD := siMul56K g3CHalf iSD
    let i8sD := siMul56K g3Inv2s2 iSD
    let d0 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD0m) i8sD))
    let d1 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD1m) i8sD))
    let d2 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD2m) i8sD))
    let d3 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y0 s01)) i2sD))
    let d4 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y1 s12)) i2sD))
    let d5 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y2 s23)) i2sD))
    let w0m := if lmY1 then siSubK (siNegK (siAddK aGchi0 (siMul56K y0 aGchi1))) cSubI else siSubK
      (siNegK a4Mm1Pi) cSubI
    let w1m := siNegK (siAddK aGchi0 (siMul56K y1 aGchi1))
    let w2m := siNegK (siAddK aGchi0 (siMul56K y2 aGchi1))
    let val := siAddK (siAddK (siAddK (siMul56K sD g3C1At12) g3C6Mm1)
        (siMul56K (siAddK (siAddK d0 d1) d2) (siNegK g3C2Mm1Pi)))
      (siAddK (siAddK (siAddK (siMul56K d3 w0m) (siMul56K d4 w1m)) (siMul56K d5 w2m)) ccI)
    siMem val (gamma3fTarget lmY1 cSubR cCR c) ∧
      siMem d3 (g3D3 (c 0) (c 1) (c 5)) ∧ siMem d4 (g3D3 (c 1) (c 5) (c 0)) ∧
      siMem d5 (g3D3 (c 5) (c 1) (c 0)) := by
  intro i2sD i8sD d0 d1 d2 d3 d4 d5 w0 w1 w2 val
  let F := gamma3fTarget lmY1 cSubR cCR
  have hi2sD_m := siMemMul56K g3CHalf_mem hiSD_mem
  have hi8sD_m := siMemMul56K g3Inv2s2_mem hiSD_mem
  have hd3_m : siMem (siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y0 s01)) (siMul56K
    g3CHalf iSD)))) (g3D3 (c 0) (c 1) (c 5)) := by
    unfold g3D3; refine siMemAddK aPi2_mem ?_; rw [siAtanValue56KEqPub]
    have h := siMem_atanValue56 (siMemMul56K (siMemNegK (siMemMul56K hy0c hs01c)) hi2sD_m)
    rwa [show -(c 0 * (c 1 * c 1 + c 5 * c 5 - c 0 * c 0)) * (1 / 2 * (Real.sqrt (g3D (c 0) (c 1) (c
      5)))⁻¹) = -(c 0 * (c 1 * c 1 + c 5 * c 5 - c 0 * c 0)) / (2 * Real.sqrt (g3D (c 0) (c 1) (c
      5))) by ring] at h
  have hd4_m : siMem (siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y1 s12)) (siMul56K
    g3CHalf iSD)))) (g3D3 (c 1) (c 5) (c 0)) := by
    unfold g3D3; refine siMemAddK aPi2_mem ?_; rw [siAtanValue56KEqPub]
    rw [show g3D (c 1) (c 5) (c 0) = g3D (c 0) (c 1) (c 5) by unfold g3D upsX; ring]
    have h := siMem_atanValue56 (siMemMul56K (siMemNegK (siMemMul56K hy1c hs12c)) hi2sD_m)
    rwa [show -(c 1 * (c 0 * c 0 + c 5 * c 5 - c 1 * c 1)) * (1 / 2 * (Real.sqrt (g3D (c 0) (c 1) (c
      5)))⁻¹) = -(c 1 * (c 5 * c 5 + c 0 * c 0 - c 1 * c 1)) / (2 * Real.sqrt (g3D (c 0) (c 1) (c
      5))) by ring] at h
  have hd5_m : siMem (siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y2 s23)) (siMul56K
    g3CHalf iSD)))) (g3D3 (c 5) (c 1) (c 0)) := by
    unfold g3D3; refine siMemAddK aPi2_mem ?_; rw [siAtanValue56KEqPub]
    rw [show g3D (c 5) (c 1) (c 0) = g3D (c 0) (c 1) (c 5) by unfold g3D upsX; ring]
    have h := siMem_atanValue56 (siMemMul56K (siMemNegK (siMemMul56K hy2c hs23c)) hi2sD_m)
    rwa [show -(c 5 * (c 0 * c 0 + c 1 * c 1 - c 5 * c 5)) * (1 / 2 * (Real.sqrt (g3D (c 0) (c 1) (c
      5)))⁻¹) = -(c 5 * (c 1 * c 1 + c 0 * c 0 - c 5 * c 5)) / (2 * Real.sqrt (g3D (c 0) (c 1) (c
      5))) by ring] at h
  have hw0m := g3_hw0_mem lmY1 hy0c hcS
  have hd0m : siMem (siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD0m) (siMul56K g3Inv2s2 iSD))))
    (g3D0 (c 0) (c 1) (c 5)) := by
    unfold g3D0; refine siMemAddK aPi2_mem ?_; rw [siAtanValue56KEqPub]
    have h := siMem_atanValue56 (siMemMul56K (siMemNegK hdD0c) hi8sD_m)
    rwa [show -g3DD (c 0) (c 1) (c 5) * ((2 * Real.sqrt 2)⁻¹ * (Real.sqrt (g3D (c 0) (c 1) (c
      5)))⁻¹) = -g3DD (c 0) (c 1) (c 5) / (2 * Real.sqrt 2 * Real.sqrt (g3D (c 0) (c 1) (c 5))) by
      ring] at h
  have hd1m : siMem (siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD1m) (siMul56K g3Inv2s2 iSD))))
    (g3D0 (c 1) (c 5) (c 0)) := by
    unfold g3D0; refine siMemAddK aPi2_mem ?_; rw [siAtanValue56KEqPub]
    rw [show g3DD (c 1) (c 5) (c 0) = g3DD (c 1) (c 0) (c 5) by unfold g3DD; ring,
        show g3D (c 1) (c 5) (c 0) = g3D (c 0) (c 1) (c 5) by unfold g3D upsX; ring]
    have h := siMem_atanValue56 (siMemMul56K (siMemNegK hdD1c) hi8sD_m)
    rwa [show -g3DD (c 1) (c 0) (c 5) * ((2 * Real.sqrt 2)⁻¹ * (Real.sqrt (g3D (c 0) (c 1) (c
      5)))⁻¹) = -g3DD (c 1) (c 0) (c 5) / (2 * Real.sqrt 2 * Real.sqrt (g3D (c 0) (c 1) (c 5))) by
      ring] at h
  have hd2m : siMem (siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD2m) (siMul56K g3Inv2s2 iSD))))
    (g3D0 (c 5) (c 0) (c 1)) := by
    unfold g3D0; refine siMemAddK aPi2_mem ?_; rw [siAtanValue56KEqPub]
    rw [show g3D (c 5) (c 0) (c 1) = g3D (c 0) (c 1) (c 5) by unfold g3D upsX; ring]
    have h := siMem_atanValue56 (siMemMul56K (siMemNegK hdD2c) hi8sD_m)
    rwa [show -g3DD (c 5) (c 0) (c 1) * ((2 * Real.sqrt 2)⁻¹ * (Real.sqrt (g3D (c 0) (c 1) (c
      5)))⁻¹) = -g3DD (c 5) (c 0) (c 1) / (2 * Real.sqrt 2 * Real.sqrt (g3D (c 0) (c 1) (c 5))) by
      ring] at h
  have hw1m := siMemNegK (siMemAddK aGchi0_mem (siMemMul56K hy1c aGchi1_mem))
  have hw2m := siMemNegK (siMemAddK aGchi0_mem (siMemMul56K hy2c aGchi1_mem))
  have hv_m : siMem (siAddK (siAddK (siAddK (siMul56K sD g3C1At12) g3C6Mm1)
      (siMul56K (siAddK (siAddK (siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD0m) (siMul56K
        g3Inv2s2 iSD))))
        (siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD1m) (siMul56K g3Inv2s2 iSD)))))
        (siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD2m) (siMul56K g3Inv2s2 iSD))))) (siNegK
          g3C2Mm1Pi)))
      (siAddK (siAddK (siAddK
        (siMul56K (siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y0 s01)) (siMul56K
          g3CHalf iSD))))
          (if lmY1 then siSubK (siNegK (siAddK aGchi0 (siMul56K y0 aGchi1))) cSubI else siSubK
            (siNegK a4Mm1Pi) cSubI))
        (siMul56K (siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y1 s12)) (siMul56K
          g3CHalf iSD))))
          (siNegK (siAddK aGchi0 (siMul56K y1 aGchi1)))))
        (siMul56K (siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y2 s23)) (siMul56K
          g3CHalf iSD))))
          (siNegK (siAddK aGchi0 (siMul56K y2 aGchi1))))) ccI)) (F c) := by
    dsimp only [F]
    rw [g3f_eq_simp lmY1 cSubR cCR c hpos.1 hpos.2.1 hpos.2.2 hdel3]
    dsimp only [g3fSimp]
    convert siMemAddK (siMemAddK (siMemAddK (siMemMul56K hsD_mem g3C1_12_mem) g3C6Mm1_mem)
      (siMemMul56K (siMemAddK (siMemAddK hd0m hd1m) hd2m) (siMemNegK g3C2Mm1Pi_mem)))
      (siMemAddK (siMemAddK (siMemAddK (siMemMul56K hd3_m hw0m)
        (siMemMul56K hd4_m hw1m)) (siMemMul56K hd5_m hw2m)) hcc) using 1; ring
  exact ⟨hv_m, hd3_m, hd4_m, hd5_m⟩

private theorem g3_body_encl_part1 {b : CBox6} (F : (Fin 6 → ℝ) → ℝ)
    (hF_c2 : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → ContDiffAt ℝ 2 F x) (i j : Fin 6) (ξ : Fin 6 → ℝ)
    (hξ : boxMemV2 b ξ) (hij : i = 2 ∨ i = 3 ∨ i = 4 ∨ j = 2 ∨ j = 3 ∨ j = 4)
    (h0' : ∀ (a k : Fin 6), a = 2 ∨ a = 3 ∨ a = 4 → partial2 k a F ξ = 0) :
    partial2 j i F ξ = 0 := by
  rcases hij with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0' 2 j (Or.inl rfl)
  · exact h0' 3 j (Or.inr (Or.inl rfl))
  · exact h0' 4 j (Or.inr (Or.inr rfl))
  · rw [partial2_comm (hF_c2 ξ hξ)]; exact h0' 2 i (Or.inl rfl)
  · rw [partial2_comm (hF_c2 ξ hξ)]; exact h0' 3 i (Or.inr (Or.inl rfl))
  · rw [partial2_comm (hF_c2 ξ hξ)]; exact h0' 4 i (Or.inr (Or.inr rfl))

private theorem g3_body_encl_part2 {b : CBox6} (lmY1 : Bool) {cSubR : ℝ} {Y1 Y2 : SI}
    {s23G dD1G : G1} {dBox iSDB : SI} {iUG i82G t2G : G1}
    (hY1m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem Y1 (x 1))
    (hY2m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem Y2 (x 5))
    (hs23m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem s23G.v (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
    (hdD1m' : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem dD1G.v (g3DD (x 1) (x 0) (x 5)))
    (hdBox_mem : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem dBox (g3D (x 0) (x 1) (x 5)))
    (hdel3 : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < g3D (x 0) (x 1) (x 5))
    (hu_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (h82_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < 8 - x 5 * x 5)
    (hiSDB_mem : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem iSDB (√(g3D (x 0) (x 1) (x 5)))⁻¹)
    (hiUG_v : ∀ (x : Fin 6 → ℝ),
          boxMemV2 b x → siMem iUG.v (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹)
    (hi82G_v : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem i82G.v (8 - x 5 * x 5)⁻¹)
    (ht2G : G1Encl b
          (fun x ↦
            g3AlgR (-(gchi0R + x 5 * gchi1R))
                ((if lmY1 = true then -(gchi0R + x 0 * gchi1R) else -(4 * mm1 / Real.pi)) -
                  cSubR)
                (-(gchi0R + x 1 * gchi1R)) (x 5) (x 0) (x 1) *
              (√(g3D (x 0) (x 1) (x 5)))⁻¹)
          t2G) :
    let w0f : (Fin 6 → ℝ) → ℝ := fun z ↦ (if lmY1 = true then -(gchi0R + z 0 * gchi1R) else -(4 *
      mm1 / Real.pi)) - cSubR
    let w1f : (Fin 6 → ℝ) → ℝ := fun z ↦ -(gchi0R + z 1 * gchi1R)
    let w2f : (Fin 6 → ℝ) → ℝ := fun z ↦ -(gchi0R + z 5 * gchi1R)
    let g2f : (Fin 6 → ℝ) → ℝ := fun z ↦
        g3AlgR (w2f z) (w0f z) (w1f z) (z 5) (z 0) (z 1) * (√(g3D (z 0) (z 1) (z 5)))⁻¹ +
          g3D3 (z 5) (z 0) (z 1) * -gchi1R
    ∀ (ξ : Fin 6 → ℝ),
    ∀ (_hξ : boxMemV2 b ξ),
    siMem
      (siAddK t2G.p1
        (siMul56K (siNegK aGchi1)
          (siMul56K
            (siNegK
              (siDblK
                (siMul56K
                  (siMul56K (siMul56K Y2 Y1) (siSubK (siDblK dBox) (siMul56K s23G.v dD1G.v)))
                  (siMul56K i82G.v iUG.v))))
            iSDB)))
      (partial1 1 g2f ξ) := by
  intro w0f w1f w2f g2f ξ hξ
  have hc_r := g3D3_mul_c1 5 0 1 ξ (hdel3 ξ hξ) (g3_D_sym _ _ _).2
  have hDsym : g3D (ξ 5) (ξ 1) (ξ 0) = g3D (ξ 0) (ξ 1) (ξ 5) := by
    unfold g3D upsX
    ring
  have hUsym : upsX (ξ 5 * ξ 5) (ξ 1 * ξ 1) (ξ 0 * ξ 0) =
      upsX (ξ 0 * ξ 0) (ξ 1 * ξ 1) (ξ 5 * ξ 5) := by
    unfold upsX
    ring
  have hd_r : HasDerivAt (fun t => g3D3 (ξ 5) (ξ 0) t * (-gchi1R)) _ (ξ 1) :=
    ((hd_g3D3_other (hDsym.symm ▸ hdel3 ξ hξ) (hUsym.symm ▸ hu_pos ξ hξ)
      (h82_pos ξ hξ)).mul_const (-gchi1R)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by dsimp only; rw [g3_d3_sym (ξ 5) t (ξ 0)])
  unfold g2f
  rw [partial1_add (ht2G.diff1 ξ hξ) hc_r, partial1EqOfHd hc_r 1 (by
    simpa [Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 1),
      Function.update_of_ne (by decide : (5 : Fin 6) ≠ 1)] using hd_r)]
  refine siMemAddK (ht2G.p1_mem ξ hξ) ?_
  have h2 := siMemMul56K (siMemNegK aGchi1_mem)
    (g3_dd_off_mem hdBox_mem hiUG_v hiSDB_mem 5 1 1 0 ξ hξ (hY2m ξ hξ) (hY1m ξ hξ)
      (by convert hs23m ξ hξ using 1; ring) (by convert hdD1m' ξ hξ using 1; unfold g3DD; ring)
      (hi82G_v ξ hξ) (by unfold g3D upsX; ring) (by unfold upsX; ring))
  convert h2 using 1; unfold g3D g3DD upsX; ring

private theorem g3_body_encl_part3 {b : CBox6} (lmY1 : Bool) {cSubR : ℝ} {Y0 Y2 : SI}
    {s23G dD0G : G1} {dBox iSDB : SI} {iUG i82G t2G : G1}
    (hY0m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem Y0 (x 0))
    (hY2m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem Y2 (x 5))
    (hs23m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem s23G.v (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
    (hdD0m' : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem dD0G.v (g3DD (x 0) (x 1) (x 5)))
    (hdBox_mem : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem dBox (g3D (x 0) (x 1) (x 5)))
    (hdel3 : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < g3D (x 0) (x 1) (x 5))
    (hu_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (h82_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < 8 - x 5 * x 5)
    (hiSDB_mem : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem iSDB (√(g3D (x 0) (x 1) (x 5)))⁻¹)
    (hiUG_v : ∀ (x : Fin 6 → ℝ),
          boxMemV2 b x → siMem iUG.v (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹)
    (hi82G_v : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem i82G.v (8 - x 5 * x 5)⁻¹)
    (ht2G : G1Encl b
          (fun x ↦
            g3AlgR (-(gchi0R + x 5 * gchi1R))
                ((if lmY1 = true then -(gchi0R + x 0 * gchi1R) else -(4 * mm1 / Real.pi)) -
                  cSubR)
                (-(gchi0R + x 1 * gchi1R)) (x 5) (x 0) (x 1) *
              (√(g3D (x 0) (x 1) (x 5)))⁻¹)
          t2G) :
    let w0f : (Fin 6 → ℝ) → ℝ := fun z ↦ (if lmY1 = true then -(gchi0R + z 0 * gchi1R) else -(4 *
      mm1 / Real.pi)) - cSubR
    let w1f : (Fin 6 → ℝ) → ℝ := fun z ↦ -(gchi0R + z 1 * gchi1R)
    let w2f : (Fin 6 → ℝ) → ℝ := fun z ↦ -(gchi0R + z 5 * gchi1R)
    let g2f : (Fin 6 → ℝ) → ℝ := fun z ↦
        g3AlgR (w2f z) (w0f z) (w1f z) (z 5) (z 0) (z 1) * (√(g3D (z 0) (z 1) (z 5)))⁻¹ +
          g3D3 (z 5) (z 0) (z 1) * -gchi1R
    ∀ (ξ : Fin 6 → ℝ),
    ∀ (_hξ : boxMemV2 b ξ),
    siMem
      (siAddK t2G.p0
        (siMul56K (siNegK aGchi1)
          (siMul56K
            (siNegK
              (siDblK
                (siMul56K
                  (siMul56K (siMul56K Y2 Y0) (siSubK (siDblK dBox) (siMul56K s23G.v dD0G.v)))
                  (siMul56K i82G.v iUG.v))))
            iSDB)))
      (partial1 0 g2f ξ) := by
  intro w0f w1f w2f g2f ξ hξ
  have hc_r := g3D3_mul_c1 5 0 1 ξ (hdel3 ξ hξ) (g3_D_sym _ _ _).2
  have hd_r := (hd_g3D3_other
    (by rw [(g3_D_sym _ _ _).2]; exact hdel3 ξ hξ)
    (by rw [(g3_ups_sym _ _ _).2]; exact hu_pos ξ hξ)
    (h82_pos ξ hξ)).mul_const (-gchi1R)
  unfold g2f
  rw [partial1_add (ht2G.diff1 ξ hξ) hc_r, partial1EqOfHd hc_r 0 (by
    simpa [Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 6) ≠ 0),
      Function.update_of_ne (by decide : (5 : Fin 6) ≠ 0)] using hd_r)]
  have h2 := siMemMul56K (siMemNegK aGchi1_mem)
    (g3_dd_off_mem hdBox_mem hiUG_v hiSDB_mem 5 0 0 1 ξ hξ (hY2m ξ hξ) (hY0m ξ hξ) (hs23m ξ hξ)
      (by convert hdD0m' ξ hξ using 1; unfold g3DD; ring) (hi82G_v ξ hξ) (g3_D_sym _ _ _).2
      (g3_ups_sym _ _ _).2)
  convert siMemAddK (ht2G.p0_mem ξ hξ) h2 using 1; ring

private theorem g3_body_encl_part4 {b : CBox6} (lmY1 : Bool) {cSubR : ℝ} {Y0 Y1 : SI}
    {s12G dD0G : G1} {dBox iSDB : SI} {iUG i81G t1G : G1}
    (hY0m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem Y0 (x 0))
    (hY1m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem Y1 (x 1))
    (hs12m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem s12G.v (x 0 * x 0 + x 5 * x 5 - x 1 * x 1))
    (hdD0m' : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem dD0G.v (g3DD (x 0) (x 1) (x 5)))
    (hdBox_mem : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem dBox (g3D (x 0) (x 1) (x 5)))
    (hdel3 : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < g3D (x 0) (x 1) (x 5))
    (hu_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (h81_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < 8 - x 1 * x 1)
    (hiSDB_mem : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem iSDB (√(g3D (x 0) (x 1) (x 5)))⁻¹)
    (hiUG_v : ∀ (x : Fin 6 → ℝ),
          boxMemV2 b x → siMem iUG.v (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹)
    (hi81G_v : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem i81G.v (8 - x 1 * x 1)⁻¹)
    (ht1G : G1Encl b
          (fun x ↦
            g3AlgR (-(gchi0R + x 1 * gchi1R))
                ((if lmY1 = true then -(gchi0R + x 0 * gchi1R) else -(4 * mm1 / Real.pi)) -
                  cSubR)
                (-(gchi0R + x 5 * gchi1R)) (x 1) (x 0) (x 5) *
              (√(g3D (x 0) (x 1) (x 5)))⁻¹)
          t1G) :
    let w0f : (Fin 6 → ℝ) → ℝ := fun z ↦ (if lmY1 = true then -(gchi0R + z 0 * gchi1R) else -(4 *
      mm1 / Real.pi)) - cSubR
    let w1f : (Fin 6 → ℝ) → ℝ := fun z ↦ -(gchi0R + z 1 * gchi1R)
    let w2f : (Fin 6 → ℝ) → ℝ := fun z ↦ -(gchi0R + z 5 * gchi1R)
    let g1f : (Fin 6 → ℝ) → ℝ := fun z ↦
        g3AlgR (w1f z) (w0f z) (w2f z) (z 1) (z 0) (z 5) * (√(g3D (z 0) (z 1) (z 5)))⁻¹ +
          g3D3 (z 1) (z 0) (z 5) * -gchi1R
    ∀ (ξ : Fin 6 → ℝ),
    ∀ (_hξ : boxMemV2 b ξ),
    siMem
      (siAddK t1G.p0
        (siMul56K (siNegK aGchi1)
          (siMul56K
            (siNegK
              (siDblK
                (siMul56K
                  (siMul56K (siMul56K Y1 Y0) (siSubK (siDblK dBox) (siMul56K s12G.v dD0G.v)))
                  (siMul56K i81G.v iUG.v))))
            iSDB)))
      (partial1 0 g1f ξ) := by
  intro w0f w1f w2f g1f ξ hξ
  have hc_r := g3D3_mul_c1 1 0 5 ξ (hdel3 ξ hξ) (g3_D_sym _ _ _).1
  have hd_r := (hd_g3D3_other
    (by rw [(g3_D_sym _ _ _).1]; exact hdel3 ξ hξ)
    (by rw [(g3_ups_sym _ _ _).1]; exact hu_pos ξ hξ)
    (h81_pos ξ hξ)).mul_const (-gchi1R)
  unfold g1f
  rw [partial1_add (ht1G.diff1 ξ hξ) hc_r, partial1EqOfHd hc_r 0 (by
    simpa [Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 6) ≠ 0),
      Function.update_of_ne (by decide : (5 : Fin 6) ≠ 0)] using hd_r)]
  have h2 := siMemMul56K (siMemNegK aGchi1_mem)
    (g3_dd_off_mem hdBox_mem hiUG_v hiSDB_mem 1 0 0 5 ξ hξ (hY1m ξ hξ) (hY0m ξ hξ) (hs12m ξ hξ)
      (hdD0m' ξ hξ) (hi81G_v ξ hξ) (g3_D_sym _ _ _).1 (g3_ups_sym _ _ _).1)
  convert siMemAddK (ht1G.p0_mem ξ hξ) h2 using 1; ring

private theorem g3_body_encl_part5 {b : CBox6} (lmY1 : Bool) {cSubR : ℝ} {X0 X1 X2 : SI}
    {s12G dD1G : G1} {dBox iSDB : SI} {iUG i81G t1G : G1}
    (hX0m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem X0 (x 0 * x 0))
    (hX1m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem X1 (x 1 * x 1))
    (hX2m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem X2 (x 5 * x 5))
    (hs12m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem s12G.v (x 0 * x 0 + x 5 * x 5 - x 1 * x 1))
    (hdD1m' : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem dD1G.v (g3DD (x 1) (x 0) (x 5)))
    (hdBox_mem : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem dBox (g3D (x 0) (x 1) (x 5)))
    (hdel3 : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < g3D (x 0) (x 1) (x 5))
    (hu_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (h81_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < 8 - x 1 * x 1)
    (hiSDB_mem : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem iSDB (√(g3D (x 0) (x 1) (x 5)))⁻¹)
    (hiUG_v : ∀ (x : Fin 6 → ℝ),
          boxMemV2 b x → siMem iUG.v (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹)
    (hi81G_v : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem i81G.v (8 - x 1 * x 1)⁻¹)
    (ht1G : G1Encl b
          (fun x ↦
            g3AlgR (-(gchi0R + x 1 * gchi1R))
                ((if lmY1 = true then -(gchi0R + x 0 * gchi1R) else -(4 * mm1 / Real.pi)) -
                  cSubR)
                (-(gchi0R + x 5 * gchi1R)) (x 1) (x 0) (x 5) *
              (√(g3D (x 0) (x 1) (x 5)))⁻¹)
          t1G) :
    let w0f : (Fin 6 → ℝ) → ℝ := fun z ↦ (if lmY1 = true then -(gchi0R + z 0 * gchi1R) else -(4 *
      mm1 / Real.pi)) - cSubR
    let w1f : (Fin 6 → ℝ) → ℝ := fun z ↦ -(gchi0R + z 1 * gchi1R)
    let w2f : (Fin 6 → ℝ) → ℝ := fun z ↦ -(gchi0R + z 5 * gchi1R)
    let g1f : (Fin 6 → ℝ) → ℝ := fun z ↦
        g3AlgR (w1f z) (w0f z) (w2f z) (z 1) (z 0) (z 5) * (√(g3D (z 0) (z 1) (z 5)))⁻¹ +
          g3D3 (z 1) (z 0) (z 5) * -gchi1R
    ∀ (ξ : Fin 6 → ℝ),
    ∀ (_hξ : boxMemV2 b ξ),
    siMem
      (siAddK t1G.p1
        (siMul56K (siNegK aGchi1)
          (siMul56K
            (siNegK
              (siDblK
                (siMul56K
                  (siSubK (siMul56K (siSubK (siSubK (siAddK X0 X2) (siDblK X1)) X1) dBox)
                    (siMul56K (siMul56K X1 s12G.v) dD1G.v))
                  (siMul56K i81G.v iUG.v))))
            iSDB)))
      (partial1 1 g1f ξ) := by
  intro w0f w1f w2f g1f ξ hξ
  have hc_r := g3D3_mul_c1 1 0 5 ξ (hdel3 ξ hξ) (g3_D_sym _ _ _).1
  have hd_r := (hd_g3D3_self
    (by rw [(g3_D_sym _ _ _).1]; exact hdel3 ξ hξ)
    (by rw [(g3_ups_sym _ _ _).1]; exact hu_pos ξ hξ)
    (h81_pos ξ hξ)).mul_const (-gchi1R)
  unfold g1f
  rw [partial1_add (ht1G.diff1 ξ hξ) hc_r, partial1EqOfHd hc_r 1 (by
    simpa [Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 1),
      Function.update_of_ne (by decide : (5 : Fin 6) ≠ 1)] using hd_r)]
  have h2 := siMemMul56K (siMemNegK aGchi1_mem)
    (g3_dd_diag_mem hdBox_mem hiUG_v hiSDB_mem 1 0 5 ξ hξ (hX1m ξ hξ) (hX0m ξ hξ) (hX2m ξ hξ)
      (hs12m ξ hξ) (hdD1m' ξ hξ) (hi81G_v ξ hξ) (g3_D_sym _ _ _).1 (g3_ups_sym _ _ _).1)
  convert siMemAddK (ht1G.p1_mem ξ hξ) h2 using 1; ring

private theorem g3_body_encl_part6 {b : CBox6} (lmY1 : Bool) {cSubR : ℝ} {X0 X1 X2 : SI}
    {s23G dD2G : G1} {dBox iSDB : SI} {iUG i82G t2G : G1}
    (hX0m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem X0 (x 0 * x 0))
    (hX1m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem X1 (x 1 * x 1))
    (hX2m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem X2 (x 5 * x 5))
    (hs23m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem s23G.v (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
    (hdD2m' : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem dD2G.v (g3DD (x 5) (x 0) (x 1)))
    (hdBox_mem : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem dBox (g3D (x 0) (x 1) (x 5)))
    (hdel3 : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < g3D (x 0) (x 1) (x 5))
    (hu_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (h82_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < 8 - x 5 * x 5)
    (hiSDB_mem : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem iSDB (√(g3D (x 0) (x 1) (x 5)))⁻¹)
    (hiUG_v : ∀ (x : Fin 6 → ℝ),
          boxMemV2 b x → siMem iUG.v (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹)
    (hi82G_v : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem i82G.v (8 - x 5 * x 5)⁻¹)
    (ht2G : G1Encl b
          (fun x ↦
            g3AlgR (-(gchi0R + x 5 * gchi1R))
                ((if lmY1 = true then -(gchi0R + x 0 * gchi1R) else -(4 * mm1 / Real.pi)) -
                  cSubR)
                (-(gchi0R + x 1 * gchi1R)) (x 5) (x 0) (x 1) *
              (√(g3D (x 0) (x 1) (x 5)))⁻¹)
          t2G) :
    let w0f : (Fin 6 → ℝ) → ℝ := fun z ↦ (if lmY1 = true then -(gchi0R + z 0 * gchi1R) else -(4 *
      mm1 / Real.pi)) - cSubR
    let w1f : (Fin 6 → ℝ) → ℝ := fun z ↦ -(gchi0R + z 1 * gchi1R)
    let w2f : (Fin 6 → ℝ) → ℝ := fun z ↦ -(gchi0R + z 5 * gchi1R)
    let g2f : (Fin 6 → ℝ) → ℝ := fun z ↦
        g3AlgR (w2f z) (w0f z) (w1f z) (z 5) (z 0) (z 1) * (√(g3D (z 0) (z 1) (z 5)))⁻¹ +
          g3D3 (z 5) (z 0) (z 1) * -gchi1R
    ∀ (ξ : Fin 6 → ℝ),
    ∀ (_hξ : boxMemV2 b ξ),
    siMem
      (siAddK t2G.p2
        (siMul56K (siNegK aGchi1)
          (siMul56K
            (siNegK
              (siDblK
                (siMul56K
                  (siSubK (siMul56K (siSubK (siSubK (siAddK X0 X1) (siDblK X2)) X2) dBox)
                    (siMul56K (siMul56K X2 s23G.v) dD2G.v))
                  (siMul56K i82G.v iUG.v))))
            iSDB)))
      (partial1 5 g2f ξ) := by
  intro w0f w1f w2f g2f ξ hξ
  have hc_r := g3D3_mul_c1 5 0 1 ξ (hdel3 ξ hξ) (g3_D_sym _ _ _).2
  have hd_r := (hd_g3D3_self
    (by rw [(g3_D_sym _ _ _).2]; exact hdel3 ξ hξ)
    (by rw [(g3_ups_sym _ _ _).2]; exact hu_pos ξ hξ)
    (h82_pos ξ hξ)).mul_const (-gchi1R)
  unfold g2f
  rw [partial1_add (ht2G.diff1 ξ hξ) hc_r, partial1EqOfHd hc_r 5 (by
    simpa [Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5),
      Function.update_of_ne (by decide : (1 : Fin 6) ≠ 5)] using hd_r)]
  have h2 := siMemMul56K (siMemNegK aGchi1_mem)
    (g3_dd_diag_mem hdBox_mem hiUG_v hiSDB_mem 5 0 1 ξ hξ (hX2m ξ hξ) (hX0m ξ hξ) (hX1m ξ hξ)
      (hs23m ξ hξ) (hdD2m' ξ hξ) (hi82G_v ξ hξ) (g3_D_sym _ _ _).2 (g3_ups_sym _ _ _).2)
  convert siMemAddK (ht2G.p2_mem ξ hξ) h2 using 1; ring

private theorem g3_body_encl_part7 {b : CBox6} {cSubR : ℝ} {X0 X1 X2 : SI} {s01G dD0G : G1}
    {dBox iSDB : SI} {iUG i80G t0G : G1}
    (hX0m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem X0 (x 0 * x 0))
    (hX1m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem X1 (x 1 * x 1))
    (hX2m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem X2 (x 5 * x 5))
    (hs01m : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem s01G.v (x 1 * x 1 + x 5 * x 5 - x 0 * x 0))
    (hdD0m' : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem dD0G.v (g3DD (x 0) (x 1) (x 5)))
    (hdBox_mem : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem dBox (g3D (x 0) (x 1) (x 5)))
    (hdel3 : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < g3D (x 0) (x 1) (x 5))
    (hu_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (h80_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < 8 - x 0 * x 0)
    (hiSDB_mem : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem iSDB (√(g3D (x 0) (x 1) (x 5)))⁻¹)
    (hiUG_v : ∀ (x : Fin 6 → ℝ),
          boxMemV2 b x → siMem iUG.v (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹)
    (hi80G_v : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → siMem i80G.v (8 - x 0 * x 0)⁻¹) :
    let w1f : (Fin 6 → ℝ) → ℝ := fun z ↦ -(gchi0R + z 1 * gchi1R)
    let w2f : (Fin 6 → ℝ) → ℝ := fun z ↦ -(gchi0R + z 5 * gchi1R)
    ∀ (ξ : Fin 6 → ℝ),
    ∀ (_hξ : boxMemV2 b ξ),
    ∀ (_ht0G : G1Encl b
          (fun x ↦
            g3AlgR
                ((if true = true then -(gchi0R + x 0 * gchi1R)
                  else -(4 * mm1 / Real.pi)) -
                  cSubR)
                (-(gchi0R + x 1 * gchi1R)) (-(gchi0R + x 5 * gchi1R)) (x 0) (x 1)
                (x 5) *
              (√(g3D (x 0) (x 1) (x 5)))⁻¹)
          t0G),
    let w0f : (Fin 6 → ℝ) → ℝ := fun z ↦ (if true = true then -(gchi0R + z 0 * gchi1R) else -(4 *
      mm1 / Real.pi)) - cSubR
    let g0f : (Fin 6 → ℝ) → ℝ := fun z ↦
        g3AlgR (w0f z) (w1f z) (w2f z) (z 0) (z 1) (z 5) * (√(g3D (z 0) (z 1) (z 5)))⁻¹ +
          if true = true then g3D3 (z 0) (z 1) (z 5) * -gchi1R else 0
    siMem
      (siAddK t0G.p0
        (if true = true then
          siMul56K (siNegK aGchi1)
            (siMul56K
              (siNegK
                (siDblK
                  (siMul56K
                    (siSubK (siMul56K (siSubK (siSubK (siAddK X1 X2) (siDblK X0)) X0) dBox)
                      (siMul56K (siMul56K X0 s01G.v) dD0G.v))
                    (siMul56K i80G.v iUG.v))))
              iSDB)
        else SI.zero))
      (partial1 0 g0f ξ) := by
  intro w1f w2f ξ hξ ht0G w0f g0f
  · simp only [g0f, ↓reduceIte]
    have hc_r := g3D3_mul_c1 0 1 5 ξ (hdel3 ξ hξ) rfl
    have hd_r := (hd_g3D3_self (hdel3 ξ hξ) (hu_pos ξ hξ) (h80_pos ξ hξ)).mul_const (-gchi1R)
    rw [partial1_add (ht0G.diff1 ξ hξ) hc_r, partial1EqOfHd hc_r 0 (by
      simpa [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 6) ≠ 0),
        Function.update_of_ne (by decide : (5 : Fin 6) ≠ 0)] using hd_r)]
    have h2 := siMemMul56K (siMemNegK aGchi1_mem)
      (g3_dd_diag_mem hdBox_mem hiUG_v hiSDB_mem 0 1 5 ξ hξ (hX0m ξ hξ) (hX1m ξ hξ) (hX2m ξ hξ)
        (hs01m ξ hξ) (hdD0m' ξ hξ) (hi80G_v ξ hξ) rfl rfl)
    convert siMemAddK (ht0G.p0_mem ξ hξ) h2 using 1; ring

private theorem g3_body_encl_part8 {b : CBox6} (lmY1 : Bool)
    {cSubR cCR : ℝ} {cSubI : SI} (hcS : siMem cSubI cSubR)
    (hpos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 5)
    {y0 y1 y2 x0 x1 x2 dD0m dD1m dD2m s12 iSD iUm i80m i81m i82m : SI}
    (hy0c : siMem y0 (boxMidV2 b 0)) (hy1c : siMem y1 (boxMidV2 b 1))
    (hy2c : siMem y2 (boxMidV2 b 5)) (hx0c : siMem x0 (boxMidV2 b 0 * boxMidV2 b 0))
    (hx1c : siMem x1 (boxMidV2 b 1 * boxMidV2 b 1))
    (hx2c : siMem x2 (boxMidV2 b 5 * boxMidV2 b 5))
    (hdD0c : siMem dD0m (g3DD (boxMidV2 b 0) (boxMidV2 b 1) (boxMidV2 b 5)))
    (hdD1c : siMem dD1m (g3DD (boxMidV2 b 1) (boxMidV2 b 0) (boxMidV2 b 5)))
    (hdD2c : siMem dD2m (g3DD (boxMidV2 b 5) (boxMidV2 b 0) (boxMidV2 b 1)))
    (hdel3 : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < g3D (x 0) (x 1) (x 5))
    (hu_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (h80_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < 8 - x 0 * x 0)
    (h81_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < 8 - x 1 * x 1)
    (h82_pos : ∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < 8 - x 5 * x 5)
    (hiSD_mem : siMem iSD (√(g3D (boxMidV2 b 0) (boxMidV2 b 1) (boxMidV2 b 5)))⁻¹)
    (hiUm_mem : siMem iUm
          (upsX (boxMidV2 b 0 * boxMidV2 b 0) (boxMidV2 b 1 * boxMidV2 b 1)
              (boxMidV2 b 5 * boxMidV2 b 5))⁻¹)
    (hi80m_mem : siMem i80m (8 - boxMidV2 b 0 * boxMidV2 b 0)⁻¹)
    (hi81m_mem : siMem i81m (8 - boxMidV2 b 1 * boxMidV2 b 1)⁻¹)
    (hi82m_mem : siMem i82m (8 - boxMidV2 b 5 * boxMidV2 b 5)⁻¹) (hm : boxMemV2 b (boxMidV2 b)) :
    let c : Fin 6 → ℝ := boxMidV2 b
    let F : (Fin 6 → ℝ) → ℝ := gamma3fTarget lmY1 cSubR cCR
    let fSimp : (Fin 6 → ℝ) → ℝ := g3fSimp lmY1 cSubR cCR
    ∀ (_hfirst : have fSimp := g3fSimp lmY1 cSubR cCR;
        have w0f := fun z ↦
          (if lmY1 = true then -(gchi0R + z 0 * gchi1R) else -(4 * mm1 / Real.pi)) -
            cSubR;
        have w1f := fun z ↦ -(gchi0R + z 1 * gchi1R);
        have w2f := fun z ↦ -(gchi0R + z 5 * gchi1R);
        have g0f := fun z ↦
          g3AlgR (w0f z) (w1f z) (w2f z) (z 0) (z 1) (z 5) *
              (√(g3D (z 0) (z 1) (z 5)))⁻¹ +
            if lmY1 = true then g3D3 (z 0) (z 1) (z 5) * -gchi1R else 0;
        have g1f := fun z ↦
          g3AlgR (w1f z) (w0f z) (w2f z) (z 1) (z 0) (z 5) *
              (√(g3D (z 0) (z 1) (z 5)))⁻¹ +
            g3D3 (z 1) (z 0) (z 5) * -gchi1R;
        have g2f := fun z ↦
          g3AlgR (w2f z) (w0f z) (w1f z) (z 5) (z 0) (z 1) *
              (√(g3D (z 0) (z 1) (z 5)))⁻¹ +
            g3D3 (z 5) (z 0) (z 1) * -gchi1R;
        ∀ (z : Fin 6 → ℝ),
          0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5 →
            0 < g3D (z 0) (z 1) (z 5) →
              0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) →
                0 < 8 - z 0 * z 0 →
                  0 < 8 - z 1 * z 1 →
                    0 < 8 - z 5 * z 5 →
                      partial1 0 fSimp z = g0f z ∧
                        partial1 1 fSimp z = g1f z ∧ partial1 5 fSimp z = g2f z),
    ∀ (_hP1_1_pt : ∀ (z : Fin 6 → ℝ),
          0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5 →
            0 < g3D (z 0) (z 1) (z 5) →
              0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) →
                0 < 8 - z 0 * z 0 →
                  0 < 8 - z 1 * z 1 →
                    0 < 8 - z 5 * z 5 →
                      partial1 1 (g3fSimp lmY1 cSubR cCR) z =
                        (fun z ↦
                            g3AlgR ((fun z ↦ -(gchi0R + z 1 * gchi1R)) z)
                                  ((fun z ↦
                                      (if lmY1 = true then -(gchi0R + z 0 * gchi1R)
                                        else -(4 * mm1 / Real.pi)) -
                                        cSubR)
                                    z)
                                  ((fun z ↦ -(gchi0R + z 5 * gchi1R)) z) (z 1) (z 0)
                                  (z 5) *
                                (√(g3D (z 0) (z 1) (z 5)))⁻¹ +
                              g3D3 (z 1) (z 0) (z 5) * -gchi1R)
                          z),
    ∀ (_hP1_ev : ∀ (i : Fin 6) (x : Fin 6 → ℝ),
          boxMemV2 b x → partial1 i F x = partial1 i fSimp x),
    ∀ (_hd4_m : siMem
          (siAddK aPi2
            (siAtanValue56K
              (siMul56K (siNegK (siMul56K y1 s12)) (siMul56K g3CHalf iSD))))
          (g3D3 (c 1) (c 5) (c 0))),
    siMem
      (siAddK
        (siMul56K (g3AlgPt lmY1 cSubI 1 y0 y1 y2 x0 x1 x2 dD0m dD1m dD2m iUm i80m i81m i82m)
          iSD)
        (siMul56K
          (siAddK aPi2
            (siAtanValue56K (siMul56K (siNegK (siMul56K y1 s12)) (siMul56K g3CHalf iSD))))
          (siNegK aGchi1)))
      (partial1 1 (gamma3fTarget lmY1 cSubR cCR) (boxMidV2 b)) := by
  intro c F fSimp hfirst hP1_1_pt hP1_ev hd4_m
  rw [hP1_ev 1 c hm, hP1_1_pt c (hpos c hm) (hdel3 c hm) (hu_pos c hm) (h80_pos c hm) (h81_pos c
    hm) (h82_pos c hm)]
  have halg := g3AlgPt_mem lmY1 cSubR hcS hy0c hy1c hy2c hx0c hx1c hx2c rfl rfl rfl hdD0c hdD1c
    hdD2c rfl rfl rfl hiUm_mem rfl hi80m_mem hi81m_mem hi82m_mem rfl rfl rfl 1 (Or.inr (Or.inl
    rfl))
  exact siMemAddK (siMemMul56K halg hiSD_mem) (siMemMul56K (by rwa [g3_d3_sym (c 1) (c 0) (c
    5)] at hd4_m) (siMemNegK aGchi1_mem))

private theorem g3_body_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (lmY1 : Bool) {cSubR cCR : ℝ} {cSubI ccI : SI}
    (hcS : siMem cSubI cSubR) (hcc : siMem ccI cCR)
    (hpos : ∀ x, boxMemV2 b x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 5)
    {y0 y1 y2 x0 x1 x2 dD0m dD1m dD2m s01 s12 s23 : SI}
    {Y0 Y1 Y2 X0 X1 X2 : SI} {s01G s12G s23G dD0G dD1G dD2G : G1}
    {dBox sD iSD iSDB iUm : SI} {iUG i80G i81G i82G : G1} {i80m i81m i82m : SI}
    {t0G t1G t2G : G1}
    (hy0c : siMem y0 (boxMidV2 b 0)) (hy1c : siMem y1 (boxMidV2 b 1)) (hy2c : siMem y2 (boxMidV2 b
    5)) (hx0c : siMem x0 (boxMidV2 b 0 * boxMidV2 b 0)) (hx1c : siMem x1 (boxMidV2 b 1 * boxMidV2 b
    1)) (hx2c : siMem x2 (boxMidV2 b 5 * boxMidV2 b 5)) (hs01c : siMem s01 (boxMidV2 b 1 * boxMidV2
    b 1 + boxMidV2 b 5 * boxMidV2 b 5 - boxMidV2 b 0 * boxMidV2 b 0)) (hs12c : siMem s12 (boxMidV2 b
    0 * boxMidV2 b 0 + boxMidV2 b 5 * boxMidV2 b 5 - boxMidV2 b 1 * boxMidV2 b 1)) (hs23c : siMem
    s23 (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 - boxMidV2 b 5 * boxMidV2 b 5))
    (hdD0c : siMem dD0m (g3DD (boxMidV2 b 0) (boxMidV2 b 1) (boxMidV2 b 5))) (hdD1c : siMem dD1m
    (g3DD (boxMidV2 b 1) (boxMidV2 b 0) (boxMidV2 b 5))) (hdD2c : siMem dD2m (g3DD (boxMidV2 b 5)
    (boxMidV2 b 0) (boxMidV2 b 1))) (hY0m : ∀ x, boxMemV2 b x → siMem Y0 (x 0)) (hY1m : ∀ x,
    boxMemV2 b x → siMem Y1 (x 1)) (hY2m : ∀ x, boxMemV2 b x → siMem Y2 (x 5)) (hX0m : ∀ x, boxMemV2
    b x → siMem X0 (x 0 * x 0)) (hX1m : ∀ x, boxMemV2 b x → siMem X1 (x 1 * x 1)) (hX2m : ∀ x,
    boxMemV2 b x → siMem X2 (x 5 * x 5)) (hs01m : ∀ x, boxMemV2 b x → siMem s01G.v (x 1 * x 1 + x 5
    * x 5 - x 0 * x 0)) (hs12m : ∀ x, boxMemV2 b x → siMem s12G.v (x 0 * x 0 + x 5 * x 5 - x 1 * x
    1)) (hs23m : ∀ x, boxMemV2 b x → siMem s23G.v (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) (hdD0m' : ∀
    x, boxMemV2 b x → siMem dD0G.v (g3DD (x 0) (x 1) (x 5))) (hdD1m' : ∀ x, boxMemV2 b x → siMem
    dD1G.v (g3DD (x 1) (x 0) (x 5))) (hdD2m' : ∀ x, boxMemV2 b x → siMem dD2G.v (g3DD (x 5) (x 0) (x
    1))) (hdBox_mem : ∀ x, boxMemV2 b x → siMem dBox (g3D (x 0) (x 1) (x 5))) (hdel3 : ∀ x, boxMemV2
    b x → 0 < g3D (x 0) (x 1) (x 5)) (hu_pos : ∀ x, boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 1 * x 1)
    (x 5 * x 5)) (h80_pos : ∀ x, boxMemV2 b x → 0 < 8 - x 0 * x 0) (h81_pos : ∀ x, boxMemV2 b x → 0
    < 8 - x 1 * x 1) (h82_pos : ∀ x, boxMemV2 b x → 0 < 8 - x 5 * x 5) (hsD_mem : siMem sD
    (Real.sqrt (g3D (boxMidV2 b 0) (boxMidV2 b 1) (boxMidV2 b 5)))) (hiSD_mem : siMem iSD (Real.sqrt
    (g3D (boxMidV2 b 0) (boxMidV2 b 1) (boxMidV2 b 5)))⁻¹) (hiSDB_mem : ∀ x, boxMemV2 b x → siMem
    iSDB (Real.sqrt (g3D (x 0) (x 1) (x 5)))⁻¹) (hiUm_mem : siMem iUm (upsX (boxMidV2 b 0 * boxMidV2
    b 0) (boxMidV2 b 1 * boxMidV2 b 1) (boxMidV2 b 5 * boxMidV2 b 5))⁻¹) (hiUG_v : ∀ x, boxMemV2 b x
    → siMem iUG.v (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹) (hi80m_mem : siMem i80m (8 -
    boxMidV2 b 0 * boxMidV2 b 0)⁻¹) (hi81m_mem : siMem i81m (8 - boxMidV2 b 1 * boxMidV2 b 1)⁻¹)
    (hi82m_mem : siMem i82m (8 - boxMidV2 b 5 * boxMidV2 b 5)⁻¹) (hi80G_v : ∀ x, boxMemV2 b x →
    siMem i80G.v (8 - x 0 * x 0)⁻¹) (hi81G_v : ∀ x, boxMemV2 b x → siMem i81G.v (8 - x 1 * x 1)⁻¹)
    (hi82G_v : ∀ x, boxMemV2 b x → siMem i82G.v (8 - x 5 * x 5)⁻¹) (ht0G : G1Encl b (fun x => g3AlgR
    ((if lmY1 then -(gchi0R + x 0 * gchi1R) else -(4 * mm1 / Real.pi)) - cSubR) (-(gchi0R + x 1 *
    gchi1R)) (-(gchi0R + x 5 * gchi1R)) (x 0) (x 1) (x 5) * (Real.sqrt (g3D (x 0) (x 1) (x 5)))⁻¹)
    t0G) (ht1G : G1Encl b (fun x => g3AlgR (-(gchi0R + x 1 * gchi1R)) ((if lmY1 then -(gchi0R + x 0
    * gchi1R) else -(4 * mm1 / Real.pi)) - cSubR) (-(gchi0R + x 5 * gchi1R)) (x 1) (x 0) (x 5) *
    (Real.sqrt (g3D (x 0) (x 1) (x 5)))⁻¹) t1G) (ht2G : G1Encl b (fun x => g3AlgR (-(gchi0R + x 5 *
    gchi1R)) ((if lmY1 then -(gchi0R + x 0 * gchi1R) else -(4 * mm1 / Real.pi)) - cSubR) (-(gchi0R +
    x 1 * gchi1R)) (x 5) (x 0) (x 1) * (Real.sqrt (g3D (x 0) (x 1) (x 5)))⁻¹) t2G) :
    let i2sD := siMul56K g3CHalf iSD
    let i8sD := siMul56K g3Inv2s2 iSD
    let d0 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD0m) i8sD))
    let d1 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD1m) i8sD))
    let d2 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK dD2m) i8sD))
    let d3 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y0 s01)) i2sD))
    let d4 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y1 s12)) i2sD))
    let d5 := siAddK aPi2 (siAtanValue56K (siMul56K (siNegK (siMul56K y2 s23)) i2sD))
    let w0m := if lmY1 then siSubK (siNegK (siAddK aGchi0 (siMul56K y0 aGchi1))) cSubI else siSubK
      (siNegK a4Mm1Pi) cSubI
    let w1m := siNegK (siAddK aGchi0 (siMul56K y1 aGchi1))
    let w2m := siNegK (siAddK aGchi0 (siMul56K y2 aGchi1))
    let val := siAddK (siAddK (siAddK (siMul56K sD g3C1At12) g3C6Mm1)
        (siMul56K (siAddK (siAddK d0 d1) d2) (siNegK g3C2Mm1Pi)))
      (siAddK (siAddK (siAddK (siMul56K d3 w0m) (siMul56K d4 w1m)) (siMul56K d5 w2m)) ccI)
    let ng1 := siNegK aGchi1
    let g0 := siAddK (siMul56K (g3AlgPt lmY1 cSubI 0 y0 y1 y2 x0 x1 x2 dD0m dD1m dD2m iUm i80m i81m
      i82m) iSD)
      (if lmY1 then siMul56K d3 ng1 else .zero)
    let g1 := siAddK (siMul56K (g3AlgPt lmY1 cSubI 1 y0 y1 y2 x0 x1 x2 dD0m dD1m dD2m iUm i80m i81m
      i82m) iSD) (siMul56K d4 ng1)
    let g2 := siAddK (siMul56K (g3AlgPt lmY1 cSubI 2 y0 y1 y2 x0 x1 x2 dD0m dD1m dD2m iUm i80m i81m
      i82m) iSD) (siMul56K d5 ng1)
    let twoD := siDblK dBox
    let h00 := siAddK t0G.p0 (if lmY1 then siMul56K ng1 (siMul56K (siNegK (siDblK (siMul56K
        (siSubK (siMul56K (siSubK (siSubK (siAddK X1 X2) (siDblK X0)) X0) dBox) (siMul56K (siMul56K
          X0 s01G.v) dD0G.v))
        (siMul56K i80G.v iUG.v)))) iSDB) else .zero)
    let h10 := siAddK t1G.p0 (siMul56K ng1 (siMul56K (siNegK (siDblK (siMul56K
        (siMul56K (siMul56K Y1 Y0) (siSubK twoD (siMul56K s12G.v dD0G.v))) (siMul56K i81G.v
          iUG.v)))) iSDB))
    let h11 := siAddK t1G.p1 (siMul56K ng1 (siMul56K (siNegK (siDblK (siMul56K
        (siSubK (siMul56K (siSubK (siSubK (siAddK X0 X2) (siDblK X1)) X1) dBox) (siMul56K (siMul56K
          X1 s12G.v) dD1G.v))
        (siMul56K i81G.v iUG.v)))) iSDB))
    let h20 := siAddK t2G.p0 (siMul56K ng1 (siMul56K (siNegK (siDblK (siMul56K
        (siMul56K (siMul56K Y2 Y0) (siSubK twoD (siMul56K s23G.v dD0G.v))) (siMul56K i82G.v
          iUG.v)))) iSDB))
    let h21 := siAddK t2G.p1 (siMul56K ng1 (siMul56K (siNegK (siDblK (siMul56K
        (siMul56K (siMul56K Y2 Y1) (siSubK twoD (siMul56K s23G.v dD1G.v))) (siMul56K i82G.v
          iUG.v)))) iSDB))
    let h22 := siAddK t2G.p2 (siMul56K ng1 (siMul56K (siNegK (siDblK (siMul56K
        (siSubK (siMul56K (siSubK (siSubK (siAddK X0 X1) (siDblK X2)) X2) dBox) (siMul56K (siMul56K
          X2 s23G.v) dD2G.v))
        (siMul56K i82G.v iUG.v)))) iSDB))
    SActiveEncl (mkSBox56 b) b (gamma3fTarget lmY1 cSubR cCR)
      (ajToSJet (mkSBox56 b) ⟨val, ⟨g0, g1, .zero, .zero, .zero, g2⟩,
        ⟨h00, h10, h11, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
         .zero, .zero, .zero, .zero, .zero, h20, h21, .zero, .zero, .zero, h22⟩⟩) := by
  have hm := sBoxOk_mid_mem (mkSBox56_ok hv)
  let c := boxMidV2 b
  let F := gamma3fTarget lmY1 cSubR cCR
  let fSimp := g3fSimp lmY1 cSubR cCR
  let w0f (z : Fin 6 → ℝ) := (if lmY1 then -(gchi0R + z 0 * gchi1R) else -(4 * mm1 / Real.pi)) -
    cSubR
  let w1f (z : Fin 6 → ℝ) := -(gchi0R + z 1 * gchi1R)
  let w2f (z : Fin 6 → ℝ) := -(gchi0R + z 5 * gchi1R)
  let g0f (z : Fin 6 → ℝ) := g3AlgR (w0f z) (w1f z) (w2f z) (z 0) (z 1) (z 5) * (Real.sqrt (g3D (z
    0) (z 1) (z 5)))⁻¹ +
    if lmY1 then g3D3 (z 0) (z 1) (z 5) * (-gchi1R) else 0
  let g1f (z : Fin 6 → ℝ) := g3AlgR (w1f z) (w0f z) (w2f z) (z 1) (z 0) (z 5) * (Real.sqrt (g3D (z
    0) (z 1) (z 5)))⁻¹ +
    g3D3 (z 1) (z 0) (z 5) * (-gchi1R)
  let g2f (z : Fin 6 → ℝ) := g3AlgR (w2f z) (w0f z) (w1f z) (z 5) (z 0) (z 1) * (Real.sqrt (g3D (z
    0) (z 1) (z 5)))⁻¹ +
    g3D3 (z 5) (z 0) (z 1) * (-gchi1R)
  have hfirst := g3_first_partials lmY1 cSubR cCR
  have hP1_0_pt z hp hD hu h80 h81 h82 := (hfirst z hp hD hu h80 h81 h82).1
  have hP1_1_pt z hp hD hu h80 h81 h82 := (hfirst z hp hD hu h80 h81 h82).2.1
  have hP1_5_pt z hp hD hu h80 h81 h82 := (hfirst z hp hD hu h80 h81 h82).2.2
  have hP1_ev : ∀ (i : Fin 6) (x : Fin 6 → ℝ), boxMemV2 b x →
      partial1 i F x = partial1 i fSimp x := by
    intro i x hx
    unfold partial1
    rw [(g3f_ev_open lmY1 cSubR cCR x (hpos x hx) (hdel3 x hx)).fderiv_eq]
  have hP2_from_P1 := g3_second_from_first lmY1 cSubR cCR hpos hdel3 hu_pos h80_pos h81_pos h82_pos
  obtain ⟨hv_m, hd3_m, hd4_m, hd5_m⟩ := g3_center_mem lmY1 hcS hcc (hpos c hm) (hdel3 c hm)
    hy0c hy1c hy2c hs01c hs12c hs23c hdD0c hdD1c hdD2c hsD_mem hiSD_mem
  have hF_c2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 F x := fun x hx =>
    (g3fSimp_cn lmY1 cSubR cCR 2 x (hdel3 x hx)).congr_of_eventuallyEq (g3f_ev_open lmY1 cSubR cCR x
      (hpos x hx) (hdel3 x hx))
  have hdep_zero : ∀ (k : Fin 6) (z : Fin 6 → ℝ), (k = 2 ∨ k = 3 ∨ k = 4) → 0 < g3D (z 0) (z 1) (z
    5) →
      partial1 k fSimp z = 0 := fun k z hk hDz =>
    partial1_indep (g3fSimp_cn lmY1 cSubR cCR 1 z hDz) fun t => by
      rcases hk with rfl | rfl | rfl <;> (dsimp only [fSimp, g3fSimp]; simp)
  have hzero : ∀ (i j : Fin 6) (ξ : Fin 6 → ℝ), boxMemV2 b ξ →
      (i = 2 ∨ i = 3 ∨ i = 4 ∨ j = 2 ∨ j = 3 ∨ j = 4) → partial2 j i F ξ = 0 := fun i j ξ hξ hij =>
        by
    have h0' : ∀ (a k : Fin 6), (a = 2 ∨ a = 3 ∨ a = 4) → partial2 k a F ξ = 0 := fun a k ha => by
      rw [hP2_from_P1 a k (fun _ => 0) ξ hξ (fun z _ hD _ _ _ _ => hdep_zero a z ha hD)]
      exact partial1EqOfHd contDiffAt_const k (hasDerivAt_const _ 0)
    exact g3_body_encl_part1 F hF_c2 i j ξ hξ hij h0'
  exact mk_sactive_g3 hv hF_c2 hv_m
    (by
      rw [hP1_ev 0 c hm, hP1_0_pt c (hpos c hm) (hdel3 c hm) (hu_pos c hm) (h80_pos c hm) (h81_pos c
        hm) (h82_pos c hm)]
      have halg := g3AlgPt_mem lmY1 cSubR hcS hy0c hy1c hy2c hx0c hx1c hx2c rfl rfl rfl hdD0c hdD1c
        hdD2c rfl rfl rfl hiUm_mem rfl hi80m_mem hi81m_mem hi82m_mem rfl rfl rfl 0 (Or.inl rfl)
      refine siMemAddK (siMemMul56K halg hiSD_mem) ?_
      cases lmY1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact siMem_zero
      · exact siMemMul56K hd3_m (siMemNegK aGchi1_mem))
    (by
      exact g3_body_encl_part8 lmY1 hcS hpos hy0c hy1c hy2c hx0c hx1c hx2c hdD0c hdD1c hdD2c
        hdel3 hu_pos h80_pos h81_pos h82_pos hiSD_mem hiUm_mem hi80m_mem hi81m_mem hi82m_mem hm
        hfirst hP1_1_pt hP1_ev hd4_m)
    (by rw [hP1_ev 2 c hm]; exact hdep_zero 2 c (Or.inl rfl) (hdel3 c hm))
    (by rw [hP1_ev 3 c hm]; exact hdep_zero 3 c (Or.inr (Or.inl rfl)) (hdel3 c hm))
    (by rw [hP1_ev 4 c hm]; exact hdep_zero 4 c (Or.inr (Or.inr rfl)) (hdel3 c hm))
    (by
      rw [hP1_ev 5 c hm, hP1_5_pt c (hpos c hm) (hdel3 c hm) (hu_pos c hm) (h80_pos c hm) (h81_pos c
        hm) (h82_pos c hm)]
      have halg := g3AlgPt_mem lmY1 cSubR hcS hy0c hy1c hy2c hx0c hx1c hx2c rfl rfl rfl hdD0c hdD1c
        hdD2c rfl rfl rfl hiUm_mem rfl hi80m_mem hi81m_mem hi82m_mem rfl rfl rfl 2 (Or.inr (Or.inr
        rfl))
      exact siMemAddK (siMemMul56K halg hiSD_mem) (siMemMul56K (by rwa [g3_d3_sym (c 5) (c 0) (c
        1)] at hd5_m) (siMemNegK aGchi1_mem)))
    (fun ξ hξ => by
      rw [hP2_from_P1 0 0 g0f ξ hξ hP1_0_pt]
      cases lmY1
      · simp only [g0f, Bool.false_eq_true, ↓reduceIte, add_zero]
        convert siMemAddK (ht0G.p0_mem ξ hξ) siMem_zero using 1; ring
      exact g3_body_encl_part7 hX0m hX1m hX2m hs01m hdD0m' hdBox_mem hdel3 hu_pos h80_pos
        hiSDB_mem hiUG_v hi80G_v ξ hξ ht0G)
    (fun ξ hξ => by
      rw [hP2_from_P1 1 0 g1f ξ hξ hP1_1_pt]
      exact g3_body_encl_part4 lmY1 hY0m hY1m hs12m hdD0m' hdBox_mem hdel3 hu_pos h81_pos
        hiSDB_mem hiUG_v hi81G_v ht1G ξ hξ)
    (fun ξ hξ => by
      rw [hP2_from_P1 1 1 g1f ξ hξ hP1_1_pt]
      exact g3_body_encl_part5 lmY1 hX0m hX1m hX2m hs12m hdD1m' hdBox_mem hdel3 hu_pos h81_pos
        hiSDB_mem hiUG_v hi81G_v ht1G ξ hξ)
    (fun ξ hξ => by
      rw [hP2_from_P1 5 0 g2f ξ hξ hP1_5_pt]
      exact g3_body_encl_part3 lmY1 hY0m hY2m hs23m hdD0m' hdBox_mem hdel3 hu_pos h82_pos
        hiSDB_mem hiUG_v hi82G_v ht2G ξ hξ)
    (fun ξ hξ => by
      rw [hP2_from_P1 5 1 g2f ξ hξ hP1_5_pt]
      exact g3_body_encl_part2 lmY1 hY1m hY2m hs23m hdD1m' hdBox_mem hdel3 hu_pos h82_pos
        hiSDB_mem hiUG_v hi82G_v ht2G ξ hξ)
    (fun ξ hξ => by
      rw [hP2_from_P1 5 5 g2f ξ hξ hP1_5_pt]
      exact g3_body_encl_part6 lmY1 hX0m hX1m hX2m hs23m hdD2m' hdBox_mem hdel3 hu_pos h82_pos
        hiSDB_mem hiUG_v hi82G_v ht2G ξ hξ)
    hzero

private theorem g3_dd_encl {b : CBox6} (i j k : Fin 6) {S B C : G1}
    (hs : G1Encl b (fun x => x j * x j + x k * x k - x i * x i) S)
    (hb : G1Encl b (fun x => x j * x j) B) (hc : G1Encl b (fun x => x k * x k) C) :
    G1Encl b (fun x => g3DD (x i) (x j) (x k)) (g1Sub (g1Dbl (g1Dbl S)) (g1Mul B C)) := by
  let f : (Fin 6 → ℝ) → ℝ := fun x => x j * x j + x k * x k - x i * x i
  have heq : (fun x => (f x + f x) + (f x + f x) - (x j * x j) * (x k * x k)) =
      fun x => g3DD (x i) (x j) (x k) := by
    funext x
    unfold f g3DD
    ring
  exact heq ▸ g1Sub_encl (g1Dbl_encl (g1Dbl_encl hs)) (g1Mul_encl hb hc)

private theorem g3_dd_center_mem {a b c : ℝ} {S B C : SI}
    (hs : siMem S (b * b + c * c - a * a))
    (hb : siMem B (b * b)) (hc : siMem C (c * c)) :
    siMem (siSubK (siDblK (siDblK S)) (siMul56K B C)) (g3DD a b c) := by
  convert siMemSubK (siMemDblK (siMemDblK hs)) (siMemMul56K hb hc) using 1
  unfold g3DD
  ring

/-- Master soundness of `evalGamma3fAJ`! (Thin wrapper — all heavy proofs live in `g3_body_encl`!)
-/
theorem evalGamma3fAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (lmY1 : Bool) (cSubDih cC : QR) (sq : List QR) {r : SJet56}
    (hpos : ∀ x, boxMemV2 b x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 5)
    (heval : evalGamma3fAJ lmY1 cSubDih cC sq (mkSBox56 b) = some r) :
    SActiveEncl (mkSBox56 b) b (gamma3fTarget lmY1 (OxCompact.qrToQ cSubDih : ℝ) (OxCompact.qrToQ cC
      : ℝ)) r := by
  have hbOk := mkSBox56_ok hv
  have hy0c : siMem (mkSBox56 b).c.c0 (boxMidV2 b 0) := hbOk.c_mem 0
  have hy1c : siMem (mkSBox56 b).c.c1 (boxMidV2 b 1) := hbOk.c_mem 1
  have hy2c : siMem (mkSBox56 b).c.c5 (boxMidV2 b 5) := hbOk.c_mem 5
  have hx0c := siMemMul56K hy0c hy0c; have hx1c := siMemMul56K hy1c hy1c; have hx2c :=
    siMemMul56K hy2c hy2c
  have hY0m : ∀ x, boxMemV2 b x → siMem (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0) (x 0) := fun x
    hx =>
    siMemZiInfA hy0c (by simpa [SBoxW.get] using sBoxOk_delta_bound hbOk hx 0)
  have hY1m : ∀ x, boxMemV2 b x → siMem (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1) (x 1) := fun x
    hx =>
    siMemZiInfA hy1c (by simpa [SBoxW.get] using sBoxOk_delta_bound hbOk hx 1)
  have hY2m : ∀ x, boxMemV2 b x → siMem (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5) (x 5) := fun x
    hx =>
    siMemZiInfA hy2c (by simpa [SBoxW.get] using sBoxOk_delta_bound hbOk hx 5)
  have hY0G := g1Coord_encl 0 (Or.inl rfl) hY0m; have hY1G := g1Coord_encl 1 (Or.inr (Or.inl rfl))
    hY1m; have hY2G := g1Coord_encl 5 (Or.inr (Or.inr rfl)) hY2m
  have hX0G := g1CoordSq_encl 0 (Or.inl rfl) hY0m; have hX1G := g1CoordSq_encl 1 (Or.inr (Or.inl
    rfl)) hY1m; have hX2G := g1CoordSq_encl 5 (Or.inr (Or.inr rfl)) hY2m
  have hs01G := g1Sub_encl (g1Add_encl hX1G hX2G) hX0G; have hs12G := g1Sub_encl (g1Add_encl hX0G
    hX2G) hX1G; have hs23G := g1Sub_encl (g1Add_encl hX0G hX1G) hX2G
  have hdD0G := g3_dd_encl 0 1 5 hs01G hX1G hX2G
  have hdD1G := g3_dd_encl 1 0 5 hs12G hX0G hX2G
  have hdD2G := g3_dd_encl 5 0 1 hs23G hX0G hX1G
  have huMc := siMemSubK (siMemDblK (siMemAddK (siMemAddK (siMemMul56K hx0c hx1c) (siMemMul56K
    hx0c hx2c)) (siMemMul56K hx1c hx2c)))
    (siMemAddK (siMemAddK (siMemMul56K hx0c hx0c) (siMemMul56K hx1c hx1c)) (siMemMul56K hx2c
      hx2c))
  rw [show ((boxMidV2 b 0 * boxMidV2 b 0 * (boxMidV2 b 1 * boxMidV2 b 1) + boxMidV2 b 0 * boxMidV2 b
    0 * (boxMidV2 b 5 * boxMidV2 b 5) + boxMidV2 b 1 * boxMidV2 b 1 * (boxMidV2 b 5 * boxMidV2 b 5))
    + (boxMidV2 b 0 * boxMidV2 b 0 * (boxMidV2 b 1 * boxMidV2 b 1) + boxMidV2 b 0 * boxMidV2 b 0 *
    (boxMidV2 b 5 * boxMidV2 b 5) + boxMidV2 b 1 * boxMidV2 b 1 * (boxMidV2 b 5 * boxMidV2 b 5))) -
    (boxMidV2 b 0 * boxMidV2 b 0 * (boxMidV2 b 0 * boxMidV2 b 0) + boxMidV2 b 1 * boxMidV2 b 1 *
    (boxMidV2 b 1 * boxMidV2 b 1) + boxMidV2 b 5 * boxMidV2 b 5 * (boxMidV2 b 5 * boxMidV2 b 5)) =
    upsX (boxMidV2 b 0 * boxMidV2 b 0) (boxMidV2 b 1 * boxMidV2 b 1) (boxMidV2 b 5 * boxMidV2 b 5)
    by unfold upsX; ring] at huMc
  have hdMc := siMemSubK (siMemDblK huMc) (siMemMul56K (siMemMul56K hx0c hx1c) hx2c)
  rw [show upsX (boxMidV2 b 0 * boxMidV2 b 0) (boxMidV2 b 1 * boxMidV2 b 1) (boxMidV2 b 5 * boxMidV2
    b 5) + upsX (boxMidV2 b 0 * boxMidV2 b 0) (boxMidV2 b 1 * boxMidV2 b 1) (boxMidV2 b 5 * boxMidV2
    b 5) - boxMidV2 b 0 * boxMidV2 b 0 * (boxMidV2 b 1 * boxMidV2 b 1) * (boxMidV2 b 5 * boxMidV2 b
    5) = g3D (boxMidV2 b 0) (boxMidV2 b 1) (boxMidV2 b 5) by unfold g3D; ring] at hdMc
  have hs01c := siMemSubK (siMemAddK hx1c hx2c) hx0c; have hs12c := siMemSubK (siMemAddK hx0c
    hx2c) hx1c; have hs23c := siMemSubK (siMemAddK hx0c hx1c) hx2c
  have hdD0c := g3_dd_center_mem (a := boxMidV2 b 0) hs01c hx1c hx2c
  have hdD1c := g3_dd_center_mem (a := boxMidV2 b 1) hs12c hx0c hx2c
  have hdD2c := g3_dd_center_mem (a := boxMidV2 b 5) hs23c hx0c hx1c
  have huBox_mem : ∀ x, boxMemV2 b x → siMem _ (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) := fun x
    hx =>
    g1BoxOf_mem hv (fun z _ => g3_ups_diff1 z)
      (fun z _ k h0 h1 h5 => partial1_indep (g3_ups_diff1 z) fun t => by simp [Function.update_of_ne
        h0.symm, Function.update_of_ne h1.symm, Function.update_of_ne h5.symm])
      huMc
      (fun z hz => by
        rw [g3_ups_p1 0 1 5 z rfl (by decide) (by decide)]
        convert siMemDblK (siMemDblK (siMemMul56K (hY0m z hz) (hs01G.v_mem z hz))) using 1
        ring)
      (fun z hz => by
        rw [g3_ups_p1 1 0 5 z (by funext w; unfold upsX; ring) (by decide) (by decide)]
        convert siMemDblK (siMemDblK (siMemMul56K (hY1m z hz) (hs12G.v_mem z hz))) using 1
        ring)
      (fun z hz => by
        rw [g3_ups_p1 5 0 1 z (by funext w; unfold upsX; ring) (by decide) (by decide)]
        convert siMemDblK (siMemDblK (siMemMul56K (hY2m z hz) (hs23G.v_mem z hz))) using 1
        ring)
      hx
  have hdBox_mem : ∀ x, boxMemV2 b x → siMem _ (g3D (x 0) (x 1) (x 5)) := fun x hx =>
    g1BoxOf_mem hv (fun z _ => g3_D_diff1 z)
      (fun z _ k h0 h1 h5 => partial1_indep (g3_D_diff1 z) fun t => by simp [Function.update_of_ne
        h0.symm, Function.update_of_ne h1.symm, Function.update_of_ne h5.symm])
      hdMc
      (fun z hz => by
        rw [partial1EqOfHd (g3_D_diff1 z) 0 (by
          simpa [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 6) ≠ 0),
            Function.update_of_ne (by decide : (5 : Fin 6) ≠ 0)] using hd_g3D (z 0) (z 1) (z 5))]
        convert siMemDblK (siMemMul56K (hY0m z hz) (hdD0G.v_mem z hz)) using 1; ring)
      (fun z hz => by
        rw [partial1EqOfHd (g3_D_diff1 z) 1 ((hd_g3D (z 1) (z 0) (z 5)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by
          simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 6) ≠ 1),
            Function.update_of_ne (by decide : (5 : Fin 6) ≠ 1)]; exact (g3_D_sym _ _ _).1.symm))]
        convert siMemDblK (siMemMul56K (hY1m z hz) (hdD1G.v_mem z hz)) using 1; ring)
      (fun z hz => by
        rw [partial1EqOfHd (g3_D_diff1 z) 5 ((hd_g3D (z 5) (z 0) (z 1)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by
          simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5),
            Function.update_of_ne (by decide : (1 : Fin 6) ≠ 5)]; unfold g3D upsX; ring))]
        convert siMemDblK (siMemMul56K (hY2m z hz) (hdD2G.v_mem z hz)) using 1; ring)
      hx
  have huG_encl : G1Encl b (fun x => upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) ⟨_, _, _, _⟩ :=
    ⟨fun x _ => g3_ups_diff1 x, huBox_mem,
     fun x hx => by
       rw [g3_ups_p1 0 1 5 x rfl (by decide) (by decide)]
       convert siMemDblK (siMemDblK (siMemMul56K (hY0m x hx) (hs01G.v_mem x hx))) using 1
       ring,
     fun x hx => by
       rw [g3_ups_p1 1 0 5 x (by funext w; unfold upsX; ring) (by decide) (by decide)]
       convert siMemDblK (siMemDblK (siMemMul56K (hY1m x hx) (hs12G.v_mem x hx))) using 1
       ring,
     fun x hx => by
       rw [g3_ups_p1 5 0 1 x (by funext w; unfold upsX; ring) (by decide) (by decide)]
       convert siMemDblK (siMemDblK (siMemMul56K (hY2m x hx) (hs23G.v_mem x hx))) using 1
       ring⟩
  have h80G := g1Sub_encl (g1Const_encl g3CEight_mem) hX0G
  have h81G := g1Sub_encl (g1Const_encl g3CEight_mem) hX1G
  have h82G := g1Sub_encl (g1Const_encl g3CEight_mem) hX2G
  let box := mkSBox56 b
  let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c5
  let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w5
  let Y0 := ziInfA y0 w0; let Y1 := ziInfA y1 w1; let Y2 := ziInfA y2 w2
  let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
  let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
  let uMid := siSubK (siDblK (siAddK (siAddK (siMul56K x0 x1) (siMul56K x0 x2)) (siMul56K x1 x2)))
                     (siAddK (siAddK (siMul56K x0 x0) (siMul56K x1 x1)) (siMul56K x2 x2))
  let dMid := siSubK (siDblK uMid) (siMul56K (siMul56K x0 x1) x2)
  let Y0G : G1 := ⟨Y0, aOne, .zero, .zero⟩; let Y1G : G1 := ⟨Y1, .zero, aOne, .zero⟩; let Y2G : G1
    := ⟨Y2, .zero, .zero, aOne⟩
  let X0G : G1 := ⟨X0, siDblK Y0, .zero, .zero⟩; let X1G : G1 := ⟨X1, .zero, siDblK Y1, .zero⟩; let
    X2G : G1 := ⟨X2, .zero, .zero, siDblK Y2⟩
  let s01G := g1Sub (g1Add X1G X2G) X0G; let s12G := g1Sub (g1Add X0G X2G) X1G; let s23G := g1Sub
    (g1Add X0G X1G) X2G
  let up0B := siDblK (siDblK (siMul56K Y0 s01G.v)); let up1B := siDblK (siDblK (siMul56K Y1
    s12G.v)); let up2B := siDblK (siDblK (siMul56K Y2 s23G.v))
  let uBox := g1BoxOf uMid up0B up1B up2B w0 w1 w2
  let uG : G1 := ⟨uBox, up0B, up1B, up2B⟩
  let dD0G := g1Sub (g1Dbl (g1Dbl s01G)) (g1Mul X1G X2G)
  let dD1G := g1Sub (g1Dbl (g1Dbl s12G)) (g1Mul X0G X2G)
  let dD2G := g1Sub (g1Dbl (g1Dbl s23G)) (g1Mul X0G X1G)
  let Dp0B := siDblK (siMul56K Y0 dD0G.v); let Dp1B := siDblK (siMul56K Y1 dD1G.v); let Dp2B :=
    siDblK (siMul56K Y2 dD2G.v)
  let dBox := g1BoxOf dMid Dp0B Dp1B Dp2B w0 w1 w2
  let e80m := siSubK g3CEight x0; let e81m := siSubK g3CEight x1; let e82m := siSubK g3CEight x2
  let e80G := g1Sub (g1Const g3CEight) X0G; let e81G := g1Sub (g1Const g3CEight) X1G; let e82G :=
    g1Sub (g1Const g3CEight) X2G
  unfold evalGamma3fAJ at heval; dsimp only at heval
  have optSome : ∀ {α β} {o : Option α} {f : α → Option β} {x : β},
      Option.casesOn o none f = some x → ∃ a, o = some a ∧ f a = some x := by
    intro α β o f x h; cases o with | none => cases h | some a => exact ⟨a, rfl, h⟩
  obtain ⟨sD, hsD_c, heval⟩ := optSome heval
  obtain ⟨sDB, hsDB_c, heval⟩ := optSome heval
  obtain ⟨iSD, hiSD_c, heval⟩ := optSome heval
  obtain ⟨iSDB, hiSDB_c, heval⟩ := optSome heval
  obtain ⟨iDB, hiDB_c, heval⟩ := optSome heval
  obtain ⟨iUm, hiUm_c, heval⟩ := optSome heval
  obtain ⟨iUG, hiUG_c, heval⟩ := optSome heval
  obtain ⟨i80m, hi80m_c, heval⟩ := optSome heval
  obtain ⟨i81m, hi81m_c, heval⟩ := optSome heval
  obtain ⟨i82m, hi82m_c, heval⟩ := optSome heval
  obtain ⟨i80G, hi80G_c, heval⟩ := optSome heval
  obtain ⟨i81G, hi81G_c, heval⟩ := optSome heval
  obtain ⟨i82G, hi82G_c, heval⟩ := optSome heval
  simp only [Option.some.injEq] at heval
  rw [siSqrtBr56K_eq] at hsD_c hsDB_c
  rw [siInvPos56K_eq] at hiSD_c hiSDB_c hiDB_c hiUm_c hi80m_c hi81m_c hi82m_c
  have hsD_mem := (siMem_sqrtBr56 hsD_c hdMc).2
  have hsDB_mem : ∀ x, boxMemV2 b x → siMem sDB (Real.sqrt (g3D (x 0) (x 1) (x 5))) := fun x hx =>
    (siMem_sqrtBr56 hsDB_c (hdBox_mem x hx)).2
  have hiSD_mem := (siMem_invPos56 hiSD_c hsD_mem).2
  have hiSDB_mem : ∀ x, boxMemV2 b x → siMem iSDB (Real.sqrt (g3D (x 0) (x 1) (x 5)))⁻¹ := fun x hx
    => (siMem_invPos56 hiSDB_c (hsDB_mem x hx)).2
  have hiDB_mem : ∀ x, boxMemV2 b x → siMem iDB (g3D (x 0) (x 1) (x 5))⁻¹ := fun x hx =>
    (siMem_invPos56 hiDB_c (hdBox_mem x hx)).2
  have hdel3 : ∀ x, boxMemV2 b x → 0 < g3D (x 0) (x 1) (x 5) := fun x hx => (siMem_invPos56 hiDB_c
    (hdBox_mem x hx)).1
  have hiUm_mem := (siMem_invPos56 hiUm_c huMc).2
  obtain ⟨hu_pos, hiUG_encl⟩ := g1InvWith_encl huG_encl huBox_mem hiUG_c
  obtain ⟨h80_pos, hi80G_encl⟩ := g1InvWith_encl h80G (fun x hx => h80G.v_mem x hx) hi80G_c
  obtain ⟨h81_pos, hi81G_encl⟩ := g1InvWith_encl h81G (fun x hx => h81G.v_mem x hx) hi81G_c
  obtain ⟨h82_pos, hi82G_encl⟩ := g1InvWith_encl h82G (fun x hx => h82G.v_mem x hx) hi82G_c
  have hi80m_mem := (siMem_invPos56 hi80m_c (siMemSubK g3CEight_mem hx0c)).2
  have hi81m_mem := (siMem_invPos56 hi81m_c (siMemSubK g3CEight_mem hx1c)).2
  have hi82m_mem := (siMem_invPos56 hi82m_c (siMemSubK g3CEight_mem hx2c)).2
  have hD_inv := g3_inv_sqrt_encl hY0m hY1m hY2m hdD0G hdD1G hdD2G hdel3 hiDB_mem hiSDB_mem
  have ht0G := g1Mul_encl (g3AlgG1_encl lmY1 (OxCompact.qrToQ cSubDih : ℝ) (siMem_packQR56K cSubDih)
    hY0G hY1G hY2G hX0G hX1G hX2G hdD0G hdD1G hdD2G hiUG_encl hi80G_encl hi81G_encl hi82G_encl 0
    (Or.inl rfl)) hD_inv
  have ht1G := g1Mul_encl (g3AlgG1_encl lmY1 (OxCompact.qrToQ cSubDih : ℝ) (siMem_packQR56K cSubDih)
    hY0G hY1G hY2G hX0G hX1G hX2G hdD0G hdD1G hdD2G hiUG_encl hi80G_encl hi81G_encl hi82G_encl 1
    (Or.inr (Or.inl rfl))) hD_inv
  have ht2G := g1Mul_encl (g3AlgG1_encl lmY1 (OxCompact.qrToQ cSubDih : ℝ) (siMem_packQR56K cSubDih)
    hY0G hY1G hY2G hX0G hX1G hX2G hdD0G hdD1G hdD2G hiUG_encl hi80G_encl hi81G_encl hi82G_encl 2
    (Or.inr (Or.inr rfl))) hD_inv
  rw [← heval]
  exact g3_body_encl hv lmY1 (siMem_packQR56K cSubDih) (siMem_packQR56K
    cC) hpos
    hy0c hy1c hy2c hx0c hx1c hx2c hs01c hs12c hs23c hdD0c hdD1c hdD2c
    hY0m hY1m hY2m hX0G.v_mem hX1G.v_mem hX2G.v_mem hs01G.v_mem hs12G.v_mem hs23G.v_mem
    hdD0G.v_mem hdD1G.v_mem hdD2G.v_mem hdBox_mem hdel3 hu_pos h80_pos h81_pos h82_pos
    hsD_mem hiSD_mem hiSDB_mem hiUm_mem hiUG_encl.v_mem hi80m_mem hi81m_mem hi82m_mem
    hi80G_encl.v_mem hi81G_encl.v_mem hi82G_encl.v_mem ht0G ht1G ht2G

/-! ## 5. Drop-In `gamma3f_tree_sound_g3analytic` (Exact Same Signature as `Flat56Bridge`!) -/

private theorem qrEqB_g3 {a b : OxI.QR} (h : qrEqB a b = true) :
    (OxCompact.qrToQ a : ℝ) = (OxCompact.qrToQ b : ℝ) := by
  unfold qrEqB at h; rw [Bool.and_eq_true] at h
  have h1 : (OxCompact.qrToQ a : ℝ) ≤ (OxCompact.qrToQ b : ℝ) := by
    exact_mod_cast (OxCompact.qrVal_le _ _).mp h.1
  have h2 : (OxCompact.qrToQ b : ℝ) ≤ (OxCompact.qrToQ a : ℝ) := by
    exact_mod_cast (OxCompact.qrVal_le _ _).mp h.2
  linarith

private theorem tBox_lo_g3 (b : CBox6) (i : Fin 6) :
    (((tBox b).lo i).toQ : ℝ) = (OxCompact.qrToQ (b.lo i) : ℝ) := by simp [tBox,
      OxCompact.qrToQ_def]
private theorem tBox_hi_g3 (b : CBox6) (i : Fin 6) :
    (((tBox b).hi i).toQ : ℝ) = (OxCompact.qrToQ (b.hi i) : ℝ) := by simp [tBox,
      OxCompact.qrToQ_def]

private theorem boxPermSymB_mem_g3 {p : Fin 6 → Fin 6} {b : CBox6}
    (hsym : boxPermSymB p b = true) {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    (tBox b).mem (permAct p x) := fun i => by
  have hi := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym i (List.mem_finRange i))
  exact ⟨by rw [tBox_lo_g3, ← qrEqB_g3 hi.1, ← tBox_lo_g3]; exact (hx (p i)).1,
         by rw [tBox_hi_g3, ← qrEqB_g3 hi.2, ← tBox_hi_g3]; exact (hx (p i)).2⟩

private theorem boxValidB_le_g3 {b : CBox6} (hv : boxValidB b.lo b.hi = true) (i : Fin 6) :
    (OxCompact.qrToQ (b.lo i) : ℝ) ≤ (OxCompact.qrToQ (b.hi i) : ℝ) := by
  exact_mod_cast (OxCompact.qrVal_le _ _).mp (List.all_eq_true.mp hv i (List.mem_finRange i))

private theorem qrMidRed_toR_g3 (a b : OxI.QR) :
    (OxCompact.qrToQ (qrMidRed a b) : ℝ) = ((OxCompact.qrToQ a : ℝ) + (OxCompact.qrToQ b : ℝ)) / 2
      := by
  unfold qrMidRed; dsimp only
  have hd : 0 < 2 * (a.d + 1) * (b.d + 1) := by positivity
  have hmk := QNorm.mkRed_toR (a.n * ((b.d + 1 : Nat) : Int) + b.n * ((a.d + 1 : Nat) : Int))
    (2 * (a.d + 1) * (b.d + 1)) hd
  unfold QNorm.toR at hmk
  have hlhs : (OxCompact.qrToQ ⟨(QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) *
    (b.d + 1))).n,
      (QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).d⟩ : ℝ) =
      (((QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).n : ℝ) /
       (((QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).d + 1 :
         Nat) : ℝ)) := by
    simp only [OxCompact.qrToQ_def]; push_cast; rfl
  rw [hlhs, hmk]; simp only [OxCompact.qrToQ_def]
  have ha : ((a.d + 1 : Nat) : ℝ) ≠ 0 := by positivity
  have hb : ((b.d + 1 : Nat) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [ha, hb]

private theorem restBoxDom_mono_g3 {b1 b2 : CBox6} (hdom : RestBoxDom b1)
    (hle : ∀ i : Fin 6, (OxCompact.qrToQ (b1.lo i) : ℝ) ≤ (OxCompact.qrToQ (b2.lo i) : ℝ)) :
    RestBoxDom b2 := ⟨le_trans hdom.1 (hle 0), fun i => le_trans (hdom.2 i) (hle i)⟩

private theorem boxSplitPair_sub_g3 {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    (mode : Z2SplitMode) (hsym : boxPermSymB mode.perm cur = true) (hiA hiB : Bool) :
    (∀ x, (tBox (boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB)).mem x → (tBox cur).mem x) ∧
    (∀ i, (OxCompact.qrToQ (cur.lo i) : ℝ) ≤ (OxCompact.qrToQ ((boxSplitPair cur mode.pair.1
      mode.pair.2 hiA hiB).lo i) : ℝ)) := by
  set ia := mode.pair.1; set ib := mode.pair.2
  have hpi := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym ia (List.mem_finRange ia))
  have hpa : mode.perm ia = ib := by cases mode <;> rfl
  rw [hpa] at hpi
  have hlo_eq := qrEqB_g3 hpi.1; have hhi_eq := qrEqB_g3 hpi.2
  have hle_a := boxValidB_le_g3 hv ia
  have hm_a : (OxCompact.qrToQ (cur.lo ia) : ℝ) ≤ (OxCompact.qrToQ (qrMidRed (cur.lo ia) (cur.hi
    ia)) : ℝ) ∧
      (OxCompact.qrToQ (qrMidRed (cur.lo ia) (cur.hi ia)) : ℝ) ≤ (OxCompact.qrToQ (cur.hi ia) : ℝ)
        := by
    rw [qrMidRed_toR_g3]; exact ⟨by linarith, by linarith⟩
  have hsub_i : ∀ i, ((OxCompact.qrToQ (cur.lo i) : ℝ) ≤ (OxCompact.qrToQ ((boxSplitPair cur ia ib
    hiA hiB).lo i) : ℝ)) ∧
      ((OxCompact.qrToQ ((boxSplitPair cur ia ib hiA hiB).hi i) : ℝ) ≤ (OxCompact.qrToQ (cur.hi i) :
        ℝ)) := fun i => by
    unfold boxSplitPair; dsimp only
    by_cases h1 : i = ia
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfLo, halfHi]
      cases hiA <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact ⟨le_rfl, hm_a.2⟩; exact
        ⟨hm_a.1, le_rfl⟩]
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : i = ib
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfLo, halfHi]
        cases hiB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact ⟨le_rfl, by linarith
          [hm_a.2, hhi_eq]⟩; exact ⟨by linarith [hm_a.1, hlo_eq], le_rfl⟩]
      · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact ⟨le_rfl,
        le_rfl⟩
  refine ⟨?_, fun i => (hsub_i i).1⟩
  intro x hx i
  constructor
  · rw [tBox_lo_g3]
    exact le_trans (hsub_i i).1 (by rw [← tBox_lo_g3]; exact (hx i).1)
  · rw [tBox_hi_g3]
    exact le_trans (by rw [← tBox_hi_g3]; exact (hx i).2) (hsub_i i).2

private theorem boxSplitV4_sub_g3 {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    (hsym : boxV4SymB cur = true) (b1 b2 b4 b5 : Bool) :
    (∀ x, (tBox (boxSplitV4 cur b1 b2 b4 b5)).mem x → (tBox cur).mem x) ∧
    (∀ i, (OxCompact.qrToQ (cur.lo i) : ℝ) ≤ (OxCompact.qrToQ ((boxSplitV4 cur b1 b2 b4 b5).lo i) :
      ℝ)) := by
  simp only [boxV4SymB, Bool.and_eq_true] at hsym
  have h1 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.1 1 (List.mem_finRange 1))
  have h2 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.2 1 (List.mem_finRange 1))
  have h3 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.2 1 (List.mem_finRange 1))
  have hlo2 := qrEqB_g3 h1.1; have hhi2 := qrEqB_g3 h1.2
  have hlo4 := qrEqB_g3 h2.1; have hhi4 := qrEqB_g3 h2.2
  have hlo5 := qrEqB_g3 h3.1; have hhi5 := qrEqB_g3 h3.2
  change (OxCompact.qrToQ (cur.lo 2) : ℝ) = _ at hlo2; change (OxCompact.qrToQ (cur.hi 2) : ℝ) = _
    at hhi2
  change (OxCompact.qrToQ (cur.lo 4) : ℝ) = _ at hlo4; change (OxCompact.qrToQ (cur.hi 4) : ℝ) = _
    at hhi4
  change (OxCompact.qrToQ (cur.lo 5) : ℝ) = _ at hlo5; change (OxCompact.qrToQ (cur.hi 5) : ℝ) = _
    at hhi5
  have hle1 := boxValidB_le_g3 hv 1
  have hm1 : (OxCompact.qrToQ (cur.lo 1) : ℝ) ≤ (OxCompact.qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) :
    ℝ) ∧
      (OxCompact.qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ) ≤ (OxCompact.qrToQ (cur.hi 1) : ℝ) :=
        by
    rw [qrMidRed_toR_g3]; exact ⟨by linarith, by linarith⟩
  have hsub_i : ∀ i : Fin 6, ((OxCompact.qrToQ (cur.lo i) : ℝ) ≤ (OxCompact.qrToQ ((boxSplitV4 cur
    b1 b2 b4 b5).lo i) : ℝ)) ∧
      ((OxCompact.qrToQ ((boxSplitV4 cur b1 b2 b4 b5).hi i) : ℝ) ≤ (OxCompact.qrToQ (cur.hi i) : ℝ))
        := fun i => by
    fin_cases i <;> simp only [boxSplitV4, halfLo, halfHi]
    · exact ⟨le_rfl, le_rfl⟩
    · cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact ⟨le_rfl, hm1.2⟩; exact
      ⟨hm1.1, le_rfl⟩]
    · cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨le_rfl, le_trans hm1.2 (le_of_eq hhi2.symm)⟩
      · exact ⟨le_trans (le_of_eq hlo2) hm1.1, le_rfl⟩
    · exact ⟨le_rfl, le_rfl⟩
    · cases b4 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨le_rfl, le_trans hm1.2 (le_of_eq hhi4.symm)⟩
      · exact ⟨le_trans (le_of_eq hlo4) hm1.1, le_rfl⟩
    · cases b5 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨le_rfl, le_trans hm1.2 (le_of_eq hhi5.symm)⟩
      · exact ⟨le_trans (le_of_eq hlo5) hm1.1, le_rfl⟩
  refine ⟨?_, fun i => (hsub_i i).1⟩
  intro x hx i
  constructor
  · rw [tBox_lo_g3]
    exact le_trans (hsub_i i).1 (by rw [← tBox_lo_g3]; exact (hx i).1)
  · rw [tBox_hi_g3]
    exact le_trans (by rw [← tBox_hi_g3]; exact (hx i).2) (hsub_i i).2

private abbrev Gamma3fGoal (lmY1 : Bool) (cSubDih cC : OxI.QR)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) :=
  RestTreeGoal [gamma3fTarget lmY1 (OxCompact.qrToQ cSubDih : ℝ) (OxCompact.qrToQ cC : ℝ)] cgs ords

private abbrev Gamma3fTreeSoundOn (lmY1 : Bool) (cSubDih cC : OxI.QR)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree) : Prop :=
  ∀ (cur : CBox6), (∀ y, (tBox cur).mem y → (tBox root).mem y) →
    (cgs ≠ [] → RestBoxDom cur) → checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp cur tree = true →
    ∀ y, (tBox cur).mem y → (cgs ≠ [] → RestCornerDom y) → Gamma3fGoal lmY1 cSubDih cC cgs ords y

private theorem gamma3fTree_v4_sound (lmY1 : Bool) (cSubDih cC : OxI.QR)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (hsymG : SymInvariant symGrp (Gamma3fGoal lmY1 cSubDih cC cgs ords))
    (t0 t1 t2 t3 t4 t5 t6 : RestTree)
    (ih0 : Gamma3fTreeSoundOn lmY1 cSubDih cC cgs ords symGrp root t0)
    (ih1 : Gamma3fTreeSoundOn lmY1 cSubDih cC cgs ords symGrp root t1)
    (ih2 : Gamma3fTreeSoundOn lmY1 cSubDih cC cgs ords symGrp root t2)
    (ih3 : Gamma3fTreeSoundOn lmY1 cSubDih cC cgs ords symGrp root t3)
    (ih4 : Gamma3fTreeSoundOn lmY1 cSubDih cC cgs ords symGrp root t4)
    (ih5 : Gamma3fTreeSoundOn lmY1 cSubDih cC cgs ords symGrp root t5)
    (ih6 : Gamma3fTreeSoundOn lmY1 cSubDih cC cgs ords symGrp root t6)
    : Gamma3fTreeSoundOn lmY1 cSubDih cC cgs ords symGrp root (.v4Split t0 t1 t2 t3 t4 t5 t6) := by
  let Goal := Gamma3fGoal lmY1 cSubDih cC cgs ords
  have hdomInv := restCornerDom_symInv_all symGrp
  intro cur hsub hbdom' hc y hy hdom
  simp only [checkGamma3fTree, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsym_eq, hv⟩, hvsym⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩ := hc
  have hsg : symGrp = .v4 := by simpa using hsym_eq
  subst hsg; rcases hsymG with ⟨hp1, hp2, hp3⟩; rcases hdomInv with ⟨hd1, hd2, hd3⟩
  have hvsym' := hvsym; simp only [boxV4SymB, Bool.and_eq_true] at hvsym'
  set mR : ℝ := (OxCompact.qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ)
  have runSub : ∀ (b1 b2 b4 b5 : Bool) (t' : RestTree)
      (ih : ∀ cur', (∀ z, (tBox cur').mem z → (tBox root).mem z) → (cgs ≠ [] → RestBoxDom cur')
        →
        checkGamma3fTree lmY1 cSubDih cC cgs ords .v4 cur' t' = true → ∀ z, (tBox cur').mem z →
          (cgs ≠ [] → RestCornerDom z) → Goal z)
      (hc' : checkGamma3fTree lmY1 cSubDih cC cgs ords .v4 (boxSplitV4 cur b1 b2 b4 b5) t' =
        true)
      (z : Fin 6 → ℝ), (tBox cur).mem z → (cgs ≠ [] → RestCornerDom z) →
      (if b1 then mR ≤ z 1 else z 1 ≤ mR) → (if b2 then mR ≤ z 2 else z 2 ≤ mR) →
      (if b4 then mR ≤ z 4 else z 4 ≤ mR) → (if b5 then mR ≤ z 5 else z 5 ≤ mR) → Goal z := by
    intro b1 b2 b4 b5 t' ih hc' z hz_c hz_d h1 h2 h4 h5
    obtain ⟨hsub', hlo'⟩ := boxSplitV4_sub_g3 hv hvsym b1 b2 b4 b5
    exact ih _ (fun w hw => hsub w (hsub' w hw)) (fun hne => restBoxDom_mono_g3 (hbdom' hne)
      hlo') hc' z (fun i => by
      fin_cases i
      · exact hz_c 0
      · cases b1 <;> [exact ⟨(hz_c 1).1, by rw [tBox_hi_g3]; simpa [boxSplitV4, halfLo, halfHi,
        mR] using h1⟩; exact ⟨by rw [tBox_lo_g3]; simpa [boxSplitV4, halfLo, halfHi, mR] using
        h1, (hz_c 1).2⟩]
      · cases b2 <;> [exact ⟨(hz_c 2).1, by rw [tBox_hi_g3]; simpa [boxSplitV4, halfLo, halfHi,
        mR] using h2⟩; exact ⟨by rw [tBox_lo_g3]; simpa [boxSplitV4, halfLo, halfHi, mR] using
        h2, (hz_c 2).2⟩]
      · exact hz_c 3
      · cases b4 <;> [exact ⟨(hz_c 4).1, by rw [tBox_hi_g3]; simpa [boxSplitV4, halfLo, halfHi,
        mR] using h4⟩; exact ⟨by rw [tBox_lo_g3]; simpa [boxSplitV4, halfLo, halfHi, mR] using
        h4, (hz_c 4).2⟩]
      · cases b5 <;> [exact ⟨(hz_c 5).1, by rw [tBox_hi_g3]; simpa [boxSplitV4, halfLo, halfHi,
        mR] using h5⟩; exact ⟨by rw [tBox_lo_g3]; simpa [boxSplitV4, halfLo, halfHi, mR] using
        h5, (hz_c 5).2⟩]) hz_d
  have hcur1 := boxPermSymB_mem_g3 hvsym'.1.1 hy
  have hcur2 := boxPermSymB_mem_g3 hvsym'.1.2 hy
  have hcur3 := boxPermSymB_mem_g3 hvsym'.2 hy
  have hdom1 (hne : cgs ≠ []) : RestCornerDom (permAct OxCompact.cOxIdx1 y) := by
    apply hd1
    rw [show permAct OxCompact.cOxIdx1 (permAct OxCompact.cOxIdx1 y) = y by
      funext i
      fin_cases i <;> rfl]
    exact hdom hne
  have hdom2 (hne : cgs ≠ []) : RestCornerDom (permAct OxCompact.cOxIdx2 y) := by
    apply hd2
    rw [show permAct OxCompact.cOxIdx2 (permAct OxCompact.cOxIdx2 y) = y by
      funext i
      fin_cases i <;> rfl]
    exact hdom hne
  have hdom3 (hne : cgs ≠ []) : RestCornerDom (permAct OxCompact.cOxIdx3 y) := by
    apply hd3
    rw [show permAct OxCompact.cOxIdx3 (permAct OxCompact.cOxIdx3 y) = y by
      funext i
      fin_cases i <;> rfl]
    exact hdom hne
  by_cases h1 : y 1 ≤ mR <;> by_cases h2 : y 2 ≤ mR <;> by_cases h4 : y 4 ≤ mR <;> by_cases h5 :
    y 5 ≤ mR
  · exact runSub false false false false t0 ih0 hc0 y hy hdom h1 h2 h4 h5
  · exact runSub false false false true t1 ih1 hc1 y hy hdom h1 h2 h4 (le_of_not_ge h5)
  · exact hp1 y (runSub false false false true t1 ih1 hc1 _ hcur1 hdom1 h2 h1 h5 (le_of_not_ge
    h4))
  · exact
      runSub false false true true t2 ih2 hc2 y hy hdom h1 h2 (le_of_not_ge h4)
        (le_of_not_ge h5)
  · exact hp2 y (runSub false false false true t1 ih1 hc1 _ hcur2 hdom2 h4 h5 h1 (le_of_not_ge
    h2))
  · exact
      runSub false true false true t3 ih3 hc3 y hy hdom h1 (le_of_not_ge h2) h4
        (le_of_not_ge h5)
  · exact
      runSub false true true false t4 ih4 hc4 y hy hdom h1 (le_of_not_ge h2) (le_of_not_ge
        h4) h5
  · exact
      runSub false true true true t5 ih5 hc5 y hy hdom h1 (le_of_not_ge h2) (le_of_not_ge
        h4) (le_of_not_ge h5)
  · exact hp3 y (runSub false false false true t1 ih1 hc1 _ hcur3 hdom3 h5 h4 h2 (le_of_not_ge
    h1))
  · exact hp1 y (runSub false true true false t4 ih4 hc4 _ hcur1 hdom1 h2 (le_of_not_ge h1)
    (le_of_not_ge h5) h4)
  · exact hp1 y (runSub false true false true t3 ih3 hc3 _ hcur1 hdom1 h2 (le_of_not_ge h1) h5
    (le_of_not_ge h4))
  · exact hp1 y (runSub false true true true t5 ih5 hc5 _ hcur1 hdom1 h2 (le_of_not_ge h1)
    (le_of_not_ge h5) (le_of_not_ge h4))
  · exact hp2 y (runSub false false true true t2 ih2 hc2 _ hcur2 hdom2 h4 h5 (le_of_not_ge h1)
    (le_of_not_ge h2))
  · exact hp2 y (runSub false true true true t5 ih5 hc5 _ hcur2 hdom2 h4 (le_of_not_ge h5)
    (le_of_not_ge h1) (le_of_not_ge h2))
  · exact hp3 y (runSub false true true true t5 ih5 hc5 _ hcur3 hdom3 h5 (le_of_not_ge h4)
    (le_of_not_ge h2) (le_of_not_ge h1))
  · exact
      runSub true true true true t6 ih6 hc6 y hy hdom (le_of_not_ge h1) (le_of_not_ge h2)
        (le_of_not_ge h4) (le_of_not_ge h5)

private theorem gamma3fTree_z2_sound (lmY1 : Bool) (cSubDih cC : OxI.QR)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (hsymG : SymInvariant symGrp (Gamma3fGoal lmY1 cSubDih cC cgs ords))
    (mode : Z2SplitMode)
    (t00 t01 t11 : RestTree)
    (ih00 : Gamma3fTreeSoundOn lmY1 cSubDih cC cgs ords symGrp root t00)
    (ih01 : Gamma3fTreeSoundOn lmY1 cSubDih cC cgs ords symGrp root t01)
    (ih11 : Gamma3fTreeSoundOn lmY1 cSubDih cC cgs ords symGrp root t11)
    : Gamma3fTreeSoundOn lmY1 cSubDih cC cgs ords symGrp root (.z2Split mode t00 t01 t11) := by
  let Goal := Gamma3fGoal lmY1 cSubDih cC cgs ords
  have hdomInv := restCornerDom_symInv_all symGrp
  intro cur hsub hbdom' hc y hy hdom
  simp only [checkGamma3fTree, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hallow, hv⟩, hpsym⟩, hc00⟩, hc01⟩, hc11⟩ := hc
  have hp_goal : ∀ z, Goal (permAct mode.perm z) → Goal z := by
    cases symGrp <;> cases mode <;> simp [Z2SplitMode.allowedIn] at hallow <;>
      simp only [SymInvariant, Z2SplitMode.perm] at hsymG ⊢ <;>
      first | exact hsymG | exact hsymG.1 | exact hsymG.2.1 | exact hsymG.2.2
  have hp_dom : ∀ z, RestCornerDom (permAct mode.perm z) → RestCornerDom z := by
    cases symGrp <;> cases mode <;> simp [Z2SplitMode.allowedIn] at hallow <;>
      simp only [SymInvariant, Z2SplitMode.perm] at hdomInv ⊢ <;>
      first | exact hdomInv | exact hdomInv.1 | exact hdomInv.2.1 | exact hdomInv.2.2
  have hperm_invol (z : Fin 6 → ℝ) : permAct mode.perm (permAct mode.perm z) = z := by
    funext i
    cases mode <;> (fin_cases i <;> rfl)
  have hperm_a : mode.perm mode.pair.1 = mode.pair.2 := by cases mode <;> rfl
  have hperm_b : mode.perm mode.pair.2 = mode.pair.1 := by cases mode <;> rfl
  set ia := mode.pair.1; set ib := mode.pair.2
  set mR : ℝ := (OxCompact.qrToQ (qrMidRed (cur.lo ia) (cur.hi ia)) : ℝ)
  have runPair : ∀ (hiA hiB : Bool) (t' : RestTree)
      (ih : ∀ cur', (∀ z, (tBox cur').mem z → (tBox root).mem z) → (cgs ≠ [] → RestBoxDom cur')
        →
        checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp cur' t' = true → ∀ z, (tBox cur').mem z
          → (cgs ≠ [] → RestCornerDom z) → Goal z)
      (hc' : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp (boxSplitPair cur ia ib hiA hiB)
        t' = true)
      (z : Fin 6 → ℝ), (tBox cur).mem z → (cgs ≠ [] → RestCornerDom z) →
      (if hiA then mR ≤ z ia else z ia ≤ mR) → (if hiB then mR ≤ z ib else z ib ≤ mR) → Goal z
        := by
    intro hiA hiB t' ih hc' z hz_c hz_d hza hzb
    obtain ⟨hsub', hlo'⟩ := boxSplitPair_sub_g3 hv mode hpsym hiA hiB
    exact ih _ (fun w hw => hsub w (hsub' w hw)) (fun hne => restBoxDom_mono_g3 (hbdom' hne)
      hlo') hc' z (fun i => by
      unfold boxSplitPair tBox; dsimp only
      by_cases h1 : i = ia
      · subst h1; dsimp only [ia, ib] at hza ⊢; simp only [beq_self_eq_true, ↓reduceIte, halfLo,
        halfHi]
        cases hiA <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact ⟨(hz_c
          mode.pair.1).1, by simpa using hza⟩; exact ⟨by simpa using hza, (hz_c mode.pair.1).2⟩]
      · dsimp only [ia, ib] at h1 hzb ⊢
        simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : i = mode.pair.2
        · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfLo, halfHi]
          cases hiB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact ⟨(hz_c
            mode.pair.2).1, by simpa using hzb⟩; exact ⟨by simpa using hzb, (hz_c
            mode.pair.2).2⟩]
        · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact hz_c i)
          hz_d
  by_cases ha : y ia ≤ mR <;> by_cases hb : y ib ≤ mR
  · exact runPair false false t00 ih00 hc00 y hy hdom ha hb
  · exact runPair false true t01 ih01 hc01 y hy hdom ha (le_of_not_ge hb)
  · have hcur_p := boxPermSymB_mem_g3 hpsym hy
    have hdom_p (hne : cgs ≠ []) : RestCornerDom (permAct mode.perm y) := by
      apply hp_dom
      rw [hperm_invol]
      exact hdom hne
    exact hp_goal y (runPair false true t01 ih01 hc01 _ hcur_p hdom_p
      (by unfold permAct; rw [hperm_a]; exact hb)
      (by unfold permAct; rw [hperm_b]; exact le_of_not_ge ha))
  · exact runPair true true t11 ih11 hc11 y hy hdom (le_of_not_ge ha) (le_of_not_ge hb)

/-- Drop-in 3-var analytic `gamma3f` tree soundness (exact same signature as
`gamma3f_tree_sound_flat56`!). -/
theorem gamma3f_tree_sound_g3analytic (lmY1 : Bool) (cSubDih cC : OxI.QR)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree)
    (hchk : checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp root tree = true)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 5)
    (hdel3 : ∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
      0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hsymG : SymInvariant symGrp (RestTreeGoal [gamma3fTarget lmY1 (OxCompact.qrToQ cSubDih : ℝ)
      (OxCompact.qrToQ cC : ℝ)] cgs ords)) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) →
      RestTreeGoal [gamma3fTarget lmY1 (OxCompact.qrToQ cSubDih : ℝ) (OxCompact.qrToQ cC : ℝ)] cgs
        ords x := by
  let Goal := RestTreeGoal [gamma3fTarget lmY1 (OxCompact.qrToQ cSubDih : ℝ) (OxCompact.qrToQ cC :
    ℝ)] cgs ords
  let _ := hdel3
  have hact_or : ∀ x, RestTreeActive cgs ords x ∨ Goal x := fun x => by
    by_cases hcg : ∃ cg ∈ cgs, cornerGuardProp cg x
    · exact Or.inr (Or.inr (Or.inl hcg))
    · by_cases hord : ∃ p ∈ ords, x p.1 < x p.2
      · exact Or.inr (Or.inr (Or.inr hord))
      · left; exact ⟨fun cg hc h => hcg ⟨cg, hc, h⟩, fun p hp h => hord ⟨p, hp, h⟩⟩
  have hleaf : ∀ (cur : CBox6) (leaf : RestTree), (∀ y, (tBox cur).mem y → (tBox root).mem y) →
      checkGamma3fLeaf lmY1 cSubDih cC cur leaf = true → ∀ y, (tBox cur).mem y → RestTreeActive cgs
        ords y →
        0 < gamma3fTarget lmY1 (OxCompact.qrToQ cSubDih : ℝ) (OxCompact.qrToQ cC : ℝ) y := by
    intro cur leaf hsub hc y hy _
    cases leaf with
    | k2t _ sqrts =>
      unfold checkGamma3fLeaf at hc
      cases hv : boxValidB cur.lo cur.hi with
      | false => simp [hv] at hc
      | true =>
        rw [hv] at hc
        dsimp only at hc
        cases hr : evalGamma3fAJ lmY1 cSubDih cC sqrts (mkSBox56 cur) with
        | none => simp [hr] at hc
        | some r =>
          rw [hr] at hc
          exact sSlackOk56_pos (mkSBox56_ok hv)
            (evalGamma3fAJ_encl hv lmY1 cSubDih cC sqrts (fun z hz => hpos z (hsub z hz)) hr)
            hc y hy
    | quad _ sqrts =>
      unfold checkGamma3fLeaf at hc
      cases hv : boxValidB cur.lo cur.hi with
      | false => simp [hv] at hc
      | true =>
        rw [hv] at hc
        dsimp only at hc
        cases hr : evalGamma3fAJ lmY1 cSubDih cC sqrts (mkSBox56 cur) with
        | none => simp [hr] at hc
        | some r =>
          rw [hr] at hc
          exact sCheckQuadCert56_pos hv
            (evalGamma3fAJ_encl hv lmY1 cSubDih cC sqrts (fun z hz => hpos z (hsub z hz)) hr)
            hc y hy
    | dualChol _ sqrts lam =>
      unfold checkGamma3fLeaf at hc
      cases hv : boxValidB cur.lo cur.hi with
      | false => simp [hv] at hc
      | true =>
        rw [hv] at hc
        dsimp only at hc
        cases hr : evalGamma3fAJ lmY1 cSubDih cC sqrts (mkSBox56 cur) with
        | none => simp [hr] at hc
        | some r =>
          rw [hr] at hc
          exact sCheckDualChol56_pos hv
            (evalGamma3fAJ_encl hv lmY1 cSubDih cC sqrts (fun z hz => hpos z (hsub z hz)) hr)
            lam hc y hy
    | _ => simp [checkGamma3fLeaf] at hc
  have go : ∀ (t : RestTree) (cur : CBox6),
      (∀ y, (tBox cur).mem y → (tBox root).mem y) → (cgs ≠ [] → RestBoxDom cur) →
      checkGamma3fTree lmY1 cSubDih cC cgs ords symGrp cur t = true →
      ∀ y, (tBox cur).mem y → (cgs ≠ [] → RestCornerDom y) → Goal y := by
    intro t; induction t with
    | k2t _ _ => intro cur hsub _ hc y hy _; exact (hact_or y).elim (fun ha => Or.inl ⟨_,
      List.mem_singleton.mpr rfl, hleaf cur _ hsub hc y hy ha⟩) id
    | quad _ _ => intro cur hsub _ hc y hy _; exact (hact_or y).elim (fun ha => Or.inl ⟨_,
      List.mem_singleton.mpr rfl, hleaf cur _ hsub hc y hy ha⟩) id
    | dualChol _ _ _ => intro cur hsub _ hc y hy _; exact (hact_or y).elim (fun ha => Or.inl ⟨_,
      List.mem_singleton.mpr rfl, hleaf cur _ hsub hc y hy ha⟩) id
    | corner cg =>
      intro cur _ hbdom' hc y hy hdom
      simp only [checkGamma3fTree, Bool.and_eq_true] at hc
      obtain ⟨cg', hcg'_m, hcg'_eq⟩ := List.any_eq_true.mp hc.1.1
      have : cg' = cg := by simpa using hcg'_eq
      subst this
      have hne : cgs ≠ [] := by intro h; rw [h] at hcg'_m; cases hcg'_m
      exact Or.inr (Or.inl ⟨cg', hcg'_m, checkCornerGuardB_sound cg' cur y (hdom hne) (hbdom' hne)
        hy hc.2⟩)
    | ord a b =>
      intro cur _ _ hc y hy _
      simp only [checkGamma3fTree, Bool.and_eq_true] at hc
      obtain ⟨p, hp_m, hp_eq⟩ := List.any_eq_true.mp hc.1
      rw [Bool.and_eq_true] at hp_eq
      have hlt := checkOrdGuardB_sound a b cur y hy hc.2
      rw [← (by simpa using hp_eq.1 : p.1 = a), ← (by simpa using hp_eq.2 : p.2 = b)] at hlt
      exact Or.inr (Or.inr ⟨p, hp_m, hlt⟩)
    | bisect dim cut l r ihl ihr =>
      intro cur hsub hbdom' hc y hy hdom
      simp only [checkGamma3fTree, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hlo_c, hc_hi⟩, hcL⟩, hcR⟩ := hc
      have hlo_cR : (OxCompact.qrToQ (cur.lo dim) : ℝ) ≤ (OxCompact.qrToQ cut : ℝ) := by
        exact_mod_cast (OxCompact.qrVal_le _ _).mp hlo_c
      have hc_hiR : (OxCompact.qrToQ cut : ℝ) ≤ (OxCompact.qrToQ (cur.hi dim) : ℝ) := by
        exact_mod_cast (OxCompact.qrVal_le _ _).mp hc_hi
      by_cases hle : y dim ≤ (OxCompact.qrToQ cut : ℝ)
      · exact ihl _ (fun z hz => hsub z fun i => by
          have hzi := hz i; dsimp only [boxSplitLeft, tBox] at hzi ⊢
          by_cases h : i = dim
          · subst h; simp only [↓reduceIte] at hzi; exact ⟨hzi.1, le_trans hzi.2 hc_hiR⟩
          · simp only [h, ↓reduceIte] at hzi; exact hzi)
          (fun hne => restBoxDom_mono_g3 (hbdom' hne) (fun i => by simp [boxSplitLeft])) hcL y
          (fun i => by
            unfold boxSplitLeft tBox; by_cases h : i = dim
            · subst h; simp only [↓reduceIte]; exact ⟨(hy i).1, hle⟩
            · simp only [h, ↓reduceIte]; exact hy i) hdom
      · exact ihr _ (fun z hz => hsub z fun i => by
          have hzi := hz i; dsimp only [boxSplitRight, tBox] at hzi ⊢
          by_cases h : i = dim
          · subst h; simp only [↓reduceIte] at hzi; exact ⟨le_trans hlo_cR hzi.1, hzi.2⟩
          · simp only [h, ↓reduceIte] at hzi; exact hzi)
          (fun hne => restBoxDom_mono_g3 (hbdom' hne) (fun i => by
            unfold boxSplitRight; dsimp only; by_cases h : i = dim
            · subst h; simp only [↓reduceIte]; exact hlo_cR
            · simp only [h, ↓reduceIte]; exact le_rfl)) hcR y
          (fun i => by
            unfold boxSplitRight tBox; by_cases h : i = dim
            · subst h; simp only [↓reduceIte]; exact ⟨le_of_not_ge hle, (hy i).2⟩
            · simp only [h, ↓reduceIte]; exact hy i) hdom
    | v4Split t0 t1 t2 t3 t4 t5 t6 ih0 ih1 ih2 ih3 ih4 ih5 ih6 =>
      exact gamma3fTree_v4_sound lmY1 cSubDih cC cgs ords symGrp root hsymG
        t0 t1 t2 t3 t4 t5 t6 ih0 ih1 ih2 ih3 ih4 ih5 ih6
    | z2Split mode t00 t01 t11 ih00 ih01 ih11 =>
      exact gamma3fTree_z2_sound lmY1 cSubDih cC cgs ords symGrp root hsymG
        mode t00 t01 t11 ih00 ih01 ih11
    | _ => intro _ _ _ hc; simp [checkGamma3fTree] at hc
  exact go tree root (fun _ h => h) hbdom hchk

end Kepler.Nli.Engines.RestCompact
