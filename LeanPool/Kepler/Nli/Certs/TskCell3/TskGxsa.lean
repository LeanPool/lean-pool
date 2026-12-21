/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

public import LeanPool.Kepler.Nli.Engines.OxCompact.CoreSound

/-!
# Tsk Gxsa

Kepler.Nli.TskCell3.TskGxsa — Self-contained True-Standard-Three closure of `bank_TSKAJXYGXSA`
(`nliTskGXSA`), retiring legacy `NliBanks15`, `NliBanks16`, `NliBanks10`, and `Gamma4ValCornerKit`.

Analytic 0-leaf proof:
- `deltaX ∈ [0, 29.52807424]` on `[7.84, 8] × [4, 4.0401]² × [7.84, 8] × [4, 4.0401]²`
- 4 `solEuler` slots `≤ 1 / 26.799`, 4 `ldih` slots `≥ 0.05622`
- `2*mm1/π` and `8*mm2/π` bracketed directly from `OxCompact.CoreSound.{mem_q4Mm1Pi, mem_qGchi1}`
- `1/12 - (2*mm1/π)*(4/26.799) + (8*mm2/π)*(4*0.05622) ≥ +1.717e-3 > 0`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.TskCell3

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (gchi1R p4Mm1Pi pGchi1 pqiMem pqiMem_p4Mm1Pi pqiMem_pGchi1)


/-! ## 1. Elementary `matan` & Constant Brackets -/

private theorem gx_nonneg_of_deriv {f : ℝ → ℝ}
    (hC : Continuous f) (hD : Differentiable ℝ f) (h0 : f 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv f x) : ∀ s : ℝ, 0 ≤ s → 0 ≤ f s := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hC.continuousOn hD.differentiableOn
      (fun x hx => hd x (le_of_lt (by simpa [interior_Ici, Set.mem_Ioi] using hx)))
  intro s hs
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  rwa [h0] at h

private theorem gx_matan_le_one {t : ℝ} (ht : 0 ≤ t) : matan t ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · unfold matan; rw [ite_eq_left rfl]
  · have hs : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr ht'
    unfold matan; rw [ite_eq_right (ne_of_gt ht'), ite_eq_left ht', div_le_one hs]
    have h := gx_nonneg_of_deriv (f := fun x : ℝ => x - Real.arctan x)
      (continuous_id.sub Real.continuous_arctan)
      (differentiable_id.sub Real.differentiable_arctan) (by simp)
      (fun x _ => by
        have hd : HasDerivAt (fun y : ℝ => y - Real.arctan y) (1 - 1 / (1 + x ^ 2)) x :=
          (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
        rw [hd.deriv]
        have : 1 - 1 / (1 + x ^ 2) = x ^ 2 / (1 + x ^ 2) := by field_simp; ring
        rw [this]; positivity) (Real.sqrt t) hs.le
    linarith

private theorem gx_matan_ge {t : ℝ} (ht : 0 ≤ t) : 1 - t / 3 ≤ matan t := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · unfold matan; rw [ite_eq_left rfl]; norm_num
  · have hs : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr ht'
    have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
    unfold matan; rw [ite_eq_right (ne_of_gt ht'), ite_eq_left ht', le_div_iff₀ hs]
    have h := gx_nonneg_of_deriv (f := fun x : ℝ => Real.arctan x - x + x ^ 3 / 3)
      ((Real.continuous_arctan.sub continuous_id).add (continuous_pow 3 |>.div_const 3))
      ((Real.differentiable_arctan.sub differentiable_id).add (differentiable_pow 3 |>.div_const 3))
      (by simp) (fun x _ => by
        have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
          simpa [pow_succ] using (hasDerivAt_pow 3 x).div_const 3
        have hd : HasDerivAt (fun y : ℝ => Real.arctan y - y + y ^ 3 / 3) (1 / (1 + x ^ 2) - 1 + x ^
          2) x :=
          ((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).add h3
        rw [hd.deriv]
        have : 1 / (1 + x ^ 2) - 1 + x ^ 2 = x ^ 4 / (1 + x ^ 2) := by field_simp; ring
        rw [this]; positivity) (Real.sqrt t) hs.le
    have hcube : Real.sqrt t ^ 3 = Real.sqrt t * t := by
      calc Real.sqrt t ^ 3 = Real.sqrt t * Real.sqrt t ^ 2 := by ring
        _ = Real.sqrt t * t := by rw [hs2]
    nlinarith [h, hcube]

private theorem gx_AB_bounds :
    (0.6443106 : ℝ) ≤ 2 * mm1 / Real.pi ∧ 2 * mm1 / Real.pi ≤ 0.64431072 ∧
    (0.06471749 : ℝ) ≤ 8 * mm2 / Real.pi := by
  have hm1 := pqiMem_p4Mm1Pi
  have hm2 := pqiMem_pGchi1
  unfold pqiMem p4Mm1Pi OxI.pS at hm1
  unfold pqiMem pGchi1 OxI.pS at hm2
  dsimp only at hm1 hm2
  norm_num at hm1 hm2
  have hrel : 8 * mm2 / Real.pi = (13 / 25 : ℝ) * gchi1R := by unfold gchi1R; ring
  have hhalf : 2 * mm1 / Real.pi = (4 * mm1 / Real.pi) / 2 := by ring
  rw [hrel, hhalf]
  refine ⟨by linarith [hm1.1], by linarith [hm1.2], by linarith [hm2.1]⟩

/-! ## 2. `deltaX` Six-Axis Monotonicity & Box Bounds -/

private theorem gx_mul_ge_neg {a b w : ℝ} (ha : a ≤ w) (ha' : -w ≤ a)
    (hb : b ≤ w) (hb' : -w ≤ b) : -(w ^ 2) ≤ a * b := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ w + a) (by linarith : (0 : ℝ) ≤ w + b),
    mul_nonneg (by linarith : (0 : ℝ) ≤ w - a) (by linarith : (0 : ℝ) ≤ w - b), sq_nonneg w]

private theorem gx_mulm {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (h3 : 0 ≤ a) (h4 : 0 ≤ c) :
    a * c ≤ b * d := mul_le_mul h1 h2 h4 (le_trans h3 h1)

private theorem gx_walk_x1 {x1 x2 x3 x4 x5 x6 c : ℝ}
    (hlo : (7.84 : ℝ) ≤ x1) (hhi : x1 ≤ c) (_hc : c ≤ 8)
    (h2 : 4 ≤ x2) (h2' : x2 ≤ 4.0401) (h3 : 4 ≤ x3) (h3' : x3 ≤ 4.0401)
    (h4 : (7.84 : ℝ) ≤ x4) (_h4' : x4 ≤ 8) (h5 : 4 ≤ x5) (h5' : x5 ≤ 4.0401)
    (h6 : 4 ≤ x6) (h6' : x6 ≤ 4.0401) :
    deltaX c x2 x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hid : deltaX x1 x2 x3 x4 x5 x6 - deltaX c x2 x3 x4 x5 x6 =
      -(x1 - c) * (x4 * (x1 - x2 - x3 + x4 - x5 - x6 + c) + (x2 - x3) * (x6 - x5)) := by
    unfold deltaX; ring
  have hP : (-(0.01 : ℝ)) ≤ (x2 - x3) * (x6 - x5) := by
    have h := gx_mul_ge_neg (a := x2 - x3) (b := x6 - x5) (w := 0.1) (by linarith) (by linarith) (by
      linarith) (by linarith)
    norm_num at h ⊢; linarith
  have hS : (0 : ℝ) ≤ x4 * (x1 - x2 - x3 + x4 - x5 - x6 + c) + (x2 - x3) * (x6 - x5) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x4) (by linarith : (0 : ℝ) ≤ x1 - x2 - x3 + x4 -
      x5 - x6 + c), hP]
  nlinarith [hid, mul_nonneg (by linarith : (0 : ℝ) ≤ -(x1 - c)) hS]

private theorem gx_walk_x4 {x1 x2 x3 x4 x5 x6 c : ℝ}
    (h1 : (7.84 : ℝ) ≤ x1) (_h1' : x1 ≤ 8)
    (h2 : 4 ≤ x2) (h2' : x2 ≤ 4.0401) (h3 : 4 ≤ x3) (h3' : x3 ≤ 4.0401)
    (hlo : (7.84 : ℝ) ≤ x4) (hhi : x4 ≤ c) (_hc : c ≤ 8)
    (h5 : 4 ≤ x5) (h5' : x5 ≤ 4.0401) (h6 : 4 ≤ x6) (h6' : x6 ≤ 4.0401) :
    deltaX x1 x2 x3 c x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hid : deltaX x1 x2 x3 x4 x5 x6 - deltaX x1 x2 x3 c x5 x6 =
      -(x4 - c) * (x1 * (x1 - x2 - x3 + x4 - x5 - x6 + c) + (x2 - x6) * (x3 - x5)) := by
    unfold deltaX; ring
  have hP : (-(0.01 : ℝ)) ≤ (x2 - x6) * (x3 - x5) := by
    have h := gx_mul_ge_neg (a := x2 - x6) (b := x3 - x5) (w := 0.1) (by linarith) (by linarith) (by
      linarith) (by linarith)
    norm_num at h ⊢; linarith
  have hS : (0 : ℝ) ≤ x1 * (x1 - x2 - x3 + x4 - x5 - x6 + c) + (x2 - x6) * (x3 - x5) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x1) (by linarith : (0 : ℝ) ≤ x1 - x2 - x3 + x4 -
      x5 - x6 + c), hP]
  nlinarith [hid, mul_nonneg (by linarith : (0 : ℝ) ≤ -(x4 - c)) hS]

private theorem gx_walk_x2 {x1 x2 x3 x4 x5 x6 c : ℝ}
    (h1 : (7.84 : ℝ) ≤ x1) (_h1' : x1 ≤ 8) (_hlo : 4 ≤ c) (hhi : c ≤ x2) (h2' : x2 ≤ 4.0401)
    (h3 : 4 ≤ x3) (h3' : x3 ≤ 4.0401) (h4 : (7.84 : ℝ) ≤ x4) (_h4' : x4 ≤ 8)
    (h5 : 4 ≤ x5) (h5' : x5 ≤ 4.0401) (h6 : 4 ≤ x6) (h6' : x6 ≤ 4.0401) :
    deltaX x1 c x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hid : deltaX x1 x2 x3 x4 x5 x6 - deltaX x1 c x3 x4 x5 x6 =
      (x2 - c) * (x5 * (x1 - x2 + x3 + x4 - x5 + x6 - c) + (x1 - x3) * (x4 - x6)) := by
    unfold deltaX; ring
  have hS : (0 : ℝ) ≤ x5 * (x1 - x2 + x3 + x4 - x5 + x6 - c) + (x1 - x3) * (x4 - x6) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x5) (by linarith : (0 : ℝ) ≤ x1 - x2 + x3 + x4 -
      x5 + x6 - c),
      mul_nonneg (by linarith : (0 : ℝ) ≤ x1 - x3) (by linarith : (0 : ℝ) ≤ x4 - x6)]
  nlinarith [hid, mul_nonneg (by linarith : (0 : ℝ) ≤ x2 - c) hS]

private theorem gx_walk_x3 {x1 x2 x3 x4 x5 x6 c : ℝ}
    (h1 : (7.84 : ℝ) ≤ x1) (_h1' : x1 ≤ 8) (h2 : 4 ≤ x2) (h2' : x2 ≤ 4.0401)
    (_hlo : 4 ≤ c) (hhi : c ≤ x3) (h3' : x3 ≤ 4.0401) (h4 : (7.84 : ℝ) ≤ x4) (_h4' : x4 ≤ 8)
    (h5 : 4 ≤ x5) (h5' : x5 ≤ 4.0401) (h6 : 4 ≤ x6) (h6' : x6 ≤ 4.0401) :
    deltaX x1 x2 c x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hid : deltaX x1 x2 x3 x4 x5 x6 - deltaX x1 x2 c x4 x5 x6 =
      (x3 - c) * (x6 * (x1 + x2 - x3 + x4 + x5 - x6 - c) + (x1 - x2) * (x4 - x5)) := by
    unfold deltaX; ring
  have hS : (0 : ℝ) ≤ x6 * (x1 + x2 - x3 + x4 + x5 - x6 - c) + (x1 - x2) * (x4 - x5) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x6) (by linarith : (0 : ℝ) ≤ x1 + x2 - x3 + x4 +
      x5 - x6 - c),
      mul_nonneg (by linarith : (0 : ℝ) ≤ x1 - x2) (by linarith : (0 : ℝ) ≤ x4 - x5)]
  nlinarith [hid, mul_nonneg (by linarith : (0 : ℝ) ≤ x3 - c) hS]

private theorem gx_walk_x5 {x1 x2 x3 x4 x5 x6 c : ℝ}
    (h1 : (7.84 : ℝ) ≤ x1) (_h1' : x1 ≤ 8) (h2 : 4 ≤ x2) (h2' : x2 ≤ 4.0401)
    (h3 : 4 ≤ x3) (h3' : x3 ≤ 4.0401) (h4 : (7.84 : ℝ) ≤ x4) (_h4' : x4 ≤ 8)
    (_hlo : 4 ≤ c) (hhi : c ≤ x5) (h5' : x5 ≤ 4.0401) (h6 : 4 ≤ x6) (h6' : x6 ≤ 4.0401) :
    deltaX x1 x2 x3 x4 c x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hid : deltaX x1 x2 x3 x4 x5 x6 - deltaX x1 x2 x3 x4 c x6 =
      (x5 - c) * (x2 * (x1 - x2 + x3 + x4 - x5 + x6 - c) + (x1 - x6) * (x4 - x3)) := by
    unfold deltaX; ring
  have hS : (0 : ℝ) ≤ x2 * (x1 - x2 + x3 + x4 - x5 + x6 - c) + (x1 - x6) * (x4 - x3) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x2) (by linarith : (0 : ℝ) ≤ x1 - x2 + x3 + x4 -
      x5 + x6 - c),
      mul_nonneg (by linarith : (0 : ℝ) ≤ x1 - x6) (by linarith : (0 : ℝ) ≤ x4 - x3)]
  nlinarith [hid, mul_nonneg (by linarith : (0 : ℝ) ≤ x5 - c) hS]

private theorem gx_walk_x6 {x1 x2 x3 x4 x5 x6 c : ℝ}
    (h1 : (7.84 : ℝ) ≤ x1) (_h1' : x1 ≤ 8) (h2 : 4 ≤ x2) (h2' : x2 ≤ 4.0401)
    (h3 : 4 ≤ x3) (h3' : x3 ≤ 4.0401) (h4 : (7.84 : ℝ) ≤ x4) (_h4' : x4 ≤ 8)
    (h5 : 4 ≤ x5) (h5' : x5 ≤ 4.0401) (_hlo : 4 ≤ c) (hhi : c ≤ x6) (h6' : x6 ≤ 4.0401) :
    deltaX x1 x2 x3 x4 x5 c ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hid : deltaX x1 x2 x3 x4 x5 x6 - deltaX x1 x2 x3 x4 x5 c =
      (x6 - c) * (x3 * (x1 + x2 - x3 + x4 + x5 - x6 - c) + (x4 - x2) * (x1 - x5)) := by
    unfold deltaX; ring
  have hS : (0 : ℝ) ≤ x3 * (x1 + x2 - x3 + x4 + x5 - x6 - c) + (x4 - x2) * (x1 - x5) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x3) (by linarith : (0 : ℝ) ≤ x1 + x2 - x3 + x4 +
      x5 - x6 - c),
      mul_nonneg (by linarith : (0 : ℝ) ≤ x4 - x2) (by linarith : (0 : ℝ) ≤ x1 - x5)]
  nlinarith [hid, mul_nonneg (by linarith : (0 : ℝ) ≤ x6 - c) hS]

private theorem gx_deltaX_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : (7.84 : ℝ) ≤ x1) (h1' : x1 ≤ 8) (h2 : 4 ≤ x2) (h2' : x2 ≤ 4.0401)
    (h3 : 4 ≤ x3) (h3' : x3 ≤ 4.0401) (h4 : (7.84 : ℝ) ≤ x4) (h4' : x4 ≤ 8)
    (h5 : 4 ≤ x5) (h5' : x5 ≤ 4.0401) (h6 : 4 ≤ x6) (h6' : x6 ≤ 4.0401) :
    (0 : ℝ) ≤ deltaX x1 x2 x3 x4 x5 x6 ∧ deltaX x1 x2 x3 x4 x5 x6 ≤ 29.52807424 := by
  constructor
  · calc (0 : ℝ) = deltaX 8 4 4 8 4 4 := by norm_num [deltaX]
      _ ≤ deltaX 8 4 4 8 4 x6 := gx_walk_x6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) h6 h6'
      _ ≤ deltaX 8 4 4 8 x5 x6 := gx_walk_x5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5 h5' h6 h6'
      _ ≤ deltaX 8 4 x3 8 x5 x6 := gx_walk_x3 (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) h3 h3' (by norm_num) (by norm_num) h5 h5' h6 h6'
      _ ≤ deltaX 8 x2 x3 8 x5 x6 := gx_walk_x2 (by norm_num) (by norm_num) (by norm_num) h2 h2' h3
        h3' (by norm_num) (by norm_num) h5 h5' h6 h6'
      _ ≤ deltaX 8 x2 x3 x4 x5 x6 := gx_walk_x4 (by norm_num) (by norm_num) h2 h2' h3 h3' h4 h4' (by
        norm_num) h5 h5' h6 h6'
      _ ≤ deltaX x1 x2 x3 x4 x5 x6 := gx_walk_x1 h1 h1' (by norm_num) h2 h2' h3 h3' h4 h4' h5 h5' h6
        h6'
  · calc deltaX x1 x2 x3 x4 x5 x6
        ≤ deltaX 7.84 x2 x3 x4 x5 x6 := gx_walk_x1 (by norm_num) h1 h1' h2 h2' h3 h3' h4 h4' h5 h5'
          h6 h6'
      _ ≤ deltaX 7.84 x2 x3 7.84 x5 x6 := gx_walk_x4 (by norm_num) (by norm_num) h2 h2' h3 h3' (by
        norm_num) h4 h4' h5 h5' h6 h6'
      _ ≤ deltaX 7.84 4.0401 x3 7.84 x5 x6 := gx_walk_x2 (by norm_num) (by norm_num) h2 h2' (by
        norm_num) h3 h3' (by norm_num) (by norm_num) h5 h5' h6 h6'
      _ ≤ deltaX 7.84 4.0401 4.0401 7.84 x5 x6 := gx_walk_x3 (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) h3 h3' (by norm_num) (by norm_num) (by norm_num) h5 h5' h6 h6'
      _ ≤ deltaX 7.84 4.0401 4.0401 7.84 4.0401 x6 := gx_walk_x5 (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5 h5' (by
        norm_num) h6 h6'
      _ ≤ deltaX 7.84 4.0401 4.0401 7.84 4.0401 4.0401 := gx_walk_x6 (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) h6 h6' (by norm_num)
      _ = 29.52807424 := by norm_num [deltaX]

/-! ## 3. `solEuler` & `ldih` Slot Bounds and Assembly -/

private theorem gx_sqrt_ge {x c : ℝ} (hx : c ^ 2 ≤ x) (hc : 0 ≤ c) : c ≤ Real.sqrt x := by
  have h := Real.sqrt_le_sqrt hx; rwa [Real.sqrt_sq hc] at h

private theorem gx_two_mul_le {s t : ℝ} (hs : 2 ≤ s) (ht : (7.7999 : ℝ) ≤ t) :
    (7.7999 : ℝ) ≤ s * t / 2 := by
  have h := mul_le_mul hs ht (by norm_num) (by linarith : (0 : ℝ) ≤ s); linarith

private theorem gx_sol_le {x1 x2 x3 x4 x5 x6 : ℝ}
    (ha : (26.799 : ℝ) ≤ Real.sqrt (x1 * x2 * x3) + Real.sqrt x1 * (x2 + x3 - x4) / 2 +
      Real.sqrt x2 * (x1 + x3 - x5) / 2 + Real.sqrt x3 * (x1 + x2 - x6) / 2)
    (hΔ : 0 ≤ deltaX x1 x2 x3 x4 x5 x6) :
    solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6 ≤ 1 / 26.799 := by
  set A := Real.sqrt (x1 * x2 * x3) + Real.sqrt x1 * (x2 + x3 - x4) / 2 +
    Real.sqrt x2 * (x1 + x3 - x5) / 2 + Real.sqrt x3 * (x1 + x2 - x6) / 2
  have ha0 : 0 < A := lt_of_lt_of_le (by norm_num) ha
  have hm := gx_matan_le_one (div_nonneg hΔ (by positivity : (0 : ℝ) ≤ 4 * A ^ 2))
  have h1 : solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6 ≤ 1 / A := by
    unfold solEulerXDivSqrtdelta
    exact div_le_div_of_nonneg_right hm ha0.le
  exact le_trans h1 (one_div_le_one_div_of_le (by norm_num) ha)

private theorem gx_eulerA_sym {a b c d e f : ℝ}
    (ha : (7.84 : ℝ) ≤ a) (hb : 4 ≤ b) (hc : 4 ≤ c)
    (hd : d ≤ 8) (he : e ≤ 4.0401) (hf : f ≤ 4.0401) :
    (26.799 : ℝ) ≤ Real.sqrt (a * b * c) + Real.sqrt a * (b + c - d) / 2 +
      Real.sqrt b * (a + c - e) / 2 + Real.sqrt c * (a + b - f) / 2 := by
  have hsb : (2 : ℝ) ≤ Real.sqrt b := gx_sqrt_ge (by linarith) (by norm_num)
  have hsc : (2 : ℝ) ≤ Real.sqrt c := gx_sqrt_ge (by linarith) (by norm_num)
  have hbc : (16 : ℝ) ≤ b * c := by linarith [gx_mulm hb hc (by norm_num) (by norm_num)]
  have ht1 : (11.2 : ℝ) ≤ Real.sqrt (a * b * c) := gx_sqrt_ge (by nlinarith) (by norm_num)
  have ht2 : (0 : ℝ) ≤ Real.sqrt a * (b + c - d) / 2 :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg a) (by linarith)) (by norm_num)
  have ht3 : (7.7999 : ℝ) ≤ Real.sqrt b * (a + c - e) / 2 := gx_two_mul_le hsb (by linarith)
  have ht4 : (7.7999 : ℝ) ≤ Real.sqrt c * (a + b - f) / 2 := gx_two_mul_le hsc (by linarith)
  linarith

private theorem gx_d4_bounds {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 4 ≤ y1) (h1' : y1 ≤ 4.0401) (h4 : 4 ≤ y4) (h4' : y4 ≤ 4.0401)
    (hpair : ((4 ≤ y2 ∧ y2 ≤ 4.0401 ∧ 4 ≤ y5 ∧ y5 ≤ 4.0401 ∧ 7.84 ≤ y3 ∧ y3 ≤ 8 ∧ 7.84 ≤ y6 ∧ y6 ≤
      8) ∨
              (7.84 ≤ y2 ∧ y2 ≤ 8 ∧ 7.84 ≤ y5 ∧ y5 ≤ 8 ∧ 4 ≤ y3 ∧ y3 ≤ 4.0401 ∧ 4 ≤ y6 ∧ y6 ≤
                4.0401))) :
    (58.9 : ℝ) ≤ deltaX4 y1 y2 y3 y4 y5 y6 ∧ deltaX4 y1 y2 y3 y4 y5 y6 ≤ 66.57 := by
  rcases hpair with ⟨h2, h2', h5, h5', h3, h3', h6, h6'⟩ | ⟨h2, h2', h5, h5', h3, h3', h6, h6'⟩ <;>
    (have hw := gx_mulm h1 (show (15.5998 : ℝ) ≤ -y1 + y2 + y3 - y4 + y5 + y6 by linarith) (by
      norm_num) (by norm_num)
     have hw' := gx_mulm h1' (show -y1 + y2 + y3 - y4 + y5 + y6 ≤ 16.0802 by linarith) (by linarith)
       (by linarith)
     have m1 := gx_mulm h2 h3 (by linarith) (by linarith)
     have m1' := gx_mulm h2' h3' (by linarith) (by linarith)
     have m2 := gx_mulm h1 h4 (by norm_num) (by norm_num)
     have m2' := gx_mulm h1' h4' (by linarith) (by linarith)
     have m3 := gx_mulm h2 h5 (by linarith) (by linarith)
     have m3' := gx_mulm h2' h5' (by linarith) (by linarith)
     have m4 := gx_mulm h3 h6 (by linarith) (by linarith)
     have m4' := gx_mulm h3' h6' (by linarith) (by linarith)
     have m5 := gx_mulm h5 h6 (by linarith) (by linarith)
     have m5' := gx_mulm h5' h6' (by linarith) (by linarith)
     unfold deltaX4; constructor <;> nlinarith)

private theorem gx_ldih_ge {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : 4 ≤ x1) (h1' : x1 ≤ 4.0401)
    (hΔ0 : 0 ≤ deltaX x1 x2 x3 x4 x5 x6) (hΔhi : deltaX x1 x2 x3 x4 x5 x6 ≤ 29.52807424)
    (hd4 : (58.9 : ℝ) ≤ deltaX4 x1 x2 x3 x4 x5 x6) (hd4' : deltaX4 x1 x2 x3 x4 x5 x6 ≤ 66.57) :
    (0.05622 : ℝ) ≤ ldihXDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
  have hd4pos : (0 : ℝ) < deltaX4 x1 x2 x3 x4 x5 x6 := by linarith
  have hsq : (0 : ℝ) < deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 := by positivity
  have hnum : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 ≤ 477.186 := by
    have h := gx_mulm (show 4 * x1 ≤ 16.1604 by linarith) hΔhi (by linarith) hΔ0
    linarith [show (16.1604 : ℝ) * 29.52807424 ≤ 477.186 by norm_num]
  have hden : (3469.21 : ℝ) ≤ deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 := by nlinarith
  have hu0 : (0 : ℝ) ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 / deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 :=
    div_nonneg (mul_nonneg (by linarith) hΔ0) hsq.le
  have hu : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 / deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 ≤ 0.137552 := by
    rw [div_le_iff₀ hsq]; nlinarith
  have hlfun : (0.9807 : ℝ) ≤ lfun (Real.sqrt x1 / 2) := by
    have hs : Real.sqrt x1 ≤ 2.01 := by
      have h := Real.sqrt_le_sqrt (show x1 ≤ (2.01 : ℝ) ^ 2 by norm_num at h1' ⊢; linarith)
      rwa [Real.sqrt_sq (by norm_num)] at h
    unfold lfun; rw [show h0 = 1.26 from rfl, le_div_iff₀ (by norm_num : (0 : ℝ) < 1.26 - 1)];
      nlinarith
  have hW : (4 / 66.57 : ℝ) ≤ Real.sqrt (4 * x1) / deltaX4 x1 x2 x3 x4 x5 x6 := by
    have hs4 : (4 : ℝ) ≤ Real.sqrt (4 * x1) := gx_sqrt_ge (by linarith) (by norm_num)
    have h1' : (4 / 66.57 : ℝ) ≤ 4 / deltaX4 x1 x2 x3 x4 x5 x6 := by
      have h := one_div_le_one_div_of_le hd4pos hd4'
      have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)
      linarith [show (4 : ℝ) * (1 / 66.57) = 4 / 66.57 by ring,
                show (4 : ℝ) * (1 / deltaX4 x1 x2 x3 x4 x5 x6) = 4 / deltaX4 x1 x2 x3 x4 x5 x6 by
                  ring]
    exact le_trans h1' (div_le_div_of_nonneg_right hs4 hd4pos.le)
  have hm : (0.95414933 : ℝ) ≤ matan (4 * x1 * deltaX x1 x2 x3 x4 x5 x6 / deltaX4 x1 x2 x3 x4 x5 x6
    ^ 2) := by
    linarith [gx_matan_ge hu0]
  have hstep1 := gx_mulm hlfun hW (by norm_num) (by norm_num)
  have hstep2 := gx_mulm hstep1 hm (by norm_num) (by norm_num)
  have hmul : lfun (Real.sqrt x1 / 2) * (Real.sqrt (4 * x1) / deltaX4 x1 x2 x3 x4 x5 x6) *
      matan (4 * x1 * deltaX x1 x2 x3 x4 x5 x6 / deltaX4 x1 x2 x3 x4 x5 x6 ^ 2) =
      ldihXDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
    unfold ldihXDivSqrtdeltaPosbranch dihXDivSqrtdeltaPosbranch; ring
  rw [← hmul]; nlinarith

theorem nliTskGXSA : bank_TSKAJXYGXSA := by
  intro x1 x2 x3 x4 x5 x6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have h28 : (2.8 : ℝ) ^ 2 = 7.84 := by norm_num
  have h201 : (2.01 : ℝ) ^ 2 = 4.0401 := by norm_num
  rw [h28] at h1 h4; rw [h201] at h2' h3' h5' h6'
  left
  obtain ⟨hΔ, hΔhi⟩ := gx_deltaX_bounds h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hrot2 : deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hrot3 : deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hrot4 : deltaX x4 x2 x6 x1 x5 x3 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hrot5 : deltaX x5 x3 x4 x2 x6 x1 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hrot6 : deltaX x6 x1 x5 x3 x4 x2 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hS1 : solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6 ≤ 1 / 26.799 :=
    gx_sol_le (gx_eulerA_sym h1 h2 h3 h4' h5' h6') hΔ
  have hS2 : solEuler345XDivSqrtdelta x1 x2 x3 x4 x5 x6 ≤ 1 / 26.799 := by
    simp only [solEuler345XDivSqrtdelta, rotate5]
    refine gx_sol_le ?_ (by rw [hrot5]; exact hΔ)
    have h := gx_eulerA_sym h4 h5 h3 h1' h2' h6'
    rw [show x5 * x3 * x4 = x4 * x5 * x3 by ring]; linarith
  have hS3 : solEuler156XDivSqrtdelta x1 x2 x3 x4 x5 x6 ≤ 1 / 26.799 := by
    simp only [solEuler156XDivSqrtdelta, rotate6]
    refine gx_sol_le ?_ (by rw [hrot6]; exact hΔ)
    have h := gx_eulerA_sym h1 h6 h5 h4' h3' h2'
    rw [show x6 * x1 * x5 = x1 * x6 * x5 by ring]; linarith
  have hS4 : solEuler246XDivSqrtdelta x1 x2 x3 x4 x5 x6 ≤ 1 / 26.799 := by
    simp only [solEuler246XDivSqrtdelta, rotate4]
    exact gx_sol_le (gx_eulerA_sym h4 h2 h6 h1' h5' h3') (by rw [hrot4]; exact hΔ)
  have hL2 : (0.05622 : ℝ) ≤ ldih2XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
    have hD := gx_d4_bounds h2 h2' h5 h5' (Or.inl ⟨h3, h3', h6, h6', h1, h1', h4, h4'⟩)
    simp only [ldih2XDivSqrtdeltaPosbranch, rotate2]
    exact gx_ldih_ge h2 h2' (by rw [hrot2]; exact hΔ) (by rw [hrot2]; exact hΔhi) hD.1 hD.2
  have hL3 : (0.05622 : ℝ) ≤ ldih3XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
    have hD := gx_d4_bounds h3 h3' h6 h6' (Or.inr ⟨h1, h1', h4, h4', h2, h2', h5, h5'⟩)
    simp only [ldih3XDivSqrtdeltaPosbranch, rotate3]
    exact gx_ldih_ge h3 h3' (by rw [hrot3]; exact hΔ) (by rw [hrot3]; exact hΔhi) hD.1 hD.2
  have hL5 : (0.05622 : ℝ) ≤ ldih5XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
    have hD := gx_d4_bounds h5 h5' h2 h2' (Or.inl ⟨h3, h3', h6, h6', h4, h4', h1, h1'⟩)
    simp only [ldih5XDivSqrtdeltaPosbranch, rotate5]
    exact gx_ldih_ge h5 h5' (by rw [hrot5]; exact hΔ) (by rw [hrot5]; exact hΔhi) hD.1 hD.2
  have hL6 : (0.05622 : ℝ) ≤ ldih6XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
    have hD := gx_d4_bounds h6 h6' h3 h3' (Or.inr ⟨h1, h1', h4, h4', h5, h5', h2, h2'⟩)
    simp only [ldih6XDivSqrtdeltaPosbranch, rotate6]
    exact gx_ldih_ge h6 h6' (by rw [hrot6]; exact hΔ) (by rw [hrot6]; exact hΔhi) hD.1 hD.2
  obtain ⟨hA1, hA2, hB1⟩ := gx_AB_bounds
  set S := solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6 + solEuler345XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
    solEuler156XDivSqrtdelta x1 x2 x3 x4 x5 x6 + solEuler246XDivSqrtdelta x1 x2 x3 x4 x5 x6
  set L := ldih2XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 + ldih3XDivSqrtdeltaPosbranch x1 x2 x3 x4
    x5 x6 +
    ldih5XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 + ldih6XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6
  have prodA : (2 * mm1 / Real.pi) * S ≤ 0.64431072 * (4 * (1 / 26.799 : ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      (mul_le_mul_of_nonneg_right hA2 (by norm_num))
  have prodB : 0.06471749 * (4 * (0.05622 : ℝ)) ≤ (8 * mm2 / Real.pi) * L :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
      (mul_le_mul_of_nonneg_right hB1 (by linarith))
  linarith [prodA, prodB]

end Kepler.Nli.TskCell3
