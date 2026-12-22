/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks3
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks8
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.W6Close
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0A1
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0B
public import LeanPool.Kepler.Nli.Masters.RM2RestHQB0
public import LeanPool.Kepler.Nli.Masters.RM3bMQ1Sub
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW1BPartC
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW1BPartE
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.NliRestGLFVCVK4
public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Bridge

/-!
# Close W1B

Kepler.Nli.RestCompact.CloseW1B — Unconditional True-Standard-Three Closure
of the final 2 W1 `Rest` debts:
1. `nliRestGLFVCVK4y4subcrit` (`bank_GLFVCVK4y4subcrit`)
2. `nliRestGLFVCVK4` (`bank_GLFVCVK4` — Parts A, B/D L0, C, E1 ball, E2 outer + `SH_D1_M0_MSSSSS`)

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW1B

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0
open Kepler.Nli.RestCompact.CloseW0B


/-! ## 0. Shared Arithmetic, Symmetry & Helpers -/

private theorem two_le_two_hminus : (2 : ℝ) ≤ 2 * hminus := by
  linarith [nb17_two_hminus_bounds.1]

private theorem two_hminus_le_sqrt8 : 2 * hminus ≤ Real.sqrt 8 := by
  linarith [nb17_two_hminus_bounds.2, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]

private theorem two_hplus_le_sqrt8 : 2 * hplus ≤ Real.sqrt 8 := by
  linarith [two_hplus_eq, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]

private theorem two_h0_le_sqrt8 : 2 * h0 ≤ Real.sqrt 8 := by
  linarith [two_h0_eq, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]

private theorem two_hminus_ge_t18 : (246350884418000923 : ℝ) / 100000000000000000 ≤ 2 * hminus :=
  Kepler.Nli.RestCompact.CloseW1BPartE.two_hminus_ge_t18

private theorem deltaX_p426153 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x4 x2 x6 x1 x5 x3 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

private theorem rhoX_p426153 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x4 x2 x6 x1 x5 x3 = rhoX x1 x2 x3 x4 x5 x6 := by
  unfold rhoX; ring

private theorem rad2X_p426153 (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX rad2X y4 y2 y6 y1 y5 y3 = yOfX rad2X y1 y2 y3 y4 y5 y6 := by
  unfold yOfX rad2X
  rw [rhoX_p426153, deltaX_p426153]

private theorem dihY_sym26_loc (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a g e d c b := by
  change dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
       dihXf (a * a) (g * g) (e * e) (d * d) (c * c) (b * b)
  unfold dihXf
  have h1 : deltaX (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
      deltaX (a * a) (g * g) (e * e) (d * d) (c * c) (b * b) := by unfold deltaX; ring
  have h2 : deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
      deltaX4 (a * a) (g * g) (e * e) (d * d) (c * c) (b * b) := by unfold deltaX4; ring
  rw [h1, h2]

private theorem dihY_sym23_loc (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a c b d g e := by
  change dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
       dihXf (a * a) (c * c) (b * b) (d * d) (g * g) (e * e)
  unfold dihXf
  have h1 : deltaX (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
      deltaX (a * a) (c * c) (b * b) (d * d) (g * g) (e * e) := by unfold deltaX; ring
  have h2 : deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
      deltaX4 (a * a) (c * c) (b * b) (d * d) (g * g) (e * e) := by unfold deltaX4; ring
  rw [h1, h2]

private theorem gamma4fgcy_p426153 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y4 y2 y6 y1 y5 y3 f = gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  unfold gamma4fgcy volY volXf vol4f
  rw [deltaX_p426153]
  have hd1 : dihY y4 y2 y6 y1 y5 y3 = dihY y4 y3 y5 y1 y6 y2 := dihY_sym26_loc _ _ _ _ _ _
  have hd2 : dihY y2 y6 y4 y5 y3 y1 = dihY y2 y3 y1 y5 y6 y4 := by
    rw [dihY_sym26_loc, dihY_sym23_loc]
  have hd3 : dihY y6 y4 y2 y3 y1 y5 = dihY y6 y1 y5 y3 y4 y2 := by
    rw [dihY_sym23_loc, dihY_sym26_loc]
  have hd4 : dihY y1 y6 y5 y4 y3 y2 = dihY y1 y2 y3 y4 y5 y6 := dihY_sym26_loc _ _ _ _ _ _
  have hd5 : dihY y5 y4 y3 y2 y1 y6 = dihY y5 y1 y6 y2 y4 y3 := by
    rw [dihY_sym23_loc, dihY_sym26_loc]
  have hd6 : dihY y3 y4 y5 y6 y1 y2 = dihY y3 y1 y2 y6 y4 y5 := by
    rw [dihY_sym26_loc, dihY_sym23_loc]
  rw [hd1, hd2, hd3, hd4, hd5, hd6]
  ring

private theorem glfv_V4_goal (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (x : Fin 6 → ℝ)
    (h : gamma4fgcy (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
          (permAct p x 4) (permAct p x 5) lmfun > 0 ∨
        norm2hh (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
          (permAct p x 4) (permAct p x 5) < (hplus - hminus) ^ 2 ∨
        yOfX rad2X (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
          (permAct p x 4) (permAct p x 5) > 2) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun > 0 ∨
      norm2hh (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < (hplus - hminus) ^ 2 ∨
      yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have hinv := v4_perm_invariants p hp x
  have hnorm : norm2hh (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
      (permAct p x 4) (permAct p x 5) = norm2hh (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    rcases hp with rfl | rfl | rfl <;>
      simp only [norm2hh, permAct, cOxIdx1, cOxIdx2, cOxIdx3, vec6] <;> ring
  rw [hinv.2.2.2.1, hnorm, hinv.2.1] at h
  exact h

private theorem gamma4_rad2_V4_goal (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p =
  cOxIdx3)
    (x : Fin 6 → ℝ)
    (h : gamma4fgcy (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
          (permAct p x 4) (permAct p x 5) lmfun > 0 ∨
        yOfX rad2X (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
          (permAct p x 4) (permAct p x 5) > 2) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun > 0 ∨
      yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have hinv := v4_perm_invariants p hp x
  rw [hinv.2.2.2.1, hinv.2.1] at h
  exact h

private theorem eval_partA_rad2 (b : CBox6) (t : RestTree)
    (hok : checkRestTreeAnalytic56 [] [.rad2Gt2] [] .id b t = true)
    (hb : BoxOK b) (x : Fin 6 → ℝ) (hx : (tBox b).mem x) (hdom : RestCornerDom x) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := restSpec_tree_sound_goal_analytic [] [.rad2Gt2] [] .id b t
    (fun z => yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2) hok
    (fun _ => restBoxDom_of_rat hb.1 hb.2.2.1) (tBox_pos_of_ge2 hb.2.2.1)
    (tBox_del_of_wide8001 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
    (fun _ hs => by cases hs)
    (fun _ _ htg => by
      rcases htg with ⟨_, hF, _⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · cases hF
      · simp only [List.mem_singleton] at hcg
        subst cg
        exact hcgp
      · cases ho)
    trivial (fun _ _ _ hFs => by cases hFs) x hx (fun _ => hdom)
  exact h

/-! ## 2. `nliRestGLFVCVK4` Sub-Cases -/

private noncomputable def cfgG (b0 b1 b2 b3 b4 b5 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 b0 b1 b2 b3 b4 b5, ⟨0, 0⟩, ⟨0, 0⟩, false⟩

private theorem cfgG_eq (b0 b1 b2 b3 b4 b5 : Bool) (x : Fin 6 → ℝ) :
    restGamma4F (cfgG b0 b1 b2 b3 b4 b5) x = gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun :=
      by
  unfold restGamma4F cfgG; simp [qrToQ_toR]

/-! ### 2D. Master Theorem `nliRestGLFVCVK4` (All 32 Subboxes) -/

private theorem glfv_i4_0_wt1 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 * hminus ≤ y3) (h3h : y3 ≤ Real.sqrt 8)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6)
      (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  by_cases h3m : y3 ≤ 2 * hplus
  · have hq := Kepler.Nli.Masters.RM3b_MQ1Sub.nliRestQITNPEA1_1_0_proved y1 y2 y3 y4 y5 y6 h1l h1h
      h2l h2h
      (by simpa [bank_QITNPEA1lo] using h3l)
      (by simpa [bank_QITNPEA1hi] using h3m)
      (by simpa [bank_QITNPEA1lo] using h4l)
      (by simpa [bank_QITNPEA1hi] using h4h) h5l h5h h6l h6h
    simp only [bankGenMid, ↓reduceIte, show (0 : ℕ) ≠ 1 from by decide] at hq
    rcases hq with hF | hR
    · exact Or.inl (by linarith)
    · exact Or.inr hR
  · have hq := Kepler.Nli.Masters.RM3b_MQ1Sub.nliRestQITNPEA1_2_0_proved y1 y2 y3 y4 y5 y6 h1l h1h
      h2l h2h
      (by simpa [bank_QITNPEA1lo] using le_of_not_ge h3m)
      (by simpa [bank_QITNPEA1hi] using h3h)
      (by simpa [bank_QITNPEA1lo] using h4l)
      (by simpa [bank_QITNPEA1hi] using h4h) h5l h5h h6l h6h
    simp only [bankGenMid, show (2 : ℕ) ≠ 1 from by decide, show (0 : ℕ) ≠ 1 from by decide,
      ↓reduceIte] at hq
    rcases hq with hF | hR
    · exact Or.inl (by linarith)
    · exact Or.inr hR

private theorem glfv_i4_1_wt0 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * hminus ≤ y4) (h4h : y4 ≤ Real.sqrt 8) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2
      ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  by_cases h4m : y4 ≤ 2 * hplus
  · have ha := Kepler.Nli.Masters.RM2_RestHQB0.nliRestGLFVCVK4a8328676778_proved y1 y2 y3 y4 y5 y6
      h1l h1h h2l h2h h3l h3h h4l h4m h5l h5h h6l h6h
    have hb := Kepler.Nli.Masters.RM2_RestHQB0.nliRestGLFVCVK4a8328676778_proved y4 y2 y6 y1 y5 y3
      h4l h4m h2l h2h h6l h6h h1l h1h h5l h5h h3l h3h
    rw [gamma4fgcy_p426153, rad2X_p426153] at hb
    rcases ha with haF | haR
    · rcases hb with hbF | hbR
      · unfold betaBumpForceY at haF hbF
        exact Or.inl (by linarith)
      · exact Or.inr hbR
    · exact Or.inr haR
  · have hq := CloseW0A1.nliRestQITNPEA9939613598 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h
      (le_of_not_ge h4m) h4h h5l h5h h6l h6h
    have hd := Kepler.NliBanks8.nliRestGCKBQEA y1 y2 y3 y4 y5 y6 h1l h1h h2l (le_trans h2h
      two_hminus_le_sqrt8)
      h3l (le_trans h3h two_hminus_le_sqrt8) (le_trans two_le_two_hminus h4l) h4h
      h5l (le_trans h5h two_hminus_le_sqrt8) h6l (le_trans h6h two_hminus_le_sqrt8)
    rcases hq with hF | hR
    · exact Or.inl (by linarith)
    · exact Or.inr hR

private theorem glfv_i4_1_wt1 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 * hminus ≤ y3) (h3h : y3 ≤ Real.sqrt 8)
    (h4l : 2 * hminus ≤ y4) (h4h : y4 ≤ Real.sqrt 8) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2
      ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  by_cases h3m : y3 ≤ 2 * hplus
  · by_cases h4m : y4 ≤ 2 * hplus
    · have hq := CloseW0B.nliRestQITNPEA1_1_1 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
        (by simpa [bank_QITNPEA1lo] using h3l)
        (by simpa [bank_QITNPEA1hi] using h3m)
        (by simpa [bank_QITNPEA1lo] using h4l)
        (by simpa [bank_QITNPEA1hi] using h4m) h5l h5h h6l
        h6h
      simp only [bankGenMid, ↓reduceIte] at hq
      rcases hq with hF | hR
      · exact Or.inl (by linarith)
      · exact Or.inr hR
    · have hq := Kepler.Nli.Tier1Diet.W64b5b.nliRestQITNPEA1_1_2 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
        (by simpa [bank_QITNPEA1lo] using h3l)
        (by simpa [bank_QITNPEA1hi] using h3m)
        (by simpa [bank_QITNPEA1lo] using le_of_not_ge h4m)
        (by simpa [bank_QITNPEA1hi] using h4h)
        h5l h5h h6l h6h
      simp only [bankGenMid, show (2 : ℕ) ≠ 1 from by decide, ↓reduceIte] at hq
      rcases hq with hF | hR
      · exact Or.inl (by linarith)
      · exact Or.inr hR
  · by_cases h4m : y4 ≤ 2 * hplus
    · have hq := Kepler.NliBanks3.nliRestQITNPEA1_2_1 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
        (by simpa [bank_QITNPEA1lo] using le_of_not_ge h3m)
        (by simpa [bank_QITNPEA1hi] using h3h)
        (by simpa [bank_QITNPEA1lo] using h4l)
        (by simpa [bank_QITNPEA1hi] using h4m) h5l h5h h6l
        h6h
      simp only [bankGenMid, show (2 : ℕ) ≠ 1 from by decide, ↓reduceIte] at hq
      rcases hq with hF | hR
      · exact Or.inl (by linarith)
      · exact Or.inr hR
    · have hq := Kepler.NliBanks3.nliRestQITNPEA1_2_2 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
        (by simpa [bank_QITNPEA1lo] using le_of_not_ge h3m)
        (by simpa [bank_QITNPEA1hi] using h3h)
        (by simpa [bank_QITNPEA1lo] using le_of_not_ge h4m)
        (by simpa [bank_QITNPEA1hi] using h4h)
        h5l h5h h6l h6h
      simp only [bankGenMid, show (2 : ℕ) ≠ 1 from by decide, ↓reduceIte] at hq
      rcases hq with hF | hR
      · exact Or.inl (by linarith)
      · exact Or.inr hR

private def qrLeRat (q : OxI.QR) (num : Int) (den : Nat) : Bool := decide (q.n * den ≤ num * (q.d +
  1))
private def ratLeQr (num : Int) (den : Nat) (q : OxI.QR) : Bool := decide (num * (q.d + 1) ≤ q.n *
  den)

private theorem qrLeRat_sound {q : OxI.QR} {num : Int} {den : Nat} (hd : 0 < den)
    (h : qrLeRat q num den = true) : (qrToQ q : ℝ) ≤ (num : ℝ) / den := by
  have h1 : q.n * den ≤ num * (q.d + 1) := of_decide_eq_true h
  rw [qrToQ_toR, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h1

private theorem ratLeQr_sound {q : OxI.QR} {num : Int} {den : Nat} (hd : 0 < den)
    (h : ratLeQr num den q = true) : (num : ℝ) / den ≤ (qrToQ q : ℝ) := by
  have h1 : num * (q.d + 1) ≤ q.n * den := of_decide_eq_true h
  rw [qrToQ_toR, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h1

private def checkBoxOK (b : CBox6) : Bool :=
  ratLeQr 24635 10000 (b.lo 0) && qrLeRat (b.hi 0) 26508 10000 &&
  (List.finRange 6).all fun i => ratLeQr 2 1 (b.lo i) && qrLeRat (b.hi i) 22627417 8000000

private theorem boxOK_of_check {b : CBox6} (h : checkBoxOK b = true) : BoxOK b := by
  simp only [checkBoxOK, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨by have := ratLeQr_sound (by norm_num) h.1.1; norm_num at this; linarith,
          by have := qrLeRat_sound (by norm_num) h.1.2; norm_num at this; linarith,
          fun i => by
            have hi := ratLeQr_sound (by norm_num) (h.2 i (List.mem_finRange i)).1
            norm_num at hi
            linarith,
          fun i => by exact qrLeRat_sound (by norm_num) (h.2 i (List.mem_finRange i)).2⟩

private def checkPartABox (b : CBox6) (s2 s3 s4 s5 s6 : Bool) : Bool :=
  checkBoxOK b &&
  qrLeRat (b.lo 0) 24635 10000 && ratLeQr 26508 10000 (b.hi 0) &&
  (List.finRange 6).all fun i =>
    if i == 0 then true
    else
      let s := match i with | 1 => s2 | 2 => s3 | 3 => s4 | 4 => s5 | _ => s6
      if s then qrLeRat (b.lo i) 24635 10000 && ratLeQr 22627417 8000000 (b.hi i)
      else qrLeRat (b.lo i) 2 1 && ratLeQr 15397 6250 (b.hi i)

private theorem sqrt8_le_hi_rat : Real.sqrt 8 ≤ (22627417 : ℝ) / 8000000 := by
  rw [Real.sqrt_le_iff]; constructor <;> norm_num

private theorem eval_partA_box (s2 s3 s4 s5 s6 : Bool) (b : CBox6) (t : RestTree)
    (hok : checkRestTreeAnalytic56 [] [.rad2Gt2] [] .id b t = true) (hchk : checkPartABox b s2 s3 s4
      s5 s6 = true)
    {y1 : ℝ} (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (a2 a3 a4 a5 a6 : ℝ)
    (h2l : (if s2 then 2 * hminus else 2) ≤ a2) (h2h : a2 ≤ (if s2 then Real.sqrt 8 else 2 *
      hminus))
    (h3l : (if s3 then 2 * hminus else 2) ≤ a3) (h3h : a3 ≤ (if s3 then Real.sqrt 8 else 2 *
      hminus))
    (h4l : (if s4 then 2 * hminus else 2) ≤ a4) (h4h : a4 ≤ (if s4 then Real.sqrt 8 else 2 *
      hminus))
    (h5l : (if s5 then 2 * hminus else 2) ≤ a5) (h5h : a5 ≤ (if s5 then Real.sqrt 8 else 2 *
      hminus))
    (h6l : (if s6 then 2 * hminus else 2) ≤ a6) (h6h : a6 ≤ (if s6 then Real.sqrt 8 else 2 *
      hminus)) :
    gamma4fgcy y1 a2 a3 a4 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 a4 a5 a6 > 2 := by
  simp only [checkPartABox, Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hbOK, h0l⟩, h0h⟩, hall⟩
  have hbnd : ∀ {s : Bool} {a : ℝ}, (if s then 2 * hminus else 2) ≤ a → a ≤ (if s then Real.sqrt 8
    else 2 * hminus) →
      (if s then (24635 : ℝ) / 10000 ≤ a ∧ a ≤ (22627417 : ℝ) / 8000000 else (2 : ℝ) ≤ a ∧ a ≤
        (15397 : ℝ) / 6250) := by
    intro s a hl hh; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl hh ⊢
    · exact ⟨hl, le_trans hh (by linarith [two_hminus_hi_rat])⟩
    · exact ⟨le_trans (by linarith [two_hminus_lo_rat]) hl, le_trans hh sqrt8_le_hi_rat⟩
  have hmem : (tBox b).mem (vec6 y1 a2 a3 a4 a5 a6) := by
    intro i
    have hi := hall i (List.mem_finRange i)
    simp only [tBox]
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6]
    · exact ⟨le_trans (qrLeRat_sound (by norm_num) h0l) (by linarith [two_hminus_lo_rat]),
             le_trans (by linarith [two_hplus_rat]) (ratLeQr_sound (by norm_num) h0h)⟩
    · simp only [Fin.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hi
      have hbi := hbnd h2l h2h; cases s2 <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true] at hi hbi
      · have hL := qrLeRat_sound (by norm_num) hi.1; norm_num at hL
        exact ⟨le_trans hL hbi.1, le_trans hbi.2 (ratLeQr_sound (by norm_num) hi.2)⟩
      · exact ⟨le_trans (qrLeRat_sound (by norm_num) hi.1) hbi.1, le_trans hbi.2 (ratLeQr_sound (by
        norm_num) hi.2)⟩
    · simp only [Fin.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hi
      have hbi := hbnd h3l h3h; cases s3 <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true] at hi hbi
      · have hL := qrLeRat_sound (by norm_num) hi.1; norm_num at hL
        exact ⟨le_trans hL hbi.1, le_trans hbi.2 (ratLeQr_sound (by norm_num) hi.2)⟩
      · exact ⟨le_trans (qrLeRat_sound (by norm_num) hi.1) hbi.1, le_trans hbi.2 (ratLeQr_sound (by
        norm_num) hi.2)⟩
    · simp only [Fin.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hi
      have hbi := hbnd h4l h4h; cases s4 <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true] at hi hbi
      · have hL := qrLeRat_sound (by norm_num) hi.1; norm_num at hL
        exact ⟨le_trans hL hbi.1, le_trans hbi.2 (ratLeQr_sound (by norm_num) hi.2)⟩
      · exact ⟨le_trans (qrLeRat_sound (by norm_num) hi.1) hbi.1, le_trans hbi.2 (ratLeQr_sound (by
        norm_num) hi.2)⟩
    · simp only [Fin.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hi
      have hbi := hbnd h5l h5h; cases s5 <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true] at hi hbi
      · have hL := qrLeRat_sound (by norm_num) hi.1; norm_num at hL
        exact ⟨le_trans hL hbi.1, le_trans hbi.2 (ratLeQr_sound (by norm_num) hi.2)⟩
      · exact ⟨le_trans (qrLeRat_sound (by norm_num) hi.1) hbi.1, le_trans hbi.2 (ratLeQr_sound (by
        norm_num) hi.2)⟩
    · simp only [Fin.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hi
      have hbi := hbnd h6l h6h; cases s6 <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true] at hi hbi
      · have hL := qrLeRat_sound (by norm_num) hi.1; norm_num at hL
        exact ⟨le_trans hL hbi.1, le_trans hbi.2 (ratLeQr_sound (by norm_num) hi.2)⟩
      · exact ⟨le_trans (qrLeRat_sound (by norm_num) hi.1) hbi.1, le_trans hbi.2 (ratLeQr_sound (by
        norm_num) hi.2)⟩
  have hdom : RestCornerDom (vec6 y1 a2 a3 a4 a5 a6) := by
    have hdom_b : ∀ {s : Bool} {a : ℝ}, (if s then 2 * hminus else 2) ≤ a → a ≤ (if s then Real.sqrt
      8 else 2 * hminus) →
        2 ≤ a ∧ a ≤ Real.sqrt 8 := by
      intro s a hl hh; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl hh
      · exact ⟨hl, le_trans hh two_hminus_le_sqrt8⟩
      · exact ⟨le_trans two_le_two_hminus hl, hh⟩
    exact restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by
      simp only [vec6]; linarith [two_hplus_eq])
      (fun i => by
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6]
        · exact ⟨le_trans two_le_two_hminus h1l, le_trans h1h two_hplus_le_sqrt8⟩
        · exact hdom_b h2l h2h
        · exact hdom_b h3l h3h
        · exact hdom_b h4l h4h
        · exact hdom_b h5l h5h
        · exact hdom_b h6l h6h)
  exact Or.inr (eval_partA_rad2 b t hok (boxOK_of_check hbOK) (vec6 y1 a2 a3 a4 a5 a6) hmem hdom)

theorem nliRestGLFVCVK4 : bank_GLFVCVK4 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have lift : ∀ {P Q R : Prop}, (P ∨ R) → P ∨ Q ∨ R := fun h => h.elim Or.inl (fun r => Or.inr
    (Or.inr r))
  have hpA_0_0101 := eval_partA_box true false false false true
    Shards.nliRestGLFVCVK4.partA_i4_0_0101_box Shards.nliRestGLFVCVK4.partA_i4_0_0101_tree
    Shards.nliRestGLFVCVK4.partA_i4_0_0101_ok (by decide) h1l h1h
  have hpA_0_0111 := eval_partA_box false true false true true
    Shards.nliRestGLFVCVK4.partA_i4_0_0111_box Shards.nliRestGLFVCVK4.partA_i4_0_0111_tree
    Shards.nliRestGLFVCVK4.partA_i4_0_0111_ok (by decide) h1l h1h
  have hpA_0_1111 := eval_partA_box true true false true true
    Shards.nliRestGLFVCVK4.partA_i4_0_1111_box Shards.nliRestGLFVCVK4.partA_i4_0_1111_tree
    Shards.nliRestGLFVCVK4.partA_i4_0_1111_ok (by decide) h1l h1h
  have hpA_1_0011 := eval_partA_box true true true false false
    Shards.nliRestGLFVCVK4.partA_i4_1_0011_box Shards.nliRestGLFVCVK4.partA_i4_1_0011_tree
    Shards.nliRestGLFVCVK4.partA_i4_1_0011_ok (by decide) h1l h1h
  have hpA_1_0101 := eval_partA_box true false true false true
    Shards.nliRestGLFVCVK4.partA_i4_1_0101_box Shards.nliRestGLFVCVK4.partA_i4_1_0101_tree
    Shards.nliRestGLFVCVK4.partA_i4_1_0101_ok (by decide) h1l h1h
  have hpA_1_0110 := eval_partA_box true false true true false
    Shards.nliRestGLFVCVK4.partA_i4_1_0110_box Shards.nliRestGLFVCVK4.partA_i4_1_0110_tree
    Shards.nliRestGLFVCVK4.partA_i4_1_0110_ok (by decide) h1l h1h
  have hpA_1_0111 := eval_partA_box false true true true true
    Shards.nliRestGLFVCVK4.partA_i4_1_0111_box Shards.nliRestGLFVCVK4.partA_i4_1_0111_tree
    Shards.nliRestGLFVCVK4.partA_i4_1_0111_ok (by decide) h1l h1h
  have hpA_1_1111 := eval_partA_box true true true true true
    Shards.nliRestGLFVCVK4.partA_i4_1_1111_box Shards.nliRestGLFVCVK4.partA_i4_1_1111_tree
    Shards.nliRestGLFVCVK4.partA_i4_1_1111_ok (by decide) h1l h1h
  -- Split all 5 non-y1 coords at 2*hminus (32 subboxes)
  by_cases h4s : y4 ≤ 2 * hminus
  · -- b4 = 0 (y4 ∈ S)
    by_cases h2s : y2 ≤ 2 * hminus <;> by_cases h3s : y3 ≤ 2 * hminus <;>
      by_cases h5s : y5 ≤ 2 * hminus <;> by_cases h6s : y6 ≤ 2 * hminus
    · -- 0000: M × S^5 (Part E1 inner + Part E2 outer)
      by_cases hin : y2 ≤ 103 / 50 ∧ y3 ≤ 103 / 50 ∧ y4 ≤ 103 / 50 ∧ y5 ≤ 103 / 50 ∧ y6 ≤ 103 / 50
      · rcases CloseW1BPartE.partE1_inner y1 y2 y3 y4 y5 y6 h1l h1h h2l hin.1 h3l hin.2.1 h4l
          hin.2.2.1 h5l hin.2.2.2.1 h6l hin.2.2.2.2 with hF | hN
        · exact Or.inl hF
        · exact Or.inr (Or.inl hN)
      · have hout : 103 / 50 ≤ y2 ∨ 103 / 50 ≤ y3 ∨ 103 / 50 ≤ y4 ∨ 103 / 50 ≤ y5 ∨ 103 / 50 ≤ y6 :=
        by
          by_contra h; push Not at h; exact hin ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2.1,
            le_of_lt h.2.2.2.1, le_of_lt h.2.2.2.2⟩
        exact lift (CloseW1BPartE.partE2_outer y1 y2 y3 y4 y5 y6 h1l h1h h2l h2s h3l h3s h4l h4s h5l
          h5s h6l h6s hout)
    · -- 0001: cOxIdx2 -> 0100
      exact lift (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx2, vec6] using glfv_i4_0_wt1 y1 y5 y6 y4 y2 y3 h1l h1h h5l h5s
          (le_of_not_ge h6s) h6h h4l h4s h2l h2s h3l h3s))
    · -- 0010: cOxIdx3 -> 0100
      exact lift (gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx3, vec6] using glfv_i4_0_wt1 y1 y6 y5 y4 y3 y2 h1l h1h h6l h6s
          (le_of_not_ge h5s) h5h h4l h4s h3l h3s h2l h2s))
    · -- 0011: cOxIdx2 -> 1100 (Part C 0011)
      exact lift (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx2, vec6] using CloseW1BPartC.partC_0011 y1 y5 y6 y4 y2 y3 h1l h1h
          (le_of_not_ge h5s) h5h (le_of_not_ge h6s) h6h h4l h4s h2l h2s h3l h3s))
    · -- 0100: wt1
      exact lift (glfv_i4_0_wt1 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2s (le_of_not_ge h3s) h3h h4l h4s h5l
        h5s h6l h6s)
    · -- 0101: cOxIdx1 -> 1010 (Part C 0110)
      exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using CloseW1BPartC.partC_0110 y1 y3 y2 y4 y6 y5 h1l h1h
          (le_of_not_ge h3s) h3h h2l h2s h4l h4s (le_of_not_ge h6s) h6h h5l h5s))
    · -- 0110: cOxIdx1 -> 1001 (Part A 0101)
      exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using hpA_0_0101 y3 y2 y4 y6 y5 (le_of_not_ge h3s) h3h h2l
          h2s h4l h4s h6l h6s (le_of_not_ge h5s) h5h))
    · -- 0111: Part A 0111
      exact lift (hpA_0_0111 y2 y3 y4 y5 y6 h2l h2s (le_of_not_ge h3s) h3h h4l h4s (le_of_not_ge
        h5s) h5h (le_of_not_ge h6s) h6h)
    · -- 1000: cOxIdx1 -> 0100
      exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using glfv_i4_0_wt1 y1 y3 y2 y4 y6 y5 h1l h1h h3l h3s
          (le_of_not_ge h2s) h2h h4l h4s h6l h6s h5l h5s))
    · -- 1001: Part A 0101
      exact lift (hpA_0_0101 y2 y3 y4 y5 y6 (le_of_not_ge h2s) h2h h3l h3s h4l h4s h5l h5s
        (le_of_not_ge h6s) h6h)
    · -- 1010: Part C 0110
      exact lift (CloseW1BPartC.partC_0110 y1 y2 y3 y4 y5 y6 h1l h1h (le_of_not_ge h2s) h2h h3l h3s
        h4l h4s (le_of_not_ge h5s) h5h h6l h6s)
    · -- 1011: cOxIdx1 -> 0111
      exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using hpA_0_0111 y3 y2 y4 y6 y5 h3l h3s (le_of_not_ge h2s)
          h2h h4l h4s (le_of_not_ge h6s) h6h (le_of_not_ge h5s) h5h))
    · -- 1100: Part C 0011
      exact lift (CloseW1BPartC.partC_0011 y1 y2 y3 y4 y5 y6 h1l h1h (le_of_not_ge h2s) h2h
        (le_of_not_ge h3s) h3h h4l h4s h5l h5s h6l h6s)
    · -- 1101: cOxIdx2 -> 0111
      exact lift (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx2, vec6] using hpA_0_0111 y5 y6 y4 y2 y3 h5l h5s (le_of_not_ge h6s)
          h6h h4l h4s (le_of_not_ge h2s) h2h (le_of_not_ge h3s) h3h))
    · -- 1110: cOxIdx3 -> 0111
      exact lift (gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx3, vec6] using hpA_0_0111 y6 y5 y4 y3 y2 h6l h6s (le_of_not_ge h5s)
          h5h h4l h4s (le_of_not_ge h3s) h3h (le_of_not_ge h2s) h2h))
    · -- 1111: Part A 1111
      exact lift (hpA_0_1111 y2 y3 y4 y5 y6 (le_of_not_ge h2s) h2h (le_of_not_ge h3s) h3h h4l h4s
        (le_of_not_ge h5s) h5h (le_of_not_ge h6s) h6h)
  · -- b4 = 1 (y4 ∈ ML)
    have h4g : 2 * hminus ≤ y4 := le_of_not_ge h4s
    by_cases h2s : y2 ≤ 2 * hminus <;> by_cases h3s : y3 ≤ 2 * hminus <;>
      by_cases h5s : y5 ≤ 2 * hminus <;> by_cases h6s : y6 ≤ 2 * hminus
    · exact lift (glfv_i4_1_wt0 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2s h3l h3s h4g h4h h5l h5s h6l h6s)
    · exact lift (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx2, vec6] using glfv_i4_1_wt1 y1 y5 y6 y4 y2 y3 h1l h1h h5l h5s
          (le_of_not_ge h6s) h6h h4g h4h h2l h2s h3l h3s))
    · exact lift (gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx3, vec6] using glfv_i4_1_wt1 y1 y6 y5 y4 y3 y2 h1l h1h h6l h6s
          (le_of_not_ge h5s) h5h h4g h4h h3l h3s h2l h2s))
    · exact lift (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx2, vec6] using hpA_1_0011 y5 y6 y4 y2 y3 (le_of_not_ge h5s) h5h
          (le_of_not_ge h6s) h6h h4g h4h h2l h2s h3l h3s))
    · exact lift (glfv_i4_1_wt1 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2s (le_of_not_ge h3s) h3h h4g h4h h5l
      h5s h6l h6s)
    · exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using hpA_1_0110 y3 y2 y4 y6 y5 (le_of_not_ge h3s) h3h h2l
          h2s h4g h4h (le_of_not_ge h6s) h6h h5l h5s))
    · exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using hpA_1_0101 y3 y2 y4 y6 y5 (le_of_not_ge h3s) h3h h2l
          h2s h4g h4h h6l h6s (le_of_not_ge h5s) h5h))
    · exact lift (hpA_1_0111 y2 y3 y4 y5 y6 h2l h2s (le_of_not_ge h3s) h3h h4g h4h (le_of_not_ge
      h5s) h5h (le_of_not_ge h6s) h6h)
    · exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using glfv_i4_1_wt1 y1 y3 y2 y4 y6 y5 h1l h1h h3l h3s
          (le_of_not_ge h2s) h2h h4g h4h h6l h6s h5l h5s))
    · exact lift (hpA_1_0101 y2 y3 y4 y5 y6 (le_of_not_ge h2s) h2h h3l h3s h4g h4h h5l h5s
      (le_of_not_ge h6s) h6h)
    · exact lift (hpA_1_0110 y2 y3 y4 y5 y6 (le_of_not_ge h2s) h2h h3l h3s h4g h4h (le_of_not_ge
      h5s) h5h h6l h6s)
    · exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using hpA_1_0111 y3 y2 y4 y6 y5 h3l h3s (le_of_not_ge h2s)
          h2h h4g h4h (le_of_not_ge h6s) h6h (le_of_not_ge h5s) h5h))
    · exact lift (hpA_1_0011 y2 y3 y4 y5 y6 (le_of_not_ge h2s) h2h (le_of_not_ge h3s) h3h h4g h4h
      h5l h5s h6l h6s)
    · exact lift (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx2, vec6] using hpA_1_0111 y5 y6 y4 y2 y3 h5l h5s (le_of_not_ge h6s)
          h6h h4g h4h (le_of_not_ge h2s) h2h (le_of_not_ge h3s) h3h))
    · exact lift (gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx3, vec6] using hpA_1_0111 y6 y5 y4 y3 y2 h6l h6s (le_of_not_ge h5s)
          h5h h4g h4h (le_of_not_ge h3s) h3h (le_of_not_ge h2s) h2h))
    · exact lift (hpA_1_1111 y2 y3 y4 y5 y6 (le_of_not_ge h2s) h2h (le_of_not_ge h3s) h3h h4g h4h
      (le_of_not_ge h5s) h5h (le_of_not_ge h6s) h6h)

end Kepler.Nli.RestCompact.CloseW1B
