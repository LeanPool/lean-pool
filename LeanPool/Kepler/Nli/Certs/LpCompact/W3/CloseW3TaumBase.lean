/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Helpers
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.HelpersW2
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertC3S830Y4C3Mu0
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1TaumBase
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSound
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.AnalyticExtSound

/-!
Shared helpers and C3_s8_30_y4 convexity for Wave W3 Taum closures.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.W3

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_058 lpIneqStatement_060 lpIneqStatement_061)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W2
open Kepler.Nli.Tier1Diet.AnalyticExt
open Filter
open scoped Topology BigOperators


/-! ## 1. W3 Box & Tag Conditions + 5-DAG/9-DAG Fermat Helpers -/

/-- Check the six coordinate bounds of the lower W3 certificate box. -/
def boxW3_lo12_ok (b : CBox6) : Bool :=
  QR.le ⟨2, 0⟩ (b.lo 0) && QR.le (b.hi 0) ⟨63, 24⟩ &&
  QR.le ⟨2, 0⟩ (b.lo 1) && QR.le (b.hi 1) ⟨63, 24⟩ &&
  QR.le ⟨2, 0⟩ (b.lo 2) && QR.le (b.hi 2) ⟨63, 24⟩ &&
  QR.le ⟨1414213562373, 499999999999⟩ (b.lo 3) && QR.le (b.hi 3) ⟨3, 0⟩ &&
  QR.le ⟨2, 0⟩ (b.lo 4) && QR.le (b.hi 4) ⟨63, 24⟩ &&
  QR.le ⟨2, 0⟩ (b.lo 5) && QR.le (b.hi 5) ⟨63, 24⟩

/-- Restrict the lower W3 box to the LL domain for inequality 5451. -/
def boxW3_5451_LL_ok (b : CBox6) : Bool :=
  boxW3_lo12_ok b &&
  QR.le ⟨3, 0⟩ (b.lo 3) && QR.le (b.hi 4) ⟨2, 0⟩ && QR.le (b.hi 5) ⟨2, 0⟩

/-- Accept the four branch signatures permitted on the lower W3 box. -/
def okW3_lo12 (sig : Nat) : Bool :=
  sig == 0 || sig == 4 || sig == 16 || sig == 20

/-- Accept the branch signatures permitted on the upper W3 box. -/
def okW3_hi0 (sig : Nat) : Bool :=
  sig == 0 || sig == 4 || sig == 16 || sig == 20 || sig == 22

theorem hokW3_lo12 : ∀ sig, okW3_lo12 sig = true →
    (sig % 4 = 1 → (0 : Fin 3).val = 1 ∨ (0 : Fin 3).val = 2) ∧ (sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → False)
      ∧
    ((sig / 4) % 4 = 1 → (1 : Fin 3).val = 1 ∨ (1 : Fin 3).val = 2) ∧ ((sig / 4) % 4 ≠ 0 ∧ (sig / 4)
      % 4 ≠ 1 → False) ∧
    ((sig / 16) % 4 = 1 → (2 : Fin 3).val = 1 ∨ (2 : Fin 3).val = 2) ∧ ((sig / 16) % 4 ≠ 0 ∧ (sig /
      16) % 4 ≠ 1 → False) := by
  intro sig h; unfold okW3_lo12 at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) <;> decide

theorem hokW3_hi0 : ∀ sig, okW3_hi0 sig = true →
    (sig % 4 = 1 → (0 : Fin 3).val = 1 ∨ (0 : Fin 3).val = 2) ∧ (sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → (0 :
      Fin 3).val = 0) ∧
    ((sig / 4) % 4 = 1 → (1 : Fin 3).val = 1 ∨ (1 : Fin 3).val = 2) ∧ ((sig / 4) % 4 ≠ 0 ∧ (sig / 4)
      % 4 ≠ 1 → (1 : Fin 3).val = 0) ∧
    ((sig / 16) % 4 = 1 → (2 : Fin 3).val = 1 ∨ (2 : Fin 3).val = 2) ∧ ((sig / 16) % 4 ≠ 0 ∧ (sig /
      16) % 4 ≠ 1 → (2 : Fin 3).val = 0) := by
  intro sig h; unfold okW3_hi0 at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide

theorem deltaX4_pos_w3_k1 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 1414213562373 / 500000000000 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) := by
  refine deltaX4_pos_of_cornersZ 10000 (by norm_num)
    40000 63504 40000 63504 40000 63504 40000 63504 40000 63504 79999 90000
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;> constructor <;>
      first | (norm_num; done) | (norm_num; nlinarith)

theorem deltaX4_pos_w3_k2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 1414213562373 / 500000000000 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) := by
  refine deltaX4_pos_of_cornersZ 10000 (by norm_num)
    40000 63504 40000 63504 40000 63504 40000 63504 79999 90000 40000 63504
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;> constructor <;>
      first | (norm_num; done) | (norm_num; nlinarith)

theorem boxW3_bounds {b : CBox6} (hb : boxW3_lo12_ok b = true) {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
  :
    (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
    (1414213562373 / 500000000000 ≤ x 3 ∧ x 3 ≤ 3) ∧ (2 ≤ x 4 ∧ x 4 ≤ 63 / 25) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63
      / 25) := by
  unfold boxW3_lo12_ok at hb
  simp only [Bool.and_eq_true] at hb
  have qle : ∀ a c : QR, QR.le a c = true → (qrToQ a : ℝ) ≤ (qrToQ c : ℝ) := fun a c h => by
    exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le a c).mp (h)
  have h2 : (qrToQ ⟨2, 0⟩ : ℝ) = 2 := by simp only [qrToQ_def]; norm_num
  have h3 : (qrToQ ⟨3, 0⟩ : ℝ) = 3 := by simp only [qrToQ_def]; norm_num
  have h252 : (qrToQ ⟨63, 24⟩ : ℝ) = 63 / 25 := by simp only [qrToQ_def]; norm_num
  have hs8 : (qrToQ ⟨1414213562373, 499999999999⟩ : ℝ) = 1414213562373 / 500000000000 := by
    simp only [qrToQ_def]; norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := qle _ _ hb.1.1.1.1.1.1.1.1.1.1.1; rw [h2] at this; exact le_trans this (hx 0).1
  · have := qle _ _ hb.1.1.1.1.1.1.1.1.1.1.2; rw [h252] at this; exact le_trans (hx 0).2 this
  · have := qle _ _ hb.1.1.1.1.1.1.1.1.1.2; rw [h2] at this; exact le_trans this (hx 1).1
  · have := qle _ _ hb.1.1.1.1.1.1.1.1.2; rw [h252] at this; exact le_trans (hx 1).2 this
  · have := qle _ _ hb.1.1.1.1.1.1.1.2; rw [h2] at this; exact le_trans this (hx 2).1
  · have := qle _ _ hb.1.1.1.1.1.1.2; rw [h252] at this; exact le_trans (hx 2).2 this
  · have := qle _ _ hb.1.1.1.1.1.2; rw [hs8] at this; exact le_trans this (hx 3).1
  · have := qle _ _ hb.1.1.1.1.2; rw [h3] at this; exact le_trans (hx 3).2 this
  · have := qle _ _ hb.1.1.1.2; rw [h2] at this; exact le_trans this (hx 4).1
  · have := qle _ _ hb.1.1.2; rw [h252] at this; exact le_trans (hx 4).2 this
  · have := qle _ _ hb.1.2; rw [h2] at this; exact le_trans this (hx 5).1
  · have := qle _ _ hb.2; rw [h252] at this; exact le_trans (hx 5).2 this

theorem condW3_lo12_of_box (b : CBox6) (hb : boxW3_lo12_ok b = true) :
    LpDeltaTagCond b (fun k => k.val = 1 ∨ k.val = 2) (fun _ => False) ∧
    (∀ x, (tBox b).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) ∧
    (∀ x, (tBox b).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) ∧
    (∀ x, (tBox b).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) ∧
    (∀ x, (tBox b).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
  have hD : ∀ x, (tBox b).mem x → 0 < deltaXY x := fun x hx => by
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := boxW3_bounds hb hx
    exact deltaY_pos_252_30_4 h0 h1 h2 ⟨by linarith [h3.1], h3.2⟩ h4 h5
  refine ⟨⟨?_, hD, ?_, fun _ h => False.elim h⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx i; obtain ⟨h0, h1, h2, h3, h4, h5⟩ := boxW3_bounds hb hx
    fin_cases i <;> (dsimp only; simp only [Kepler.Nli.LpCompact.CloseW1.fin6_val]; linarith)
  · intro k hk x hx
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := boxW3_bounds hb hx
    rcases hk with hk1 | hk2
    · have hk' : k = 1 := Fin.ext hk1; subst hk'
      dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by
        decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by
        decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte,
        Kepler.Nli.LpCompact.CloseW1.fin6_val]
      exact t_lt_one_of_d4_pos (by linarith [h1.1]) (hD x hx) (deltaX4_pos_w3_k1 h0 h1 h2 h3 h4 h5)
    · have hk' : k = 2 := Fin.ext hk2; subst hk'
      dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by
        decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by
        decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte,
        Kepler.Nli.LpCompact.CloseW1.fin6_val]
      exact t_lt_one_of_d4_pos (by linarith [h2.1]) (hD x hx) (deltaX4_pos_w3_k2 h0 h1 h2 h3 h4 h5)
  · intro x hx; obtain ⟨h0, h1, _, _, _, h5⟩ := boxW3_bounds hb hx
    exact upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith)
  · intro x hx; obtain ⟨_, h1, h2, h3, _, _⟩ := boxW3_bounds hb hx
    exact upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith)
  · intro x hx; obtain ⟨h0, _, h2, _, h4, _⟩ := boxW3_bounds hb hx
    exact upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith)
  · intro x hx; obtain ⟨h0, h1, h2, h3, h4, h5⟩ := boxW3_bounds hb hx
    exact twoEulerAY_pos_wide h0 h1 h2 ⟨by linarith [h3.1], h3.2⟩ ⟨h4.1, by linarith⟩ ⟨h5.1, by
      linarith⟩

theorem condW3_hi0_of_box (b : CBox6) (hb : boxW3_5451_LL_ok b = true) :
    LpDeltaTagCond b (fun k => k.val = 1 ∨ k.val = 2) (fun k => k.val = 0) ∧
    (∀ x, (tBox b).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) ∧
    (∀ x, (tBox b).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) ∧
    (∀ x, (tBox b).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) ∧
    (∀ x, (tBox b).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
  unfold boxW3_5451_LL_ok at hb; simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨hpos, hD, hlo, _⟩, hu1, hu2, hu3, hea⟩ := condW3_lo12_of_box b hb.1.1.1
  have qle : ∀ a c : QR, QR.le a c = true → (qrToQ a : ℝ) ≤ (qrToQ c : ℝ) := fun a c h => by
    exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le a c).mp (h)
  have h2 : (qrToQ ⟨2, 0⟩ : ℝ) = 2 := by simp only [qrToQ_def]; norm_num
  have h3 : (qrToQ ⟨3, 0⟩ : ℝ) = 3 := by simp only [qrToQ_def]; norm_num
  refine ⟨⟨hpos, hD, hlo, ?_⟩, hu1, hu2, hu3, hea⟩
  intro k hk x hx
  have hk' : k = 0 := Fin.ext hk; subst hk'
  obtain ⟨h0, h1, h2b, h3b, h4b, h5b⟩ := boxW3_bounds hb.1.1.1 hx
  have hx3 : x 3 = 3 := by
    have hlo3 := qle _ _ hb.1.1.2; rw [h3] at hlo3; have h3x := (hx 3).1; dsimp [tBox] at hlo3 h3x;
      simp only [qrToQ_def] at hlo3 h3x; linarith [hlo3, h3x, h3b.2]
  have hx4 : x 4 = 2 := by
    have hhi4 := qle _ _ hb.1.2; rw [h2] at hhi4; have h4x := (hx 4).2; dsimp [tBox] at hhi4 h4x;
      simp only [qrToQ_def] at hhi4 h4x; linarith [hhi4, h4x, h4b.1]
  have hx5 : x 5 = 2 := by
    have hhi5 := qle _ _ hb.2; rw [h2] at hhi5; have h5x := (hx 5).2; dsimp [tBox] at hhi5 h5x; simp
      only [qrToQ_def] at hhi5 h5x; linarith [hhi5, h5x, h5b.1]
  dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by
    decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by
    decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte,
    Kepler.Nli.LpCompact.CloseW1.fin6_val]
  have hdn : deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) < 0 :=
    by
    exact Kepler.Nli.LpCompact.CloseW1.deltaX4_lt_of_corners (S := 10000) (by norm_num) (cI := 0) (m
      := 51752) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 63504)
      (a4 := 90000) (b4 := 90000) (a5 := 40000) (b5 := 40000) (a6 := 40000) (b6 := 40000) (by
      norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by
      push_cast; constructor <;> nlinarith [h1.1, h1.2]) (by push_cast; constructor <;> nlinarith
      [h2b.1, h2b.2]) (by push_cast; constructor <;> nlinarith [hx3]) (by push_cast; constructor <;>
      nlinarith [hx4]) (by push_cast; constructor <;> nlinarith [hx5])
  have hden : 0 < x 0 * (Real.sqrt (deltaXY x) * 2) := by
    have := Real.sqrt_pos.mpr (hD x hx); have := hpos x hx 0; positivity
  have hpos_t : 0 < -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x
    5)) *
      (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ :=
    mul_pos (by linarith) (inv_pos.mpr hden)
  linarith

theorem fermat5_slot2_taum_disj_of_tree (cLin c0 : QR) (cy : Fin 6 → QR) (hcne : cLin.n ≠ 0)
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
      [mkCleanDerivLinAdapter 2 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 2 true cLin ⟨0, 0⟩,
       mkMuAdapter 2 cLin,
       mkUy2Adapter 2 cLin,
       mkEulerTaumAdapter ⟨0, 0⟩ c0 cy] none symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) 0 x ∨
      0 < cleanDerivLinTarget 2 true (qrToQ cLin : ℝ) 0 x ∨
      0 < muTarget 2 (qrToQ cLin : ℝ) x ∨
      0 < uy2Target 2 (qrToQ cLin : ℝ) x ∨
      0 < eulerTaumTarget 0 (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  have h0q : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  have hchk' : CheckLpTreeOK
      [mkCleanDerivLinAdapter 2 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 2 true cLin ⟨0, 0⟩,
       mkMuAdapter 2 cLin,
       mkUy2Adapter 2 cLin,
       gatedAdapter ok (mkEulerTaumAdapter ⟨0, 0⟩ c0 cy)] none symPairs root tree := by
    have hg := checkLpTreeOK_gate_list_of 4 ok
      [mkCleanDerivLinAdapter 2 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 2 true cLin ⟨0, 0⟩,
       mkMuAdapter 2 cLin,
       mkUy2Adapter 2 cLin,
       mkEulerTaumAdapter ⟨0, 0⟩ c0 cy] none tree symPairs root htags hchk
    dsimp only [List.mapIdx, List.mapIdx.go] at hg; exact hg
  set Fs : List ((Fin 6 → ℝ) → ℝ) :=
    [cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget 2 true (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget 2 (qrToQ cLin : ℝ),
     uy2Target 2 (qrToQ cLin : ℝ),
     eulerTaumTarget (qrToQ ⟨0, 0⟩ : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))]
  have hres := checkLpTreeOK_sound
    [mkCleanDerivLinAdapter 2 false cLin ⟨0, 0⟩,
     mkCleanDerivLinAdapter 2 true cLin ⟨0, 0⟩,
     mkMuAdapter 2 cLin,
     mkUy2Adapter 2 cLin,
     gatedAdapter ok (mkEulerTaumAdapter ⟨0, 0⟩ c0 cy)]
    Fs none root rfl (by
      intro idx mk F hmk hF
      match idx with
      | 0 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_cleanDerivLin 2 false cLin ⟨0, 0⟩ hcne root
      | 1 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_cleanDerivLin 2 true cLin ⟨0, 0⟩ hcne root
      | 2 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_mu 2 cLin hcne root
      | 3 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_uy2 2 cLin hcne root
      | 4 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_eulerTaum_tagged ⟨0, 0⟩ c0 cy ok allowLo allowHi root hcond hok hu1 hu2 hu3 hea
      | _ + 5 => simp only [List.getElem?_cons_succ, List.getElem?_nil] at hmk; cases hmk)
    tree symPairs root (fun _ h => h) hchk'
  intro x hx hsym
  obtain ⟨F, hFm, hFx⟩ := hres x hx hsym trivial
  simp only [Fs, List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl | rfl | rfl
  · left; rwa [h0q] at hFx
  · right; left; rwa [h0q] at hFx
  · right; right; left; exact hFx
  · right; right; right; left; exact hFx
  · right; right; right; right; rwa [h0q] at hFx

theorem fermat9_y56_taum_disj_of_tree (cLin c0 : QR) (cy : Fin 6 → QR) (hcne : cLin.n ≠ 0)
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
    (htags : treeTagsOkAt 8 ok tree = true)
    (hchk : CheckLpTreeOK
      [mkCleanDerivLinAdapter 1 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 1 true cLin ⟨0, 0⟩,
       mkMuAdapter 1 cLin,
       mkUy2Adapter 1 cLin,
       mkCleanDerivLinAdapter 2 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 2 true cLin ⟨0, 0⟩,
       mkMuAdapter 2 cLin,
       mkUy2Adapter 2 cLin,
       mkEulerTaumAdapter ⟨0, 0⟩ c0 cy] none symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      (0 < cleanDerivLinTarget 1 false (qrToQ cLin : ℝ) 0 x ∨
       0 < cleanDerivLinTarget 1 true (qrToQ cLin : ℝ) 0 x ∨
       0 < muTarget 1 (qrToQ cLin : ℝ) x ∨
       0 < uy2Target 1 (qrToQ cLin : ℝ) x) ∨
      (0 < cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) 0 x ∨
       0 < cleanDerivLinTarget 2 true (qrToQ cLin : ℝ) 0 x ∨
       0 < muTarget 2 (qrToQ cLin : ℝ) x ∨
       0 < uy2Target 2 (qrToQ cLin : ℝ) x) ∨
      0 < eulerTaumTarget 0 (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  have h0q : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  have hchk' : CheckLpTreeOK
      [mkCleanDerivLinAdapter 1 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 1 true cLin ⟨0, 0⟩,
       mkMuAdapter 1 cLin,
       mkUy2Adapter 1 cLin,
       mkCleanDerivLinAdapter 2 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 2 true cLin ⟨0, 0⟩,
       mkMuAdapter 2 cLin,
       mkUy2Adapter 2 cLin,
       gatedAdapter ok (mkEulerTaumAdapter ⟨0, 0⟩ c0 cy)] none symPairs root tree := by
    have hg := checkLpTreeOK_gate_list_of 8 ok
      [mkCleanDerivLinAdapter 1 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 1 true cLin ⟨0, 0⟩,
       mkMuAdapter 1 cLin,
       mkUy2Adapter 1 cLin,
       mkCleanDerivLinAdapter 2 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 2 true cLin ⟨0, 0⟩,
       mkMuAdapter 2 cLin,
       mkUy2Adapter 2 cLin,
       mkEulerTaumAdapter ⟨0, 0⟩ c0 cy] none tree symPairs root htags hchk
    dsimp only [List.mapIdx, List.mapIdx.go] at hg; exact hg
  set Fs : List ((Fin 6 → ℝ) → ℝ) :=
    [cleanDerivLinTarget 1 false (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget 1 true (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget 1 (qrToQ cLin : ℝ),
     uy2Target 1 (qrToQ cLin : ℝ),
     cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget 2 true (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget 2 (qrToQ cLin : ℝ),
     uy2Target 2 (qrToQ cLin : ℝ),
     eulerTaumTarget (qrToQ ⟨0, 0⟩ : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))]
  have hres := checkLpTreeOK_sound
    [mkCleanDerivLinAdapter 1 false cLin ⟨0, 0⟩,
     mkCleanDerivLinAdapter 1 true cLin ⟨0, 0⟩,
     mkMuAdapter 1 cLin,
     mkUy2Adapter 1 cLin,
     mkCleanDerivLinAdapter 2 false cLin ⟨0, 0⟩,
     mkCleanDerivLinAdapter 2 true cLin ⟨0, 0⟩,
     mkMuAdapter 2 cLin,
     mkUy2Adapter 2 cLin,
     gatedAdapter ok (mkEulerTaumAdapter ⟨0, 0⟩ c0 cy)]
    Fs none root rfl (by
      intro idx mk F hmk hF
      match idx with
      | 0 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_cleanDerivLin 1 false cLin ⟨0, 0⟩ hcne root
      | 1 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_cleanDerivLin 1 true cLin ⟨0, 0⟩ hcne root
      | 2 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_mu 1 cLin hcne root
      | 3 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_uy2 1 cLin hcne root
      | 4 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_cleanDerivLin 2 false cLin ⟨0, 0⟩ hcne root
      | 5 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_cleanDerivLin 2 true cLin ⟨0, 0⟩ hcne root
      | 6 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_mu 2 cLin hcne root
      | 7 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_uy2 2 cLin hcne root
      | 8 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF
        injection hmk with hmk
        injection hF with hF
        subst hmk
        subst hF
        exact spec_eulerTaum_tagged ⟨0, 0⟩ c0 cy ok allowLo allowHi root hcond hok hu1 hu2 hu3 hea
      | _ + 9 => simp only [List.getElem?_cons_succ, List.getElem?_nil] at hmk; cases hmk)
    tree symPairs root (fun _ h => h) hchk'
  intro x hx hsym
  obtain ⟨F, hFm, hFx⟩ := hres x hx hsym trivial
  simp only [Fs, List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; left; rwa [h0q] at hFx
  · left; right; left; rwa [h0q] at hFx
  · left; right; right; left; exact hFx
  · left; right; right; right; exact hFx
  · right; left; left; rwa [h0q] at hFx
  · right; left; right; left; rwa [h0q] at hFx
  · right; left; right; right; left; exact hFx
  · right; left; right; right; right; exact hFx
  · right; right; rwa [h0q] at hFx


theorem fermat5_slot2_taum_disj_of_analytic (cLin c0 : QR) (cy : Fin 6 → QR) (hcne : cLin.n ≠ 0)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkLpTreeAnalytic
      [.cleanDerivLin 2 false cLin, .cleanDerivLin 2 true cLin, .mu 2 cLin, .uy2 2 cLin, .eulerTaum0
        c0 cy]
      none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) 0 x ∨
      0 < cleanDerivLinTarget 2 true (qrToQ cLin : ℝ) 0 x ∨
      0 < muTarget 2 (qrToQ cLin : ℝ) x ∨
      0 < uy2Target 2 (qrToQ cLin : ℝ) x ∨
      0 < eulerTaumTarget 0 (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  set Fs : List ((Fin 6 → ℝ) → ℝ) :=
    [cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) 0, cleanDerivLinTarget 2 true (qrToQ cLin : ℝ) 0,
     muTarget 2 (qrToQ cLin : ℝ), uy2Target 2 (qrToQ cLin : ℝ),
     eulerTaumTarget 0 (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))]
  have hres := checkLpTreeAnalytic_sound
    [.cleanDerivLin 2 false cLin, .cleanDerivLin 2 true cLin, .mu 2 cLin, .uy2 2 cLin, .eulerTaum0
      c0 cy]
    Fs none root rfl (by
      intro idx sp F hsp hF
      match idx with
      | 0 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_cleanDerivLin 2 false cLin hcne root
      | 1 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_cleanDerivLin 2 true cLin hcne root
      | 2 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_mu 2 cLin hcne root
      | 3 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_uy2 2 cLin hcne root
      | 4 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_eulerTaum0 c0 cy root hpos hu1 hu2 hu3 hea
      | _ + 5 => simp only [List.getElem?_cons_succ, List.getElem?_nil] at hsp; cases hsp)
    tree symPairs root (fun _ h => h) hchk
  intro x hx hsym
  obtain ⟨F, hFm, hFx⟩ := hres x hx hsym trivial
  simp only [Fs, List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hFx
  · exact Or.inr (Or.inl hFx)
  · exact Or.inr (Or.inr (Or.inl hFx))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hFx)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hFx)))

theorem fermat9_y56_taum_disj_of_analytic (cLin c0 : QR) (cy : Fin 6 → QR) (hcne : cLin.n ≠ 0)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkLpTreeAnalytic
      [.cleanDerivLin 1 false cLin, .cleanDerivLin 1 true cLin, .mu 1 cLin, .uy2 1 cLin,
       .cleanDerivLin 2 false cLin, .cleanDerivLin 2 true cLin, .mu 2 cLin, .uy2 2 cLin, .eulerTaum0
         c0 cy]
      none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      (0 < cleanDerivLinTarget 1 false (qrToQ cLin : ℝ) 0 x ∨
       0 < cleanDerivLinTarget 1 true (qrToQ cLin : ℝ) 0 x ∨
       0 < muTarget 1 (qrToQ cLin : ℝ) x ∨
       0 < uy2Target 1 (qrToQ cLin : ℝ) x) ∨
      (0 < cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) 0 x ∨
       0 < cleanDerivLinTarget 2 true (qrToQ cLin : ℝ) 0 x ∨
       0 < muTarget 2 (qrToQ cLin : ℝ) x ∨
       0 < uy2Target 2 (qrToQ cLin : ℝ) x) ∨
      0 < eulerTaumTarget 0 (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  set Fs : List ((Fin 6 → ℝ) → ℝ) :=
    [cleanDerivLinTarget 1 false (qrToQ cLin : ℝ) 0, cleanDerivLinTarget 1 true (qrToQ cLin : ℝ) 0,
     muTarget 1 (qrToQ cLin : ℝ), uy2Target 1 (qrToQ cLin : ℝ),
     cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) 0, cleanDerivLinTarget 2 true (qrToQ cLin : ℝ) 0,
     muTarget 2 (qrToQ cLin : ℝ), uy2Target 2 (qrToQ cLin : ℝ),
     eulerTaumTarget 0 (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))]
  have hres := checkLpTreeAnalytic_sound
    [.cleanDerivLin 1 false cLin, .cleanDerivLin 1 true cLin, .mu 1 cLin, .uy2 1 cLin,
     .cleanDerivLin 2 false cLin, .cleanDerivLin 2 true cLin, .mu 2 cLin, .uy2 2 cLin, .eulerTaum0
       c0 cy]
    Fs none root rfl (by
      intro idx sp F hsp hF
      match idx with
      | 0 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_cleanDerivLin 1 false cLin hcne root
      | 1 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_cleanDerivLin 1 true cLin hcne root
      | 2 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_mu 1 cLin hcne root
      | 3 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_uy2 1 cLin hcne root
      | 4 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_cleanDerivLin 2 false cLin hcne root
      | 5 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_cleanDerivLin 2 true cLin hcne root
      | 6 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_mu 2 cLin hcne root
      | 7 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_uy2 2 cLin hcne root
      | 8 =>
        dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hsp hF
        injection hsp with hsp
        injection hF with hF
        subst hsp
        subst hF
        exact specAnalytic_eulerTaum0 c0 cy root hpos hu1 hu2 hu3 hea
      | _ + 9 => simp only [List.getElem?_cons_succ, List.getElem?_nil] at hsp; cases hsp)
    tree symPairs root (fun _ h => h) hchk
  intro x hx hsym
  obtain ⟨F, hFm, hFx⟩ := hres x hx hsym trivial
  simp only [Fs, List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; left; exact hFx
  · left; right; left; exact hFx
  · left; right; right; left; exact hFx
  · left; right; right; right; exact hFx
  · right; left; left; exact hFx
  · right; left; right; left; exact hFx
  · right; left; right; right; left; exact hFx
  · right; left; right; right; right; exact hFx
  · right; right; exact hFx

/-! ## 2. Shared `C3_s8_30_y4` (`muCore 0 > 0` + `dmPoly > 0` ⇒ `muCore c > 0` for all `c ≥ 0`) -/

theorem c3_mu0_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 1414213562373 / 500000000000 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < muCore 0 y1 y2 y3 y4 y5 y6 := by
  by_cases h23 : y2 ≤ y3
  · have hp := checkLpTreeExt_1_sound (.mu0 0) _ none box_C3_s8_30_y4_c3_mu0
      (specExt_mu0 0 _) [(1, 2)] tree_C3_s8_30_y4_c3_mu0 cert_C3_s8_30_y4_c3_mu0
      (vec6 y1 y2 y3 y4 y5 y6) (fun i => by
        fin_cases i <;>
          (dsimp [box_C3_s8_30_y4_c3_mu0, tBox, vec6]; simp only [qrToQ_def]; norm_num)
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6)
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23) trivial
    simpa [muTarget, Fin.val_zero, vec6] using hp
  · have hp := checkLpTreeExt_1_sound (.mu0 0) _ none box_C3_s8_30_y4_c3_mu0
      (specExt_mu0 0 _) [(1, 2)] tree_C3_s8_30_y4_c3_mu0 cert_C3_s8_30_y4_c3_mu0
      (vec6 y1 y3 y2 y4 y6 y5) (fun i => by
        fin_cases i <;>
          (dsimp [box_C3_s8_30_y4_c3_mu0, tBox, vec6]; simp only [qrToQ_def]; norm_num)
        · exact h1
        · exact h3
        · exact h2
        · exact h4
        · exact h6
        · exact h5)
      (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact le_of_not_ge h23) trivial
    simp only [muTarget, Fin.val_zero, vec6] at hp
    have heq : muCore 0 y1 y3 y2 y4 y6 y5 = muCore 0 y1 y2 y3 y4 y5 y6 := by
      unfold muCore mPolyCore mpPolyCore deltaX4; simp only [↓reduceIte]; ring
    linarith

theorem c3_mu_nonneg_of_pos_c {c y1 y2 y3 y4 y5 y6 : ℝ} (hc : 0 < c)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 1414213562373 / 500000000000 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 ≤ muCore c y1 y2 y3 y4 y5 y6 := by
  have hmu0 := c3_mu0_pos h1 h2 h3 h4 h5 h6
  have hdm : 0 < Kepler.Nli.LpCompact.CloseW1.dmPoly (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 *
    y5) (y6 * y6) := by
    have h := Kepler.Nli.LpCompact.CloseW1.dmSlotCornersOkB_sound 0 box_C3_s8_30_y4_c3_mu0
      (by decide +kernel)
      (vec6 y1 y2 y3 y4 y5 y6) (fun i => by
        fin_cases i <;>
          (dsimp [box_C3_s8_30_y4_c3_mu0, tBox, vec6]; simp only [qrToQ_def]; norm_num)
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6)
    simpa [Kepler.Nli.LpCompact.CloseW1.dmPolySlot, vec6] using h
  have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 := deltaY_pos_252_30_4 h1 h2 h3 ⟨by linarith [h4.1], h4.2⟩
    h5 h6
  have hu : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) :=
    upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hne : c ≠ 0 := ne_of_gt hc
  unfold muCore at hmu0 ⊢
  simp only [↓reduceIte, hne] at hmu0 ⊢
  have hu_eq : 4 * (y2 * y2 * (y3 * y3)) - (y2 * y2 + y3 * y3 - y4 * y4) * (y2 * y2 + y3 * y3 - y4 *
    y4) =
      upsX (y2 * y2) (y3 * y3) (y4 * y4) := by unfold upsX; ring
  have hdm_eq : y1 * y1 * (y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) -
      y2 * y2 * ((y1 * y1 + y3 * y3 - y5 * y5) * (y1 * y1 + y3 * y3 - y5 * y5)) -
      y3 * y3 * ((y1 * y1 + y2 * y2 - y6 * y6) * (y1 * y1 + y2 * y2 - y6 * y6)) +
      (y2 * y2 + y3 * y3) * ((y1 * y1 + y3 * y3 - y5 * y5) * (y1 * y1 + y2 * y2 - y6 * y6)) =
      Kepler.Nli.LpCompact.CloseW1.dmPoly (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 *
        y6) := by
    unfold Kepler.Nli.LpCompact.CloseW1.dmPoly; ring
  rw [hu_eq, hdm_eq]
  have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr hD
  have hy2 : 0 < y2 := (by linarith); have hy3 : 0 < y3 := (by linarith); have hy4 : 0 < y4 := by
    linarith
  have ht1 : 0 < 2 * (mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 * (2 * (y2 * y2 + y3 *
    y3 - y4 * y4)) -
      mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 * upsX (y2 * y2) (y3 * y3) (y4 * y4))
        *
      (upsX (y2 * y2) (y3 * y3) (y4 * y4))⁻¹ := by
    rw [hu_eq] at hmu0; positivity
  have ht2 : 0 < c * ((y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4)) *
      (Kepler.Nli.LpCompact.CloseW1.dmPoly (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 *
        y6) *
        (y4 * (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))⁻¹)) := by positivity
  linarith

/-! ## 3. Target Functions & Sharded Stage Lemmas (`7863247282@√8` & `5451229371@3`) -/

/-- The taum score shifted by the affine coefficients of the 78s8 inequality. -/
noncomputable def F78s8 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  taum y1 y2 y3 y4 y5 y6 + (6154 / 3125 : ℝ) +
    (-(3533 / 25000 : ℝ)) * y1 + (-(3533 / 50000 : ℝ)) * y2 + (-(3533 / 50000 : ℝ)) * y3 +
    (-(381 / 1000 : ℝ)) * y5 + (-(381 / 1000 : ℝ)) * y6

theorem F78s8_sym (y1 y2 y3 y4 y5 y6 : ℝ) :
    F78s8 y1 y3 y2 y4 y6 y5 = F78s8 y1 y2 y3 y4 y5 y6 := by
  unfold F78s8; rw [taum_swap23]; ring

/-- The taum score shifted by the affine coefficients of inequality 54. -/
noncomputable def F54 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  taum y1 y2 y3 y4 y5 y6 + (24691 / 12500 : ℝ) +
    (-(3533 / 25000 : ℝ)) * y1 + (-(3533 / 50000 : ℝ)) * y2 + (-(3533 / 50000 : ℝ)) * y3 +
    (-(19 / 50 : ℝ)) * y5 + (-(19 / 50 : ℝ)) * y6

theorem F54_sym (y1 y2 y3 y4 y5 y6 : ℝ) :
    F54 y1 y3 y2 y4 y6 y5 = F54 y1 y2 y3 y4 y5 y6 := by
  unfold F54; rw [taum_swap23]; ring


/-! ## 4. Generic 1D/2D Fermat Face Closures for `F78s8@√8` and `F54@3` -/

theorem face_pos_y6_edge {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {cLin C y1 y2 y3 y4 y5 : ℝ}
    (hcne : cLin ≠ 0)
    (hFeq : ∀ t6, F y1 y2 y3 y4 y5 t6 = taum y1 y2 y3 y4 y5 t6 + cLin * t6 + C)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 3) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25)
    (hlo : 0 < F y1 y2 y3 y4 y5 2) (hhi : 0 < F y1 y2 y3 y4 y5 (63 / 25))
    (hdisj : ∀ t6 ∈ Set.Ioo (2 : ℝ) (63 / 25),
      0 < cleanDerivLinCore cLin (rho y3) (rho y1) (rho y2) y3 y1 y2 t6 y4 y5 ∨
      0 < -cleanDerivLinCore cLin (rho y3) (rho y1) (rho y2) y3 y1 y2 t6 y4 y5 ∨
      0 < muCore cLin y3 y1 y2 t6 y4 y5 ∨
      0 < uy2Core cLin y3 y1 y2 t6 y4 y5 ∨
      0 < F y1 y2 y3 y4 y5 t6) :
    ∀ t6 ∈ Set.Icc (2 : ℝ) (63 / 25), 0 < F y1 y2 y3 y4 y5 t6 := by
  set g' : ℝ → ℝ := fun t6 => t6 * mPolyCore (rho y3) (rho y1) (rho y2) y3 y1 y2 t6 y4 y5 /
      (y1 * y2 * upsX (y1 * y1) (y2 * y2) (t6 * t6) * Real.sqrt (deltaY y3 y1 y2 t6 y4 y5)) + cLin
  refine pos_of_fermat_disj_1D (F := fun t6 => F y1 y2 y3 y4 y5 t6) (F' := g') (by norm_num) hlo hhi
    ?_ ?_
  · intro t6 ht6
    have hD : 0 < deltaY y3 y1 y2 t6 y4 y5 := by
      have : deltaY y3 y1 y2 t6 y4 y5 = deltaY y1 y2 y3 y4 y5 t6 := by unfold deltaY deltaX; ring
      rw [this]; exact deltaY_pos_252_30_4 h1 h2 h3 h4 h5 ht6
    have hu : 0 < upsX (y1 * y1) (y2 * y2) (t6 * t6) :=
      upsX_pos_tri (by linarith) (by linarith) (by linarith [ht6.1]) (by linarith [ht6.2]) (by
        linarith [ht6.1]) (by linarith [ht6.1])
    have ht := taumCombo_hasDerivAt_y4_M 0 y3 y1 y2 t6 y4 y5 (by linarith) (by linarith) (by
      linarith) (by linarith [ht6.1]) hD hu
    have hl : HasDerivAt (fun s => cLin * s + C) cLin t6 := by
      have h1' : HasDerivAt (fun s => cLin * s + C) (cLin * 1 + 0) t6 := ((hasDerivAt_id
        t6).const_mul cLin).add (hasDerivAt_const t6 C); rwa [mul_one, add_zero] at h1'
    simp only [zero_mul, add_zero] at ht
    exact (ht.add hl).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      dsimp only [Pi.add_apply]
      rw [hFeq, taum_cyc2]
      ring)
  · intro t6 ht6
    rcases hdisj t6 ht6 with h | h | h | h | hF
    · have hD : 0 < deltaY y3 y1 y2 t6 y4 y5 := by
        have : deltaY y3 y1 y2 t6 y4 y5 = deltaY y1 y2 y3 y4 y5 t6 := by unfold deltaY deltaX; ring
        rw [this]; exact deltaY_pos_252_30_4 h1 h2 h3 h4 h5 (Set.Ioo_subset_Icc_self ht6)
      have hu : 0 < upsX (y1 * y1) (y2 * y2) (t6 * t6) :=
        upsX_pos_tri (by linarith) (by linarith) (by linarith [ht6.1]) (by linarith [ht6.2]) (by
          linarith [ht6.1]) (by linarith [ht6.1])
      exact Or.inr (fermat_slot_branch hcne (by linarith) (by linarith) (by linarith) (by linarith
        [ht6.1]) hD hu (Or.inl h))
    · have hD : 0 < deltaY y3 y1 y2 t6 y4 y5 := by
        have : deltaY y3 y1 y2 t6 y4 y5 = deltaY y1 y2 y3 y4 y5 t6 := by unfold deltaY deltaX; ring
        rw [this]; exact deltaY_pos_252_30_4 h1 h2 h3 h4 h5 (Set.Ioo_subset_Icc_self ht6)
      have hu : 0 < upsX (y1 * y1) (y2 * y2) (t6 * t6) :=
        upsX_pos_tri (by linarith) (by linarith) (by linarith [ht6.1]) (by linarith [ht6.2]) (by
          linarith [ht6.1]) (by linarith [ht6.1])
      exact Or.inr (fermat_slot_branch hcne (by linarith) (by linarith) (by linarith) (by linarith
        [ht6.1]) hD hu (Or.inr (Or.inl h)))
    · have hD : 0 < deltaY y3 y1 y2 t6 y4 y5 := by
        have : deltaY y3 y1 y2 t6 y4 y5 = deltaY y1 y2 y3 y4 y5 t6 := by unfold deltaY deltaX; ring
        rw [this]; exact deltaY_pos_252_30_4 h1 h2 h3 h4 h5 (Set.Ioo_subset_Icc_self ht6)
      have hu : 0 < upsX (y1 * y1) (y2 * y2) (t6 * t6) :=
        upsX_pos_tri (by linarith) (by linarith) (by linarith [ht6.1]) (by linarith [ht6.2]) (by
          linarith [ht6.1]) (by linarith [ht6.1])
      exact Or.inr (fermat_slot_branch hcne (by linarith) (by linarith) (by linarith) (by linarith
        [ht6.1]) hD hu (Or.inr (Or.inr (Or.inl h))))
    · have hD : 0 < deltaY y3 y1 y2 t6 y4 y5 := by
        have : deltaY y3 y1 y2 t6 y4 y5 = deltaY y1 y2 y3 y4 y5 t6 := by unfold deltaY deltaX; ring
        rw [this]; exact deltaY_pos_252_30_4 h1 h2 h3 h4 h5 (Set.Ioo_subset_Icc_self ht6)
      have hu : 0 < upsX (y1 * y1) (y2 * y2) (t6 * t6) :=
        upsX_pos_tri (by linarith) (by linarith) (by linarith [ht6.1]) (by linarith [ht6.2]) (by
          linarith [ht6.1]) (by linarith [ht6.1])
      exact Or.inr (fermat_slot_branch hcne (by linarith) (by linarith) (by linarith) (by linarith
        [ht6.1]) hD hu (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inl hF

theorem face_pos_y56_square {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {cLin C y1 y2 y3 y4 : ℝ}
    (hcne : cLin ≠ 0)
    (hFeq : ∀ t5 t6, F y1 y2 y3 y4 t5 t6 = taum y1 y2 y3 y4 t5 t6 + cLin * t5 + cLin * t6 + C)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 3)
    (hbdr : ∀ t5 ∈ Set.Icc (2 : ℝ) (63 / 25), ∀ t6 ∈ Set.Icc (2 : ℝ) (63 / 25),
      (t5 = 2 ∨ t5 = 63 / 25 ∨ t6 = 2 ∨ t6 = 63 / 25) → 0 < F y1 y2 y3 y4 t5 t6)
    (hdisj : ∀ t5 ∈ Set.Ioo (2 : ℝ) (63 / 25), ∀ t6 ∈ Set.Ioo (2 : ℝ) (63 / 25),
      (0 < cleanDerivLinCore cLin (rho y2) (rho y3) (rho y1) y2 y3 y1 t5 t6 y4 ∨
       0 < -cleanDerivLinCore cLin (rho y2) (rho y3) (rho y1) y2 y3 y1 t5 t6 y4 ∨
       0 < muCore cLin y2 y3 y1 t5 t6 y4 ∨
       0 < uy2Core cLin y2 y3 y1 t5 t6 y4) ∨
      (0 < cleanDerivLinCore cLin (rho y3) (rho y1) (rho y2) y3 y1 y2 t6 y4 t5 ∨
       0 < -cleanDerivLinCore cLin (rho y3) (rho y1) (rho y2) y3 y1 y2 t6 y4 t5 ∨
       0 < muCore cLin y3 y1 y2 t6 y4 t5 ∨
       0 < uy2Core cLin y3 y1 y2 t6 y4 t5) ∨
      0 < F y1 y2 y3 y4 t5 t6) :
    ∀ t5 ∈ Set.Icc (2 : ℝ) (63 / 25), ∀ t6 ∈ Set.Icc (2 : ℝ) (63 / 25), 0 < F y1 y2 y3 y4 t5 t6 :=
      by
  set F1 : ℝ → ℝ → ℝ := fun t5 t6 => t5 * mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t5 t6 y4 /
      (y3 * y1 * upsX (y3 * y3) (y1 * y1) (t5 * t5) * Real.sqrt (deltaY y2 y3 y1 t5 t6 y4)) + cLin
  set F2 : ℝ → ℝ → ℝ := fun t5 t6 => t6 * mPolyCore (rho y3) (rho y1) (rho y2) y3 y1 y2 t6 y4 t5 /
      (y1 * y2 * upsX (y1 * y1) (y2 * y2) (t6 * t6) * Real.sqrt (deltaY y3 y1 y2 t6 y4 t5)) + cLin
  refine pos_of_fermat_disj_2D (F := fun t5 t6 => F y1 y2 y3 y4 t5 t6) (F1 := F1) (F2 := F2) (by
    norm_num) (by norm_num) ?_ hbdr ?_ ?_ ?_
  · have hc := continuousOn_taum_y56 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (c5 := cLin) (c6 :=
    cLin) (C := C)
      (a5 := 2) (b5 := 63 / 25) (a6 := 2) (b6 := 63 / 25) (by linarith) (by linarith) (by linarith)
      (fun p hp => deltaY_pos_252_30_4 h1 h2 h3 h4 hp.1 hp.2)
    exact hc.congr fun p _ => hFeq p.1 p.2
  · intro t5 ht5 t6 ht6
    have hD : 0 < deltaY y2 y3 y1 t5 t6 y4 := by
      have : deltaY y2 y3 y1 t5 t6 y4 = deltaY y1 y2 y3 y4 t5 t6 := by unfold deltaY deltaX; ring
      rw [this]; exact deltaY_pos_252_30_4 h1 h2 h3 h4 ht5 ht6
    have hu : 0 < upsX (y3 * y3) (y1 * y1) (t5 * t5) :=
      upsX_pos_tri (by linarith) (by linarith) (by linarith [ht5.1]) (by linarith [ht5.2]) (by
        linarith [ht5.1]) (by linarith [ht5.1])
    have ht := taumCombo_hasDerivAt_y4_M 0 y2 y3 y1 t5 t6 y4 (by linarith) (by linarith) (by
      linarith) (by linarith [ht5.1]) hD hu
    have hl : HasDerivAt (fun s => cLin * s + (cLin * t6 + C)) cLin t5 := by
      have h1' : HasDerivAt (fun s => cLin * s + (cLin * t6 + C)) (cLin * 1 + 0) t5 :=
        ((hasDerivAt_id t5).const_mul cLin).add (hasDerivAt_const t5 (cLin * t6 + C)); rwa [mul_one,
        add_zero] at h1'
    simp only [zero_mul, add_zero] at ht
    exact (ht.add hl).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      dsimp only [Pi.add_apply]
      rw [hFeq, taum_cyc]
      ring)
  · intro t5 ht5 t6 ht6
    have hD : 0 < deltaY y3 y1 y2 t6 y4 t5 := by
      have : deltaY y3 y1 y2 t6 y4 t5 = deltaY y1 y2 y3 y4 t5 t6 := by unfold deltaY deltaX; ring
      rw [this]; exact deltaY_pos_252_30_4 h1 h2 h3 h4 ht5 ht6
    have hu : 0 < upsX (y1 * y1) (y2 * y2) (t6 * t6) :=
      upsX_pos_tri (by linarith) (by linarith) (by linarith [ht6.1]) (by linarith [ht6.2]) (by
        linarith [ht6.1]) (by linarith [ht6.1])
    have ht := taumCombo_hasDerivAt_y4_M 0 y3 y1 y2 t6 y4 t5 (by linarith) (by linarith) (by
      linarith) (by linarith [ht6.1]) hD hu
    have hl : HasDerivAt (fun s => cLin * s + (cLin * t5 + C)) cLin t6 := by
      have h1' : HasDerivAt (fun s => cLin * s + (cLin * t5 + C)) (cLin * 1 + 0) t6 :=
        ((hasDerivAt_id t6).const_mul cLin).add (hasDerivAt_const t6 (cLin * t5 + C)); rwa [mul_one,
        add_zero] at h1'
    simp only [zero_mul, add_zero] at ht
    exact (ht.add hl).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      dsimp only [Pi.add_apply]
      rw [hFeq, taum_cyc2]
      ring)
  · intro t5 ht5 t6 ht6
    rcases hdisj t5 ht5 t6 ht6 with hd1 | hd2 | hF
    · have hD : 0 < deltaY y2 y3 y1 t5 t6 y4 := by
        have : deltaY y2 y3 y1 t5 t6 y4 = deltaY y1 y2 y3 y4 t5 t6 := by unfold deltaY deltaX; ring
        rw [this]; exact deltaY_pos_252_30_4 h1 h2 h3 h4 (Set.Ioo_subset_Icc_self ht5)
          (Set.Ioo_subset_Icc_self ht6)
      have hu : 0 < upsX (y3 * y3) (y1 * y1) (t5 * t5) :=
        upsX_pos_tri (by linarith) (by linarith) (by linarith [ht5.1]) (by linarith [ht5.2]) (by
          linarith [ht5.1]) (by linarith [ht5.1])
      rcases fermat_slot_branch hcne (by linarith) (by linarith) (by linarith) (by linarith [ht5.1])
        hD hu hd1 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · have hD : 0 < deltaY y3 y1 y2 t6 y4 t5 := by
        have : deltaY y3 y1 y2 t6 y4 t5 = deltaY y1 y2 y3 y4 t5 t6 := by unfold deltaY deltaX; ring
        rw [this]; exact deltaY_pos_252_30_4 h1 h2 h3 h4 (Set.Ioo_subset_Icc_self ht5)
          (Set.Ioo_subset_Icc_self ht6)
      have hu : 0 < upsX (y1 * y1) (y2 * y2) (t6 * t6) :=
        upsX_pos_tri (by linarith) (by linarith) (by linarith [ht6.1]) (by linarith [ht6.2]) (by
          linarith [ht6.1]) (by linarith [ht6.1])
      rcases fermat_slot_branch hcne (by linarith) (by linarith) (by linarith) (by linarith [ht6.1])
        hD hu hd2 with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inl hF

end Kepler.Nli.LpCompact.W3
