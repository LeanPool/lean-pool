/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CloseW2TaumBase
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSound
public import LeanPool.Kepler.Nli.Engines.FermatPoly.Sound
public import LeanPool.Kepler.Nli.Certs.LpCompact.Fermat5DSound
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertR38248Uy26dY4
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertR38248Uy25d252
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertR38248Uy25dS8
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertW2Taum82B0
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertW2Taum82B1
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertW2Taum82B3
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertW2Taum82B2
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertNliLp8248508703Face3dS8LLS0

/-!
# Close W2Taum82

Wave W2 Taum closure for `nliLp_8248508703` (`lpIneqStatement_075`).
All 38 legacy Fermat shards (3,570 L) replaced by 3 pure-kernel `FermatPoly` certs (186 L).
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.W2

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_075)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.Engines.FermatPoly
open Kepler.Nli.LpCompact.Fermat5D (checkFermat5DTree_sound)
open Filter
open scoped Topology BigOperators


private noncomputable def F82 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  taum y1 y2 y3 y4 y5 y6 + (1182 / 625 : ℝ) +
    ((-(4 / 25 : ℝ)) * y1 + (-(23 / 200 : ℝ)) * y2 + (-(23 / 200 : ℝ)) * y3 +
     (-(3 / 50 : ℝ)) * y4 + (-(53 / 200 : ℝ)) * y5 + (-(53 / 200 : ℝ)) * y6)

private theorem F82_sym (y1 y2 y3 y4 y5 y6 : ℝ) :
    F82 y1 y3 y2 y4 y6 y5 = F82 y1 y2 y3 y4 y5 y6 := by
  unfold F82; rw [taum_swap23]; ring

private def ok82LL (sig : Nat) : Bool :=
  (sig % 4 == 0) && ((sig / 4) % 4 ≤ 1) && ((sig / 16) % 4 ≤ 1)

private def ok82LH (sig : Nat) : Bool :=
  (sig % 4 == 0) && ((sig / 4) % 4 ≤ 1) && ((sig / 16) % 4 == 0)

private def ok82HH (sig : Nat) : Bool := sig == 0

private def boxIn82BaseB (b : CBox6) : Bool :=
  qrLeB qr2 (b.lo 0) && qrLeB (b.hi 0) qr252 &&
  qrLeB qr2 (b.lo 1) && qrLeB (b.hi 1) qr252 &&
  qrLeB qr2 (b.lo 2) && qrLeB (b.hi 2) qr252 &&
  qrLeB qr252 (b.lo 3) && qrLeB (b.hi 3) qrS8Hi &&
  qrLeB qr2 (b.lo 4) && qrLeB (b.hi 4) qr252 &&
  qrLeB qr2 (b.lo 5) && qrLeB (b.hi 5) qr252

private def boxIn82LLB (b : CBox6) : Bool :=
  boxIn82BaseB b && qrLeB (b.hi 4) qr2 && qrLeB (b.hi 5) qr2

private def boxIn82LHB (b : CBox6) : Bool :=
  boxIn82BaseB b && qrLeB (b.hi 4) qr2

private theorem boxIn82BaseB_sound (b : CBox6) (hb : boxIn82BaseB b = true) :
    ∀ x, (tBox b).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      (63 / 25 ≤ x 3 ∧ x 3 ≤ 2828427124747 / 1000000000000) ∧
      (2 ≤ x 4 ∧ x 4 ≤ 63 / 25) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25) := by
  unfold boxIn82BaseB at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l0, u0⟩, l1⟩, u1⟩, l2⟩, u2⟩, l3⟩, u3⟩, l4⟩, u4⟩, l5⟩, u5⟩ := hb
  have hl0 := qrLeB_sound _ _ l0; rw [qr2_val] at hl0
  have hu0 := qrLeB_sound _ _ u0; rw [qr252_val] at hu0
  have hl1 := qrLeB_sound _ _ l1; rw [qr2_val] at hl1
  have hu1 := qrLeB_sound _ _ u1; rw [qr252_val] at hu1
  have hl2 := qrLeB_sound _ _ l2; rw [qr2_val] at hl2
  have hu2 := qrLeB_sound _ _ u2; rw [qr252_val] at hu2
  have hl3 := qrLeB_sound _ _ l3; rw [qr252_val] at hl3
  have hu3 := qrLeB_sound _ _ u3; rw [qrS8Hi_val] at hu3
  have hl4 := qrLeB_sound _ _ l4; rw [qr2_val] at hl4
  have hu4 := qrLeB_sound _ _ u4; rw [qr252_val] at hu4
  have hl5 := qrLeB_sound _ _ l5; rw [qr2_val] at hl5
  have hu5 := qrLeB_sound _ _ u5; rw [qr252_val] at hu5
  intro x hx
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx
    5
  dsimp [tBox] at h0 h1 h2 h3 h4 h5 hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 hl5 hu5; simp only
    [qrToQ_def] at h0 h1 h2 h3 h4 h5 hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 hl5 hu5
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem euler82_LL_of_box (b : CBox6) (sp : List (Fin 6 × Fin 6)) (t : LpTreeL2Plus)
    (hbase : boxIn82BaseB b = true)
    (hchk : checkLpTreeAnalytic [.eulerTaum0 ⟨(1182 : Int), 624⟩ (vec6 ⟨(-4 : Int), 24⟩ ⟨(-23 :
      Int), 199⟩ ⟨(-23 : Int), 199⟩ ⟨(-3 : Int), 49⟩ ⟨(-53 : Int), 199⟩ ⟨(-53 : Int), 199⟩)] none sp
      b t = true)
    {y1 y2 y3 y4 y5 y6 : ℝ} (hmem : (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6))
    (hsym : ∀ p ∈ sp, vec6 y1 y2 y3 y4 y5 y6 p.1 ≤ vec6 y1 y2 y3 y4 y5 y6 p.2) :
    0 < F82 y1 y2 y3 y4 y5 y6 := by
  have hb := boxIn82BaseB_sound b hbase
  have hp := eulerTaum0_pos_of_analytic ⟨(1182 : Int), 624⟩ (vec6 ⟨(-4 : Int), 24⟩ ⟨(-23 : Int),
    199⟩ ⟨(-23 : Int), 199⟩ ⟨(-3 : Int), 49⟩ ⟨(-53 : Int), 199⟩ ⟨(-53 : Int), 199⟩) none b
    (fun x hx => by obtain ⟨h0, h1, h2, _, _, _⟩ := hb x hx; exact ⟨by linarith, by linarith, by
      linarith⟩)
    (fun x hx => by
      obtain ⟨h0, h1, _, _, _, h5⟩ := hb x hx
      exact upsX_pos_tri (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith))
    (fun x hx => by
      obtain ⟨_, h1, h2, h3, _, _⟩ := hb x hx
      exact upsX_pos_tri (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith))
    (fun x hx => by
      obtain ⟨h0, _, h2, _, h4, _⟩ := hb x hx
      exact upsX_pos_tri (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith))
    (fun x hx => by
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb x hx
      exact twoEulerAY_pos_wide h0 h1 h2
        ⟨by linarith, by linarith⟩ ⟨h4.1, by linarith⟩ ⟨h5.1, by linarith⟩)
    sp t hchk _ hmem hsym trivial
  unfold eulerTaumTarget at hp
  simp only [Fin.sum_univ_six, vec6, qrToQ_def] at hp
  norm_num at hp
  unfold F82; linarith

private theorem euler82_LH_of_box (b : CBox6) (sp : List (Fin 6 × Fin 6)) (t : LpTreeL2Plus)
    (hbase : boxIn82BaseB b = true)
    (hchk : checkLpTreeAnalytic [.eulerTaum0 ⟨(1182 : Int), 624⟩ (vec6 ⟨(-4 : Int), 24⟩ ⟨(-23 :
      Int), 199⟩ ⟨(-23 : Int), 199⟩ ⟨(-3 : Int), 49⟩ ⟨(-53 : Int), 199⟩ ⟨(-53 : Int), 199⟩)] none sp
      b t = true)
    {y1 y2 y3 y4 y5 y6 : ℝ} (hmem : (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6))
    (hsym : ∀ p ∈ sp, vec6 y1 y2 y3 y4 y5 y6 p.1 ≤ vec6 y1 y2 y3 y4 y5 y6 p.2) :
    0 < F82 y1 y2 y3 y4 y5 y6 := by
  have hb := boxIn82BaseB_sound b hbase
  have hp := eulerTaum0_pos_of_analytic ⟨(1182 : Int), 624⟩ (vec6 ⟨(-4 : Int), 24⟩ ⟨(-23 : Int),
    199⟩ ⟨(-23 : Int), 199⟩ ⟨(-3 : Int), 49⟩ ⟨(-53 : Int), 199⟩ ⟨(-53 : Int), 199⟩) none b
    (fun x hx => by obtain ⟨h0, h1, h2, _, _, _⟩ := hb x hx; exact ⟨by linarith, by linarith, by
      linarith⟩)
    (fun x hx => by
      obtain ⟨h0, h1, _, _, _, h5⟩ := hb x hx
      exact upsX_pos_tri (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith))
    (fun x hx => by
      obtain ⟨_, h1, h2, h3, _, _⟩ := hb x hx
      exact upsX_pos_tri (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith))
    (fun x hx => by
      obtain ⟨h0, _, h2, _, h4, _⟩ := hb x hx
      exact upsX_pos_tri (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith))
    (fun x hx => by
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb x hx
      exact twoEulerAY_pos_wide h0 h1 h2
        ⟨by linarith, by linarith⟩ ⟨h4.1, by linarith⟩ ⟨h5.1, by linarith⟩)
    sp t hchk _ hmem hsym trivial
  unfold eulerTaumTarget at hp
  simp only [Fin.sum_univ_six, vec6, qrToQ_def] at hp
  norm_num at hp
  unfold F82; linarith

private theorem euler82_HH_of_box (b : CBox6) (sp : List (Fin 6 × Fin 6)) (t : LpTreeL2Plus)
    (hbase : boxIn82BaseB b = true)
    (hchk : checkLpTreeAnalytic [.eulerTaum0 ⟨(1182 : Int), 624⟩ (vec6 ⟨(-4 : Int), 24⟩ ⟨(-23 :
      Int), 199⟩ ⟨(-23 : Int), 199⟩ ⟨(-3 : Int), 49⟩ ⟨(-53 : Int), 199⟩ ⟨(-53 : Int), 199⟩)] none sp
      b t = true)
    {y1 y2 y3 y4 y5 y6 : ℝ} (hmem : (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6))
    (hsym : ∀ p ∈ sp, vec6 y1 y2 y3 y4 y5 y6 p.1 ≤ vec6 y1 y2 y3 y4 y5 y6 p.2) :
    0 < F82 y1 y2 y3 y4 y5 y6 := by
  have hb := boxIn82BaseB_sound b hbase
  have hp := eulerTaum0_pos_of_analytic ⟨(1182 : Int), 624⟩ (vec6 ⟨(-4 : Int), 24⟩ ⟨(-23 : Int),
    199⟩ ⟨(-23 : Int), 199⟩ ⟨(-3 : Int), 49⟩ ⟨(-53 : Int), 199⟩ ⟨(-53 : Int), 199⟩) none b
    (fun x hx => by obtain ⟨h0, h1, h2, _, _, _⟩ := hb x hx; exact ⟨by linarith, by linarith, by
      linarith⟩)
    (fun x hx => by
      obtain ⟨h0, h1, _, _, _, h5⟩ := hb x hx
      exact upsX_pos_tri (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith))
    (fun x hx => by
      obtain ⟨_, h1, h2, h3, _, _⟩ := hb x hx
      exact upsX_pos_tri (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith))
    (fun x hx => by
      obtain ⟨h0, _, h2, _, h4, _⟩ := hb x hx
      exact upsX_pos_tri (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith))
    (fun x hx => by
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb x hx
      exact twoEulerAY_pos_wide h0 h1 h2
        ⟨by linarith, by linarith⟩ ⟨h4.1, by linarith⟩ ⟨h5.1, by linarith⟩)
    sp t hchk _ hmem hsym trivial
  unfold eulerTaumTarget at hp
  simp only [Fin.sum_univ_six, vec6, qrToQ_def] at hp
  norm_num at hp
  unfold F82; linarith


private theorem uy2_82_6d_y4 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) (h23 : y2 ≤ y3) :
    0 < uy2Core (-(3 / 50 : ℝ)) y1 y2 y3 y4 y5 y6 := by
  have hcl : (qrToQ cLin_R3_8248_uy2_6d_y4 : ℝ) = -(3 / 50 : ℝ) := by
    dsimp [cLin_R3_8248_uy2_6d_y4]; simp only [qrToQ_def]; norm_num
  have hmem : (tBox box_R3_8248_uy2_6d_y4).mem (vec6 y1 y2 y3 y4 y5 y6) := fun i => by
    fin_cases i <;> (dsimp [box_R3_8248_uy2_6d_y4, tBox, vec6]; simp only [qrToQ_def]; norm_num)
    · exact hb1
    · exact hb2
    · exact hb3
    · exact ⟨hb4.1, by linarith [hb4.2]⟩
    · exact hb5
    · exact hb6
  have hsym : ∀ p ∈ sym_R3_8248_uy2_6d_y4, vec6 y1 y2 y3 y4 y5 y6 p.1 ≤ vec6 y1 y2 y3 y4 y5 y6 p.2
    := by
    intro p hp; simp only [sym_R3_8248_uy2_6d_y4, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact h23
  have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    deltaY_pos_252_30_4 hb1 hb2 hb3 ⟨by linarith [hb4.1], by linarith [hb4.2]⟩ hb5 hb6
  have hp := checkFermatTree_sound 0 cLin_R3_8248_uy2_6d_y4 sym_R3_8248_uy2_6d_y4
    box_R3_8248_uy2_6d_y4 tree_R3_8248_uy2_6d_y4 cert_R3_8248_uy2_6d_y4
    (vec6 y1 y2 y3 y4 y5 y6) hmem hsym (by simpa [vec6] using hD)
  simpa [uy2Target, vec6, hcl] using hp

private theorem uy2_82_5d_252 {y1 y2 y3 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < uy2Core (-(53 / 200 : ℝ)) y2 y3 y1 y5 y6 (63 / 25) := by
  have hcl : (qrToQ cLin_R3_8248_uy2_5d_252 : ℝ) = -(53 / 200 : ℝ) := by
    dsimp [cLin_R3_8248_uy2_5d_252]; simp only [qrToQ_def]; norm_num
  have hmem : (tBox box_R3_8248_uy2_5d_252).mem (vec6 y1 y2 y3 (63 / 25) y5 y6) := fun i => by
    fin_cases i <;> (dsimp [box_R3_8248_uy2_5d_252, tBox, vec6]; simp only [qrToQ_def]; norm_num)
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb5
    · exact hb6
  have hD : 0 < deltaY y1 y2 y3 (63 / 25) y5 y6 :=
    deltaY_pos_252_30_4 hb1 hb2 hb3 ⟨by norm_num, by norm_num⟩ hb5 hb6
  have hp := checkFermat5DTree_sound 2 1 cLin_R3_8248_uy2_5d_252 sym_R3_8248_uy2_5d_252
    box_R3_8248_uy2_5d_252 tree_R3_8248_uy2_5d_252 cert_R3_8248_uy2_5d_252
    (vec6 y1 y2 y3 (63 / 25) y5 y6) hmem (fun _ h => by cases h) (by simpa [vec6] using hD)
  simpa [uy2Target, vec6, hcl] using hp

private theorem uy2_82_5d_s8 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb4 : 1414213562373 / 500000000000 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < uy2Core (-(53 / 200 : ℝ)) y2 y3 y1 y5 y6 y4 := by
  have hcl : (qrToQ cLin_R3_8248_uy2_5d_s8 : ℝ) = -(53 / 200 : ℝ) := by
    dsimp [cLin_R3_8248_uy2_5d_s8]; simp only [qrToQ_def]; norm_num
  have hmem : (tBox box_R3_8248_uy2_5d_s8).mem (vec6 y1 y2 y3 y4 y5 y6) := fun i => by
    fin_cases i <;> (dsimp [box_R3_8248_uy2_5d_s8, tBox, vec6]; simp only [qrToQ_def]; norm_num)
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hb6
  have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    deltaY_pos_252_30_4 hb1 hb2 hb3 ⟨by linarith [hb4.1], by linarith [hb4.2]⟩ hb5 hb6
  have hp := checkFermat5DTree_sound 0 1 cLin_R3_8248_uy2_5d_s8 sym_R3_8248_uy2_5d_s8
    box_R3_8248_uy2_5d_s8 tree_R3_8248_uy2_5d_s8 cert_R3_8248_uy2_5d_s8
    (vec6 y1 y2 y3 y4 y5 y6) hmem (fun _ h => by cases h) (by simpa [vec6] using hD)
  simpa [uy2Target, vec6, hcl] using hp

private theorem s7_82_face_252_LL {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 2 ≤ y5 ∧ y5 ≤ 2) (hb6 : 2 ≤ y6 ∧ y6 ≤ 2) (h23 : y2 ≤ y3) :
    0 < F82 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), boxIn82BaseB b = true →
      checkLpTreeAnalytic [.eulerTaum0 ⟨(1182 : Int), 624⟩ (vec6 ⟨(-4 : Int), 24⟩ ⟨(-23 : Int), 199⟩
        ⟨(-23 : Int), 199⟩ ⟨(-3 : Int), 49⟩ ⟨(-53 : Int), 199⟩ ⟨(-53 : Int), 199⟩)] none [(1, 2)] b
        t = true →
      (tBox b).mem x → 0 < F82 y1 y2 y3 y4 y5 y6 := fun b t hok hchk hmem => euler82_LL_of_box b
        [(1, 2)] t hok hchk hmem (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact h23)
  exact hrun box_nliLp_8248508703_face_3d_252_LL tree_nliLp_8248508703_face_3d_252_LL (by decide)
    cert_nliLp_8248508703_face_3d_252_LL fun i => by
    fin_cases i <;>
      (dsimp [x, box_nliLp_8248508703_face_3d_252_LL, tBox, vec6];
        simp only [qrToQ_def]; norm_num)
    · exact ⟨hb1.1, hb1.2⟩
    · exact ⟨hb2.1, hb2.2⟩
    · exact ⟨hb3.1, hb3.2⟩
    · exact ⟨hb4.1, hb4.2⟩
    · exact ⟨hb5.1, hb5.2⟩
    · exact ⟨hb6.1, hb6.2⟩

private theorem s8_82_face_252_LH {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 2 ≤ y5 ∧ y5 ≤ 2) (hb6 : 63 / 25 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < F82 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), boxIn82BaseB b = true →
      checkLpTreeAnalytic [.eulerTaum0 ⟨(1182 : Int), 624⟩ (vec6 ⟨(-4 : Int), 24⟩ ⟨(-23 : Int), 199⟩
        ⟨(-23 : Int), 199⟩ ⟨(-3 : Int), 49⟩ ⟨(-53 : Int), 199⟩ ⟨(-53 : Int), 199⟩)] none [] b t =
        true →
      (tBox b).mem x → 0 < F82 y1 y2 y3 y4 y5 y6 := fun b t hok hchk hmem => euler82_LH_of_box b []
        t hok hchk hmem (fun _ h => by cases h)
  by_cases hc_0_8341 : y1 ≤ (113 / 50 : ℝ)
  · exact hrun box_nliLp_8248508703_face_3d_252_LH_s0 tree_nliLp_8248508703_face_3d_252_LH_s0 (by
    decide) cert_nliLp_8248508703_face_3d_252_LH_s0 fun i => by
      fin_cases i <;>
        (dsimp [x, box_nliLp_8248508703_face_3d_252_LH_s0, tBox, vec6];
          simp only [qrToQ_def]; norm_num)
      · exact ⟨hb1.1, hc_0_8341⟩
      · exact ⟨hb2.1, hb2.2⟩
      · exact ⟨hb3.1, hb3.2⟩
      · exact ⟨hb4.1, hb4.2⟩
      · exact ⟨hb5.1, hb5.2⟩
      · exact ⟨hb6.1, hb6.2⟩
  · exact hrun box_nliLp_8248508703_face_3d_252_LH_s1 tree_nliLp_8248508703_face_3d_252_LH_s1 (by
    decide) cert_nliLp_8248508703_face_3d_252_LH_s1 fun i => by
      fin_cases i <;>
        (dsimp [x, box_nliLp_8248508703_face_3d_252_LH_s1, tBox, vec6];
          simp only [qrToQ_def]; norm_num)
      · exact ⟨le_of_not_ge hc_0_8341, hb1.2⟩
      · exact ⟨hb2.1, hb2.2⟩
      · exact ⟨hb3.1, hb3.2⟩
      · exact ⟨hb4.1, hb4.2⟩
      · exact ⟨hb5.1, hb5.2⟩
      · exact ⟨hb6.1, hb6.2⟩

private theorem s9_82_face_252_HH {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 63 / 25 ≤ y5 ∧ y5 ≤ 63 / 25) (hb6 : 63 / 25 ≤ y6 ∧ y6 ≤ 63 / 25) (h23 : y2 ≤ y3) :
    0 < F82 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), boxIn82BaseB b = true →
      checkLpTreeAnalytic [.eulerTaum0 ⟨(1182 : Int), 624⟩ (vec6 ⟨(-4 : Int), 24⟩ ⟨(-23 : Int), 199⟩
        ⟨(-23 : Int), 199⟩ ⟨(-3 : Int), 49⟩ ⟨(-53 : Int), 199⟩ ⟨(-53 : Int), 199⟩)] none [(1, 2)] b
        t = true →
      (tBox b).mem x → 0 < F82 y1 y2 y3 y4 y5 y6 := fun b t hok hchk hmem => euler82_HH_of_box b
        [(1, 2)] t hok hchk hmem (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact h23)
  exact hrun box_nliLp_8248508703_face_3d_252_HH tree_nliLp_8248508703_face_3d_252_HH (by decide)
    cert_nliLp_8248508703_face_3d_252_HH fun i => by
    fin_cases i <;>
      (dsimp [x, box_nliLp_8248508703_face_3d_252_HH, tBox, vec6];
        simp only [qrToQ_def]; norm_num)
    · exact ⟨hb1.1, hb1.2⟩
    · exact ⟨hb2.1, hb2.2⟩
    · exact ⟨hb3.1, hb3.2⟩
    · exact ⟨hb4.1, hb4.2⟩
    · exact ⟨hb5.1, hb5.2⟩
    · exact ⟨hb6.1, hb6.2⟩

private theorem s10_82_face_s8_LL {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb4 : 1414213562373 / 500000000000 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (hb5 : 2 ≤ y5 ∧ y5 ≤ 2) (hb6 : 2 ≤ y6 ∧ y6 ≤ 2) (h23 : y2 ≤ y3) :
    0 < F82 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), boxIn82BaseB b = true →
      checkLpTreeAnalytic [.eulerTaum0 ⟨(1182 : Int), 624⟩ (vec6 ⟨(-4 : Int), 24⟩ ⟨(-23 : Int), 199⟩
        ⟨(-23 : Int), 199⟩ ⟨(-3 : Int), 49⟩ ⟨(-53 : Int), 199⟩ ⟨(-53 : Int), 199⟩)] none [(1, 2)] b
        t = true →
      (tBox b).mem x → 0 < F82 y1 y2 y3 y4 y5 y6 := fun b t hok hchk hmem => euler82_LL_of_box b
        [(1, 2)] t hok hchk hmem (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact h23)
  by_cases hc_0_1296 : y1 ≤ (113 / 50 : ℝ)
  · by_cases hc_1_6057 : y2 ≤ (113 / 50 : ℝ)
    · exact hrun box_nliLp_8248508703_face_3d_s8_LL_s0 tree_nliLp_8248508703_face_3d_s8_LL_s0 (by
      decide) cert_nliLp_8248508703_face_3d_s8_LL_s0 fun i => by
        fin_cases i <;>
          (dsimp [x, box_nliLp_8248508703_face_3d_s8_LL_s0, tBox, vec6];
            simp only [qrToQ_def]; norm_num)
        · exact ⟨hb1.1, hc_0_1296⟩
        · exact ⟨hb2.1, hc_1_6057⟩
        · exact ⟨hb3.1, hb3.2⟩
        · exact ⟨hb4.1, hb4.2⟩
        · exact ⟨hb5.1, hb5.2⟩
        · exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_8248508703_face_3d_s8_LL_s1 tree_nliLp_8248508703_face_3d_s8_LL_s1 (by
      decide) cert_nliLp_8248508703_face_3d_s8_LL_s1 fun i => by
        fin_cases i <;>
          (dsimp [x, box_nliLp_8248508703_face_3d_s8_LL_s1, tBox, vec6];
            simp only [qrToQ_def]; norm_num)
        · exact ⟨hb1.1, hc_0_1296⟩
        · exact ⟨le_of_not_ge hc_1_6057, hb2.2⟩
        · exact ⟨hb3.1, hb3.2⟩
        · exact ⟨hb4.1, hb4.2⟩
        · exact ⟨hb5.1, hb5.2⟩
        · exact ⟨hb6.1, hb6.2⟩
  · exact hrun box_nliLp_8248508703_face_3d_s8_LL_s2 tree_nliLp_8248508703_face_3d_s8_LL_s2 (by
    decide) cert_nliLp_8248508703_face_3d_s8_LL_s2 fun i => by
      fin_cases i <;>
        (dsimp [x, box_nliLp_8248508703_face_3d_s8_LL_s2, tBox, vec6];
          simp only [qrToQ_def]; norm_num)
      · exact ⟨le_of_not_ge hc_0_1296, hb1.2⟩
      · exact ⟨hb2.1, hb2.2⟩
      · exact ⟨hb3.1, hb3.2⟩
      · exact ⟨hb4.1, hb4.2⟩
      · exact ⟨hb5.1, hb5.2⟩
      · exact ⟨hb6.1, hb6.2⟩

private theorem s11_82_face_s8_LH {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb4 : 1414213562373 / 500000000000 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (hb5 : 2 ≤ y5 ∧ y5 ≤ 2) (hb6 : 63 / 25 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < F82 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), boxIn82BaseB b = true →
      checkLpTreeAnalytic [.eulerTaum0 ⟨(1182 : Int), 624⟩ (vec6 ⟨(-4 : Int), 24⟩ ⟨(-23 : Int), 199⟩
        ⟨(-23 : Int), 199⟩ ⟨(-3 : Int), 49⟩ ⟨(-53 : Int), 199⟩ ⟨(-53 : Int), 199⟩)] none [] b t =
        true →
      (tBox b).mem x → 0 < F82 y1 y2 y3 y4 y5 y6 := fun b t hok hchk hmem => euler82_LH_of_box b []
        t hok hchk hmem (fun _ h => by cases h)
  exact hrun box_nliLp_8248508703_face_3d_s8_LH tree_nliLp_8248508703_face_3d_s8_LH (by decide)
    cert_nliLp_8248508703_face_3d_s8_LH fun i => by
    fin_cases i <;>
      (dsimp [x, box_nliLp_8248508703_face_3d_s8_LH, tBox, vec6];
        simp only [qrToQ_def]; norm_num)
    · exact ⟨hb1.1, hb1.2⟩
    · exact ⟨hb2.1, hb2.2⟩
    · exact ⟨hb3.1, hb3.2⟩
    · exact ⟨hb4.1, hb4.2⟩
    · exact ⟨hb5.1, hb5.2⟩
    · exact ⟨hb6.1, hb6.2⟩

private theorem s12_82_face_s8_HH {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb4 : 1414213562373 / 500000000000 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (hb5 : 63 / 25 ≤ y5 ∧ y5 ≤ 63 / 25) (hb6 : 63 / 25 ≤ y6 ∧ y6 ≤ 63 / 25) (h23 : y2 ≤ y3) :
    0 < F82 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), boxIn82BaseB b = true →
      checkLpTreeAnalytic [.eulerTaum0 ⟨(1182 : Int), 624⟩ (vec6 ⟨(-4 : Int), 24⟩ ⟨(-23 : Int), 199⟩
        ⟨(-23 : Int), 199⟩ ⟨(-3 : Int), 49⟩ ⟨(-53 : Int), 199⟩ ⟨(-53 : Int), 199⟩)] none [(1, 2)] b
        t = true →
      (tBox b).mem x → 0 < F82 y1 y2 y3 y4 y5 y6 := fun b t hok hchk hmem => euler82_HH_of_box b
        [(1, 2)] t hok hchk hmem (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact h23)
  exact hrun box_nliLp_8248508703_face_3d_s8_HH tree_nliLp_8248508703_face_3d_s8_HH (by decide)
    cert_nliLp_8248508703_face_3d_s8_HH fun i => by
    fin_cases i <;>
      (dsimp [x, box_nliLp_8248508703_face_3d_s8_HH, tBox, vec6];
        simp only [qrToQ_def]; norm_num)
    · exact ⟨hb1.1, hb1.2⟩
    · exact ⟨hb2.1, hb2.2⟩
    · exact ⟨hb3.1, hb3.2⟩
    · exact ⟨hb4.1, hb4.2⟩
    · exact ⟨hb5.1, hb5.2⟩
    · exact ⟨hb6.1, hb6.2⟩


theorem lpW2_8248508703 : lpIneqStatement_075 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (2.0 : ℝ) = 2 := by norm_num
  have hfl1 : (2.52 : ℝ) = 63 / 25 := by norm_num
  have hfl2 : (0.1 : ℝ) = 1 / 10 := by norm_num
  have hfl3 : (0.265 : ℝ) = 53 / 200 := by norm_num
  have hfl4 : (4.0 : ℝ) = 4 := by norm_num
  have hfl5 : (0.06 : ℝ) = 3 / 50 := by norm_num
  have hfl6 : (0.16 : ℝ) = 4 / 25 := by norm_num
  have hfl7 : (0.115 : ℝ) = 23 / 200 := by norm_num
  have hfl8 : (0.0 : ℝ) = 0 := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  suffices hF : 0 < F82 y1 y2 y3 y4 y5 y6 by unfold F82 at hF; linarith
  have hs8_b : 1414213562373 / 500000000000 ≤ sqrt8 ∧ sqrt8 ≤ 2828427124747 / 1000000000000 :=
    ⟨lo5_le_sqrt8, sqrt8_le_hi⟩
  -- Helper: reduce y5 ∈ [2, 63/25] to endpoints `{2, 63/25}` using `uy2 > 0`!
  have hred_y5 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (63 / 25 ≤ a4 ∧ a4 ≤ 3) → (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      (∀ q ∈ Set.Ioo (2 : ℝ) (63 / 25), 0 < uy2Core (-(53 / 200 : ℝ)) a2 a3 a1 q a6 a4) →
      0 < F82 a1 a2 a3 a4 2 a6 → 0 < F82 a1 a2 a3 a4 (63 / 25) a6 →
      0 < F82 a1 a2 a3 a4 a5 a6 := by
    intro a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 huy hlo hhi
    have hmin := taum_min_at_endpoints_of_uy2 (cLin := -(53 / 200 : ℝ))
      (y1 := a2) (y2 := a3) (y3 := a1) (y5 := a6) (y6 := a4) (a := 2) (b := 63 / 25) (y4 := a5)
      (by linarith) (by linarith) (by linarith) (by norm_num)
      (fun q hq => by
        have : deltaY a2 a3 a1 q a6 a4 = deltaY a1 a2 a3 a4 q a6 := by unfold deltaY deltaX; ring
        rw [this]; exact deltaY_pos_252_30_4 h1 h2 h3 ⟨by linarith, h4.2⟩ hq h6)
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith
        [hq.2]) (by linarith [hq.1]) (by linarith [hq.1]))
      (fun q hq => le_of_lt (huy q hq)) h5
    rw [← taum_cyc a1 a2 a3 a4 2 a6, ← taum_cyc a1 a2 a3 a4 (63 / 25) a6, ← taum_cyc a1 a2 a3 a4 a5
      a6] at hmin
    have hmn : min (F82 a1 a2 a3 a4 2 a6) (F82 a1 a2 a3 a4 (63 / 25) a6) ≤ F82 a1 a2 a3 a4 a5 a6 :=
      by
      unfold F82
      rcases min_le_iff.mp hmin with h | h
      · exact le_trans (min_le_left _ _) (by linarith)
      · exact le_trans (min_le_right _ _) (by linarith)
    exact lt_of_lt_of_le (lt_min hlo hhi) hmn
  -- Slice 1: y4 = 63/25 (reduce y5 then y6 directly to 3D faces!)
  have h_252_all : ∀ a1 a2 a3 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      0 < F82 a1 a2 a3 (63 / 25) a5 a6 := by
    have h_LL : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤
      63 / 25) →
        0 < F82 a1 a2 a3 (63 / 25) 2 2 := fun a1 a2 a3 h1 h2 h3 => by
      by_cases h23 : a2 ≤ a3
      · exact s7_82_face_252_LL h1 h2 h3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ h23
      · rw [← F82_sym]; exact s7_82_face_252_LL h1 h3 h2 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl,
        le_rfl⟩ (le_of_not_ge h23)
    have h_LH : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤
      63 / 25) →
        0 < F82 a1 a2 a3 (63 / 25) 2 (63 / 25) := fun a1 a2 a3 h1 h2 h3 =>
      s8_82_face_252_LH h1 h2 h3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have h_HH : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤
      63 / 25) →
        0 < F82 a1 a2 a3 (63 / 25) (63 / 25) (63 / 25) := fun a1 a2 a3 h1 h2 h3 => by
      by_cases h23 : a2 ≤ a3
      · exact s9_82_face_252_HH h1 h2 h3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ h23
      · rw [← F82_sym]; exact s9_82_face_252_HH h1 h3 h2 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl,
        le_rfl⟩ (le_of_not_ge h23)
    intro a1 a2 a3 a5 a6 h1 h2 h3 h5 h6
    refine hred_y5 a1 a2 a3 (63 / 25) a5 a6 h1 h2 h3 ⟨le_rfl, by norm_num⟩ h5 h6
      (fun q hq => uy2_82_5d_252 h1 h2 h3 (Set.Ioo_subset_Icc_self hq) h6) ?_ ?_
    · rw [← F82_sym]
      refine hred_y5 a1 a3 a2 (63 / 25) a6 2 h1 h3 h2 ⟨le_rfl, by norm_num⟩ h6 ⟨le_rfl, by norm_num⟩
        (fun q hq => uy2_82_5d_252 h1 h3 h2 (Set.Ioo_subset_Icc_self hq) ⟨le_rfl, by norm_num⟩)
        (h_LL a1 a3 a2 h1 h3 h2) (by rw [← F82_sym]; exact h_LH a1 a2 a3 h1 h2 h3)
    · rw [← F82_sym]
      refine hred_y5 a1 a3 a2 (63 / 25) a6 (63 / 25) h1 h3 h2 ⟨le_rfl, by norm_num⟩ h6 ⟨by norm_num,
        le_rfl⟩
        (fun q hq => uy2_82_5d_252 h1 h3 h2 (Set.Ioo_subset_Icc_self hq) ⟨by norm_num, le_rfl⟩)
        (h_LH a1 a3 a2 h1 h3 h2) (h_HH a1 a3 a2 h1 h3 h2)
  -- Slice 2: y4 = sqrt8 (reduce y5 then y6 directly to 3D faces!)
  have h_s8_all : ∀ a1 a2 a3 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      0 < F82 a1 a2 a3 sqrt8 a5 a6 := by
    have h_LL : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤
      63 / 25) →
        0 < F82 a1 a2 a3 sqrt8 2 2 := fun a1 a2 a3 h1 h2 h3 => by
      by_cases h23 : a2 ≤ a3
      · exact s10_82_face_s8_LL h1 h2 h3 hs8_b ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ h23
      · rw [← F82_sym]
        exact s10_82_face_s8_LL h1 h3 h2 hs8_b ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ (le_of_not_ge h23)
    have h_LH : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤
      63 / 25) →
        0 < F82 a1 a2 a3 sqrt8 2 (63 / 25) := fun a1 a2 a3 h1 h2 h3 =>
      s11_82_face_s8_LH h1 h2 h3 hs8_b ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have h_HH : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤
      63 / 25) →
        0 < F82 a1 a2 a3 sqrt8 (63 / 25) (63 / 25) := fun a1 a2 a3 h1 h2 h3 => by
      by_cases h23 : a2 ≤ a3
      · exact s12_82_face_s8_HH h1 h2 h3 hs8_b ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ h23
      · rw [← F82_sym]
        exact s12_82_face_s8_HH h1 h3 h2 hs8_b ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ (le_of_not_ge h23)
    intro a1 a2 a3 a5 a6 h1 h2 h3 h5 h6
    refine hred_y5 a1 a2 a3 sqrt8 a5 a6 h1 h2 h3 ⟨by linarith [hs8_b.1], by linarith [hs8_b.2]⟩ h5
      h6
      (fun q hq => uy2_82_5d_s8 h1 h2 h3 hs8_b (Set.Ioo_subset_Icc_self hq) h6) ?_ ?_
    · rw [← F82_sym]
      refine hred_y5 a1 a3 a2 sqrt8 a6 2 h1 h3 h2 ⟨by linarith [hs8_b.1], by linarith [hs8_b.2]⟩ h6
        ⟨le_rfl, by norm_num⟩
        (fun q hq => uy2_82_5d_s8 h1 h3 h2 hs8_b (Set.Ioo_subset_Icc_self hq) ⟨le_rfl, by norm_num⟩)
        (h_LL a1 a3 a2 h1 h3 h2) (by rw [← F82_sym]; exact h_LH a1 a2 a3 h1 h2 h3)
    · rw [← F82_sym]
      refine hred_y5 a1 a3 a2 sqrt8 a6 (63 / 25) h1 h3 h2 ⟨by linarith [hs8_b.1], by linarith
        [hs8_b.2]⟩ h6 ⟨by norm_num, le_rfl⟩
        (fun q hq => uy2_82_5d_s8 h1 h3 h2 hs8_b (Set.Ioo_subset_Icc_self hq) ⟨by norm_num, le_rfl⟩)
        (h_LH a1 a3 a2 h1 h3 h2) (h_HH a1 a3 a2 h1 h3 h2)
  -- Final 1D `uy2` endpoint reduction in y4 ∈ [63/25, sqrt8] with WLOG y2 ≤ y3!
  suffices hord : ∀ b2 b3 b5 b6 : ℝ, (2 ≤ b2 ∧ b2 ≤ 63 / 25) → (2 ≤ b3 ∧ b3 ≤ 63 / 25) → b2 ≤ b3 →
      (2 ≤ b5 ∧ b5 ≤ 63 / 25) → (2 ≤ b6 ∧ b6 ≤ 63 / 25) → 0 < F82 y1 b2 b3 y4 b5 b6 by
    by_cases h23 : y2 ≤ y3
    · exact hord y2 y3 y5 y6 hy2 hy3 h23 hy5 hy6
    · rw [← F82_sym]; exact hord y3 y2 y6 y5 hy3 hy2 (le_of_not_ge h23) hy6 hy5
  intro b2 b3 b5 b6 hb2 hb3 h23 hb5 hb6
  have hmin := taum_min_at_endpoints_of_uy2 (cLin := -(3 / 50 : ℝ))
    (y1 := y1) (y2 := b2) (y3 := b3) (y5 := b5) (y6 := b6) (a := 63 / 25) (b := sqrt8) (y4 := y4)
    (by linarith) (by linarith) (by linarith) (by norm_num)
    (fun q hq => deltaY_pos_252_30_4 hy1 hb2 hb3 ⟨by linarith [hq.1], by linarith [hq.2, hs8_b.2]⟩
      hb5 hb6)
    (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2,
      hs8_b.2]) (by linarith [hq.1]) (by linarith [hq.1]))
    (fun q hq => le_of_lt (uy2_82_6d_y4 hy1 hb2 hb3 ⟨le_of_lt hq.1, le_trans (le_of_lt hq.2)
      hs8_b.2⟩ hb5 hb6 h23)) hy4
  have hlo := h_252_all y1 b2 b3 b5 b6 hy1 hb2 hb3 hb5 hb6
  have hhi := h_s8_all y1 b2 b3 b5 b6 hy1 hb2 hb3 hb5 hb6
  have hmn : min (F82 y1 b2 b3 (63 / 25) b5 b6) (F82 y1 b2 b3 sqrt8 b5 b6) ≤ F82 y1 b2 b3 y4 b5 b6
    := by
    unfold F82
    rcases min_le_iff.mp hmin with h | h
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
  exact lt_of_lt_of_le (lt_min hlo hhi) hmn

end Kepler.Nli.LpCompact.W2
