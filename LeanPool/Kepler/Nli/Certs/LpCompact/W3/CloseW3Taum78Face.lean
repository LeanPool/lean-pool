/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Wave W3 Taum √8-face closure (`F78s8_pos_at_sqrt8`) for `nliLp_7863247282`.
-/
module

public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CloseW3TaumBase
public import LeanPool.Kepler.Nli.Engines.FermatPoly.Sound
public import LeanPool.Kepler.Nli.Certs.LpCompact.Fermat5DSound
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertR378635dY6le226
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertR378635dY2ge226Y6ge226
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertNliLp7863247282Fermat5dY56S3
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertNliLp7863247282Fermat5dY56S11
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertNliLp7863247282Fermat4dY5hiS0
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertNliLp7863247282Fermat4dY5hiS1
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertNliLp7863247282Fermat4dY5hiS2
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertNliLp7863247282Fermat4dY5hiS3
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertNliLp7863247282Fermat4dY5hiS4
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertNliLp7863247282Face3dLL
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertNliLp7863247282Face3dLH
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CertNliLp7863247282Face3dHH

/-! # Certificate closure for the `y4 = √8` face -/

@[expose] public section

namespace Kepler.Nli.LpCompact.W3

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement058 lpIneqStatement060 lpIneqStatement061)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.FermatPoly
open Kepler.Nli.LpCompact.Fermat5D (checkFermat5DTree_sound)
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W2
open Filter
open scoped Topology BigOperators


private theorem uy2_78_slot1_y6le226 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ))
    (hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ))
    (hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ))
    (hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) (hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (113 / 50 : ℝ)) :
    0 < uy2Core (-(381 / 1000 : ℝ)) y2 y3 y1 y5 y6 y4 := by
  have hcl : (qrToQ cLinR3At7863At5dY6le226 : ℝ) = -(381 / 1000 : ℝ) := by
    dsimp [cLinR3At7863At5dY6le226]; simp only [qrToQ_def]; norm_num
  have hmem : (tBox boxR3At7863At5dY6le226).mem (vec6 y1 y2 y3 y4 y5 y6) := fun i => by
    fin_cases i <;> (dsimp [boxR3At7863At5dY6le226, tBox, vec6]; simp only [qrToQ_def]; norm_num)
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hb6
  have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    deltaY_pos_252_30_4 hb1 hb2 hb3 ⟨by linarith [hb4.1], by linarith [hb4.2]⟩ hb5 ⟨hb6.1, by
      linarith [hb6.2]⟩
  have hp := checkFermat5DTree_sound 0 1 cLinR3At7863At5dY6le226 symR3At7863At5dY6le226
    boxR3At7863At5dY6le226 treeR3At7863At5dY6le226 cert_R3_7863_5d_y6le226
    (vec6 y1 y2 y3 y4 y5 y6) hmem (fun _ h => by cases h) (by simpa [vec6] using hD)
  simpa [uy2Target, vec6, hcl] using hp

private theorem uy2_78_slot1_y2ge226_y6ge226 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (113 / 50 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ))
    (hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ))
    (hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ))
    (hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) (hb6 : (113 / 50 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) :
    0 < uy2Core (-(381 / 1000 : ℝ)) y2 y3 y1 y5 y6 y4 := by
  have hcl : (qrToQ cLinR3At7863At5dY2ge226Y6ge226 : ℝ) = -(381 / 1000 : ℝ) := by
    dsimp [cLinR3At7863At5dY2ge226Y6ge226]; simp only [qrToQ_def]; norm_num
  have hmem : (tBox boxR3At7863At5dY2ge226Y6ge226).mem (vec6 y1 y2 y3 y4 y5 y6) := fun i => by
    fin_cases i <;> dsimp [boxR3At7863At5dY2ge226Y6ge226, tBox, vec6] <;>
      simp only [qrToQ_def] <;> norm_num
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hb6
  have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    deltaY_pos_252_30_4 hb1 ⟨by linarith [hb2.1], hb2.2⟩ hb3 ⟨by linarith [hb4.1], by linarith
      [hb4.2]⟩ hb5 ⟨by linarith [hb6.1], hb6.2⟩
  have hp := checkFermat5DTree_sound 0 1 cLinR3At7863At5dY2ge226Y6ge226
    symR3At7863At5dY2ge226Y6ge226
    boxR3At7863At5dY2ge226Y6ge226 treeR3At7863At5dY2ge226Y6ge226 cert_R3_7863_5d_y2ge226_y6ge226
    (vec6 y1 y2 y3 y4 y5 y6) hmem (fun _ h => by cases h) (by simpa [vec6] using hD)
  simpa [uy2Target, vec6, hcl] using hp

private theorem s_78_fermat_5d_y56 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) (hb3 : (2 :
      ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤
      (2828427124747 / 1000000000000 : ℝ)) (hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) (hb6 : (2 : ℝ)
      ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) (h23 : y2 ≤ y3) :
    (0 < cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y2) (rho y3) (rho y1) y2 y3 y1 y5 y6 y4 ∨
     0 < -cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y2) (rho y3) (rho y1) y2 y3 y1 y5 y6 y4 ∨
     0 < muCore (-(381 / 1000 : ℝ)) y2 y3 y1 y5 y6 y4 ∨
     0 < uy2Core (-(381 / 1000 : ℝ)) y2 y3 y1 y5 y6 y4) ∨
    (0 < cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4 y5 ∨
     0 < -cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4 y5 ∨
     0 < muCore (-(381 / 1000 : ℝ)) y3 y1 y2 y6 y4 y5 ∨
     0 < uy2Core (-(381 / 1000 : ℝ)) y3 y1 y2 y6 y4 y5) ∨
    0 < F78s8 y1 y2 y3 y4 y5 y6 := by
  by_cases h6le : y6 ≤ (113 / 50 : ℝ)
  · left; right; right; right
    exact uy2_78_slot1_y6le226 hb1 hb2 hb3 hb4 hb5 ⟨hb6.1, h6le⟩
  · by_cases h5le : y5 ≤ (113 / 50 : ℝ)
    · right; left; right; right; right
      rw [← uy2Core_swap2356]
      exact uy2_78_slot1_y6le226 hb1 hb3 hb2 hb4 hb6 ⟨hb5.1, h5le⟩
    · by_cases h2le : y2 ≤ (113 / 50 : ℝ)
      · by_cases h3le : y3 ≤ (113 / 50 : ℝ)
        · -- The low-(y2,y3), high-(y5,y6) corner uses S3 and S11 on either side of y1 = 2.26.
          set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
          have hcl : (qrToQ ⟨(-381 : Int), 999⟩ : ℝ) = (-(381 / 1000 : ℝ)) := by
            norm_num [qrToQ_def]
          have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), boxW3Lo12Ok b = true →
              checkLpTreeAnalytic [.cleanDerivLin 1 false ⟨(-381 : Int), 999⟩, .cleanDerivLin 1 true
                ⟨(-381 : Int), 999⟩, .mu 1 ⟨(-381 : Int), 999⟩, .uy2 1 ⟨(-381 : Int), 999⟩,
                .cleanDerivLin 2 false ⟨(-381 : Int), 999⟩, .cleanDerivLin 2 true ⟨(-381 : Int),
                999⟩, .mu 2 ⟨(-381 : Int), 999⟩, .uy2 2 ⟨(-381 : Int), 999⟩, .eulerTaum0 ⟨(6154 :
                Int), 3124⟩ (vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(-3533 : Int),
                49999⟩ ⟨(0 : Int), 0⟩ ⟨(-381 : Int), 999⟩ ⟨(-381 : Int), 999⟩)] none [(1, 2)] b t =
                true →
              (tBox b).mem x →
              ((0 < cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y2) (rho y3) (rho y1) y2 y3 y1 y5 y6
                y4 ∨
                0 < -cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y2) (rho y3) (rho y1) y2 y3 y1 y5 y6
                  y4 ∨
                0 < muCore (-(381 / 1000 : ℝ)) y2 y3 y1 y5 y6 y4 ∨
                0 < uy2Core (-(381 / 1000 : ℝ)) y2 y3 y1 y5 y6 y4) ∨
               (0 < cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4
                 y5 ∨
                0 < -cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4
                  y5 ∨
                0 < muCore (-(381 / 1000 : ℝ)) y3 y1 y2 y6 y4 y5 ∨
                0 < uy2Core (-(381 / 1000 : ℝ)) y3 y1 y2 y6 y4 y5) ∨
               0 < F78s8 y1 y2 y3 y4 y5 y6) := fun b t hok hchk hmem => by
            obtain ⟨hc, hu1, hu2, hu3, hea⟩ := condW3_lo12_of_box b hok
            have hp := fermat9_y56_taum_disj_of_analytic ⟨(-381 : Int), 999⟩ ⟨(6154 : Int), 3124⟩
              (vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(0 : Int),
              0⟩ ⟨(-381 : Int), 999⟩ ⟨(-381 : Int), 999⟩) (by decide) b [(1, 2)] t (fun z hz =>
              ⟨hc.coord_pos z hz 0, hc.coord_pos z hz 1,
                  hc.coord_pos z hz 2⟩) hu1 hu2 hu3 hea hchk x hmem (fun p hp => by
              simp only [List.mem_singleton] at hp; subst hp; exact h23)
            rcases hp with h | h | h
            · left; simpa [cleanDerivLinTarget, muTarget, uy2Target, Fin.val_zero, Fin.val_one,
              Fin.val_two, vec6, x, hcl] using h
            · right; left; simpa [cleanDerivLinTarget, muTarget, uy2Target, Fin.val_zero,
              Fin.val_one, Fin.val_two, vec6, x, hcl] using h
            · right; right; unfold eulerTaumTarget at h; simp only [Fin.sum_univ_six, vec6, x,
              qrToQ_def] at h; unfold F78s8; norm_num at h ⊢; linarith
          by_cases h1le : y1 ≤ (113 / 50 : ℝ)
          · exact hrun
              boxNliLp7863247282Fermat5dY56S3 treeNliLp7863247282Fermat5dY56S3
              (by decide +kernel) cert_nliLp_7863247282_fermat_5d_y56_s3
              (fun i => by
                fin_cases i <;> dsimp [x, boxNliLp7863247282Fermat5dY56S3, tBox, vec6] <;>
                  simp only [qrToQ_def] <;> norm_num
                · exact ⟨hb1.1, h1le⟩
                · exact ⟨hb2.1, h2le⟩
                · exact ⟨hb3.1, h3le⟩
                · exact ⟨hb4.1, hb4.2⟩
                · exact ⟨le_of_not_ge h5le, hb5.2⟩
                · exact ⟨le_of_not_ge h6le, hb6.2⟩)
          · exact hrun
              boxNliLp7863247282Fermat5dY56S11
              treeNliLp7863247282Fermat5dY56S11 (by decide +kernel)
              cert_nliLp_7863247282_fermat_5d_y56_s11
              (fun i => by
                fin_cases i <;> dsimp [x, boxNliLp7863247282Fermat5dY56S11, tBox, vec6] <;>
                  simp only [qrToQ_def] <;> norm_num
                · exact ⟨le_of_not_ge h1le, hb1.2⟩
                · exact ⟨hb2.1, h2le⟩
                · exact ⟨hb3.1, h3le⟩
                · exact ⟨hb4.1, hb4.2⟩
                · exact ⟨le_of_not_ge h5le, hb5.2⟩
                · exact ⟨hb6.1, hb6.2⟩)
        · right; left; right; right; right
          rw [← uy2Core_swap2356]
          exact uy2_78_slot1_y2ge226_y6ge226 hb1 ⟨le_of_not_ge h3le, hb3.2⟩ hb2 hb4 hb6
            ⟨le_of_not_ge h5le, hb5.2⟩
      · left; right; right; right
        exact uy2_78_slot1_y2ge226_y6ge226 hb1 ⟨le_of_not_ge h2le, hb2.2⟩ hb3 hb4 hb5 ⟨le_of_not_ge
          h6le, hb6.2⟩

private theorem s_78_fermat_4d_y5lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) (hb3 : (2 :
      ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤
      (2828427124747 / 1000000000000 : ℝ)) (hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (2 : ℝ)) (hb6 : (2 : ℝ) ≤ y6 ∧
      y6 ≤ (63 / 25 : ℝ)) :
    0 < cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4 y5 ∨
    0 < -cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4 y5 ∨
    0 < muCore (-(381 / 1000 : ℝ)) y3 y1 y2 y6 y4 y5 ∨
    0 < uy2Core (-(381 / 1000 : ℝ)) y3 y1 y2 y6 y4 y5 ∨
    0 < F78s8 y1 y2 y3 y4 y5 y6 := by
  right; right; right; left
  rw [← uy2Core_swap2356]
  exact uy2_78_slot1_y6le226 hb1 hb3 hb2 hb4 hb6 ⟨hb5.1, by linarith [hb5.2]⟩

private theorem s_78_fermat_4d_y5hi {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) (hb3 : (2 :
      ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤
      (2828427124747 / 1000000000000 : ℝ)) (hb5 : (63 / 25 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) (hb6 : (2
      : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) :
    0 < cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4 y5 ∨
    0 < -cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4 y5 ∨
    0 < muCore (-(381 / 1000 : ℝ)) y3 y1 y2 y6 y4 y5 ∨
    0 < uy2Core (-(381 / 1000 : ℝ)) y3 y1 y2 y6 y4 y5 ∨
    0 < F78s8 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hcl : (qrToQ ⟨(-381 : Int), 999⟩ : ℝ) = (-(381 / 1000 : ℝ)) := by
    norm_num [qrToQ_def]
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), boxW3Lo12Ok b = true →
      checkLpTreeAnalytic [.cleanDerivLin 2 false ⟨(-381 : Int), 999⟩, .cleanDerivLin 2 true ⟨(-381
        : Int), 999⟩, .mu 2 ⟨(-381 : Int), 999⟩, .uy2 2 ⟨(-381 : Int), 999⟩, .eulerTaum0 ⟨(6154 :
        Int), 3124⟩ (vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(0 :
        Int), 0⟩ ⟨(-381 : Int), 999⟩ ⟨(-381 : Int), 999⟩)] none [] b t = true →
      (tBox b).mem x → (0 < cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1
        y2 y6 y4 y5 ∨ 0 < -cleanDerivLinCore (-(381 / 1000 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2
        y6 y4 y5 ∨ 0 < muCore (-(381 / 1000 : ℝ)) y3 y1 y2 y6 y4 y5 ∨ 0 < uy2Core (-(381 / 1000 :
        ℝ)) y3 y1 y2 y6 y4 y5 ∨ 0 < F78s8 y1 y2 y3 y4 y5 y6) := fun b t hok hchk hmem => by
    obtain ⟨hc, hu1, hu2, hu3, hea⟩ := condW3_lo12_of_box b hok
    have hp := fermat5_slot2_taum_disj_of_analytic ⟨(-381 : Int), 999⟩ ⟨(6154 : Int), 3124⟩ (vec6
      ⟨(-3533 : Int), 24999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(0 : Int), 0⟩ ⟨(-381 :
      Int), 999⟩ ⟨(-381 : Int), 999⟩) (by decide) b [] t (fun z hz =>
          ⟨hc.coord_pos z hz 0, hc.coord_pos z hz 1,
      hc.coord_pos z hz 2⟩) hu1 hu2 hu3 hea hchk x hmem (fun _ h => by cases h)
    rcases hp with h | h | h | h | h
    · left; simpa [cleanDerivLinTarget, Fin.val_zero, Fin.val_one, Fin.val_two, vec6, x, hcl] using
      h
    · right; left; simpa [cleanDerivLinTarget, Fin.val_zero, Fin.val_one, Fin.val_two, vec6, x, hcl]
      using h
    · right; right; left; simpa [muTarget, Fin.val_zero, Fin.val_one, Fin.val_two, vec6, x, hcl]
      using h
    · right; right; right; left; simpa [uy2Target, Fin.val_zero, Fin.val_one, Fin.val_two, vec6, x,
      hcl] using h
    · right; right; right; right; unfold eulerTaumTarget at h; simp only [Fin.sum_univ_six, vec6, x,
      qrToQ_def] at h; unfold F78s8; norm_num at h ⊢; linarith
  by_cases hc_0_4625 : y1 ≤ (113 / 50 : ℝ)
  · by_cases hc_1_5379 : y2 ≤ (113 / 50 : ℝ)
    · exact hrun
        boxNliLp7863247282Fermat4dY5hiS0 treeNliLp7863247282Fermat4dY5hiS0
        (by decide +kernel) cert_nliLp_7863247282_fermat_4d_y5hi_s0
        (fun i => by
          fin_cases i <;> dsimp [x, boxNliLp7863247282Fermat4dY5hiS0, tBox, vec6] <;>
            simp only [qrToQ_def] <;> norm_num
          · exact ⟨hb1.1, hc_0_4625⟩
          · exact ⟨hb2.1, hc_1_5379⟩
          · exact ⟨hb3.1, hb3.2⟩
          · exact ⟨hb4.1, hb4.2⟩
          · exact ⟨hb5.1, hb5.2⟩
          · exact ⟨hb6.1, hb6.2⟩)
    · exact hrun
        boxNliLp7863247282Fermat4dY5hiS1 treeNliLp7863247282Fermat4dY5hiS1
        (by decide +kernel) cert_nliLp_7863247282_fermat_4d_y5hi_s1
        (fun i => by
          fin_cases i <;> dsimp [x, boxNliLp7863247282Fermat4dY5hiS1, tBox, vec6] <;>
            simp only [qrToQ_def] <;> norm_num
          · exact ⟨hb1.1, hc_0_4625⟩
          · exact ⟨le_of_not_ge hc_1_5379, hb2.2⟩
          · exact ⟨hb3.1, hb3.2⟩
          · exact ⟨hb4.1, hb4.2⟩
          · exact ⟨hb5.1, hb5.2⟩
          · exact ⟨hb6.1, hb6.2⟩)
  · by_cases hc_1_5379 : y2 ≤ (113 / 50 : ℝ)
    · by_cases hc_5_3185 : y6 ≤ (113 / 50 : ℝ)
      · exact hrun
          boxNliLp7863247282Fermat4dY5hiS2 treeNliLp7863247282Fermat4dY5hiS2
          (by decide +kernel) cert_nliLp_7863247282_fermat_4d_y5hi_s2
          (fun i => by
            fin_cases i <;> dsimp [x, boxNliLp7863247282Fermat4dY5hiS2, tBox, vec6] <;>
              simp only [qrToQ_def] <;> norm_num
            · exact ⟨le_of_not_ge hc_0_4625, hb1.2⟩
            · exact ⟨hb2.1, hc_1_5379⟩
            · exact ⟨hb3.1, hb3.2⟩
            · exact ⟨hb4.1, hb4.2⟩
            · exact ⟨hb5.1, hb5.2⟩
            · exact ⟨hb6.1, hc_5_3185⟩)
      · exact hrun
          boxNliLp7863247282Fermat4dY5hiS3 treeNliLp7863247282Fermat4dY5hiS3
          (by decide +kernel) cert_nliLp_7863247282_fermat_4d_y5hi_s3
          (fun i => by
            fin_cases i <;> dsimp [x, boxNliLp7863247282Fermat4dY5hiS3, tBox, vec6] <;>
              simp only [qrToQ_def] <;> norm_num
            · exact ⟨le_of_not_ge hc_0_4625, hb1.2⟩
            · exact ⟨hb2.1, hc_1_5379⟩
            · exact ⟨hb3.1, hb3.2⟩
            · exact ⟨hb4.1, hb4.2⟩
            · exact ⟨hb5.1, hb5.2⟩
            · exact ⟨le_of_not_ge hc_5_3185, hb6.2⟩)
    · exact hrun
        boxNliLp7863247282Fermat4dY5hiS4 treeNliLp7863247282Fermat4dY5hiS4
        (by decide +kernel) cert_nliLp_7863247282_fermat_4d_y5hi_s4
        (fun i => by
          fin_cases i <;> dsimp [x, boxNliLp7863247282Fermat4dY5hiS4, tBox, vec6] <;>
            simp only [qrToQ_def] <;> norm_num
          · exact ⟨le_of_not_ge hc_0_4625, hb1.2⟩
          · exact ⟨le_of_not_ge hc_1_5379, hb2.2⟩
          · exact ⟨hb3.1, hb3.2⟩
          · exact ⟨hb4.1, hb4.2⟩
          · exact ⟨hb5.1, hb5.2⟩
          · exact ⟨hb6.1, hb6.2⟩)

private theorem s_78_face_3d_LL {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) (hb3 : (2 :
      ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤
      (2828427124747 / 1000000000000 : ℝ)) (hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (2 : ℝ)) (hb6 : (2 : ℝ) ≤ y6 ∧
      y6 ≤ (2 : ℝ)) (h23 : y2 ≤ y3) :
    0 < F78s8 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), boxW3Lo12Ok b = true →
      checkLpTreeAnalytic [.eulerTaum0 ⟨(6154 : Int), 3124⟩ (vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533 :
        Int), 49999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(0 : Int), 0⟩ ⟨(-381 : Int), 999⟩ ⟨(-381 : Int), 999⟩)]
        none [(1, 2)] b t = true →
      (tBox b).mem x → (0 < F78s8 y1 y2 y3 y4 y5 y6) := fun b t hok hchk hmem => by
    obtain ⟨hc, hu1, hu2, hu3, hea⟩ := condW3_lo12_of_box b hok
    have hp := eulerTaum0_pos_of_analytic ⟨(6154 : Int), 3124⟩ (vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533
      : Int), 49999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(0 : Int), 0⟩ ⟨(-381 : Int), 999⟩ ⟨(-381 : Int), 999⟩)
      none b (fun z hz => ⟨hc.coord_pos z hz 0, hc.coord_pos z hz 1,
          hc.coord_pos z hz 2⟩) hu1 hu2 hu3 hea [(1, 2)] t hchk x
      hmem (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23) trivial
    unfold eulerTaumTarget at hp; simp only [Fin.sum_univ_six, vec6, x, qrToQ_def] at hp
    unfold F78s8
    norm_num at hp ⊢; linarith
  exact hrun boxNliLp7863247282Face3dLL treeNliLp7863247282Face3dLL (by decide +kernel)
    cert_nliLp_7863247282_face_3d_LL fun i => by
    fin_cases i <;> dsimp [x, boxNliLp7863247282Face3dLL, tBox, vec6] <;>
      simp only [qrToQ_def] <;> norm_num
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hb6

private theorem s_78_face_3d_LH {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) (hb3 : (2 :
      ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤
      (2828427124747 / 1000000000000 : ℝ)) (hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (2 : ℝ)) (hb6 : (63 / 25 : ℝ)
      ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) :
    0 < F78s8 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), boxW3Lo12Ok b = true →
      checkLpTreeAnalytic [.eulerTaum0 ⟨(6154 : Int), 3124⟩ (vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533 :
        Int), 49999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(0 : Int), 0⟩ ⟨(-381 : Int), 999⟩ ⟨(-381 : Int), 999⟩)]
        none [] b t = true →
      (tBox b).mem x → (0 < F78s8 y1 y2 y3 y4 y5 y6) := fun b t hok hchk hmem => by
    obtain ⟨hc, hu1, hu2, hu3, hea⟩ := condW3_lo12_of_box b hok
    have hp := eulerTaum0_pos_of_analytic ⟨(6154 : Int), 3124⟩ (vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533
      : Int), 49999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(0 : Int), 0⟩ ⟨(-381 : Int), 999⟩ ⟨(-381 : Int), 999⟩)
      none b (fun z hz => ⟨hc.coord_pos z hz 0, hc.coord_pos z hz 1,
          hc.coord_pos z hz 2⟩) hu1 hu2 hu3 hea [] t hchk x hmem
      (fun _ h => by cases h) trivial
    unfold eulerTaumTarget at hp; simp only [Fin.sum_univ_six, vec6, x, qrToQ_def] at hp
    unfold F78s8
    norm_num at hp ⊢; linarith
  exact hrun boxNliLp7863247282Face3dLH treeNliLp7863247282Face3dLH (by decide +kernel)
    cert_nliLp_7863247282_face_3d_LH fun i => by
    fin_cases i <;> dsimp [x, boxNliLp7863247282Face3dLH, tBox, vec6] <;>
      simp only [qrToQ_def] <;> norm_num
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hb6

private theorem s_78_face_3d_HH {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) (hb3 : (2 :
      ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤
      (2828427124747 / 1000000000000 : ℝ)) (hb5 : (63 / 25 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) (hb6 :
      (63 / 25 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) (h23 : y2 ≤ y3) :
    0 < F78s8 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), boxW3Lo12Ok b = true →
      checkLpTreeAnalytic [.eulerTaum0 ⟨(6154 : Int), 3124⟩ (vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533 :
        Int), 49999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(0 : Int), 0⟩ ⟨(-381 : Int), 999⟩ ⟨(-381 : Int), 999⟩)]
        none [(1, 2)] b t = true →
      (tBox b).mem x → (0 < F78s8 y1 y2 y3 y4 y5 y6) := fun b t hok hchk hmem => by
    obtain ⟨hc, hu1, hu2, hu3, hea⟩ := condW3_lo12_of_box b hok
    have hp := eulerTaum0_pos_of_analytic ⟨(6154 : Int), 3124⟩ (vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533
      : Int), 49999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(0 : Int), 0⟩ ⟨(-381 : Int), 999⟩ ⟨(-381 : Int), 999⟩)
      none b (fun z hz => ⟨hc.coord_pos z hz 0, hc.coord_pos z hz 1,
          hc.coord_pos z hz 2⟩) hu1 hu2 hu3 hea [(1, 2)] t hchk x
      hmem (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23) trivial
    unfold eulerTaumTarget at hp; simp only [Fin.sum_univ_six, vec6, x, qrToQ_def] at hp
    unfold F78s8
    norm_num at hp ⊢; linarith
  exact hrun boxNliLp7863247282Face3dHH treeNliLp7863247282Face3dHH (by decide +kernel)
    cert_nliLp_7863247282_face_3d_HH fun i => by
    fin_cases i <;> dsimp [x, boxNliLp7863247282Face3dHH, tBox, vec6] <;>
      simp only [qrToQ_def] <;> norm_num
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hb6


theorem F78s8_pos_at_sqrt8 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < F78s8 y1 y2 y3 sqrt8 y5 y6 := by
  have hs8 : 1414213562373 / 500000000000 ≤ sqrt8 ∧ sqrt8 ≤ 2828427124747 / 1000000000000 :=
    ⟨lo5_le_sqrt8, sqrt8_le_hi⟩
  have h4b : 2 ≤ sqrt8 ∧ sqrt8 ≤ 3 := ⟨by linarith [hs8.1], by linarith [hs8.2]⟩
  have h_LL : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → 0 < F78s8 y1 a2 a3 sqrt8
    2 2 := fun a2 a3 ha2 ha3 => by
    by_cases h23 : a2 ≤ a3
    · exact s_78_face_3d_LL h1 ha2 ha3 hs8 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ h23
    · rw [← F78s8_sym]
      exact s_78_face_3d_LL h1 ha3 ha2 hs8 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ (le_of_not_ge h23)
  have h_LH : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → 0 < F78s8 y1 a2 a3 sqrt8
    2 (63 / 25) := fun a2 a3 ha2 ha3 =>
    s_78_face_3d_LH h1 ha2 ha3 hs8 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have h_HH : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → 0 < F78s8 y1 a2 a3 sqrt8
    (63 / 25) (63 / 25) := fun a2 a3 ha2 ha3 => by
    by_cases h23 : a2 ≤ a3
    · exact s_78_face_3d_HH h1 ha2 ha3 hs8 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ h23
    · rw [← F78s8_sym]
      exact s_78_face_3d_HH h1 ha3 ha2 hs8 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
        (le_of_not_ge h23)
  have h_edge_lo : ∀ a2 a3 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63
    / 25) →
      0 < F78s8 y1 a2 a3 sqrt8 2 a6 := fun a2 a3 a6 ha2 ha3 ha6 =>
    face_pos_y6_edge (F := F78s8) (cLin := (-(381 / 1000 : ℝ)))
      (C := (6154 / 3125 : ℝ) + (-(3533 / 25000 : ℝ)) * y1 + (-(3533 / 50000 : ℝ)) * a2 + (-(3533 /
        50000 : ℝ)) * a3 + (-(381 / 1000 : ℝ)) * 2)
      (by norm_num) (fun t6 => by unfold F78s8; ring) h1 ha2 ha3 h4b ⟨le_rfl, by norm_num⟩
      (h_LL a2 a3 ha2 ha3) (h_LH a2 a3 ha2 ha3)
      (fun t6 ht6 => s_78_fermat_4d_y5lo h1 ha2 ha3 hs8 ⟨le_rfl, le_rfl⟩ (Set.Ioo_subset_Icc_self
        ht6)) a6 ha6
  have h_edge_hi : ∀ a2 a3 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63
    / 25) →
      0 < F78s8 y1 a2 a3 sqrt8 (63 / 25) a6 := fun a2 a3 a6 ha2 ha3 ha6 =>
    face_pos_y6_edge (F := F78s8) (cLin := (-(381 / 1000 : ℝ)))
      (C := (6154 / 3125 : ℝ) + (-(3533 / 25000 : ℝ)) * y1 + (-(3533 / 50000 : ℝ)) * a2 + (-(3533 /
        50000 : ℝ)) * a3 + (-(381 / 1000 : ℝ)) * (63 / 25))
      (by norm_num) (fun t6 => by unfold F78s8; ring) h1 ha2 ha3 h4b ⟨by norm_num, le_rfl⟩
      (by rw [← F78s8_sym]; exact h_LH a3 a2 ha3 ha2) (h_HH a2 a3 ha2 ha3)
      (fun t6 ht6 => s_78_fermat_4d_y5hi h1 ha2 ha3 hs8 ⟨le_rfl, le_rfl⟩ (Set.Ioo_subset_Icc_self
        ht6)) a6 ha6
  refine face_pos_y56_square (F := F78s8) (cLin := (-(381 / 1000 : ℝ)))
    (C := (6154 / 3125 : ℝ) + (-(3533 / 25000 : ℝ)) * y1 + (-(3533 / 50000 : ℝ)) * y2 + (-(3533 /
      50000 : ℝ)) * y3)
    (by norm_num) (fun t5 t6 => by unfold F78s8; ring) h1 h2 h3 h4b ?_ ?_ y5 h5 y6 h6
  · intro t5 ht5 t6 ht6 hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact h_edge_lo y2 y3 t6 h2 h3 ht6
    · exact h_edge_hi y2 y3 t6 h2 h3 ht6
    · rw [← F78s8_sym]; exact h_edge_lo y3 y2 t5 h3 h2 ht5
    · rw [← F78s8_sym]; exact h_edge_hi y3 y2 t5 h3 h2 ht5
  · intro t5 ht5 t6 ht6
    by_cases h23 : y2 ≤ y3
    · exact s_78_fermat_5d_y56 h1 h2 h3 hs8 (Set.Ioo_subset_Icc_self ht5) (Set.Ioo_subset_Icc_self
      ht6) h23
    · have hsw :=
        s_78_fermat_5d_y56 h1 h3 h2 hs8 (Set.Ioo_subset_Icc_self ht6)
          (Set.Ioo_subset_Icc_self ht5) (le_of_not_ge h23)
      rcases hsw with hd1 | hd2 | hF
      · right; left
        rcases hd1 with h | h | h | h
        · left; convert h using 1; unfold cleanDerivLinCore mPolyCore deltaY deltaX deltaX4 upsX;
          simp only [show (-(381 / 1000 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]; ring_nf
        · right; left; convert h using 1
          unfold cleanDerivLinCore mPolyCore deltaY deltaX deltaX4
            upsX
          simp only [show (-(381 / 1000 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]
          ring_nf
        · right; right; left; convert h using 1
          unfold muCore mPolyCore mpPolyCore deltaY deltaX
            deltaX4
          simp only [show (-(381 / 1000 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]
          ring_nf
        · right; right; right; rwa [← uy2Core_swap2356]
      · left
        rcases hd2 with h | h | h | h
        · left; convert h using 1; unfold cleanDerivLinCore mPolyCore deltaY deltaX deltaX4 upsX;
          simp only [show (-(381 / 1000 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]; ring_nf
        · right; left; convert h using 1
          unfold cleanDerivLinCore mPolyCore deltaY deltaX deltaX4
            upsX
          simp only [show (-(381 / 1000 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]
          ring_nf
        · right; right; left; convert h using 1
          unfold muCore mPolyCore mpPolyCore deltaY deltaX
            deltaX4
          simp only [show (-(381 / 1000 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]
          ring_nf
        · right; right; right; rwa [← uy2Core_swap2356]
      · right; right; rwa [F78s8_sym] at hF

end Kepler.Nli.LpCompact.W3
