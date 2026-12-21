/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.HelpersW2
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSound
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertW2CosB0

/-!
# Close W2Cos

Kepler.Nli.LpCompact.W2.CloseW2Cos — Wave W2 CosElim LP NLI Closures (all 8 theorems).

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.W2

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_013 lpIneqStatement_015 lpIneqStatement_023
  lpIneqStatement_030 lpIneqStatement_053)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open scoped BigOperators


theorem lpW2_4306175952 : lpIneqStatement_013 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0035 : ℝ) = (7 / 2000 : ℝ) := (by norm_num); have hfl1 : (0.00563427 : ℝ) = (563427
    / 100000000 : ℝ) := (by norm_num); have hfl2 : (0.0771574 : ℝ) = (385787 / 5000000 : ℝ) := (by
    norm_num); have hfl3 : (0.132628 : ℝ) = (33157 / 250000 : ℝ) := (by norm_num); have hfl4 :
    (0.219284 : ℝ) = (54821 / 250000 : ℝ) := (by norm_num); have hfl5 : (0.222178 : ℝ) = (111089 /
    500000 : ℝ) := (by norm_num); have hfl6 : (0.59096 : ℝ) = (7387 / 12500 : ℝ) := (by norm_num);
    have hfl7 : (1.05036 : ℝ) = (26259 / 25000 : ℝ) := (by norm_num); have hfl8 : (2.18 : ℝ) = (109
    / 50 : ℝ) := (by norm_num); have hfl9 : (2.25 : ℝ) = (9 / 4 : ℝ) := (by norm_num); have hfl10 :
    (2.36 : ℝ) = (59 / 25 : ℝ) := (by norm_num); have hfl11 : (2.52 : ℝ) = (63 / 25 : ℝ) := by
    norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11]
    at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (109 / 50 : ℝ) ≤ y1 ∧ y1 ≤ (59 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 /
    50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧
    y4 ≤ (9 / 4 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ)
    ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(1408719161 : Int), 1999999999⟩ : ℝ) = (1408719161 / 2000000000 : ℝ) := by
    simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-111089 : Int), 499999⟩ ⟨(33157 : Int), 249999⟩
    ⟨(-54821 : Int), 249999⟩ ⟨(563427 : Int), 99999999⟩ ⟨(7387 : Int), 12499⟩ ⟨(-385787 : Int),
    4999999⟩ i) : ℝ)) = vec6 (-(111089 / 500000 : ℝ)) ((33157 / 250000 : ℝ)) (-(54821 / 250000 : ℝ))
    ((563427 / 100000000 : ℝ)) ((7387 / 12500 : ℝ)) (-(385787 / 5000000 : ℝ)) := by
    funext i
    fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 1 false ⟨(1408719161 :
    Int), 1999999999⟩ (vec6 ⟨(-111089 : Int), 499999⟩ ⟨(33157 : Int), 249999⟩ ⟨(-54821 : Int),
    249999⟩ ⟨(563427 : Int), 99999999⟩ ⟨(7387 : Int), 12499⟩ ⟨(-385787 : Int), 4999999⟩) ⟨(1 : Int),
    999999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 1 false (1408719161 /
    2000000000 : ℝ) (vec6 (-(111089 / 500000 : ℝ)) ((33157 / 250000 : ℝ)) (-(54821 / 250000 : ℝ))
    ((563427 / 100000000 : ℝ)) ((7387 / 12500 : ℝ)) (-(385787 / 5000000 : ℝ))) (1 / 1000000000000 :
    ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 1 false ⟨(1408719161 : Int), 1999999999⟩
      (vec6 ⟨(-111089 : Int), 499999⟩ ⟨(33157 : Int), 249999⟩ ⟨(-54821 : Int), 249999⟩ ⟨(563427 :
      Int), 99999999⟩ ⟨(7387 : Int), 12499⟩ ⟨(-385787 : Int), 4999999⟩) ⟨(1 : Int), 999999999999⟩
      none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (1408719161 / 2000000000 : ℝ) (vec6 (-(111089 / 500000 : ℝ))
    ((33157 / 250000 : ℝ)) (-(54821 / 250000 : ℝ)) ((563427 / 100000000 : ℝ)) ((7387 / 12500 : ℝ))
    (-(385787 / 5000000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_4306175952_cos_elim tree_nliLp_4306175952_cos_elim
      cert_nliLp_4306175952_cos_elim fun i => by
      fin_cases i <;>
        (dsimp [x, box_nliLp_4306175952_cos_elim, tBox, vec6];
          simp only [qrToQ_def]; norm_num)
      · exact ⟨hb1.1, hb1.2⟩
      · exact ⟨hb2.1, hb2.2⟩
      · exact ⟨hb3.1, hb3.2⟩
      · exact ⟨hb4.1, hb4.2⟩
      · exact ⟨hb5.1, hb5.2⟩
      · exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (604809 / 1000000 : ℝ)) 1 false
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_one] at hres; linarith

theorem lpW2_6410081357 : lpIneqStatement_015 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0087 : ℝ) = (87 / 10000 : ℝ) := (by norm_num); have hfl1 : (0.0210289 : ℝ) =
    (210289 / 10000000 : ℝ) := (by norm_num); have hfl2 : (0.032258 : ℝ) = (16129 / 500000 : ℝ) :=
    (by norm_num); have hfl3 : (0.289629 : ℝ) = (289629 / 1000000 : ℝ) := (by norm_num); have hfl4 :
    (0.397053 : ℝ) = (397053 / 1000000 : ℝ) := (by norm_num); have hfl5 : (0.436647 : ℝ) = (436647 /
    1000000 : ℝ) := (by norm_num); have hfl6 : (0.683341 : ℝ) = (683341 / 1000000 : ℝ) := (by
    norm_num); have hfl7 : (1.18616 : ℝ) = (14827 / 12500 : ℝ) := (by norm_num); have hfl8 : (2.18 :
    ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl9 : (2.25 : ℝ) = (9 / 4 : ℝ) := (by norm_num);
    have hfl10 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10]
    at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (109 / 50 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 :
    ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (9 / 4 : ℝ) ≤ y4 ∧
    y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 :
    ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(105300697 : Int), 99999999⟩ : ℝ) = (105300697 / 100000000 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-436647 : Int), 999999⟩ ⟨(-16129 : Int), 499999⟩
    ⟨(289629 : Int), 999999⟩ ⟨(-397053 : Int), 999999⟩ ⟨(210289 : Int), 9999999⟩ ⟨(683341 : Int),
    999999⟩ i) : ℝ)) = vec6 (-(436647 / 1000000 : ℝ)) (-(16129 / 500000 : ℝ)) ((289629 / 1000000 :
    ℝ)) (-(397053 / 1000000 : ℝ)) ((210289 / 10000000 : ℝ)) ((683341 / 1000000 : ℝ)) := by
    funext i
    fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 2 true ⟨(105300697 :
    Int), 99999999⟩ (vec6 ⟨(-436647 : Int), 999999⟩ ⟨(-16129 : Int), 499999⟩ ⟨(289629 : Int),
    999999⟩ ⟨(-397053 : Int), 999999⟩ ⟨(210289 : Int), 9999999⟩ ⟨(683341 : Int), 999999⟩) ⟨(1 :
    Int), 999999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 2 true (105300697 /
    100000000 : ℝ) (vec6 (-(436647 / 1000000 : ℝ)) (-(16129 / 500000 : ℝ)) ((289629 / 1000000 : ℝ))
    (-(397053 / 1000000 : ℝ)) ((210289 / 10000000 : ℝ)) ((683341 / 1000000 : ℝ))) (1 / 1000000000000
    : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 2 true ⟨(105300697 : Int), 99999999⟩
      (vec6 ⟨(-436647 : Int), 999999⟩ ⟨(-16129 : Int), 499999⟩ ⟨(289629 : Int), 999999⟩ ⟨(-397053 :
      Int), 999999⟩ ⟨(210289 : Int), 9999999⟩ ⟨(683341 : Int), 999999⟩) ⟨(1 : Int), 999999999999⟩
      none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 2 true (105300697 / 100000000 : ℝ) (vec6 (-(436647 / 1000000 : ℝ))
    (-(16129 / 500000 : ℝ)) ((289629 / 1000000 : ℝ)) (-(397053 / 1000000 : ℝ)) ((210289 / 10000000 :
    ℝ)) ((683341 / 1000000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_6410081357_cos_elim tree_nliLp_6410081357_cos_elim
      cert_nliLp_6410081357_cos_elim fun i => by
      fin_cases i <;>
        (dsimp [x, box_nliLp_6410081357_cos_elim, tBox, vec6];
          simp only [qrToQ_def]; norm_num)
      · exact ⟨hb1.1, hb1.2⟩
      · exact ⟨hb2.1, hb2.2⟩
      · exact ⟨hb3.1, hb3.2⟩
      · exact ⟨hb4.1, hb4.2⟩
      · exact ⟨hb5.1, hb5.2⟩
      · exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (552579 / 1000000 : ℝ)) 2 true
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by norm_num) hpos
  simp only [↓reduceIte, vec6, Fin.val_two] at hres; linarith

theorem lpW2_6987934000 : lpIneqStatement_023 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0042 : ℝ) = (21 / 5000 : ℝ) := (by norm_num); have hfl1 : (0.0656612 : ℝ) = (164153
    / 2500000 : ℝ) := (by norm_num); have hfl2 : (0.0831764 : ℝ) = (207941 / 2500000 : ℝ) := (by
    norm_num); have hfl3 : (0.130607 : ℝ) = (130607 / 1000000 : ℝ) := (by norm_num); have hfl4 :
    (0.168729 : ℝ) = (168729 / 1000000 : ℝ) := (by norm_num); have hfl5 : (0.268837 : ℝ) = (268837 /
    1000000 : ℝ) := (by norm_num); have hfl6 : (0.580152 : ℝ) = (72519 / 125000 : ℝ) := (by
    norm_num); have hfl7 : (0.952682 : ℝ) = (476341 / 500000 : ℝ) := (by norm_num); have hfl8 :
    (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl9 : (2.25 : ℝ) = (9 / 4 : ℝ) := (by
    norm_num); have hfl10 : (2.36 : ℝ) = (59 / 25 : ℝ) := (by norm_num); have hfl11 : (2.52 : ℝ) =
    (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11]
    at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (109 / 50 : ℝ) ≤ y1 ∧ y1 ≤ (59 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 /
    50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (9 / 4 : ℝ) ≤
    y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 :
    (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(140186037 : Int), 249999999⟩ : ℝ) = (140186037 / 250000000 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-268837 : Int), 999999⟩ ⟨(130607 : Int), 999999⟩
    ⟨(-168729 : Int), 999999⟩ ⟨(-207941 : Int), 2499999⟩ ⟨(72519 : Int), 124999⟩ ⟨(164153 : Int),
    2499999⟩ i) : ℝ)) = vec6 (-(268837 / 1000000 : ℝ)) ((130607 / 1000000 : ℝ)) (-(168729 / 1000000
    : ℝ)) (-(207941 / 2500000 : ℝ)) ((72519 / 125000 : ℝ)) ((164153 / 2500000 : ℝ)) := by
    funext i
    fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 1 false ⟨(140186037 :
    Int), 249999999⟩ (vec6 ⟨(-268837 : Int), 999999⟩ ⟨(130607 : Int), 999999⟩ ⟨(-168729 : Int),
    999999⟩ ⟨(-207941 : Int), 2499999⟩ ⟨(72519 : Int), 124999⟩ ⟨(164153 : Int), 2499999⟩) ⟨(1 :
    Int), 999999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 1 false (140186037
    / 250000000 : ℝ) (vec6 (-(268837 / 1000000 : ℝ)) ((130607 / 1000000 : ℝ)) (-(168729 / 1000000 :
    ℝ)) (-(207941 / 2500000 : ℝ)) ((72519 / 125000 : ℝ)) ((164153 / 2500000 : ℝ))) (1 /
    1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 1 false ⟨(140186037 : Int), 249999999⟩
      (vec6 ⟨(-268837 : Int), 999999⟩ ⟨(130607 : Int), 999999⟩ ⟨(-168729 : Int), 999999⟩ ⟨(-207941 :
      Int), 2499999⟩ ⟨(72519 : Int), 124999⟩ ⟨(164153 : Int), 2499999⟩) ⟨(1 : Int), 999999999999⟩
      none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (140186037 / 250000000 : ℝ) (vec6 (-(268837 / 1000000 : ℝ))
    ((130607 / 1000000 : ℝ)) (-(168729 / 1000000 : ℝ)) (-(207941 / 2500000 : ℝ)) ((72519 / 125000 :
    ℝ)) ((164153 / 2500000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_6987934000_cos_elim tree_nliLp_6987934000_cos_elim
      cert_nliLp_6987934000_cos_elim fun i => by
      fin_cases i <;>
        (dsimp [x, box_nliLp_6987934000_cos_elim, tBox, vec6];
          simp only [qrToQ_def]; norm_num)
      · exact ⟨hb1.1, hb1.2⟩
      · exact ⟨hb2.1, hb2.2⟩
      · exact ⟨hb3.1, hb3.2⟩
      · exact ⟨hb4.1, hb4.2⟩
      · exact ⟨hb5.1, hb5.2⟩
      · exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (334551 / 500000 : ℝ)) 1 false
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_one] at hres; linarith

theorem lpW2_7409690040 : lpIneqStatement_030 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0792439 : ℝ) = (792439 / 10000000 : ℝ) := (by norm_num); have hfl1 : (0.207561 : ℝ)
    = (207561 / 1000000 : ℝ) := (by norm_num); have hfl2 : (0.215328 : ℝ) = (6729 / 31250 : ℝ) :=
    (by norm_num); have hfl3 : (0.297823 : ℝ) = (297823 / 1000000 : ℝ) := (by norm_num); have hfl4 :
    (0.422674 : ℝ) = (211337 / 500000 : ℝ) := (by norm_num); have hfl5 : (0.647416 : ℝ) = (80927 /
    125000 : ℝ) := (by norm_num); have hfl6 : (1.0494 : ℝ) = (5247 / 5000 : ℝ) := (by norm_num);
    have hfl7 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl8 : (2.25 : ℝ) = (9 / 4 : ℝ)
    := (by norm_num); have hfl9 : (2.36 : ℝ) = (59 / 25 : ℝ) := (by norm_num); have hfl10 : (2.52 :
    ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10]
    at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (109 / 50 : ℝ) ≤ y1 ∧ y1 ≤ (59 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 /
    50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (9 / 4 : ℝ) ≤
    y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 :
    (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(77570029 : Int), 49999999⟩ : ℝ) = (77570029 / 50000000 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 199999999999⟩ : ℝ) = (1 / 200000000000 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-297823 : Int), 999999⟩ ⟨(6729 : Int), 31249⟩
    ⟨(-792439 : Int), 9999999⟩ ⟨(-211337 : Int), 499999⟩ ⟨(80927 : Int), 124999⟩ ⟨(-207561 : Int),
    999999⟩ i) : ℝ)) = vec6 (-(297823 / 1000000 : ℝ)) ((6729 / 31250 : ℝ)) (-(792439 / 10000000 :
    ℝ)) (-(211337 / 500000 : ℝ)) ((80927 / 125000 : ℝ)) (-(207561 / 1000000 : ℝ)) := by
    funext i
    fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 1 false ⟨(77570029 :
    Int), 49999999⟩ (vec6 ⟨(-297823 : Int), 999999⟩ ⟨(6729 : Int), 31249⟩ ⟨(-792439 : Int), 9999999⟩
    ⟨(-211337 : Int), 499999⟩ ⟨(80927 : Int), 124999⟩ ⟨(-207561 : Int), 999999⟩) ⟨(1 : Int),
    199999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 1 false (77570029 /
    50000000 : ℝ) (vec6 (-(297823 / 1000000 : ℝ)) ((6729 / 31250 : ℝ)) (-(792439 / 10000000 : ℝ))
    (-(211337 / 500000 : ℝ)) ((80927 / 125000 : ℝ)) (-(207561 / 1000000 : ℝ))) (1 / 200000000000 :
    ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 1 false ⟨(77570029 : Int), 49999999⟩
      (vec6 ⟨(-297823 : Int), 999999⟩ ⟨(6729 : Int), 31249⟩ ⟨(-792439 : Int), 9999999⟩ ⟨(-211337 :
      Int), 499999⟩ ⟨(80927 : Int), 124999⟩ ⟨(-207561 : Int), 999999⟩) ⟨(1 : Int), 199999999999⟩
      none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (77570029 / 50000000 : ℝ) (vec6 (-(297823 / 1000000 : ℝ))
    ((6729 / 31250 : ℝ)) (-(792439 / 10000000 : ℝ)) (-(211337 / 500000 : ℝ)) ((80927 / 125000 : ℝ))
    (-(207561 / 1000000 : ℝ))) (1 / 200000000000 : ℝ) x := by
    exact hrun box_nliLp_7409690040_cos_elim tree_nliLp_7409690040_cos_elim
      cert_nliLp_7409690040_cos_elim fun i => by
      fin_cases i <;>
        (dsimp [x, box_nliLp_7409690040_cos_elim, tBox, vec6];
          simp only [qrToQ_def]; norm_num)
      · exact ⟨hb1.1, hb1.2⟩
      · exact ⟨hb2.1, hb2.2⟩
      · exact ⟨hb3.1, hb3.2⟩
      · exact ⟨hb4.1, hb4.2⟩
      · exact ⟨hb5.1, hb5.2⟩
      · exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (151543 / 200000 : ℝ)) 1 false
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_one] at hres; linarith

theorem lpW2_1550635295 : lpIneqStatement_053 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y2 ∧
    y2 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (9 / 4 : ℝ))
    → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (9 / 4 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (9 / 4 : ℝ)) → y2 ≤ y3 → dihY y1 y2
    y3 y4 y5 y6 < (371 / 500 : ℝ) + (y1 * (261 / 1000 : ℝ) + y2 * -(203 / 1000 : ℝ) + y3 * -(203 /
    1000 : ℝ) + y4 * (193 / 250 : ℝ) + y5 * -(191 / 1000 : ℝ) + y6 * -(191 / 1000 : ℝ)) by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.191 : ℝ) = (191 / 1000 : ℝ) :=
      (by norm_num); have hfl2 : (0.203 : ℝ) = (203 / 1000 : ℝ) := (by norm_num); have hfl3 : (0.261
      : ℝ) = (261 / 1000 : ℝ) := (by norm_num); have hfl4 : (0.772 : ℝ) = (193 / 250 : ℝ) := (by
      norm_num); have hfl5 : (1.232 : ℝ) = (154 / 125 : ℝ) := (by norm_num); have hfl6 : (2.0 : ℝ) =
      (2 : ℝ) := (by norm_num); have hfl7 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl8
      : (2.25 : ℝ) = (9 / 4 : ℝ) := (by norm_num); have hfl9 : (4.0 : ℝ) = (4 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9]
      at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (109 / 50 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 :
      ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4
      ≤ (9 / 4 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (9 / 4 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤
      y6 ∧ y6 ≤ (9 / 4 : ℝ) := hy6
    have hcmp : dihY y1 y2 y3 y4 y5 y6 < (371 / 500 : ℝ) + (y1 * (261 / 1000 : ℝ) + y2 * -(203 /
      1000 : ℝ) + y3 * -(203 / 1000 : ℝ) + y4 * (193 / 250 : ℝ) + y5 * -(191 / 1000 : ℝ) + y6 *
      -(191 / 1000 : ℝ)) := by
      by_cases h23 : y2 ≤ y3
      · exact hcore y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 h23
      · have h := hcore y1 y3 y2 y4 y6 y5 hb1 hb3 hb2 hb4 hb6 hb5 (le_of_not_ge h23); rw [←
        dihY_sym_wing y1 y2 y3 y4 y5 y6] at h; linarith
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(371 : Int), 499⟩ : ℝ) = (371 / 500 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(261 : Int), 999⟩ ⟨(-203 : Int), 999⟩ ⟨(-203 : Int),
    999⟩ ⟨(193 : Int), 249⟩ ⟨(-191 : Int), 999⟩ ⟨(-191 : Int), 999⟩ i) : ℝ)) = vec6 ((261 / 1000 :
    ℝ)) (-(203 / 1000 : ℝ)) (-(203 / 1000 : ℝ)) ((193 / 250 : ℝ)) (-(191 / 1000 : ℝ)) (-(191 / 1000
    : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 0 true ⟨(371 : Int),
    499⟩ (vec6 ⟨(261 : Int), 999⟩ ⟨(-203 : Int), 999⟩ ⟨(-203 : Int), 999⟩ ⟨(193 : Int), 249⟩ ⟨(-191
    : Int), 999⟩ ⟨(-191 : Int), 999⟩) ⟨(1 : Int), 999999999999⟩] none [(1, 2)] b t = true → (tBox
    b).mem x → 0 < cosElimTarget 0 true (371 / 500 : ℝ) (vec6 ((261 / 1000 : ℝ)) (-(203 / 1000 : ℝ))
    (-(203 / 1000 : ℝ)) ((193 / 250 : ℝ)) (-(191 / 1000 : ℝ)) (-(191 / 1000 : ℝ))) (1 /
    1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 0 true ⟨(371 : Int), 499⟩ (vec6 ⟨(261 :
      Int), 999⟩ ⟨(-203 : Int), 999⟩ ⟨(-203 : Int), 999⟩ ⟨(193 : Int), 249⟩ ⟨(-191 : Int), 999⟩
      ⟨(-191 : Int), 999⟩) ⟨(1 : Int), 999999999999⟩ none b [(1, 2)] t hchk x hmem (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact hsp0) trivial
    rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 true (371 / 500 : ℝ) (vec6 ((261 / 1000 : ℝ)) (-(203 / 1000 : ℝ))
    (-(203 / 1000 : ℝ)) ((193 / 250 : ℝ)) (-(191 / 1000 : ℝ)) (-(191 / 1000 : ℝ))) (1 /
    1000000000000 : ℝ) x := by
    exact hrun box_nliLp_1550635295_cos_elim tree_nliLp_1550635295_cos_elim
      cert_nliLp_1550635295_cos_elim fun i => by
      fin_cases i <;>
        (dsimp [x, box_nliLp_1550635295_cos_elim, tBox, vec6];
          simp only [qrToQ_def]; norm_num)
      · exact ⟨hb1.1, hb1.2⟩
      · exact ⟨hb2.1, hb2.2⟩
      · exact ⟨hb3.1, hb3.2⟩
      · exact ⟨hb4.1, hb4.2⟩
      · exact ⟨hb5.1, hb5.2⟩
      · exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (507377 / 1000000 : ℝ)) 0 true
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith)
    (by norm_num) hpos
  simp only [↓reduceIte, vec6, Fin.val_zero] at hres; linarith

end Kepler.Nli.LpCompact.W2
