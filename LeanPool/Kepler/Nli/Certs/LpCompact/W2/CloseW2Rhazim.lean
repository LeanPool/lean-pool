/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.HelpersW2
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSound
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertW2RhazimB0
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertW2RhazimB1
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertW2RhazimB3
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertW2RhazimB2

/-!
# Close W2Rhazim

Kepler.Nli.LpCompact.W2.CloseW2Rhazim — Wave W2 RhazimCos LP NLI Closures (all 4 theorems).

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.W2

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Assembly (lpIneqStatement_067 lpIneqStatement_071 lpIneqStatement_080)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open scoped BigOperators


private theorem replay9251360200 {goal : Prop} (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.rhazimCos0 ⟨(4074 : Int),
    3124⟩ (vec6 ⟨(433 : Int), 499⟩ ⟨(-761 : Int), 1999⟩ ⟨(-761 : Int), 1999⟩ ⟨(841 : Int), 999⟩
    ⟨(-501 : Int), 999⟩ ⟨(-501 : Int), 999⟩) ⟨(51 : Int), 499999999999⟩] none [(1, 2)] b t = true →
      (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6) → goal) : goal := by
  let x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  by_cases hc_0_5191 : y1 ≤ (113 / 50 : ℝ)
  · by_cases hc_4_2848 : y5 ≤ (113 / 50 : ℝ)
    · by_cases hc_5_3318 : y6 ≤ (113 / 50 : ℝ)
      · by_cases hc_1_3103 : y2 ≤ (113 / 50 : ℝ)
        · by_cases hc_2_5299 : y3 ≤ (113 / 50 : ℝ)
          · by_cases hc_0_6325 : y1 ≤ (213 / 100 : ℝ)
            · by_cases hc_4_3982 : y5 ≤ (213 / 100 : ℝ)
              · exact hrun box_nliLp_9251360200_rhazim_cos_s0 tree_nliLp_9251360200_rhazim_cos_s0
                  cert_nliLp_9251360200_rhazim_cos_s0 fun i => by
                    fin_cases i <;>
                      (dsimp [x, box_nliLp_9251360200_rhazim_cos_s0, tBox, vec6];
                        simp only [qrToQ_def]; norm_num)
                    · exact ⟨hb1.1, hc_0_6325⟩
                    · exact ⟨hb2.1, hc_1_3103⟩
                    · exact ⟨hb3.1, hc_2_5299⟩
                    · exact ⟨hb4.1, hb4.2⟩
                    · exact ⟨hb5.1, hc_4_3982⟩
                    · exact ⟨hb6.1, hc_5_3318⟩
              · exact hrun box_nliLp_9251360200_rhazim_cos_s1 tree_nliLp_9251360200_rhazim_cos_s1
                  cert_nliLp_9251360200_rhazim_cos_s1 fun i => by
                    fin_cases i <;>
                      (dsimp [x, box_nliLp_9251360200_rhazim_cos_s1, tBox, vec6];
                        simp only [qrToQ_def]; norm_num)
                    · exact ⟨hb1.1, hc_0_6325⟩
                    · exact ⟨hb2.1, hc_1_3103⟩
                    · exact ⟨hb3.1, hc_2_5299⟩
                    · exact ⟨hb4.1, hb4.2⟩
                    · exact ⟨le_of_not_ge hc_4_3982, hc_4_2848⟩
                    · exact ⟨hb6.1, hc_5_3318⟩
            · exact hrun box_nliLp_9251360200_rhazim_cos_s2 tree_nliLp_9251360200_rhazim_cos_s2
                cert_nliLp_9251360200_rhazim_cos_s2 fun i => by
                  fin_cases i <;>
                    (dsimp [x, box_nliLp_9251360200_rhazim_cos_s2, tBox, vec6];
                      simp only [qrToQ_def]; norm_num)
                  · exact ⟨le_of_not_ge hc_0_6325, hc_0_5191⟩
                  · exact ⟨hb2.1, hc_1_3103⟩
                  · exact ⟨hb3.1, hc_2_5299⟩
                  · exact ⟨hb4.1, hb4.2⟩
                  · exact ⟨hb5.1, hc_4_2848⟩
                  · exact ⟨hb6.1, hc_5_3318⟩
          · by_cases hc_4_5817 : y5 ≤ (213 / 100 : ℝ)
            · exact hrun box_nliLp_9251360200_rhazim_cos_s3 tree_nliLp_9251360200_rhazim_cos_s3
                cert_nliLp_9251360200_rhazim_cos_s3 fun i => by
                  fin_cases i <;>
                    (dsimp [x, box_nliLp_9251360200_rhazim_cos_s3, tBox, vec6];
                      simp only [qrToQ_def]; norm_num)
                  · exact ⟨hb1.1, hc_0_5191⟩
                  · exact ⟨hb2.1, hc_1_3103⟩
                  · exact ⟨le_of_not_ge hc_2_5299, hb3.2⟩
                  · exact ⟨hb4.1, hb4.2⟩
                  · exact ⟨hb5.1, hc_4_5817⟩
                  · exact ⟨hb6.1, hc_5_3318⟩
            · exact hrun box_nliLp_9251360200_rhazim_cos_s4 tree_nliLp_9251360200_rhazim_cos_s4
                cert_nliLp_9251360200_rhazim_cos_s4 fun i => by
                  fin_cases i <;>
                    (dsimp [x, box_nliLp_9251360200_rhazim_cos_s4, tBox, vec6];
                      simp only [qrToQ_def]; norm_num)
                  · exact ⟨hb1.1, hc_0_5191⟩
                  · exact ⟨hb2.1, hc_1_3103⟩
                  · exact ⟨le_of_not_ge hc_2_5299, hb3.2⟩
                  · exact ⟨hb4.1, hb4.2⟩
                  · exact ⟨le_of_not_ge hc_4_5817, hc_4_2848⟩
                  · exact ⟨hb6.1, hc_5_3318⟩
        · exact hrun box_nliLp_9251360200_rhazim_cos_s5 tree_nliLp_9251360200_rhazim_cos_s5
            cert_nliLp_9251360200_rhazim_cos_s5 fun i => by
              fin_cases i <;>
                (dsimp [x, box_nliLp_9251360200_rhazim_cos_s5, tBox, vec6];
                  simp only [qrToQ_def]; norm_num)
              · exact ⟨hb1.1, hc_0_5191⟩
              · exact ⟨le_of_not_ge hc_1_3103, hb2.2⟩
              · exact ⟨hb3.1, hb3.2⟩
              · exact ⟨hb4.1, hb4.2⟩
              · exact ⟨hb5.1, hc_4_2848⟩
              · exact ⟨hb6.1, hc_5_3318⟩
      · by_cases hc_1_3103 : y2 ≤ (113 / 50 : ℝ)
        · exact hrun box_nliLp_9251360200_rhazim_cos_s6 tree_nliLp_9251360200_rhazim_cos_s6
            cert_nliLp_9251360200_rhazim_cos_s6 fun i => by
              fin_cases i <;>
                (dsimp [x, box_nliLp_9251360200_rhazim_cos_s6, tBox, vec6];
                  simp only [qrToQ_def]; norm_num)
              · exact ⟨hb1.1, hc_0_5191⟩
              · exact ⟨hb2.1, hc_1_3103⟩
              · exact ⟨hb3.1, hb3.2⟩
              · exact ⟨hb4.1, hb4.2⟩
              · exact ⟨hb5.1, hc_4_2848⟩
              · exact ⟨le_of_not_ge hc_5_3318, hb6.2⟩
        · exact hrun box_nliLp_9251360200_rhazim_cos_s7 tree_nliLp_9251360200_rhazim_cos_s7
            cert_nliLp_9251360200_rhazim_cos_s7 fun i => by
              fin_cases i <;>
                (dsimp [x, box_nliLp_9251360200_rhazim_cos_s7, tBox, vec6];
                  simp only [qrToQ_def]; norm_num)
              · exact ⟨hb1.1, hc_0_5191⟩
              · exact ⟨le_of_not_ge hc_1_3103, hb2.2⟩
              · exact ⟨hb3.1, hb3.2⟩
              · exact ⟨hb4.1, hb4.2⟩
              · exact ⟨hb5.1, hc_4_2848⟩
              · exact ⟨le_of_not_ge hc_5_3318, hb6.2⟩
    · by_cases hc_5_3318 : y6 ≤ (113 / 50 : ℝ)
      · exact hrun box_nliLp_9251360200_rhazim_cos_s8 tree_nliLp_9251360200_rhazim_cos_s8
          cert_nliLp_9251360200_rhazim_cos_s8 fun i => by
            fin_cases i <;>
              (dsimp [x, box_nliLp_9251360200_rhazim_cos_s8, tBox, vec6];
                simp only [qrToQ_def]; norm_num)
            · exact ⟨hb1.1, hc_0_5191⟩
            · exact ⟨hb2.1, hb2.2⟩
            · exact ⟨hb3.1, hb3.2⟩
            · exact ⟨hb4.1, hb4.2⟩
            · exact ⟨le_of_not_ge hc_4_2848, hb5.2⟩
            · exact ⟨hb6.1, hc_5_3318⟩
      · exact hrun box_nliLp_9251360200_rhazim_cos_s9 tree_nliLp_9251360200_rhazim_cos_s9
          cert_nliLp_9251360200_rhazim_cos_s9 fun i => by
            fin_cases i <;>
              (dsimp [x, box_nliLp_9251360200_rhazim_cos_s9, tBox, vec6];
                simp only [qrToQ_def]; norm_num)
            · exact ⟨hb1.1, hc_0_5191⟩
            · exact ⟨hb2.1, hb2.2⟩
            · exact ⟨hb3.1, hb3.2⟩
            · exact ⟨hb4.1, hb4.2⟩
            · exact ⟨le_of_not_ge hc_4_2848, hb5.2⟩
            · exact ⟨le_of_not_ge hc_5_3318, hb6.2⟩
  · by_cases hc_4_2848 : y5 ≤ (113 / 50 : ℝ)
    · by_cases hc_5_3318 : y6 ≤ (113 / 50 : ℝ)
      · by_cases hc_1_3103 : y2 ≤ (113 / 50 : ℝ)
        · exact hrun box_nliLp_9251360200_rhazim_cos_s10 tree_nliLp_9251360200_rhazim_cos_s10
            cert_nliLp_9251360200_rhazim_cos_s10 fun i => by
              fin_cases i <;>
                (dsimp [x, box_nliLp_9251360200_rhazim_cos_s10, tBox, vec6];
                  simp only [qrToQ_def]; norm_num)
              · exact ⟨le_of_not_ge hc_0_5191, hb1.2⟩
              · exact ⟨hb2.1, hc_1_3103⟩
              · exact ⟨hb3.1, hb3.2⟩
              · exact ⟨hb4.1, hb4.2⟩
              · exact ⟨hb5.1, hc_4_2848⟩
              · exact ⟨hb6.1, hc_5_3318⟩
        · exact hrun box_nliLp_9251360200_rhazim_cos_s11 tree_nliLp_9251360200_rhazim_cos_s11
            cert_nliLp_9251360200_rhazim_cos_s11 fun i => by
              fin_cases i <;>
                (dsimp [x, box_nliLp_9251360200_rhazim_cos_s11, tBox, vec6];
                  simp only [qrToQ_def]; norm_num)
              · exact ⟨le_of_not_ge hc_0_5191, hb1.2⟩
              · exact ⟨le_of_not_ge hc_1_3103, hb2.2⟩
              · exact ⟨hb3.1, hb3.2⟩
              · exact ⟨hb4.1, hb4.2⟩
              · exact ⟨hb5.1, hc_4_2848⟩
              · exact ⟨hb6.1, hc_5_3318⟩
      · exact hrun box_nliLp_9251360200_rhazim_cos_s12 tree_nliLp_9251360200_rhazim_cos_s12
          cert_nliLp_9251360200_rhazim_cos_s12 fun i => by
            fin_cases i <;>
              (dsimp [x, box_nliLp_9251360200_rhazim_cos_s12, tBox, vec6];
                simp only [qrToQ_def]; norm_num)
            · exact ⟨le_of_not_ge hc_0_5191, hb1.2⟩
            · exact ⟨hb2.1, hb2.2⟩
            · exact ⟨hb3.1, hb3.2⟩
            · exact ⟨hb4.1, hb4.2⟩
            · exact ⟨hb5.1, hc_4_2848⟩
            · exact ⟨le_of_not_ge hc_5_3318, hb6.2⟩
    · exact hrun box_nliLp_9251360200_rhazim_cos_s13 tree_nliLp_9251360200_rhazim_cos_s13
        cert_nliLp_9251360200_rhazim_cos_s13 fun i => by
          fin_cases i <;>
            (dsimp [x, box_nliLp_9251360200_rhazim_cos_s13, tBox, vec6];
              simp only [qrToQ_def]; norm_num)
          · exact ⟨le_of_not_ge hc_0_5191, hb1.2⟩
          · exact ⟨hb2.1, hb2.2⟩
          · exact ⟨hb3.1, hb3.2⟩
          · exact ⟨hb4.1, hb4.2⟩
          · exact ⟨le_of_not_ge hc_4_2848, hb5.2⟩
          · exact ⟨hb6.1, hb6.2⟩

theorem lpW2_9251360200 : lpIneqStatement_071 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2
    ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤ y4 ∧ y4 ≤
    (2828427124747 / 1000000000000 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6
    ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → (4074 / 3125 : ℝ) + (y1 * (433 / 500 : ℝ) + y2 * -(761 / 2000 : ℝ)
    + y3 * -(761 / 2000 : ℝ) + y4 * (841 / 1000 : ℝ) + y5 * -(501 / 1000 : ℝ) + y6 * -(501 / 1000 :
    ℝ)) < rhazim y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.3805 : ℝ) = (761 / 2000 : ℝ) :=
      (by norm_num); have hfl2 : (0.501 : ℝ) = (501 / 1000 : ℝ) := (by norm_num); have hfl3 : (0.841
      : ℝ) = (841 / 1000 : ℝ) := (by norm_num); have hfl4 : (0.866 : ℝ) = (433 / 500 : ℝ) := (by
      norm_num); have hfl5 : (1.629 : ℝ) = (1629 / 1000 : ℝ) := (by norm_num); have hfl6 : (2.0 : ℝ)
      = (2 : ℝ) := (by norm_num); have hfl7 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl8
      : (4.0 : ℝ) = (4 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 :
      ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4
      ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 :
      (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : (4074 / 3125 : ℝ) + (y1 * (433 / 500 : ℝ) + y2 * -(761 / 2000 : ℝ) + y3 * -(761 /
      2000 : ℝ) + y4 * (841 / 1000 : ℝ) + y5 * -(501 / 1000 : ℝ) + y6 * -(501 / 1000 : ℝ)) < rhazim
      y1 y2 y3 y4 y5 y6 := by
      by_cases h23 : y2 ≤ y3
      · exact hcore y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 h23
      · have h := hcore y1 y3 y2 y4 y6 y5 hb1 hb3 hb2 hb4 hb6 hb5 (le_of_not_ge h23); rw [←
        rhazim_sym_wing y1 y2 y3 y4 y5 y6] at h; linarith
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(4074 : Int), 3124⟩ : ℝ) = (4074 / 3125 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hRm_c : (qrToQ ⟨(51 : Int), 499999999999⟩ : ℝ) = (51 / 500000000000 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(433 : Int), 499⟩ ⟨(-761 : Int), 1999⟩ ⟨(-761 : Int),
    1999⟩ ⟨(841 : Int), 999⟩ ⟨(-501 : Int), 999⟩ ⟨(-501 : Int), 999⟩ i) : ℝ)) = vec6 ((433 / 500 :
    ℝ)) (-(761 / 2000 : ℝ)) (-(761 / 2000 : ℝ)) ((841 / 1000 : ℝ)) (-(501 / 1000 : ℝ)) (-(501 / 1000
    : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.rhazimCos0 ⟨(4074 : Int),
    3124⟩ (vec6 ⟨(433 : Int), 499⟩ ⟨(-761 : Int), 1999⟩ ⟨(-761 : Int), 1999⟩ ⟨(841 : Int), 999⟩
    ⟨(-501 : Int), 999⟩ ⟨(-501 : Int), 999⟩) ⟨(51 : Int), 499999999999⟩] none [(1, 2)] b t = true →
    (tBox b).mem x → 0 < rhazimCosTarget 0 false (4074 / 3125 : ℝ) (vec6 ((433 / 500 : ℝ)) (-(761 /
    2000 : ℝ)) (-(761 / 2000 : ℝ)) ((841 / 1000 : ℝ)) (-(501 / 1000 : ℝ)) (-(501 / 1000 : ℝ))) (51 /
    500000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := rhazimCos0_pos_of_analytic ⟨(4074 : Int), 3124⟩ (vec6 ⟨(433 :
      Int), 499⟩ ⟨(-761 : Int), 1999⟩ ⟨(-761 : Int), 1999⟩ ⟨(841 : Int), 999⟩ ⟨(-501 : Int), 999⟩
      ⟨(-501 : Int), 999⟩) ⟨(51 : Int), 499999999999⟩ none b [(1, 2)] t hchk x hmem (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact hsp0) trivial
    rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos := replay9251360200 y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hrun
  obtain ⟨hc1_lo, hc1_hi⟩ := const1_bounds
  have hrho_lo : 1 + (y1 - 2) * ((25 / 13 : ℝ) * (175479 / 1000000)) ≤ rho y1 := by
    rw [rho_eq]
    nlinarith [hb1.1]
  have hrho_hi : rho y1 ≤ 1 + (y1 - 2) * ((25 / 13 : ℝ) * (175480 / 1000000)) := by
    rw [rho_eq]
    nlinarith [hb1.1]
  have hres := rhazimSlot_gt_of_rhazimCos_box (M_up := (4293 / 5000 : ℝ)) ⟨0, by omega⟩ hb1 hb2 hb3
    (deltaY_pos_252_30_4 (y4 := y4) hb1 hb2 hb3 ⟨by linarith, by linarith⟩ hb5 hb6)
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [↓reduceIte, vec6] at hres; linarith

theorem lpW2_5957966880 : lpIneqStatement_080 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2
    ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ)) →
    ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 →
    y2 ≤ y6 → (393 / 250 : ℝ) + (y1 * (3 / 5 : ℝ) + y2 * -(3639 / 10000 : ℝ) + y3 * -(3639 / 10000 :
    ℝ) + y4 * (137 / 200 : ℝ) + y5 * -(3639 / 10000 : ℝ) + y6 * -(3639 / 10000 : ℝ)) < rhazim y1 y2
    y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.3639 : ℝ) = (3639 / 10000 : ℝ)
      := (by norm_num); have hfl2 : (0.6 : ℝ) = (3 / 5 : ℝ) := (by norm_num); have hfl3 : (0.685 :
      ℝ) = (137 / 200 : ℝ) := (by norm_num); have hfl4 : (1.2308 : ℝ) = (3077 / 2500 : ℝ) := (by
      norm_num); have hfl5 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl6 : (2.52 : ℝ) = (63 / 25
      : ℝ) := (by norm_num); have hfl7 : (8.0 : ℝ) = (8 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 :
      ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤
      (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ)
      ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : (393 / 250 : ℝ) + (y1 * (3 / 5 : ℝ) + y2 * -(3639 / 10000 : ℝ) + y3 * -(3639 / 10000
      : ℝ) + y4 * (137 / 200 : ℝ) + y5 * -(3639 / 10000 : ℝ) + y6 * -(3639 / 10000 : ℝ)) < rhazim y1
      y2 y3 y4 y5 y6 := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 :
      ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤
      a4 ∧ a4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25
      : ℝ)) → (393 / 250 : ℝ) + (a1 * (3 / 5 : ℝ) + a2 * -(3639 / 10000 : ℝ) + a3 * -(3639 / 10000 :
      ℝ) + a4 * (137 / 200 : ℝ) + a5 * -(3639 / 10000 : ℝ) + a6 * -(3639 / 10000 : ℝ)) < rhazim a1
      a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hp := h h1 h3 h2 h4 h6 h5
        rw [← rhazim_sym_wing a1 a2 a3 a4 a5 a6] at hp
        linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hp := h h1 h6 h5 h4 h3 h2
        rw [← rhazim_sym_fb a1 a2 a3 a4 a5 a6] at hp
        linarith)
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5
        h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(393 : Int), 249⟩ : ℝ) = (393 / 250 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hRm_c : (qrToQ ⟨(603 : Int), 499999999999⟩ : ℝ) = (603 / 500000000000 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(3 : Int), 4⟩ ⟨(-3639 : Int), 9999⟩ ⟨(-3639 : Int),
    9999⟩ ⟨(137 : Int), 199⟩ ⟨(-3639 : Int), 9999⟩ ⟨(-3639 : Int), 9999⟩ i) : ℝ)) = vec6 ((3 / 5 :
    ℝ)) (-(3639 / 10000 : ℝ)) (-(3639 / 10000 : ℝ)) ((137 / 200 : ℝ)) (-(3639 / 10000 : ℝ)) (-(3639
    / 10000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.rhazimCos0 ⟨(393 : Int), 249⟩
    (vec6 ⟨(3 : Int), 4⟩ ⟨(-3639 : Int), 9999⟩ ⟨(-3639 : Int), 9999⟩ ⟨(137 : Int), 199⟩ ⟨(-3639 :
    Int), 9999⟩ ⟨(-3639 : Int), 9999⟩) ⟨(603 : Int), 499999999999⟩] none [(1, 2), (1, 4), (1, 5)] b
    t = true → (tBox b).mem x → 0 < rhazimCosTarget 0 false (393 / 250 : ℝ) (vec6 ((3 / 5 : ℝ))
    (-(3639 / 10000 : ℝ)) (-(3639 / 10000 : ℝ)) ((137 / 200 : ℝ)) (-(3639 / 10000 : ℝ)) (-(3639 /
    10000 : ℝ))) (603 / 500000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := rhazimCos0_pos_of_analytic ⟨(393 : Int), 249⟩ (vec6 ⟨(3 : Int),
      4⟩ ⟨(-3639 : Int), 9999⟩ ⟨(-3639 : Int), 9999⟩ ⟨(137 : Int), 199⟩ ⟨(-3639 : Int), 9999⟩
      ⟨(-3639 : Int), 9999⟩) ⟨(603 : Int), 499999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk x
      hmem
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact hsp0
        · exact hsp1
        · exact hsp2) trivial
    rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < rhazimCosTarget 0 false (393 / 250 : ℝ) (vec6 ((3 / 5 : ℝ)) (-(3639 / 10000 : ℝ))
    (-(3639 / 10000 : ℝ)) ((137 / 200 : ℝ)) (-(3639 / 10000 : ℝ)) (-(3639 / 10000 : ℝ))) (603 /
    500000000000 : ℝ) x := by
    by_cases hc_0_2559 : y1 ≤ (113 / 50 : ℝ)
    · by_cases hc_1_7771 : y2 ≤ (113 / 50 : ℝ)
      · by_cases hc_4_7011 : y5 ≤ (113 / 50 : ℝ)
        · by_cases hc_2_9839 : y3 ≤ (113 / 50 : ℝ)
          · exact hrun box_nliLp_5957966880_rhazim_cos_s0 tree_nliLp_5957966880_rhazim_cos_s0
              cert_nliLp_5957966880_rhazim_cos_s0 fun i => by
                fin_cases i <;>
                  (dsimp [x, box_nliLp_5957966880_rhazim_cos_s0, tBox, vec6];
                    simp only [qrToQ_def]; norm_num)
                · exact ⟨hb1.1, hc_0_2559⟩
                · exact ⟨hb2.1, hc_1_7771⟩
                · exact ⟨hb3.1, hc_2_9839⟩
                · exact ⟨hb4.1, hb4.2⟩
                · exact ⟨hb5.1, hc_4_7011⟩
                · exact ⟨hb6.1, hb6.2⟩
          · exact hrun box_nliLp_5957966880_rhazim_cos_s1 tree_nliLp_5957966880_rhazim_cos_s1
              cert_nliLp_5957966880_rhazim_cos_s1 fun i => by
                fin_cases i <;>
                  (dsimp [x, box_nliLp_5957966880_rhazim_cos_s1, tBox, vec6];
                    simp only [qrToQ_def]; norm_num)
                · exact ⟨hb1.1, hc_0_2559⟩
                · exact ⟨hb2.1, hc_1_7771⟩
                · exact ⟨le_of_not_ge hc_2_9839, hb3.2⟩
                · exact ⟨hb4.1, hb4.2⟩
                · exact ⟨hb5.1, hc_4_7011⟩
                · exact ⟨hb6.1, hb6.2⟩
        · exact hrun box_nliLp_5957966880_rhazim_cos_s2 tree_nliLp_5957966880_rhazim_cos_s2
            cert_nliLp_5957966880_rhazim_cos_s2 fun i => by
              fin_cases i <;>
                (dsimp [x, box_nliLp_5957966880_rhazim_cos_s2, tBox, vec6];
                  simp only [qrToQ_def]; norm_num)
              · exact ⟨hb1.1, hc_0_2559⟩
              · exact ⟨hb2.1, hc_1_7771⟩
              · exact ⟨hb3.1, hb3.2⟩
              · exact ⟨hb4.1, hb4.2⟩
              · exact ⟨le_of_not_ge hc_4_7011, hb5.2⟩
              · exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_5957966880_rhazim_cos_s3 tree_nliLp_5957966880_rhazim_cos_s3
          cert_nliLp_5957966880_rhazim_cos_s3 fun i => by
            fin_cases i <;>
              (dsimp [x, box_nliLp_5957966880_rhazim_cos_s3, tBox, vec6];
                simp only [qrToQ_def]; norm_num)
            · exact ⟨hb1.1, hc_0_2559⟩
            · exact ⟨le_of_not_ge hc_1_7771, hb2.2⟩
            · exact ⟨hb3.1, hb3.2⟩
            · exact ⟨hb4.1, hb4.2⟩
            · exact ⟨hb5.1, hb5.2⟩
            · exact ⟨hb6.1, hb6.2⟩
    · by_cases hc_1_7771 : y2 ≤ (113 / 50 : ℝ)
      · by_cases hc_4_7011 : y5 ≤ (113 / 50 : ℝ)
        · exact hrun box_nliLp_5957966880_rhazim_cos_s4 tree_nliLp_5957966880_rhazim_cos_s4
            cert_nliLp_5957966880_rhazim_cos_s4 fun i => by
              fin_cases i <;>
                (dsimp [x, box_nliLp_5957966880_rhazim_cos_s4, tBox, vec6];
                  simp only [qrToQ_def]; norm_num)
              · exact ⟨le_of_not_ge hc_0_2559, hb1.2⟩
              · exact ⟨hb2.1, hc_1_7771⟩
              · exact ⟨hb3.1, hb3.2⟩
              · exact ⟨hb4.1, hb4.2⟩
              · exact ⟨hb5.1, hc_4_7011⟩
              · exact ⟨hb6.1, hb6.2⟩
        · exact hrun box_nliLp_5957966880_rhazim_cos_s5 tree_nliLp_5957966880_rhazim_cos_s5
            cert_nliLp_5957966880_rhazim_cos_s5 fun i => by
              fin_cases i <;>
                (dsimp [x, box_nliLp_5957966880_rhazim_cos_s5, tBox, vec6];
                  simp only [qrToQ_def]; norm_num)
              · exact ⟨le_of_not_ge hc_0_2559, hb1.2⟩
              · exact ⟨hb2.1, hc_1_7771⟩
              · exact ⟨hb3.1, hb3.2⟩
              · exact ⟨hb4.1, hb4.2⟩
              · exact ⟨le_of_not_ge hc_4_7011, hb5.2⟩
              · exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_5957966880_rhazim_cos_s6 tree_nliLp_5957966880_rhazim_cos_s6
          cert_nliLp_5957966880_rhazim_cos_s6 fun i => by
            fin_cases i <;>
              (dsimp [x, box_nliLp_5957966880_rhazim_cos_s6, tBox, vec6];
                simp only [qrToQ_def]; norm_num)
            · exact ⟨le_of_not_ge hc_0_2559, hb1.2⟩
            · exact ⟨le_of_not_ge hc_1_7771, hb2.2⟩
            · exact ⟨hb3.1, hb3.2⟩
            · exact ⟨hb4.1, hb4.2⟩
            · exact ⟨hb5.1, hb5.2⟩
            · exact ⟨hb6.1, hb6.2⟩
  obtain ⟨hc1_lo, hc1_hi⟩ := const1_bounds
  have hrho_lo : 1 + (y1 - 2) * ((25 / 13 : ℝ) * (175479 / 1000000)) ≤ rho y1 := by
    rw [rho_eq]
    nlinarith [hb1.1]
  have hrho_hi : rho y1 ≤ 1 + (y1 - 2) * ((25 / 13 : ℝ) * (175480 / 1000000)) := by
    rw [rho_eq]
    nlinarith [hb1.1]
  have hres := rhazimSlot_gt_of_rhazimCos_box (M_up := (1097 / 1000 : ℝ)) ⟨0, by omega⟩ hb1 hb2 hb3
    (deltaY_pos_252_30_4 (y4 := y4) hb1 hb2 hb3 ⟨by linarith, by linarith⟩ hb5 hb6)
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith)
    (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [↓reduceIte, vec6] at hres; linarith

end Kepler.Nli.LpCompact.W2
