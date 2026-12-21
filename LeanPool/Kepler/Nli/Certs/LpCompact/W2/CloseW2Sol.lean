/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.HelpersW2
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSound
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertW2SolB0
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CertW2SolB1

/-!
# Close W2Sol

Kepler.Nli.LpCompact.W2.CloseW2Sol — Wave W2 SolTan LP NLI Closures (all 4 theorems).
Uses `useSq=false` on `nliLp_7726998381` (6 shards) and `nliLp_8611785756` (4 shards).
Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.W2

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_050 lpIneqStatement_062 lpIneqStatement_084)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open scoped BigOperators


theorem lpW2_7394240696 : lpIneqStatement_084 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2
    ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ)) →
    ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y1 ≤ y2 → y2 ≤ y3 →
    2 * ((6621 / 8000 : ℝ) + (y1 * -(19 / 100 : ℝ) + y2 * -(19 / 100 : ℝ) + y3 * -(19 / 100 : ℝ) +
    y4 * (49 / 500 : ℝ) + y5 * (49 / 500 : ℝ) + y6 * (49 / 500 : ℝ))) < solY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.196 : ℝ) = (49 / 250 : ℝ) :=
      (by norm_num); have hfl2 : (0.38 : ℝ) = (19 / 50 : ℝ) := (by norm_num); have hfl3 : (0.55125 :
      ℝ) = (441 / 800 : ℝ) := (by norm_num); have hfl4 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have
      hfl5 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl6 : (6.0 : ℝ) = (6 : ℝ) := by
      norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hcmp : 2 * ((6621 / 8000 : ℝ) + (y1 * -(19 / 100 : ℝ) + y2 * -(19 / 100 : ℝ) + y3 * -(19 /
      100 : ℝ) + y4 * (49 / 500 : ℝ) + y5 * (49 / 500 : ℝ) + y6 * (49 / 500 : ℝ))) < solY y1 y2 y3
      y4 y5 y6 := s3_sort_6 (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2
      : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a4 ∧ a4 ≤
      (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → 2
      * ((6621 / 8000 : ℝ) + (a1 * -(19 / 100 : ℝ) + a2 * -(19 / 100 : ℝ) + a3 * -(19 / 100 : ℝ) +
      a4 * (49 / 500 : ℝ) + a5 * (49 / 500 : ℝ) + a6 * (49 / 500 : ℝ))) < solY a1 a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hp := h h2 h1 h3 h5 h4 h6
        rw [← solY_swap12 a1 a2 a3 a4 a5 a6] at hp
        linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hp := h h1 h3 h2 h4 h6 h5
        rw [← solY_swap23 a1 a2 a3 a4 a5 a6] at hp
        linarith)
      (fun a1 a2 a3 a4 a5 a6 h12 h23 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
        h12 h23)
      y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have huc_c : (qrToQ ⟨(6621 : Int), 7999⟩ : ℝ) = (6621 / 8000 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have hRm_c : (qrToQ ⟨(3 : Int), 999999999999⟩ : ℝ) = (3 / 1000000000000 : ℝ) := by
    simp only [qrToQ_def]
    norm_num
  have huy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-19 : Int), 99⟩ ⟨(-19 : Int), 99⟩ ⟨(-19 : Int), 99⟩
    ⟨(49 : Int), 499⟩ ⟨(49 : Int), 499⟩ ⟨(49 : Int), 499⟩ i) : ℝ)) = vec6 (-(19 / 100 : ℝ)) (-(19 /
    100 : ℝ)) (-(19 / 100 : ℝ)) ((49 / 500 : ℝ)) ((49 / 500 : ℝ)) ((49 / 500 : ℝ)) := by
    funext i
    fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.solTan0 ⟨(6621 : Int), 7999⟩
    (vec6 ⟨(-19 : Int), 99⟩ ⟨(-19 : Int), 99⟩ ⟨(-19 : Int), 99⟩ ⟨(49 : Int), 499⟩ ⟨(49 : Int), 499⟩
    ⟨(49 : Int), 499⟩) ⟨(3 : Int), 999999999999⟩] none [(0, 1), (1, 2)] b t = true → (tBox b).mem x
    → 0 < solTanTarget false false (6621 / 8000 : ℝ) (vec6 (-(19 / 100 : ℝ)) (-(19 / 100 : ℝ)) (-(19
    / 100 : ℝ)) ((49 / 500 : ℝ)) ((49 / 500 : ℝ)) ((49 / 500 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := solTan0_pos_of_analytic ⟨(6621 : Int), 7999⟩ (vec6 ⟨(-19 : Int),
      99⟩ ⟨(-19 : Int), 99⟩ ⟨(-19 : Int), 99⟩ ⟨(49 : Int), 499⟩ ⟨(49 : Int), 499⟩ ⟨(49 : Int), 499⟩)
      ⟨(3 : Int), 999999999999⟩ none b [(0, 1), (1, 2)] t hchk x hmem
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hsp0
        · exact hsp1) trivial
    rwa [huc_c, huy_c, hRm_c] at hp
  have hpos : 0 < solTanTarget false false (6621 / 8000 : ℝ) (vec6 (-(19 / 100 : ℝ)) (-(19 / 100 :
    ℝ)) (-(19 / 100 : ℝ)) ((49 / 500 : ℝ)) ((49 / 500 : ℝ)) ((49 / 500 : ℝ))) (3 / 1000000000000 :
    ℝ) x := by
    by_cases hc_0_9299 : y1 ≤ (113 / 50 : ℝ)
    · by_cases hc_1_8977 : y2 ≤ (113 / 50 : ℝ)
      · by_cases hc_2_3957 : y3 ≤ (113 / 50 : ℝ)
        · by_cases hc_3_6047 : y4 ≤ (113 / 50 : ℝ)
          · by_cases hc_4_7294 : y5 ≤ (113 / 50 : ℝ)
            · by_cases hc_5_4042 : y6 ≤ (113 / 50 : ℝ)
              · exact hrun box_nliLp_7394240696_sol_tan_s0 tree_nliLp_7394240696_sol_tan_s0
                  cert_nliLp_7394240696_sol_tan_s0 fun i => by
                    fin_cases i <;>
                      (dsimp [x, box_nliLp_7394240696_sol_tan_s0, tBox, vec6];
                        simp only [qrToQ_def]; norm_num)
                    · exact ⟨hb1.1, hc_0_9299⟩
                    · exact ⟨hb2.1, hc_1_8977⟩
                    · exact ⟨hb3.1, hc_2_3957⟩
                    · exact ⟨hb4.1, hc_3_6047⟩
                    · exact ⟨hb5.1, hc_4_7294⟩
                    · exact ⟨hb6.1, hc_5_4042⟩
              · exact hrun box_nliLp_7394240696_sol_tan_s1 tree_nliLp_7394240696_sol_tan_s1
                  cert_nliLp_7394240696_sol_tan_s1 fun i => by
                    fin_cases i <;>
                      (dsimp [x, box_nliLp_7394240696_sol_tan_s1, tBox, vec6];
                        simp only [qrToQ_def]; norm_num)
                    · exact ⟨hb1.1, hc_0_9299⟩
                    · exact ⟨hb2.1, hc_1_8977⟩
                    · exact ⟨hb3.1, hc_2_3957⟩
                    · exact ⟨hb4.1, hc_3_6047⟩
                    · exact ⟨hb5.1, hc_4_7294⟩
                    · exact ⟨le_of_not_ge hc_5_4042, hb6.2⟩
            · exact hrun box_nliLp_7394240696_sol_tan_s2 tree_nliLp_7394240696_sol_tan_s2
                cert_nliLp_7394240696_sol_tan_s2 fun i => by
                  fin_cases i <;>
                    (dsimp [x, box_nliLp_7394240696_sol_tan_s2, tBox, vec6];
                      simp only [qrToQ_def]; norm_num)
                  · exact ⟨hb1.1, hc_0_9299⟩
                  · exact ⟨hb2.1, hc_1_8977⟩
                  · exact ⟨hb3.1, hc_2_3957⟩
                  · exact ⟨hb4.1, hc_3_6047⟩
                  · exact ⟨le_of_not_ge hc_4_7294, hb5.2⟩
                  · exact ⟨hb6.1, hb6.2⟩
          · exact hrun box_nliLp_7394240696_sol_tan_s3 tree_nliLp_7394240696_sol_tan_s3
              cert_nliLp_7394240696_sol_tan_s3 fun i => by
                fin_cases i <;>
                  (dsimp [x, box_nliLp_7394240696_sol_tan_s3, tBox, vec6];
                    simp only [qrToQ_def]; norm_num)
                · exact ⟨hb1.1, hc_0_9299⟩
                · exact ⟨hb2.1, hc_1_8977⟩
                · exact ⟨hb3.1, hc_2_3957⟩
                · exact ⟨le_of_not_ge hc_3_6047, hb4.2⟩
                · exact ⟨hb5.1, hb5.2⟩
                · exact ⟨hb6.1, hb6.2⟩
        · by_cases hc_3_6047 : y4 ≤ (113 / 50 : ℝ)
          · exact hrun box_nliLp_7394240696_sol_tan_s4 tree_nliLp_7394240696_sol_tan_s4
              cert_nliLp_7394240696_sol_tan_s4 fun i => by
                fin_cases i <;>
                  (dsimp [x, box_nliLp_7394240696_sol_tan_s4, tBox, vec6];
                    simp only [qrToQ_def]; norm_num)
                · exact ⟨hb1.1, hc_0_9299⟩
                · exact ⟨hb2.1, hc_1_8977⟩
                · exact ⟨le_of_not_ge hc_2_3957, hb3.2⟩
                · exact ⟨hb4.1, hc_3_6047⟩
                · exact ⟨hb5.1, hb5.2⟩
                · exact ⟨hb6.1, hb6.2⟩
          · exact hrun box_nliLp_7394240696_sol_tan_s5 tree_nliLp_7394240696_sol_tan_s5
              cert_nliLp_7394240696_sol_tan_s5 fun i => by
                fin_cases i <;>
                  (dsimp [x, box_nliLp_7394240696_sol_tan_s5, tBox, vec6];
                    simp only [qrToQ_def]; norm_num)
                · exact ⟨hb1.1, hc_0_9299⟩
                · exact ⟨hb2.1, hc_1_8977⟩
                · exact ⟨le_of_not_ge hc_2_3957, hb3.2⟩
                · exact ⟨le_of_not_ge hc_3_6047, hb4.2⟩
                · exact ⟨hb5.1, hb5.2⟩
                · exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_7394240696_sol_tan_s6 tree_nliLp_7394240696_sol_tan_s6
          cert_nliLp_7394240696_sol_tan_s6 fun i => by
            fin_cases i <;>
              (dsimp [x, box_nliLp_7394240696_sol_tan_s6, tBox, vec6];
                simp only [qrToQ_def]; norm_num)
            · exact ⟨hb1.1, hc_0_9299⟩
            · exact ⟨le_of_not_ge hc_1_8977, hb2.2⟩
            · exact ⟨hb3.1, hb3.2⟩
            · exact ⟨hb4.1, hb4.2⟩
            · exact ⟨hb5.1, hb5.2⟩
            · exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_7394240696_sol_tan_s7 tree_nliLp_7394240696_sol_tan_s7
        cert_nliLp_7394240696_sol_tan_s7 fun i => by
          fin_cases i <;>
            (dsimp [x, box_nliLp_7394240696_sol_tan_s7, tBox, vec6];
              simp only [qrToQ_def]; norm_num)
          · exact ⟨le_of_not_ge hc_0_9299, hb1.2⟩
          · exact ⟨hb2.1, hb2.2⟩
          · exact ⟨hb3.1, hb3.2⟩
          · exact ⟨hb4.1, hb4.2⟩
          · exact ⟨hb5.1, hb5.2⟩
          · exact ⟨hb6.1, hb6.2⟩
  have hres := solY_of_solTan_box (U_up := (42851 / 100000 : ℝ)) false false
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
    (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith)
    (by norm_num) (by norm_num) (by norm_num)
    (fun hsq => by cases hsq) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6] at hres; linarith

end Kepler.Nli.LpCompact.W2
