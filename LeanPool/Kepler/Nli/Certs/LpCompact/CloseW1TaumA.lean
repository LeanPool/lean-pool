/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1TaumBase
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSound
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.AnalyticExtSound
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1TaumAB0
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertNliLp1642527039S2DirtyY1

/-!
Wave W1 Taum Closure Part A: `8282573160`, `7043724150_a_reduced_v2`, `1642527039`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Assembly (lpIneqStatement_051 lpIneqStatement_117 lpIneqStatement_059
  lpIneqStatement_116 lpIneqStatement_107 lpIneqStatement_097 lpIneqStatement_069)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W1
open Kepler.Nli.Tier1Diet.AnalyticExt
open Filter
open scoped BigOperators Topology


private theorem qr_le_sound {a b : QR} (h : a.le b = true) :
    (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  unfold QR.le at h
  have h' := of_decide_eq_true h
  simp only [qrToQ_def]
  push_cast
  have ha : (0 : ℝ) < (a.d : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (b.d : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ ha hb]
  exact_mod_cast h'

private theorem memVec6_qr (b : CBox6) (y1 y2 y3 y4 y5 y6 : ℝ)
    (l1 l2 l3 l4 l5 l6 u1 u2 u3 u4 u5 u6 : QR)
    (hchk : (b.lo 0).le l1 && u1.le (b.hi 0) &&
            (b.lo 1).le l2 && u2.le (b.hi 1) &&
            (b.lo 2).le l3 && u3.le (b.hi 2) &&
            (b.lo 3).le l4 && u4.le (b.hi 3) &&
            (b.lo 4).le l5 && u5.le (b.hi 4) &&
            (b.lo 5).le l6 && u6.le (b.hi 5) = true)
    (h1 : (qrToQ l1 : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ u1 : ℝ))
    (h2 : (qrToQ l2 : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ u2 : ℝ))
    (h3 : (qrToQ l3 : ℝ) ≤ y3 ∧ y3 ≤ (qrToQ u3 : ℝ))
    (h4 : (qrToQ l4 : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ u4 : ℝ))
    (h5 : (qrToQ l5 : ℝ) ≤ y5 ∧ y5 ≤ (qrToQ u5 : ℝ))
    (h6 : (qrToQ l6 : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ u6 : ℝ)) :
    (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6) := by
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hu0⟩, hl1⟩, hu1⟩, hl2⟩, hu2⟩, hl3⟩, hu3⟩, hl4⟩, hu4⟩, hl5⟩, hu5⟩
  intro i; match i with
  | 0 => exact ⟨le_trans (qr_le_sound hl0) h1.1, le_trans h1.2 (qr_le_sound hu0)⟩
  | 1 => exact ⟨le_trans (qr_le_sound hl1) h2.1, le_trans h2.2 (qr_le_sound hu1)⟩
  | 2 => exact ⟨le_trans (qr_le_sound hl2) h3.1, le_trans h3.2 (qr_le_sound hu2)⟩
  | 3 => exact ⟨le_trans (qr_le_sound hl3) h4.1, le_trans h4.2 (qr_le_sound hu3)⟩
  | 4 => exact ⟨le_trans (qr_le_sound hl4) h5.1, le_trans h5.2 (qr_le_sound hu4)⟩
  | 5 => exact ⟨le_trans (qr_le_sound hl5) h6.1, le_trans h6.2 (qr_le_sound hu5)⟩

private theorem memBox_qr (b : CBox6) (l1 l2 l3 l4 l5 l6 u1 u2 u3 u4 u5 u6 : QR)
    (hchk : l1.le (b.lo 0) && (b.hi 0).le u1 &&
            l2.le (b.lo 1) && (b.hi 1).le u2 &&
            l3.le (b.lo 2) && (b.hi 2).le u3 &&
            l4.le (b.lo 3) && (b.hi 3).le u4 &&
            l5.le (b.lo 4) && (b.hi 4).le u5 &&
            l6.le (b.lo 5) && (b.hi 5).le u6 = true)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    ((qrToQ l1 : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ u1 : ℝ)) ∧
    ((qrToQ l2 : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ u2 : ℝ)) ∧
    ((qrToQ l3 : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ u3 : ℝ)) ∧
    ((qrToQ l4 : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ u4 : ℝ)) ∧
    ((qrToQ l5 : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ u5 : ℝ)) ∧
    ((qrToQ l6 : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ u6 : ℝ)) := by
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hu0⟩, hl1⟩, hu1⟩, hl2⟩, hu2⟩, hl3⟩, hu3⟩, hl4⟩, hu4⟩, hl5⟩, hu5⟩
  exact ⟨⟨le_trans (qr_le_sound hl0) (hx 0).1, le_trans (hx 0).2 (qr_le_sound hu0)⟩,
         ⟨le_trans (qr_le_sound hl1) (hx 1).1, le_trans (hx 1).2 (qr_le_sound hu1)⟩,
         ⟨le_trans (qr_le_sound hl2) (hx 2).1, le_trans (hx 2).2 (qr_le_sound hu2)⟩,
         ⟨le_trans (qr_le_sound hl3) (hx 3).1, le_trans (hx 3).2 (qr_le_sound hu3)⟩,
         ⟨le_trans (qr_le_sound hl4) (hx 4).1, le_trans (hx 4).2 (qr_le_sound hu4)⟩,
         ⟨le_trans (qr_le_sound hl5) (hx 5).1, le_trans (hx 5).2 (qr_le_sound hu5)⟩⟩

private theorem sq_box_10000 {a b y lo hi : ℝ}
    (hlo_nn : 0 ≤ lo) (hy : lo ≤ y ∧ y ≤ hi)
    (ha : a ≤ (lo * lo) * 10000) (hb : (hi * hi) * 10000 ≤ b) :
    a ≤ (y * y) * 10000 ∧ (y * y) * 10000 ≤ b := by
  have hy_nn : 0 ≤ y := le_trans hlo_nn hy.1
  exact ⟨le_trans ha (mul_le_mul_of_nonneg_right (mul_le_mul hy.1 hy.1 hlo_nn hy_nn) (by norm_num)),
         le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hy.2 hy.2 hy_nn (le_trans hy_nn hy.2)) (by
           norm_num)) hb⟩

private theorem sq_box_2_2 {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 2) :
    ((40000 : ℤ) : ℝ) ≤ (y * y) * 10000 ∧ (y * y) * 10000 ≤ ((40000 : ℤ) : ℝ) :=
  sq_box_10000 (by norm_num) hy (by norm_num) (by norm_num)

private theorem sq_box_2_252 {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 63 / 25) :
    ((40000 : ℤ) : ℝ) ≤ (y * y) * 10000 ∧ (y * y) * 10000 ≤ ((63504 : ℤ) : ℝ) :=
  sq_box_10000 (by norm_num) hy (by norm_num) (by norm_num)

private theorem sq_box_s8_3 {y : ℝ} (hy : 1414213562373 / 500000000000 ≤ y ∧ y ≤ 3) :
    ((79999 : ℤ) : ℝ) ≤ (y * y) * 10000 ∧ (y * y) * 10000 ≤ ((90000 : ℤ) : ℝ) :=
  sq_box_10000 (by norm_num) hy (by norm_num) (by norm_num)

private def qr2 : QR := ⟨2, 0⟩
private def qr252 : QR := ⟨63, 24⟩
private def qr3 : QR := ⟨3, 0⟩
private def qrS8Lo : QR := ⟨1414213562373, 499999999999⟩

private theorem qr2_eq : (qrToQ qr2 : ℝ) = 2 := by simp [qr2, qrToQ_def]
private theorem qr252_eq : (qrToQ qr252 : ℝ) = 63 / 25 := by simp [qr252, qrToQ_def]; norm_num
private theorem qr3_eq : (qrToQ qr3 : ℝ) = 3 := by simp [qr3, qrToQ_def]
private theorem qrS8Lo_eq : (qrToQ qrS8Lo : ℝ) = 1414213562373 / 500000000000 := by
  simp [qrS8Lo, qrToQ_def]; norm_num

/-! ## 3. `nliLp_1642527039` (`lpIneqStatement_059`) -/

theorem lpW1_1642527039 : lpIneqStatement_059 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hf1 : (2.0 : ℝ) = 2 := (by norm_num); have hf2 : (2.52 : ℝ) = 63 / 25 := (by norm_num); have
    hf3 : (3.0 : ℝ) = 3 := by norm_num
  have hf4 : (0.128 : ℝ) = 16 / 125 := (by norm_num); have hf5 : (0.053 : ℝ) = 53 / 1000 := (by
    norm_num); have hf6 : (2.75 : ℝ) / (2 : ℝ) = 11 / 8 := by norm_num
  simp only [hf1, hf2, hf3, hf4, hf5, hf6] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hy4' : 1414213562373 / 500000000000 ≤ y4 ∧ y4 ≤ 3 := ⟨le_trans lo5_le_sqrt8 hy4.1, hy4.2⟩
  have hy4_23 : 2 ≤ y4 ∧ y4 ≤ 3 := ⟨by linarith [hy4'.1], hy4.2⟩
  have hclean5 : ∀ a1 a2 a3 a5 a6 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧
    a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      taum a1 a2 a3 y4 2 a6 - 53 / 1000 * 2 ≤ taum a1 a2 a3 y4 a5 a6 - 53 / 1000 * a5 := by
    intro a1 a2 a3 a5 a6 b1 b2 b3 b5 b6
    have := tl_mono_y5 (-(53 / 1000 : ℝ)) a1 a2 a3 y4 2 a5 a6 (by linarith) (by linarith) (by
      linarith) (by norm_num) b5.1
      (fun q hq => deltaY_pos_252_30_4 b1 b2 b3 hy4_23 ⟨hq.1, le_trans hq.2 b5.2⟩ b6)
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2,
        b5.2, b1.1, b3.1]) (by linarith [hq.1, b1.1, b3.2]) (by linarith [hq.1, b1.2, b3.1]))
      (fun q hq => by
        have hmem : (tBox box_nliLp_1642527039_s1_clean_y5).mem (vec6 a1 a2 a3 y4 q a6) := by
          have hm := memVec6_qr box_nliLp_1642527039_s1_clean_y5 a1 a2 a3 y4 q a6
            qr2 qr2 qr2 qrS8Lo qr2 qr2 qr252 qr252 qr252 qr3 qr252 qr252 (by decide +kernel)
          simp only [qr2_eq, qr252_eq, qr3_eq, qrS8Lo_eq] at hm
          exact hm b1 b2 b3 hy4' ⟨hq.1, le_trans hq.2 b5.2⟩ b6
        have hp := cleanDerivLin_pos_of_analytic 1 false ⟨-53, 999⟩ (by decide) none _ [] _
          cert_nliLp_1642527039_s1_clean_y5
          (vec6 a1 a2 a3 y4 q a6) hmem (fun _ h => by cases h) trivial
        simp only [qrToQ_def] at hp; norm_num at hp; exact le_of_lt hp)
    linarith
  have hs1a := hclean5 y1 y2 y3 y5 y6 hy1 hy2 hy3 hy5 hy6
  have hs1b : taum y1 y2 y3 y4 2 2 - 53 / 1000 * 2 ≤ taum y1 y2 y3 y4 2 y6 - 53 / 1000 * y6 := by
    rw [taum_swap23 y1 y2 y3 y4 2 2, taum_swap23 y1 y2 y3 y4 2 y6]; exact hclean5 y1 y3 y2 y6 2 hy1
      hy3 hy2 hy6 (by norm_num)
  have hmem23 : ∀ (b : CBox6) (x : Fin 6 → ℝ),
      qr2.le (b.lo 0) && (b.hi 0).le qr252 &&
      qr2.le (b.lo 1) && (b.hi 1).le qr252 &&
      qr2.le (b.lo 2) && (b.hi 2).le qr252 &&
      qrS8Lo.le (b.lo 3) && (b.hi 3).le qr3 &&
      qr2.le (b.lo 4) && (b.hi 4).le qr2 &&
      qr2.le (b.lo 5) && (b.hi 5).le qr2 = true →
      (tBox b).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      (1414213562373 / 500000000000 ≤ x 3 ∧ x 3 ≤ 3) ∧ (2 ≤ x 4 ∧ x 4 ≤ 2) ∧ (2 ≤ x 5 ∧ x 5 ≤ 2) :=
        by
    intro b x hchk hx
    have hm := memBox_qr b qr2 qr2 qr2 qrS8Lo qr2 qr2 qr252 qr252 qr252 qr3 qr2 qr2 hchk hx
    simpa only [qr2_eq, qr252_eq, qr3_eq, qrS8Lo_eq] using hm
  have hs2 : taum 2 y2 y3 y4 2 2 ≤ taum y1 y2 y3 y4 2 2 := by
    have hbox : ∀ x, (tBox box_nliLp_1642527039_s2_dirty_y1).mem x →
        (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
        (1414213562373 / 500000000000 ≤ x 3 ∧ x 3 ≤ 3) ∧ (2 ≤ x 4 ∧ x 4 ≤ 2) ∧ (2 ≤ x 5 ∧ x 5 ≤ 2)
          :=
      fun x hx => hmem23 _ x (by decide +kernel) hx
    have hev := checkLpTreeExt_1_sound (.dirtyDeriv 0 false ⟨0, 0⟩) _ none
      box_nliLp_1642527039_s2_dirty_y1
      (specExt_dirtyDeriv 0 false ⟨0, 0⟩ _ fun x hx => by
        obtain ⟨h0, h1', h2', _, _, _⟩ := hbox x hx; exact ⟨by linarith, by linarith, by linarith⟩)
      [(1, 2)] tree_nliLp_1642527039_s2_dirty_y1 cert_nliLp_1642527039_s2_dirty_y1
    have hm : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 → taumCombo 0 2
      a2 a3 y4 2 2 ≤ taumCombo 0 y1 a2 a3 y4 2 2 := fun a2 a3 b2 b3 h23 =>
      tc_mono_y1 0 2 y1 a2 a3 y4 2 2 (by norm_num) (by linarith) (by linarith) hy1.1
        (fun q hq => deltaY_pos_252_30_4 ⟨hq.1, le_trans hq.2 hy1.2⟩ b2 b3 hy4_23 (by norm_num) (by
          norm_num))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith
          [hq.1, b2.1]) (by linarith [hq.2, hy1.2, b2.1]) (by linarith [hq.1, b2.2]))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith
          [hq.1, b3.1]) (by linarith [hq.2, hy1.2, b3.1]) (by linarith [hq.1, b3.2]))
        (fun q hq => by
          have hmem : (tBox box_nliLp_1642527039_s2_dirty_y1).mem (vec6 q a2 a3 y4 2 2) := by
            have hm' := memVec6_qr box_nliLp_1642527039_s2_dirty_y1 q a2 a3 y4 2 2
              qr2 qr2 qr2 qrS8Lo qr2 qr2 qr252 qr252 qr252 qr3 qr2 qr2 (by decide +kernel)
            simp only [qr2_eq, qr252_eq, qr3_eq, qrS8Lo_eq] at hm'
            exact hm' ⟨hq.1, le_trans hq.2 hy1.2⟩ b2 b3 hy4' ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
          have hp := hev (vec6 q a2 a3 y4 2 2) hmem (fun p hp => by
            simp only [List.mem_singleton] at hp
            subst hp
            exact h23) trivial
          simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, vec6, V2Sound.qrToQ] at hp;
            norm_num at hp; exact hp)
    by_cases h23 : y2 ≤ y3
    · simpa [taumCombo] using hm y2 y3 hy2 hy3 h23
    · rw [taum_swap23 2 y2 y3 y4 2 2, taum_swap23 y1 y2 y3 y4 2 2]
      simpa [taumCombo] using hm y3 y2 hy3 hy2 (le_of_not_ge h23)
  have hs3 : taum 2 2 2 y4 2 2 ≤ taum 2 y2 y3 y4 2 2 := by
    have hbox : ∀ x, (tBox box_nliLp_1642527039_s3_dirty_y2).mem x →
        (2 ≤ x 0 ∧ x 0 ≤ 2) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
        (1414213562373 / 500000000000 ≤ x 3 ∧ x 3 ≤ 3) ∧ (2 ≤ x 4 ∧ x 4 ≤ 2) ∧ (2 ≤ x 5 ∧ x 5 ≤ 2)
          := fun x hx => by
      have hm := memBox_qr box_nliLp_1642527039_s3_dirty_y2 qr2 qr2 qr2 qrS8Lo qr2 qr2 qr2 qr252
        qr252 qr3 qr2 qr2 (by decide +kernel) hx
      simpa only [qr2_eq, qr252_eq, qr3_eq, qrS8Lo_eq] using hm
    have hev := checkLpTreeExt_1_sound (.dirtyDeriv 1 false ⟨0, 0⟩) _ none
      box_nliLp_1642527039_s3_dirty_y2
      (specExt_dirtyDeriv 1 false ⟨0, 0⟩ _ fun x hx => by
        obtain ⟨h0, h1', h2', _, _, _⟩ := hbox x hx; exact ⟨by linarith, by linarith, by linarith⟩)
      [] tree_nliLp_1642527039_s3_dirty_y2 cert_nliLp_1642527039_s3_dirty_y2
    have hstep : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → taum 2 2 a3 y4 2 2 ≤
      taum 2 a2 a3 y4 2 2 := fun a2 a3 b2 b3 => by
      simpa [taumCombo] using tc_mono_y2 0 2 2 a2 a3 y4 2 2 (by norm_num) (by norm_num) (by
        linarith) b2.1
        (fun q hq => deltaY_pos_252_30_4 (by norm_num) ⟨hq.1, le_trans hq.2 b2.2⟩ b3 hy4_23 (by
          norm_num) (by norm_num))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by linarith [hy4_23.1]) (by
          linarith [hq.1, b3.1, hy4_23.2]) (by linarith [hq.2, b2.2, b3.1, hy4_23.1]) (by linarith
          [hq.1, b3.2, hy4_23.1]))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by norm_num) (by norm_num) (by linarith
          [hq.1]) (by linarith [hq.2, b2.2]) (by linarith [hq.1]))
        (fun q hq => by
          have hmem : (tBox box_nliLp_1642527039_s3_dirty_y2).mem (vec6 2 q a3 y4 2 2) := by
            have hm' := memVec6_qr box_nliLp_1642527039_s3_dirty_y2 2 q a3 y4 2 2
              qr2 qr2 qr2 qrS8Lo qr2 qr2 qr2 qr252 qr252 qr3 qr2 qr2 (by decide +kernel)
            simp only [qr2_eq, qr252_eq, qr3_eq, qrS8Lo_eq] at hm'
            exact hm' ⟨le_rfl, le_rfl⟩ ⟨hq.1, le_trans hq.2 b2.2⟩ b3 hy4' ⟨le_rfl, le_rfl⟩ ⟨le_rfl,
              le_rfl⟩
          have hp := hev (vec6 2 q a3 y4 2 2) hmem (fun _ h => by cases h) trivial
          simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, vec6, V2Sound.qrToQ] at hp;
            norm_num at hp; exact hp)
    have := hstep y2 y3 hy2 hy3
    have : taum 2 2 2 y4 2 2 ≤ taum 2 2 y3 y4 2 2 := by
      rw [taum_swap23 2 2 2 y4 2 2, taum_swap23 2 2 y3 y4 2 2]
      exact hstep y3 2 hy3 (by norm_num)
    linarith
  have hs4 : 0 < taum 2 2 2 y4 2 2 + 583 / 8000 * y4 - 53 / 1000 * 2 - 53 / 1000 * 2 -
    976973013727501 / 8000000000000000 := by
    have hmem : ∀ x, (tBox box_nliLp_1642527039_s4_euler_1d).mem x → x 0 = 2 ∧ x 1 = 2 ∧ x 2 = 2 ∧
      (1414213562373 / 500000000000 ≤ x 3 ∧ x 3 ≤ 3) ∧ x 4 = 2 ∧ x 5 = 2 := fun x hx => by
      have hm := memBox_qr box_nliLp_1642527039_s4_euler_1d qr2 qr2 qr2 qrS8Lo qr2 qr2 qr2 qr2 qr2
        qr3 qr2 qr2 (by decide +kernel) hx
      simp only [qr2_eq, qr3_eq, qrS8Lo_eq] at hm
      exact ⟨le_antisymm hm.1.2 hm.1.1, le_antisymm hm.2.1.2 hm.2.1.1, le_antisymm hm.2.2.1.2
        hm.2.2.1.1,
        hm.2.2.2.1, le_antisymm hm.2.2.2.2.1.2 hm.2.2.2.2.1.1, le_antisymm hm.2.2.2.2.2.2
          hm.2.2.2.2.2.1⟩
    have hcnd : LpDeltaTagCond box_nliLp_1642527039_s4_euler_1d (fun k => k = 1 ∨ k = 2) (fun _ =>
      False) :=
      ⟨fun x hx i => by
        have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx
        match i with
        | 0 => linarith [h0] | 1 => linarith [h1'] | 2 => linarith [h2']
        | 3 => linarith [h3'.1] | 4 => linarith [h4'] | 5 => linarith [h5'],
       fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact deltaY_pos_252_30_4 ⟨by
         linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'],
         by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by
         linarith [h5'], by linarith [h5']⟩,
       fun k hk x hx => by
         have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx
         have hD : 0 < deltaXY x := deltaY_pos_252_30_4 ⟨by linarith [h0], by linarith [h0]⟩ ⟨by
           linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith
           [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith
           [h5']⟩
         have hb0 : 2 ≤ x 0 ∧ x 0 ≤ 2 := ⟨le_of_eq h0.symm, le_of_eq h0⟩
         have hb1 : 2 ≤ x 1 ∧ x 1 ≤ 2 := ⟨le_of_eq h1'.symm, le_of_eq h1'⟩
         have hb2 : 2 ≤ x 2 ∧ x 2 ≤ 2 := ⟨le_of_eq h2'.symm, le_of_eq h2'⟩
         have hb4 : 2 ≤ x 4 ∧ x 4 ≤ 2 := ⟨le_of_eq h4'.symm, le_of_eq h4'⟩
         have hb5 : 2 ≤ x 5 ∧ x 5 ≤ 2 := ⟨le_of_eq h5'.symm, le_of_eq h5'⟩
         rcases hk with rfl | rfl
         · dsimp only [cycPerm, Fin.val_one]; simp only [show (0 : Nat) < 6 by decide, show (1 :
           Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 :
           Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; exact
           t_lt_one_of_d4_pos (by linarith [h1']) hD (deltaX4_gt_of_corners (S := 10000) (by
           norm_num) (cI := 0) (a1 := 40000) (b1 := 40000) (a2 := 40000) (b2 := 40000) (a3 := 40000)
           (b3 := 40000) (a4 := 40000) (b4 := 40000) (a5 := 40000) (b5 := 40000) (a6 := 79999) (b6
           := 90000) (by norm_num) (by decide +kernel) (sq_box_2_2 hb1) (sq_box_2_2 hb2) (sq_box_2_2
           hb0) (sq_box_2_2 hb4) (sq_box_2_2 hb5) (sq_box_s8_3 h3'))
         · dsimp only [cycPerm, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 :
           Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 :
           Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; exact
           t_lt_one_of_d4_pos (by linarith [h2']) hD (deltaX4_gt_of_corners (S := 10000) (by
           norm_num) (cI := 0) (a1 := 40000) (b1 := 40000) (a2 := 40000) (b2 := 40000) (a3 := 40000)
           (b3 := 40000) (a4 := 40000) (b4 := 40000) (a5 := 79999) (b5 := 90000) (a6 := 40000) (b6
           := 40000) (by norm_num) (by decide +kernel) (sq_box_2_2 hb2) (sq_box_2_2 hb0) (sq_box_2_2
           hb1) (sq_box_2_2 hb5) (sq_box_s8_3 h3') (sq_box_2_2 hb4)),
       fun _ h => False.elim h⟩
    have haux : ∀ x, (tBox box_nliLp_1642527039_s4_euler_1d).mem x →
        0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ∧
        0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
        0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ∧
        0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := fun x hx => by
      have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx
      exact eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith
        [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith
        [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩
    have hmem_pt : (tBox box_nliLp_1642527039_s4_euler_1d).mem (vec6 2 2 2 y4 2 2) := by
      have hm' := memVec6_qr box_nliLp_1642527039_s4_euler_1d 2 2 2 y4 2 2
        qr2 qr2 qr2 qrS8Lo qr2 qr2 qr2 qr2 qr2 qr3 qr2 qr2 (by decide +kernel)
      simp only [qr2_eq, qr3_eq, qrS8Lo_eq] at hm'
      exact hm' ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hy4' ⟨le_rfl, le_rfl⟩ ⟨le_rfl,
        le_rfl⟩
    have hp := eulerTaum0_pos_of_analytic ⟨-976973013727501, 7999999999999999⟩
      (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨583, 7999⟩ ⟨-53, 999⟩ ⟨-53, 999⟩) none _
      (fun x hx => ⟨by linarith [(hmem x hx).1], by linarith [(hmem x hx).2.1], by linarith [(hmem x
        hx).2.2.1]⟩)
      (fun x hx => (haux x hx).1) (fun x hx => (haux x hx).2.1) (fun x hx => (haux x hx).2.2.1) (fun
        x hx => (haux x hx).2.2.2)
      [] _ cert_nliLp_1642527039_s4_euler_1d (vec6 2 2 2 y4 2 2) hmem_pt (fun _ h => by cases h)
        trivial
    simp only [eulerTaumTarget, Fin.sum_univ_six, vec6, qrToQ_def] at hp; norm_num at hp; linarith
  have hs8 := sqrt8_le_hi; linarith

end Kepler.Nli.LpCompact.CloseW1
