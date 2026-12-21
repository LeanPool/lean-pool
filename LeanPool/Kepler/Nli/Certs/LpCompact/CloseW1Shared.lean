/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Helpers
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSound
public import LeanPool.Kepler.Nli.Engines.FermatPoly.Sound
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertR3C1225Uy26d
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertR3C1Std6Uy26d
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1SharedB0

/-!
# Close W1Shared

Kepler.Nli.LpCompact.CloseW1Shared — Shared `C1_225_y456` & `C1_std6_c171` Endpoint-Minimum
Theorems + Closures of `nliLp_4491491732`, `nliLp_3636849632`.

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Assembly (lpIneqStatement_041 lpIneqStatement_052)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.FermatPoly
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W1
open Filter
open scoped Topology BigOperators


private theorem qr_le_sound_s {a b : QR} (h : a.le b = true) :
    (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  unfold QR.le at h
  have h' := of_decide_eq_true h
  simp only [qrToQ_def]; push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h'

private theorem qrToQ_rat_eq_s (q : QR) (a b : Nat)
    (hb : 0 < b := by decide)
    (h : q.n * (b : Int) = (a : Int) * ((q.d : Int) + 1) := by decide +kernel) :
    (qrToQ q : ℝ) = (a : ℝ) / (b : ℝ) := by
  simp only [qrToQ_def]; push_cast
  rw [div_eq_div_iff (by positivity) (by exact_mod_cast hb.ne')]
  exact_mod_cast h

private theorem qrToQ_neg_rat_eq_s (q : QR) (a b : Nat)
    (hb : 0 < b := by decide)
    (h : q.n * (b : Int) = -(a : Int) * ((q.d : Int) + 1) := by decide +kernel) :
    (qrToQ q : ℝ) = -((a : ℝ) / (b : ℝ)) := by
  simp only [qrToQ_def]; push_cast
  rw [← neg_div, div_eq_div_iff (by positivity) (by exact_mod_cast hb.ne')]
  exact_mod_cast h

private theorem sub252_of_qr (b : CBox6)
    (hchk : (⟨2, 0⟩ : QR).le (b.lo 0) && (b.hi 0).le ⟨63, 24⟩ &&
            (⟨2, 0⟩ : QR).le (b.lo 1) && (b.hi 1).le ⟨63, 24⟩ &&
            (⟨2, 0⟩ : QR).le (b.lo 2) && (b.hi 2).le ⟨63, 24⟩ &&
            (⟨2, 0⟩ : QR).le (b.lo 3) && (b.hi 3).le ⟨63, 24⟩ &&
            (⟨2, 0⟩ : QR).le (b.lo 4) && (b.hi 4).le ⟨63, 24⟩ &&
            (⟨2, 0⟩ : QR).le (b.lo 5) && (b.hi 5).le ⟨63, 24⟩ = true) :
    ∀ x, (tBox b).mem x → ∀ i : Fin 6, (2 : ℝ) ≤ x i ∧ x i ≤ 63 / 25 := by
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hu0⟩, hl1⟩, hu1⟩, hl2⟩, hu2⟩, hl3⟩, hu3⟩, hl4⟩, hu4⟩, hl5⟩, hu5⟩
  have h2 : (qrToQ ⟨2, 0⟩ : ℝ) = 2 := by simp [qrToQ_def]
  have h252 : (qrToQ ⟨63, 24⟩ : ℝ) = 63 / 25 := qrToQ_rat_eq_s ⟨63, 24⟩ 63 25
  intro x hx i
  have hi := hx i
  match i with
  | 0 =>
    refine ⟨le_trans ?_ hi.1, le_trans hi.2 ?_⟩
    · rw [← h2]
      exact qr_le_sound_s hl0
    · rw [← h252]
      exact qr_le_sound_s hu0
  | 1 =>
    refine ⟨le_trans ?_ hi.1, le_trans hi.2 ?_⟩
    · rw [← h2]
      exact qr_le_sound_s hl1
    · rw [← h252]
      exact qr_le_sound_s hu1
  | 2 =>
    refine ⟨le_trans ?_ hi.1, le_trans hi.2 ?_⟩
    · rw [← h2]
      exact qr_le_sound_s hl2
    · rw [← h252]
      exact qr_le_sound_s hu2
  | 3 =>
    refine ⟨le_trans ?_ hi.1, le_trans hi.2 ?_⟩
    · rw [← h2]
      exact qr_le_sound_s hl3
    · rw [← h252]
      exact qr_le_sound_s hu3
  | 4 =>
    refine ⟨le_trans ?_ hi.1, le_trans hi.2 ?_⟩
    · rw [← h2]
      exact qr_le_sound_s hl4
    · rw [← h252]
      exact qr_le_sound_s hu4
  | 5 =>
    refine ⟨le_trans ?_ hi.1, le_trans hi.2 ?_⟩
    · rw [← h2]
      exact qr_le_sound_s hl5
    · rw [← h252]
      exact qr_le_sound_s hu5

private theorem memVec6_qr_s (b : CBox6) (y1 y2 y3 y4 y5 y6 : ℝ)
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
  | 0 => exact ⟨le_trans (qr_le_sound_s hl0) h1.1, le_trans h1.2 (qr_le_sound_s hu0)⟩
  | 1 => exact ⟨le_trans (qr_le_sound_s hl1) h2.1, le_trans h2.2 (qr_le_sound_s hu1)⟩
  | 2 => exact ⟨le_trans (qr_le_sound_s hl2) h3.1, le_trans h3.2 (qr_le_sound_s hu2)⟩
  | 3 => exact ⟨le_trans (qr_le_sound_s hl3) h4.1, le_trans h4.2 (qr_le_sound_s hu3)⟩
  | 4 => exact ⟨le_trans (qr_le_sound_s hl4) h5.1, le_trans h5.2 (qr_le_sound_s hu4)⟩
  | 5 => exact ⟨le_trans (qr_le_sound_s hl5) h6.1, le_trans h6.2 (qr_le_sound_s hu5)⟩

private theorem qr2_eq_s : (qrToQ ⟨2, 0⟩ : ℝ) = (2 : ℝ) := by simp [qrToQ_def]
private theorem qr109_eq_s : (qrToQ ⟨109, 49⟩ : ℝ) = (109 / 50 : ℝ) := qrToQ_rat_eq_s ⟨109, 49⟩ 109
  50
private theorem qr9_4_eq_s : (qrToQ ⟨9, 3⟩ : ℝ) = (9 / 4 : ℝ) := qrToQ_rat_eq_s ⟨9, 3⟩ 9 4
private theorem qr252_eq_s : (qrToQ ⟨63, 24⟩ : ℝ) = (63 / 25 : ℝ) := qrToQ_rat_eq_s ⟨63, 24⟩ 63 25

/-! ## 1. Shared Lemma `C1_225_y456` via 29-leaf Pure-Kernel `FermatPoly` (`uy2Core (-11/50) > 0` on
`[2,2.52]^3 × [2,2.25]^3`) -/

private theorem uy2_c22_pos_on_225 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 9 / 4) (h5 : 2 ≤ y5 ∧ y5 ≤ 9 / 4) (h6 : 2 ≤ y6 ∧ y6 ≤ 9 / 4) :
    0 < uy2Core (-(11 / 50 : ℝ)) y1 y2 y3 y4 y5 y6 := by
  have hcl : (qrToQ cLin_R3_C1_225_uy2_6d : ℝ) = -(11 / 50 : ℝ) :=
    qrToQ_neg_rat_eq_s cLin_R3_C1_225_uy2_6d 11 50
  have hord : ∀ a2 a3 a5 a6 : ℝ,
      (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 9 / 4) → (2 ≤ a6 ∧ a6 ≤ 9 / 4) → a2 ≤ a3 →
      0 < uy2Core (-(11 / 50 : ℝ)) y1 a2 a3 y4 a5 a6 := by
    intro a2 a3 a5 a6 ha2 ha3 ha5 ha6 h23
    have hmem : (tBox box_R3_C1_225_uy2_6d).mem (vec6 y1 a2 a3 y4 a5 a6) := by
      have hm := memVec6_qr_s box_R3_C1_225_uy2_6d y1 a2 a3 y4 a5 a6
        ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩
        ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨9, 3⟩ ⟨9, 3⟩ ⟨9, 3⟩ (by decide +kernel)
      rw [qr2_eq_s, qr252_eq_s, qr9_4_eq_s] at hm
      exact hm h1 ha2 ha3 h4 ha5 ha6
    have hsym : ∀ p ∈ sym_R3_C1_225_uy2_6d, vec6 y1 a2 a3 y4 a5 a6 p.1 ≤ vec6 y1 a2 a3 y4 a5 a6 p.2
      := by
      intro p hp; simp only [sym_R3_C1_225_uy2_6d, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; exact h23
    have hD : 0 < deltaY y1 a2 a3 y4 a5 a6 :=
      deltaY_pos_252_30_4 h1 ha2 ha3 ⟨h4.1, by linarith [h4.2]⟩
        ⟨ha5.1, by linarith [ha5.2]⟩ ⟨ha6.1, by linarith [ha6.2]⟩
    have hp := checkFermatTree_sound 0 cLin_R3_C1_225_uy2_6d sym_R3_C1_225_uy2_6d
      box_R3_C1_225_uy2_6d tree_R3_C1_225_uy2_6d cert_R3_C1_225_uy2_6d
      (vec6 y1 a2 a3 y4 a5 a6) hmem hsym (by simpa [vec6] using hD)
    simpa [uy2Target, vec6, hcl] using hp
  by_cases h23 : y2 ≤ y3
  · exact hord y2 y3 y5 y6 h2 h3 h5 h6 h23
  · rw [← uy2Core_swap2356]
    exact hord y3 y2 y6 y5 h3 h2 h6 h5 (le_of_not_ge h23)

private theorem uy2_pos_of_ge_c22 {c y1 y2 y3 y4 y5 y6 : ℝ}
    (hc : -(11 / 50 : ℝ) ≤ c)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 9 / 4) (h5 : 2 ≤ y5 ∧ y5 ≤ 9 / 4) (h6 : 2 ≤ y6 ∧ y6 ≤ 9 / 4) :
    0 < uy2Core c y1 y2 y3 y4 y5 y6 := by
  have hbase := uy2_c22_pos_on_225 h1 h2 h3 h4 h5 h6
  have hdiff : 0 ≤ (y4 * y4) * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3) := by
    have hx2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ 3969 / 625 :=
      ⟨by have := mul_le_mul h2.1 h2.1 (by norm_num) (by linarith); linarith,
       by have := mul_le_mul h2.2 h2.2 (by linarith) (by norm_num); linarith⟩
    have hx3 : 4 ≤ y3 * y3 ∧ y3 * y3 ≤ 3969 / 625 :=
      ⟨by have := mul_le_mul h3.1 h3.1 (by norm_num) (by linarith); linarith,
       by have := mul_le_mul h3.2 h3.2 (by linarith) (by norm_num); linarith⟩
    have hx4 : 4 ≤ y4 * y4 := by have := mul_le_mul h4.1 h4.1 (by norm_num) (by linarith); linarith
    have habs : |y2 * y2 - y3 * y3| ≤ y4 * y4 := by rw [abs_le]; constructor <;> linarith
    have hsq : (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3) ≤ (y4 * y4) * (y4 * y4) := by
      have hm := mul_le_mul habs habs (abs_nonneg _) (by linarith)
      rwa [← sq, sq_abs, sq] at hm
    linarith
  have hfac : 0 ≤ (y2 * y3 * (((y4 * y4) * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) *
    y4⁻¹)) *
      Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := by
    have hy2p : 0 < y2 := by linarith [h2.1]
    have hy3p : 0 < y3 := by linarith [h3.1]
    have hy4p : 0 < y4 := by linarith [h4.1]
    have hsd : 0 ≤ Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_nonneg _
    positivity
  unfold uy2Core at hbase ⊢
  rw [ite_eq_right (by norm_num)] at hbase
  have hadd := mul_nonneg (show 0 ≤ c - -(11 / 50 : ℝ) by linarith) hfac
  split_ifs with hc0
  · subst hc0; linarith
  · linarith

theorem c1_225_y4_min_endpoints {c y1 y2 y3 y4 y5 y6 : ℝ}
    (hc : -(11 / 50 : ℝ) ≤ c) (_hcne : c ≠ 0)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 9 / 4) (h5 : 2 ≤ y5 ∧ y5 ≤ 9 / 4) (h6 : 2 ≤ y6 ∧ y6 ≤ 9 / 4) :
    min (taum y1 y2 y3 2 y5 y6 + c * 2) (taum y1 y2 y3 (9 / 4) y5 y6 + c * (9 / 4)) ≤
      taum y1 y2 y3 y4 y5 y6 + c * y4 := by
  have hy1 : 0 < y1 := by linarith
  have hy2 : 0 < y2 := by linarith
  have hy3 : 0 < y3 := by linarith
  set g : ℝ → ℝ := fun q => taum y1 y2 y3 q y5 y6 + c * q
  set g' : ℝ → ℝ := fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
      (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + c
  have hderiv : ∀ q ∈ Set.Icc (2 : ℝ) (9 / 4), HasDerivAt g (g' q) q := by
    intro q hq
    have hDq := deltaY_pos_252_30_4 h1 h2 h3 ⟨hq.1, by linarith [hq.2]⟩
      ⟨h5.1, by linarith [h5.2]⟩ ⟨h6.1, by linarith [h6.2]⟩
    have hUq : 0 < upsX (y2 * y2) (y3 * y3) (q * q) :=
      upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1])
        (by linarith [hq.2]) (by linarith [hq.1]) (by linarith [hq.1])
    have ht := taumCombo_hasDerivAt_y4_M 0 y1 y2 y3 q y5 y6 hy1 hy2 hy3 (by linarith [hq.1]) hDq hUq
    have ht' : HasDerivAt (fun s => taum y1 y2 y3 s y5 y6)
        (q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
          (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6))) q :=
            by
      simpa using ht
    exact ht'.add (by simpa using (hasDerivAt_id q).const_mul c)
  have hcont : ContinuousOn g (Set.Icc 2 (9 / 4)) := fun q hq =>
    (hderiv q hq).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(2 : ℝ), le_rfl, by norm_num⟩ hcont
  have hmin_le : g t ≤ g y4 := isMinOn_iff.mp hmin y4 h4
  have hbd : t = 2 ∨ t = 9 / 4 := by
    by_contra hnb; push Not at hnb
    have hto : 2 < t ∧ t < 9 / 4 := ⟨lt_of_le_of_ne ht.1 (Ne.symm hnb.1), lt_of_le_of_ne ht.2 hnb.2⟩
    have hloc : IsLocalMin g t := hmin.isLocalMin (Icc_mem_nhds hto.1 hto.2)
    have hd0 : g' t = 0 := hloc.hasDerivAt_eq_zero (hderiv t ht)
    have hg_ev : ∀ᶠ s in 𝓝 t, HasDerivAt g (g' s) s := by
      filter_upwards [Icc_mem_nhds hto.1 hto.2] with s hs; exact hderiv s hs
    have hDt := deltaY_pos_252_30_4 h1 h2 h3 ⟨ht.1, by linarith [ht.2]⟩
      ⟨h5.1, by linarith [h5.2]⟩ ⟨h6.1, by linarith [h6.2]⟩
    have hUt : 0 < upsX (y2 * y2) (y3 * y3) (t * t) :=
      upsX_pos_tri (by linarith) (by linarith) (by linarith [ht.1])
        (by linarith [ht.2]) (by linarith [ht.1]) (by linarith [ht.1])
    set W : ℝ → ℝ := fun q => y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) / (q * q)
    have hW_deriv : HasDerivAt (fun q => W q * g' q)
        (-(1 / (t * t * Real.sqrt (deltaY y1 y2 y3 t y5 y6))) * uy2Core c y1 y2 y3 t y5 y6) t :=
      taum_weighted_deriv_uy2 hy1 hy2 hy3 (by linarith [ht.1]) hDt hUt
    have hW_ev : ∀ᶠ s in 𝓝 t, 0 < W s := by
      filter_upwards [Icc_mem_nhds hto.1 hto.2] with s hs
      have hUs : 0 < upsX (y2 * y2) (y3 * y3) (s * s) :=
        upsX_pos_tri (by linarith) (by linarith) (by linarith [hs.1])
          (by linarith [hs.2]) (by linarith [hs.1]) (by linarith [hs.1])
      have hs0 : 0 < s := by linarith [hs.1]
      dsimp only [W]; positivity
    have huy : 0 < uy2Core c y1 y2 y3 t y5 y6 := uy2_pos_of_ge_c22 hc h1 h2 h3 ht h5 h6
    have hneg : -(1 / (t * t * Real.sqrt (deltaY y1 y2 y3 t y5 y6))) * uy2Core c y1 y2 y3 t y5 y6 <
      0 := by
      have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 t y5 y6) := Real.sqrt_pos.mpr hDt
      have ht0 : 0 < t := by linarith [ht.1]
      have hfac : 0 < 1 / (t * t * Real.sqrt (deltaY y1 y2 y3 t y5 y6)) := by positivity
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hfac) huy
    exact not_isLocalMin_of_weighted_deriv_neg (hderiv t ht) hd0 hW_ev hg_ev hW_deriv hneg hloc
  rcases hbd with rfl | rfl
  · exact le_trans (min_le_left _ _) hmin_le
  · exact le_trans (min_le_right _ _) hmin_le

/-- Full 3D corner reduction on `[2, 2.52]^3 × [2, 2.25]^3` for `taum + c*(y4+y5+y6) + K` (`-11/50 ≤
c, c ≠ 0`). -/
theorem c1_225_pos_of_corners {c K y1 y2 y3 y4 y5 y6 : ℝ}
    (hc : -(11 / 50 : ℝ) ≤ c) (hcne : c ≠ 0)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 9 / 4) (h5 : 2 ≤ y5 ∧ y5 ≤ 9 / 4) (h6 : 2 ≤ y6 ∧ y6 ≤ 9 / 4)
    (hcor : ∀ a4 ∈ ({(2 : ℝ), 9 / 4} : Set ℝ), ∀ a5 ∈ ({(2 : ℝ), 9 / 4} : Set ℝ),
      ∀ a6 ∈ ({(2 : ℝ), 9 / 4} : Set ℝ), 0 < taum y1 y2 y3 a4 a5 a6 + c * (a4 + a5 + a6) + K) :
    0 < taum y1 y2 y3 y4 y5 y6 + c * (y4 + y5 + y6) + K := by
  have hstep6 : ∀ a4 ∈ ({(2 : ℝ), 9 / 4} : Set ℝ), ∀ a5 ∈ ({(2 : ℝ), 9 / 4} : Set ℝ),
      0 < taum y1 y2 y3 a4 a5 y6 + c * (a4 + a5 + y6) + K := by
    intro a4 ha4 a5 ha5
    have ha4b : 2 ≤ a4 ∧ a4 ≤ 9 / 4 := by rcases ha4 with rfl | rfl <;> constructor <;> norm_num
    have ha5b : 2 ≤ a5 ∧ a5 ≤ 9 / 4 := by rcases ha5 with rfl | rfl <;> constructor <;> norm_num
    have hm := c1_225_y4_min_endpoints hc hcne h3 h1 h2 h6 ha4b ha5b
    rw [← taum_cyc2 y1 y2 y3 a4 a5 2, ← taum_cyc2 y1 y2 y3 a4 a5 (9 / 4), ← taum_cyc2 y1 y2 y3 a4 a5
      y6] at hm
    have h0 := hcor a4 ha4 a5 ha5 2 (Or.inl rfl)
    have h1' := hcor a4 ha4 a5 ha5 (9 / 4) (Or.inr rfl)
    linarith [lt_min_iff.mpr ⟨show -(c * (a4 + a5) + K) < taum y1 y2 y3 a4 a5 2 + c * 2 by linarith,
                              show -(c * (a4 + a5) + K) < taum y1 y2 y3 a4 a5 (9 / 4) + c * (9 / 4)
                                by linarith⟩]
  have hstep5 : ∀ a4 ∈ ({(2 : ℝ), 9 / 4} : Set ℝ),
      0 < taum y1 y2 y3 a4 y5 y6 + c * (a4 + y5 + y6) + K := by
    intro a4 ha4
    have ha4b : 2 ≤ a4 ∧ a4 ≤ 9 / 4 := by rcases ha4 with rfl | rfl <;> constructor <;> norm_num
    have hm := c1_225_y4_min_endpoints hc hcne h2 h3 h1 h5 h6 ha4b
    rw [← taum_cyc y1 y2 y3 a4 2 y6, ← taum_cyc y1 y2 y3 a4 (9 / 4) y6, ← taum_cyc y1 y2 y3 a4 y5
      y6] at hm
    have h0 := hstep6 a4 ha4 2 (Or.inl rfl)
    have h1' := hstep6 a4 ha4 (9 / 4) (Or.inr rfl)
    linarith [lt_min_iff.mpr ⟨show -(c * (a4 + y6) + K) < taum y1 y2 y3 a4 2 y6 + c * 2 by linarith,
                              show -(c * (a4 + y6) + K) < taum y1 y2 y3 a4 (9 / 4) y6 + c * (9 / 4)
                                by linarith⟩]
  have hm := c1_225_y4_min_endpoints hc hcne h1 h2 h3 h4 h5 h6
  have h0 := hstep5 2 (Or.inl rfl)
  have h1' := hstep5 (9 / 4) (Or.inr rfl)
  linarith [lt_min_iff.mpr ⟨show -(c * (y5 + y6) + K) < taum y1 y2 y3 2 y5 y6 + c * 2 by linarith,
                            show -(c * (y5 + y6) + K) < taum y1 y2 y3 (9 / 4) y5 y6 + c * (9 / 4) by
                              linarith⟩]

/-! ## 2. Reusable 3D `eulerTaum` Face Helper on Sub-boxes of `[2, 2.52]^6` -/

theorem eulerTaum_pos_on_sub252 {c0 : QR} {cy : Fin 6 → QR} {root : CBox6}
    {sp : List (Fin 6 × Fin 6)} {tree : LpTreeL2Plus}
    (hsub : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hchk : checkLpTreeAnalytic [.eulerTaum0 c0 cy] none sp root tree = true)
    {x : Fin 6 → ℝ} (hx : (tBox root).mem x) (hsp : ∀ p ∈ sp, x p.1 ≤ x p.2) :
    0 < taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ) + ∑ i : Fin 6, x i * (qrToQ (cy i)
      : ℝ) := by
  have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by
    simp only [qrToQ_def]; norm_num
  have hp := eulerTaum0_pos_of_analytic c0 cy none root
    (fun z hz => ⟨by linarith [(hsub z hz 0).1], by linarith [(hsub z hz 1).1], by linarith [(hsub z
      hz 2).1]⟩)
    (fun z hz => upsX_pos_tri (by linarith [(hsub z hz 0).1]) (by linarith [(hsub z hz 1).1]) (by
      linarith [(hsub z hz 5).1])
      (by linarith [(hsub z hz 0).1, (hsub z hz 1).1, (hsub z hz 5).2])
      (by linarith [(hsub z hz 0).2, (hsub z hz 1).1, (hsub z hz 5).1])
      (by linarith [(hsub z hz 0).1, (hsub z hz 1).2, (hsub z hz 5).1]))
    (fun z hz => upsX_pos_tri (by linarith [(hsub z hz 1).1]) (by linarith [(hsub z hz 2).1]) (by
      linarith [(hsub z hz 3).1])
      (by linarith [(hsub z hz 1).1, (hsub z hz 2).1, (hsub z hz 3).2])
      (by linarith [(hsub z hz 1).2, (hsub z hz 2).1, (hsub z hz 3).1])
      (by linarith [(hsub z hz 1).1, (hsub z hz 2).2, (hsub z hz 3).1]))
    (fun z hz => upsX_pos_tri (by linarith [(hsub z hz 0).1]) (by linarith [(hsub z hz 2).1]) (by
      linarith [(hsub z hz 4).1])
      (by linarith [(hsub z hz 0).1, (hsub z hz 2).1, (hsub z hz 4).2])
      (by linarith [(hsub z hz 0).2, (hsub z hz 2).1, (hsub z hz 4).1])
      (by linarith [(hsub z hz 0).1, (hsub z hz 2).2, (hsub z hz 4).1]))
    (fun z hz => twoEulerAY_pos_wide (hsub z hz 0) (hsub z hz 1) (hsub z hz 2)
      ⟨(hsub z hz 3).1, by linarith [(hsub z hz 3).2]⟩
      ⟨(hsub z hz 4).1, by linarith [(hsub z hz 4).2]⟩
      ⟨(hsub z hz 5).1, by linarith [(hsub z hz 5).2]⟩)
    sp tree hchk x hx hsp trivial
  simpa [eulerTaumTarget, h0] using hp

/-! ## 3. Closure of `nliLp_4491491732` (`lpIneqStatement_052`) -/

private theorem close_s3_225_family {bhi c0_r ca_r cb_r : ℝ} {c0_q : QR} {cy_q : Fin 6 → QR}
    (hbhi : 2 ≤ bhi ∧ bhi ≤ 63 / 25)
    (hcb : -(11 / 50 : ℝ) ≤ cb_r) (hcb_ne : cb_r ≠ 0)
    (hc0 : (qrToQ c0_q : ℝ) = c0_r)
    (hcy : ∀ i : Fin 6, (qrToQ (cy_q i) : ℝ) = if i.val < 3 then ca_r else cb_r)
    {bLLL bLLH bLHH bHHH : CBox6} {tLLL tLLH tLHH tHHH : LpTreeL2Plus}
    (hsubLLL : ∀ x, (tBox bLLL).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hsubLLH : ∀ x, (tBox bLLH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hsubLHH : ∀ x, (tBox bLHH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hsubHHH : ∀ x, (tBox bHHH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hLLL : checkLpTreeAnalytic [.eulerTaum0 c0_q cy_q] none [(0, 1), (1, 2)] bLLL tLLL = true)
    (hLLH : checkLpTreeAnalytic [.eulerTaum0 c0_q cy_q] none [(1, 2)] bLLH tLLH = true)
    (hLHH : checkLpTreeAnalytic [.eulerTaum0 c0_q cy_q] none [(1, 2)] bLHH tLHH = true)
    (hHHH : checkLpTreeAnalytic [.eulerTaum0 c0_q cy_q] none [(0, 1), (1, 2)] bHHH tHHH = true)
    (hmLLL : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) → (tBox
      bLLL).mem (vec6 a1 a2 a3 2 2 2))
    (hmLLH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) → (tBox
      bLLH).mem (vec6 a1 a2 a3 (9 / 4) 2 2))
    (hmLHH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) → (tBox
      bLHH).mem (vec6 a1 a2 a3 2 (9 / 4) (9 / 4)))
    (hmHHH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) → (tBox
      bHHH).mem (vec6 a1 a2 a3 (9 / 4) (9 / 4) (9 / 4)))
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ bhi) (h2 : 2 ≤ y2 ∧ y2 ≤ bhi) (h3 : 2 ≤ y3 ∧ y3 ≤ bhi)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 9 / 4) (h5 : 2 ≤ y5 ∧ y5 ≤ 9 / 4) (h6 : 2 ≤ y6 ∧ y6 ≤ 9 / 4) :
    0 < taum y1 y2 y3 y4 y5 y6 + c0_r + ca_r * (y1 + y2 + y3) + cb_r * (y4 + y5 + y6) := by
  have heval : ∀ {b t sp} (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
      (hc : checkLpTreeAnalytic [.eulerTaum0 c0_q cy_q] none sp b t = true)
      {a1 a2 a3 a4 a5 a6 : ℝ}, (tBox b).mem (vec6 a1 a2 a3 a4 a5 a6) →
      (∀ p ∈ sp, vec6 a1 a2 a3 a4 a5 a6 p.1 ≤ vec6 a1 a2 a3 a4 a5 a6 p.2) →
      0 < taum a1 a2 a3 a4 a5 a6 + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (a4 + a5 + a6) := by
    intro b t sp hsub hc a1 a2 a3 a4 a5 a6 hm hsp
    have hp := eulerTaum_pos_on_sub252 hsub hc hm hsp
    simp only [Fin.sum_univ_six, vec6, hc0, hcy] at hp
    norm_num at hp; linarith
  have fLLL : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) →
      0 < taum a1 a2 a3 2 2 2 + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (2 + 2 + 2) := by
    have hs := s3_sort_taum
      (P := fun a1 a2 a3 _ _ _ => (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) →
        0 < taum a1 a2 a3 2 2 2 + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (2 + 2 + 2))
      (fun a1 a2 a3 _ _ _ h ha1 ha2 ha3 => by rw [taum_swap12]; have := h ha2 ha1 ha3; linarith)
      (fun a1 a2 a3 _ _ _ h ha1 ha2 ha3 => by rw [taum_swap23]; have := h ha1 ha3 ha2; linarith)
      (fun a1 a2 a3 _ _ _ h12 h23 ha1 ha2 ha3 => heval hsubLLL hLLL (hmLLL a1 a2 a3 ha1 ha2 ha3) fun
        p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact h12
        · exact h23)
    exact fun a1 a2 a3 => hs a1 a2 a3 2 2 2
  have fHHH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) →
      0 < taum a1 a2 a3 (9 / 4) (9 / 4) (9 / 4) + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (9 / 4 + 9 /
        4 + 9 / 4) := by
    have hs := s3_sort_taum
      (P := fun a1 a2 a3 _ _ _ => (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) →
        0 < taum a1 a2 a3 (9 / 4) (9 / 4) (9 / 4) + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (9 / 4 + 9
          / 4 + 9 / 4))
      (fun a1 a2 a3 _ _ _ h ha1 ha2 ha3 => by rw [taum_swap12]; have := h ha2 ha1 ha3; linarith)
      (fun a1 a2 a3 _ _ _ h ha1 ha2 ha3 => by rw [taum_swap23]; have := h ha1 ha3 ha2; linarith)
      (fun a1 a2 a3 _ _ _ h12 h23 ha1 ha2 ha3 => heval hsubHHH hHHH (hmHHH a1 a2 a3 ha1 ha2 ha3) fun
        p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact h12
        · exact h23)
    exact fun a1 a2 a3 => hs a1 a2 a3 (9 / 4) (9 / 4) (9 / 4)
  have fLLH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) →
      0 < taum a1 a2 a3 (9 / 4) 2 2 + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (9 / 4 + 2 + 2) := by
    intro a1 a2 a3 ha1 ha2 ha3
    by_cases h23 : a2 ≤ a3
    · exact heval hsubLLH hLLH (hmLLH a1 a2 a3 ha1 ha2 ha3) (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact h23)
    · rw [taum_swap23]
      have := heval hsubLLH hLLH (hmLLH a1 a3 a2 ha1 ha3 ha2) fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact le_of_not_ge h23
      linarith
  have fLHH : ∀ a1 a2 a3, (2 ≤ a1 ∧ a1 ≤ bhi) → (2 ≤ a2 ∧ a2 ≤ bhi) → (2 ≤ a3 ∧ a3 ≤ bhi) →
      0 < taum a1 a2 a3 2 (9 / 4) (9 / 4) + c0_r + ca_r * (a1 + a2 + a3) + cb_r * (2 + 9 / 4 + 9 /
        4) := by
    intro a1 a2 a3 ha1 ha2 ha3
    by_cases h23 : a2 ≤ a3
    · exact heval hsubLHH hLHH (hmLHH a1 a2 a3 ha1 ha2 ha3) (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact h23)
    · rw [taum_swap23]
      have := heval hsubLHH hLHH (hmLHH a1 a3 a2 ha1 ha3 ha2) fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact le_of_not_ge h23
      linarith
  have hres := c1_225_pos_of_corners (K := c0_r + ca_r * (y1 + y2 + y3)) hcb hcb_ne
    ⟨h1.1, le_trans h1.2 hbhi.2⟩ ⟨h2.1, le_trans h2.2 hbhi.2⟩ ⟨h3.1, le_trans h3.2 hbhi.2⟩ h4 h5 h6
      ?_
  · linarith
  · intro a4 ha4 a5 ha5 a6 ha6
    rcases ha4 with rfl | rfl <;> rcases ha5 with rfl | rfl <;> rcases ha6 with rfl | rfl
    · have := fLLL y1 y2 y3 h1 h2 h3; linarith
    · rw [taum_cyc2]; have := fLLH y3 y1 y2 h3 h1 h2; linarith
    · rw [taum_cyc]; have := fLLH y2 y3 y1 h2 h3 h1; linarith
    · have := fLHH y1 y2 y3 h1 h2 h3; linarith
    · have := fLLH y1 y2 y3 h1 h2 h3; linarith
    · rw [taum_cyc]; have := fLHH y2 y3 y1 h2 h3 h1; linarith
    · rw [taum_cyc2]; have := fLHH y3 y1 y2 h3 h1 h2; linarith
    · have := fHHH y1 y2 y3 h1 h2 h3; linarith

theorem lpW1_4491491732 : lpIneqStatement_052 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h218 : (2.18 : ℝ) = 109 / 50 := by norm_num
  have h225 : (2.25 : ℝ) = 9 / 4 := by norm_num
  have hf1 : (0.0008 : ℝ) = 1 / 1250 := by norm_num
  have hf2 : (0.1631 : ℝ) = 1631 / 10000 := by norm_num
  have hf3 : (6.0 : ℝ) = 6 := by norm_num
  have hf4 : (0.2127 : ℝ) = 2127 / 10000 := by norm_num
  have hf0 : (0.0 : ℝ) = 0 := by norm_num
  simp only [h218, h225, hf1, hf2, hf3, hf4, hf0] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hres := close_s3_225_family (bhi := 109 / 50) (c0_r := 5639 / 2500) (ca_r := -(1631 / 10000))
    (cb_r := -(2127 / 10000))
    (c0_q := ⟨5639, 2499⟩) (cy_q := vec6 ⟨-1631, 9999⟩ ⟨-1631, 9999⟩ ⟨-1631, 9999⟩ ⟨-2127, 9999⟩
      ⟨-2127, 9999⟩ ⟨-2127, 9999⟩)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by simp only [qrToQ_def]; norm_num)
    (fun i => by
      match i with
      | 0 | 1 | 2 => exact qrToQ_neg_rat_eq_s ⟨-1631, 9999⟩ 1631 10000
      | 3 | 4 | 5 => exact qrToQ_neg_rat_eq_s ⟨-2127, 9999⟩ 2127 10000)
    (sub252_of_qr box_nliLp_4491491732_face_3d_LLL (by decide +kernel))
    (sub252_of_qr box_nliLp_4491491732_face_3d_LLH (by decide +kernel))
    (sub252_of_qr box_nliLp_4491491732_face_3d_LHH (by decide +kernel))
    (sub252_of_qr box_nliLp_4491491732_face_3d_HHH (by decide +kernel))
    cert_nliLp_4491491732_face_3d_LLL cert_nliLp_4491491732_face_3d_LLH
      cert_nliLp_4491491732_face_3d_LHH cert_nliLp_4491491732_face_3d_HHH
    (fun a1 a2 a3 h1 h2 h3 => by
      have hm := memVec6_qr_s box_nliLp_4491491732_face_3d_LLL a1 a2 a3 2 2 2
        ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩
          (by decide +kernel)
      rw [qr2_eq_s, qr109_eq_s] at hm; exact hm h1 h2 h3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl,
        le_rfl⟩)
    (fun a1 a2 a3 h1 h2 h3 => by
      have hm := memVec6_qr_s box_nliLp_4491491732_face_3d_LLH a1 a2 a3 (9 / 4) 2 2
        ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨9, 3⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨9, 3⟩ ⟨2, 0⟩ ⟨2, 0⟩
          (by decide +kernel)
      rw [qr2_eq_s, qr109_eq_s, qr9_4_eq_s] at hm; exact hm h1 h2 h3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl,
        le_rfl⟩ ⟨le_rfl, le_rfl⟩)
    (fun a1 a2 a3 h1 h2 h3 => by
      have hm := memVec6_qr_s box_nliLp_4491491732_face_3d_LHH a1 a2 a3 2 (9 / 4) (9 / 4)
        ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨9, 3⟩ ⟨9, 3⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨2, 0⟩ ⟨9, 3⟩ ⟨9, 3⟩
          (by decide +kernel)
      rw [qr2_eq_s, qr109_eq_s, qr9_4_eq_s] at hm; exact hm h1 h2 h3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl,
        le_rfl⟩ ⟨le_rfl, le_rfl⟩)
    (fun a1 a2 a3 h1 h2 h3 => by
      have hm := memVec6_qr_s box_nliLp_4491491732_face_3d_HHH a1 a2 a3 (9 / 4) (9 / 4) (9 / 4)
        ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨9, 3⟩ ⟨9, 3⟩ ⟨9, 3⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨9, 3⟩ ⟨9, 3⟩ ⟨9, 3⟩
          (by decide +kernel)
      rw [qr2_eq_s, qr109_eq_s, qr9_4_eq_s] at hm; exact hm h1 h2 h3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl,
        le_rfl⟩ ⟨le_rfl, le_rfl⟩)
    hy1 hy2 hy3 hy4 hy5 hy6
  linarith

/-! ## 4. Shared Lemma `C1_std6_c171` via 121-leaf Pure-Kernel `FermatPoly` (`uy2Core (-171/1000) >
0` on `[2, 63/25]^6`) -/

private theorem uy2_c171_pos_on_std6 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < uy2Core (-(171 / 1000 : ℝ)) y1 y2 y3 y4 y5 y6 := by
  have hcl : (qrToQ cLin_R3_C1_std6_uy2_6d : ℝ) = -(171 / 1000 : ℝ) :=
    qrToQ_neg_rat_eq_s cLin_R3_C1_std6_uy2_6d 171 1000
  have hord : ∀ a2 a3 a5 a6 : ℝ,
      (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) → a2 ≤ a3 →
      0 < uy2Core (-(171 / 1000 : ℝ)) y1 a2 a3 y4 a5 a6 := by
    intro a2 a3 a5 a6 ha2 ha3 ha5 ha6 h23
    have hmem : (tBox box_R3_C1_std6_uy2_6d).mem (vec6 y1 a2 a3 y4 a5 a6) := by
      have hm := memVec6_qr_s box_R3_C1_std6_uy2_6d y1 a2 a3 y4 a5 a6
        ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩
        ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ (by decide +kernel)
      rw [qr2_eq_s, qr252_eq_s] at hm
      exact hm h1 ha2 ha3 h4 ha5 ha6
    have hsym : ∀ p ∈ sym_R3_C1_std6_uy2_6d, vec6 y1 a2 a3 y4 a5 a6 p.1 ≤ vec6 y1 a2 a3 y4 a5 a6 p.2
      := by
      intro p hp; simp only [sym_R3_C1_std6_uy2_6d, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; exact h23
    have hD : 0 < deltaY y1 a2 a3 y4 a5 a6 :=
      deltaY_pos_252_30_4 h1 ha2 ha3 ⟨h4.1, by linarith [h4.2]⟩ ha5 ha6
    have hp := checkFermatTree_sound 0 cLin_R3_C1_std6_uy2_6d sym_R3_C1_std6_uy2_6d
      box_R3_C1_std6_uy2_6d tree_R3_C1_std6_uy2_6d cert_R3_C1_std6_uy2_6d
      (vec6 y1 a2 a3 y4 a5 a6) hmem hsym (by simpa [vec6] using hD)
    simpa [uy2Target, vec6, hcl] using hp
  by_cases h23 : y2 ≤ y3
  · exact hord y2 y3 y5 y6 h2 h3 h5 h6 h23
  · rw [← uy2Core_swap2356]
    exact hord y3 y2 y6 y5 h3 h2 h6 h5 (le_of_not_ge h23)

private theorem uy2_pos_of_ge_c171 {c y1 y2 y3 y4 y5 y6 : ℝ}
    (hc : -(171 / 1000 : ℝ) ≤ c)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < uy2Core c y1 y2 y3 y4 y5 y6 := by
  have hbase := uy2_c171_pos_on_std6 h1 h2 h3 h4 h5 h6
  have hdiff : 0 ≤ (y4 * y4) * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3) := by
    have hx2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ 3969 / 625 :=
      ⟨by have := mul_le_mul h2.1 h2.1 (by norm_num) (by linarith); linarith,
       by have := mul_le_mul h2.2 h2.2 (by linarith) (by norm_num); linarith⟩
    have hx3 : 4 ≤ y3 * y3 ∧ y3 * y3 ≤ 3969 / 625 :=
      ⟨by have := mul_le_mul h3.1 h3.1 (by norm_num) (by linarith); linarith,
       by have := mul_le_mul h3.2 h3.2 (by linarith) (by norm_num); linarith⟩
    have hx4 : 4 ≤ y4 * y4 := by have := mul_le_mul h4.1 h4.1 (by norm_num) (by linarith); linarith
    have habs : |y2 * y2 - y3 * y3| ≤ y4 * y4 := by rw [abs_le]; constructor <;> linarith
    have hsq : (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3) ≤ (y4 * y4) * (y4 * y4) := by
      have hm := mul_le_mul habs habs (abs_nonneg _) (by linarith)
      rwa [← sq, sq_abs, sq] at hm
    linarith
  have hfac : 0 ≤ (y2 * y3 * (((y4 * y4) * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) *
    y4⁻¹)) *
      Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := by
    have hy2p : 0 < y2 := by linarith [h2.1]
    have hy3p : 0 < y3 := by linarith [h3.1]
    have hy4p : 0 < y4 := by linarith [h4.1]
    have hsd : 0 ≤ Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_nonneg _
    positivity
  unfold uy2Core at hbase ⊢
  rw [ite_eq_right (by norm_num)] at hbase
  have hadd := mul_nonneg (show 0 ≤ c - -(171 / 1000 : ℝ) by linarith) hfac
  split_ifs with hc0
  · subst hc0; linarith
  · linarith

private theorem not_localMin_y4_of_uy2 {c K y1 y2 y3 y4 y5 y6 : ℝ}
    (hc : -(171 / 1000 : ℝ) ≤ c)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 < y4 ∧ y4 < 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    ¬ IsLocalMin (fun q => taum y1 y2 y3 q y5 y6 + c * q + K) y4 := by
  intro hloc
  have hy1 : 0 < y1 := by linarith
  have hy2 : 0 < y2 := by linarith
  have hy3 : 0 < y3 := by linarith
  have hy4 : 0 < y4 := by linarith [h4.1]
  have h4I : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨le_of_lt h4.1, le_of_lt h4.2⟩
  have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    deltaY_pos_252_30_4 h1 h2 h3 ⟨h4I.1, by linarith [h4I.2]⟩ h5 h6
  have hU : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) :=
    upsX_pos_tri (by linarith) (by linarith) (by linarith [h4.1]) (by linarith [h4.2]) (by linarith
      [h4.1]) (by linarith [h4.1])
  set g : ℝ → ℝ := fun q => taum y1 y2 y3 q y5 y6 + c * q + K
  set g' : ℝ → ℝ := fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
      (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + c
  have hderiv : ∀ q ∈ Set.Icc (2 : ℝ) (63 / 25), HasDerivAt g (g' q) q := by
    intro q hq
    have hDq := deltaY_pos_252_30_4 h1 h2 h3 ⟨hq.1, by linarith [hq.2]⟩ h5 h6
    have hUq : 0 < upsX (y2 * y2) (y3 * y3) (q * q) :=
      upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2]) (by
        linarith [hq.1]) (by linarith [hq.1])
    have ht := taumCombo_hasDerivAt_y4_M 0 y1 y2 y3 q y5 y6 hy1 hy2 hy3 (by linarith [hq.1]) hDq hUq
    have ht' : HasDerivAt (fun s => taum y1 y2 y3 s y5 y6)
        (q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
          (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6))) q :=
            by
      simpa using ht
    have hlin : HasDerivAt (fun s => c * s) c q := by simpa using (hasDerivAt_id q).const_mul c
    exact (ht'.add hlin).add_const K
  have hd0 : g' y4 = 0 := hloc.hasDerivAt_eq_zero (hderiv y4 h4I)
  have hg_ev : ∀ᶠ s in 𝓝 y4, HasDerivAt g (g' s) s := by
    filter_upwards [Icc_mem_nhds h4.1 h4.2] with s hs; exact hderiv s hs
  set W : ℝ → ℝ := fun q => y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) / (q * q)
  have hW_deriv : HasDerivAt (fun q => W q * g' q)
      (-(1 / (y4 * y4 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) * uy2Core c y1 y2 y3 y4 y5 y6) y4 :=
    taum_weighted_deriv_uy2 hy1 hy2 hy3 hy4 hD hU
  have hW_ev : ∀ᶠ s in 𝓝 y4, 0 < W s := by
    filter_upwards [Icc_mem_nhds h4.1 h4.2] with s hs
    have hUs : 0 < upsX (y2 * y2) (y3 * y3) (s * s) :=
      upsX_pos_tri (by linarith) (by linarith) (by linarith [hs.1]) (by linarith [hs.2]) (by
        linarith [hs.1]) (by linarith [hs.1])
    have hs0 : 0 < s := by linarith [hs.1]
    dsimp only [W]; positivity
  have huy : 0 < uy2Core c y1 y2 y3 y4 y5 y6 := uy2_pos_of_ge_c171 hc h1 h2 h3 h4I h5 h6
  have hneg : -(1 / (y4 * y4 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) * uy2Core c y1 y2 y3 y4 y5 y6
    < 0 := by
    have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr hD
    have hfac : 0 < 1 / (y4 * y4 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) := by positivity
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hfac) huy
  exact not_isLocalMin_of_weighted_deriv_neg (hderiv y4 h4I) hd0 hW_ev hg_ev hW_deriv hneg hloc

/-- Continuity of `(y4, y5, y6) ↦ taum y1 y2 y3 y4 y5 y6 + c4*y4 + c5*y5 + c6*y6 + K` on `[2,
63/25]^3`. -/
theorem continuousOn_taum_y456 {c4 c5 c6 K y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
        taum y1 y2 y3 p.1.1 p.1.2 p.2 + c4 * p.1.1 + c5 * p.1.2 + c6 * p.2 + K)
      ((Set.Icc 2 (63 / 25) ×ˢ Set.Icc 2 (63 / 25)) ×ˢ Set.Icc 2 (63 / 25)) := by
  have hD : ∀ p ∈ ((Set.Icc (2 : ℝ) (63 / 25) ×ˢ Set.Icc (2 : ℝ) (63 / 25)) ×ˢ Set.Icc (2 : ℝ) (63 /
    25)),
      0 < deltaY y1 y2 y3 p.1.1 p.1.2 p.2 := fun p hp =>
    deltaY_pos_252_30_4 h1 h2 h3 ⟨hp.1.1.1, by linarith [hp.1.1.2]⟩ hp.1.2 hp.2
  have hdih : ∀ (a b c : ℝ) (f4 f5 f6 : (ℝ × ℝ) × ℝ → ℝ),
      0 < a → Continuous f4 → Continuous f5 → Continuous f6 →
      (∀ p ∈ ((Set.Icc (2 : ℝ) (63 / 25) ×ˢ Set.Icc (2 : ℝ) (63 / 25)) ×ˢ Set.Icc (2 : ℝ) (63 /
          25)),
        0 < deltaY a b c (f4 p) (f5 p) (f6 p)) →
      ContinuousOn (fun p => dihY a b c (f4 p) (f5 p) (f6 p))
        ((Set.Icc 2 (63 / 25) ×ˢ Set.Icc 2 (63 / 25)) ×ˢ Set.Icc 2 (63 / 25)) := by
    intro a b c f4 f5 f6 ha hf4 hf5 hf6 hDp
    refine ContinuousOn.congr (f := fun p => Real.pi / 2 + Real.arctan (-deltaX4 (a * a) (b * b) (c
      * c) (f4 p * f4 p) (f5 p * f5 p) (f6 p * f6 p) *
        (Real.sqrt (4 * (a * a) * deltaY a b c (f4 p) (f5 p) (f6 p)))⁻¹)) ?_ ?_
    · refine continuousOn_const.add (Real.continuous_arctan.comp_continuousOn ?_)
      refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ ?_ ?_)
      · exact ((by unfold deltaX4; fun_prop : Continuous fun p => -deltaX4 (a * a) (b * b) (c * c)
        (f4 p * f4 p) (f5 p * f5 p) (f6 p * f6 p))).continuousOn
      · exact ((by unfold deltaY deltaX; fun_prop : Continuous fun p => Real.sqrt (4 * (a * a) *
        deltaY a b c (f4 p) (f5 p) (f6 p)))).continuousOn
      · intro p hp; exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos (by positivity) (hDp p hp)))
    · intro p hp; exact Kepler.Nli.Engines.OxCompact.dihY_eq_atn ha (hDp p hp)
  have heq : (fun p : (ℝ × ℝ) × ℝ => taum y1 y2 y3 p.1.1 p.1.2 p.2 + c4 * p.1.1 + c5 * p.1.2 + c6 *
    p.2 + K) =
      (fun p => rho y1 * dihY y1 y2 y3 p.1.1 p.1.2 p.2 + rho y2 * dihY y2 y3 y1 p.1.2 p.2 p.1.1 +
        rho y3 * dihY y3 y1 y2 p.2 p.1.1 p.1.2 - (Real.pi + sol0) + c4 * p.1.1 + c5 * p.1.2 + c6 *
          p.2 + K) := by
    funext p; rw [taum_eq_rhoDih]
  rw [heq]
  have hd1 := hdih y1 y2 y3 (fun p => p.1.1) (fun p => p.1.2) (fun p => p.2) (by linarith) (by
    fun_prop) (by fun_prop) (by fun_prop) hD
  have hd2 := hdih y2 y3 y1 (fun p => p.1.2) (fun p => p.2) (fun p => p.1.1) (by linarith) (by
    fun_prop) (by fun_prop) (by fun_prop)
    (fun p hp => by
      have : deltaY y2 y3 y1 p.1.2 p.2 p.1.1 = deltaY y1 y2 y3 p.1.1 p.1.2 p.2 := by
        unfold deltaY deltaX
        ring
      rw [this]
      exact hD p hp)
  have hd3 := hdih y3 y1 y2 (fun p => p.2) (fun p => p.1.1) (fun p => p.1.2) (by linarith) (by
    fun_prop) (by fun_prop) (by fun_prop)
    (fun p hp => by
      have : deltaY y3 y1 y2 p.2 p.1.1 p.1.2 = deltaY y1 y2 y3 p.1.1 p.1.2 p.2 := by
        unfold deltaY deltaX
        ring
      rw [this]
      exact hD p hp)
  exact (((((((continuousOn_const.mul hd1).add (continuousOn_const.mul hd2)).add
    (continuousOn_const.mul hd3)).sub continuousOn_const).add
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => c4 * p.1.1).continuousOn).add
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => c5 * p.1.2).continuousOn).add
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => c6 * p.2).continuousOn).add continuousOn_const

/-- **Reusable `C1_std6_c171` Boundary Elimination**: any `(t4, t5, t6) ∈ [2, 63/25]^3`
where interior coordinates are local minima MUST lie at a corner `{2, 63/25}^3`! -/
theorem c1_std6_all_bd_of_locMin {c4 c5 c6 K y1 y2 y3 t4 t5 t6 : ℝ}
    (hc4 : -(171 / 1000 : ℝ) ≤ c4) (_hc4n : c4 ≠ 0)
    (hc5 : -(171 / 1000 : ℝ) ≤ c5) (_hc5n : c5 ≠ 0)
    (hc6 : -(171 / 1000 : ℝ) ≤ c6) (_hc6n : c6 ≠ 0)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (ht4 : 2 ≤ t4 ∧ t4 ≤ 63 / 25) (ht5 : 2 ≤ t5 ∧ t5 ≤ 63 / 25) (ht6 : 2 ≤ t6 ∧ t6 ≤ 63 / 25)
    (hloc4 : 2 < t4 → t4 < 63 / 25 → IsLocalMin (fun q => taum y1 y2 y3 q t5 t6 + c4 * q + c5 * t5 +
      c6 * t6 + K) t4)
    (hloc5 : 2 < t5 → t5 < 63 / 25 → IsLocalMin (fun q => taum y1 y2 y3 t4 q t6 + c4 * t4 + c5 * q +
      c6 * t6 + K) t5)
    (hloc6 : 2 < t6 → t6 < 63 / 25 → IsLocalMin (fun q => taum y1 y2 y3 t4 t5 q + c4 * t4 + c5 * t5
      + c6 * q + K) t6) :
    (t4 = 2 ∨ t4 = 63 / 25) ∧ (t5 = 2 ∨ t5 = 63 / 25) ∧ (t6 = 2 ∨ t6 = 63 / 25) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hb4; push Not at hb4
    have h4o : 2 < t4 ∧ t4 < 63 / 25 := ⟨lt_of_le_of_ne ht4.1 (Ne.symm hb4.1), lt_of_le_of_ne ht4.2
      hb4.2⟩
    refine not_localMin_y4_of_uy2 (c := c4) (K := c5 * t5 + c6 * t6 + K) hc4 h1 h2 h3 h4o ht5 ht6 ?_
    have heq : (fun q => taum y1 y2 y3 q t5 t6 + c4 * q + (c5 * t5 + c6 * t6 + K)) =
        (fun q => taum y1 y2 y3 q t5 t6 + c4 * q + c5 * t5 + c6 * t6 + K) := by funext q; ring
    rw [heq]; exact hloc4 h4o.1 h4o.2
  · by_contra hb5; push Not at hb5
    have h5o : 2 < t5 ∧ t5 < 63 / 25 := ⟨lt_of_le_of_ne ht5.1 (Ne.symm hb5.1), lt_of_le_of_ne ht5.2
      hb5.2⟩
    refine not_localMin_y4_of_uy2 (c := c5) (K := c4 * t4 + c6 * t6 + K) hc5 h2 h3 h1 h5o ht6 ht4 ?_
    have heq : (fun q => taum y2 y3 y1 q t6 t4 + c5 * q + (c4 * t4 + c6 * t6 + K)) =
        (fun q => taum y1 y2 y3 t4 q t6 + c4 * t4 + c5 * q + c6 * t6 + K) := by
      funext q; rw [← taum_cyc]; ring
    rw [heq]; exact hloc5 h5o.1 h5o.2
  · by_contra hb6; push Not at hb6
    have h6o : 2 < t6 ∧ t6 < 63 / 25 := ⟨lt_of_le_of_ne ht6.1 (Ne.symm hb6.1), lt_of_le_of_ne ht6.2
      hb6.2⟩
    refine not_localMin_y4_of_uy2 (c := c6) (K := c4 * t4 + c5 * t5 + K) hc6 h3 h1 h2 h6o ht4 ht5 ?_
    have heq : (fun q => taum y3 y1 y2 q t4 t5 + c6 * q + (c4 * t4 + c5 * t5 + K)) =
        (fun q => taum y1 y2 y3 t4 t5 q + c4 * t4 + c5 * t5 + c6 * q + K) := by
      funext q; rw [← taum_cyc2]; ring
    rw [heq]; exact hloc6 h6o.1 h6o.2

/-- **Master `C1_std6_c171` Full-Cube Corner Positivity** on `[2, 63/25]^3`. -/
theorem c1_std6_pos_of_corners {c4 c5 c6 K y1 y2 y3 y4 y5 y6 : ℝ}
    (hc4 : -(171 / 1000 : ℝ) ≤ c4) (hc4n : c4 ≠ 0)
    (hc5 : -(171 / 1000 : ℝ) ≤ c5) (hc5n : c5 ≠ 0)
    (hc6 : -(171 / 1000 : ℝ) ≤ c6) (hc6n : c6 ≠ 0)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hcor : ∀ a4 ∈ ({(2 : ℝ), 63 / 25} : Set ℝ), ∀ a5 ∈ ({(2 : ℝ), 63 / 25} : Set ℝ),
      ∀ a6 ∈ ({(2 : ℝ), 63 / 25} : Set ℝ), 0 < taum y1 y2 y3 a4 a5 a6 + c4 * a4 + c5 * a5 + c6 * a6
        + K) :
    0 < taum y1 y2 y3 y4 y5 y6 + c4 * y4 + c5 * y5 + c6 * y6 + K := by
  let S : Set ((ℝ × ℝ) × ℝ) := (Set.Icc (2 : ℝ) (63 / 25) ×ˢ Set.Icc (2 : ℝ) (63 / 25)) ×ˢ Set.Icc
    (2 : ℝ) (63 / 25)
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p => taum y1 y2 y3 p.1.1 p.1.2 p.2 + c4 * p.1.1 + c5 * p.1.2 + c6 *
    p.2 + K
  have hcomp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hne : S.Nonempty := ⟨((2, 2), 2), ⟨⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, ⟨le_rfl,
    by norm_num⟩⟩⟩
  have hcont : ContinuousOn F S := continuousOn_taum_y456 h1 h2 h3
  obtain ⟨⟨⟨t4, t5⟩, t6⟩, ⟨⟨ht4, ht5⟩, ht6⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hmin' : ∀ p ∈ S, F ((t4, t5), t6) ≤ F p := fun p hp => isMinOn_iff.mp hmin p hp
  suffices hpos : 0 < F ((t4, t5), t6) from lt_of_lt_of_le hpos (hmin' ((y4, y5), y6) ⟨⟨h4, h5⟩,
    h6⟩)
  have hl4 : ∀ (_ : 2 < t4) (_ : t4 < 63 / 25), IsLocalMin (fun q => taum y1 y2 y3 q t5 t6 + c4 * q
    + c5 * t5 + c6 * t6 + K) t4 := by
    intro a b
    filter_upwards [Icc_mem_nhds a b] with s hs
    exact hmin' ((s, t5), t6) ⟨⟨hs, ht5⟩, ht6⟩
  have hl5 : ∀ (_ : 2 < t5) (_ : t5 < 63 / 25), IsLocalMin (fun q => taum y1 y2 y3 t4 q t6 + c4 * t4
    + c5 * q + c6 * t6 + K) t5 := by
    intro a b
    filter_upwards [Icc_mem_nhds a b] with s hs
    exact hmin' ((t4, s), t6) ⟨⟨ht4, hs⟩, ht6⟩
  have hl6 : ∀ (_ : 2 < t6) (_ : t6 < 63 / 25), IsLocalMin (fun q => taum y1 y2 y3 t4 t5 q + c4 * t4
    + c5 * t5 + c6 * q + K) t6 := by
    intro a b
    filter_upwards [Icc_mem_nhds a b] with s hs
    exact hmin' ((t4, t5), s) ⟨⟨ht4, ht5⟩, hs⟩
  obtain ⟨hb4, hb5, hb6⟩ := c1_std6_all_bd_of_locMin hc4 hc4n hc5 hc5n hc6 hc6n h1 h2 h3 ht4 ht5 ht6
    hl4 hl5 hl6
  exact hcor t4 hb4 t5 hb5 t6 hb6

/-! ## 5. Closure of `nliLp_3636849632` (`lpIneqStatement_041`) via `C1_std6_c171` -/

theorem lpW1_3636849632 : lpIneqStatement_041 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h218 : (2.18 : ℝ) = 109 / 50 := by norm_num
  have h252 : (2.52 : ℝ) = 63 / 25 := by norm_num
  have hf1 : (0.0345 : ℝ) = 69 / 2000 := by norm_num
  have hf2 : (0.185545 : ℝ) = 37109 / 200000 := by norm_num
  have hf3 : (0.193139 : ℝ) = 193139 / 1000000 := by norm_num
  have hf4 : (0.170148 : ℝ) = 42537 / 250000 := by norm_num
  have hf5 : (0.13195 : ℝ) = 2639 / 20000 := by norm_num
  simp only [h218, h252, hf1, hf2, hf3, hf4, hf5] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  set c0q : QR := ⟨20106401, 9999999⟩
  set cyq : Fin 6 → QR := vec6 ⟨-37109, 199999⟩ ⟨-193139, 999999⟩ ⟨-193139, 999999⟩
    ⟨-42537, 249999⟩ ⟨-2639, 19999⟩ ⟨-2639, 19999⟩
  have hc0 : (qrToQ c0q : ℝ) = 20106401 / 10000000 :=
    qrToQ_rat_eq_s c0q 20106401 10000000
  have hcy : (fun i : Fin 6 => (qrToQ (cyq i) : ℝ)) =
      vec6 (-(37109 / 200000)) (-(193139 / 1000000)) (-(193139 / 1000000))
        (-(42537 / 250000)) (-(2639 / 20000)) (-(2639 / 20000)) := by
    funext i; match i with
    | 0 => exact qrToQ_neg_rat_eq_s ⟨-37109, 199999⟩ 37109 200000
    | 1 | 2 => exact qrToQ_neg_rat_eq_s ⟨-193139, 999999⟩ 193139 1000000
    | 3 => exact qrToQ_neg_rat_eq_s ⟨-42537, 249999⟩ 42537 250000
    | 4 | 5 => exact qrToQ_neg_rat_eq_s ⟨-2639, 19999⟩ 2639 20000
  have heval : ∀ {b t sp} (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
      (hc : checkLpTreeAnalytic [.eulerTaum0 c0q cyq] none sp b t = true)
      {a1 a2 a3 a4 a5 a6 : ℝ}, (tBox b).mem (vec6 a1 a2 a3 a4 a5 a6) →
      (∀ p ∈ sp, vec6 a1 a2 a3 a4 a5 a6 p.1 ≤ vec6 a1 a2 a3 a4 a5 a6 p.2) →
      0 < taum a1 a2 a3 a4 a5 a6 + (-(42537 / 250000)) * a4 + (-(2639 / 20000)) * a5 + (-(2639 /
        20000)) * a6 +
        (20106401 / 10000000 - 37109 / 200000 * a1 - 193139 / 1000000 * a2 - 193139 / 1000000 * a3)
          := by
    intro b t sp hsub hc a1 a2 a3 a4 a5 a6 hm hsp
    have hp := eulerTaum_pos_on_sub252 hsub hc hm hsp
    have hcyi : ∀ i : Fin 6, (qrToQ (cyq i) : ℝ) = vec6 (-(37109 / 200000)) (-(193139 / 1000000))
      (-(193139 / 1000000))
        (-(42537 / 250000)) (-(2639 / 20000)) (-(2639 / 20000)) i := fun i => congrFun hcy i
    simp only [Fin.sum_univ_six, vec6, hc0, hcyi] at hp; linarith
  have hres := c1_std6_pos_of_corners
    (c4 := -(42537 / 250000)) (c5 := -(2639 / 20000)) (c6 := -(2639 / 20000))
    (K := 20106401 / 10000000 - 37109 / 200000 * y1 - 193139 / 1000000 * y2 - 193139 / 1000000 * y3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by linarith [hy1.1], hy1.2⟩ ⟨hy2.1, by linarith [hy2.2]⟩ ⟨hy3.1, by linarith [hy3.2]⟩ hy4 hy5
      hy6 ?_
  · linarith
  · intro a4 ha4 a5 ha5 a6 ha6
    have hwing : ∀ {b t} (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
        (hc : checkLpTreeAnalytic [.eulerTaum0 c0q cyq] none [(1, 2)] b t = true)
        {q4 q5 : ℝ},
        (∀ b2 b3, (2 ≤ b2 ∧ b2 ≤ 109 / 50) → (2 ≤ b3 ∧ b3 ≤ 109 / 50) → (tBox b).mem (vec6 y1 b2 b3
          q4 q5 q5)) →
        0 < taum y1 y2 y3 q4 q5 q5 + (-(42537 / 250000)) * q4 + (-(2639 / 20000)) * q5 + (-(2639 /
          20000)) * q5 +
          (20106401 / 10000000 - 37109 / 200000 * y1 - 193139 / 1000000 * y2 - 193139 / 1000000 *
            y3) := by
      intro b t hsub hc q4 q5 hmem
      by_cases h23 : y2 ≤ y3
      · exact heval hsub hc (hmem y2 y3 hy2 hy3) (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact h23)
      · rw [taum_swap23]
        have := heval hsub hc (hmem y3 y2 hy3 hy2) fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact le_of_not_ge h23
        linarith
    rcases ha4 with rfl | rfl <;> rcases ha5 with rfl | rfl <;> rcases ha6 with rfl | rfl
    · exact hwing (sub252_of_qr box_nliLp_3636849632_face_3d_LLL (by decide +kernel))
        cert_nliLp_3636849632_face_3d_LLL fun b2 b3 hb2 hb3 => by
          have hm := memVec6_qr_s box_nliLp_3636849632_face_3d_LLL y1 b2 b3 2 2 2
            ⟨109, 49⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨2, 0⟩ ⟨2, 0⟩
              ⟨2, 0⟩ (by decide +kernel)
          simp only [qr2_eq_s, qr109_eq_s, qr252_eq_s] at hm; exact hm hy1 hb2 hb3 ⟨le_rfl, le_rfl⟩
            ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    · exact heval (sub252_of_qr box_nliLp_3636849632_face_3d_LLH (by decide +kernel))
        cert_nliLp_3636849632_face_3d_LLH (by
          have hm := memVec6_qr_s box_nliLp_3636849632_face_3d_LLH y1 y2 y3 2 2 (63 / 25)
            ⟨109, 49⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨2, 0⟩ ⟨2,
              0⟩ ⟨63, 24⟩ (by decide +kernel)
          simp only [qr2_eq_s, qr109_eq_s, qr252_eq_s] at hm; exact hm hy1 hy2 hy3 ⟨le_rfl, le_rfl⟩
            ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩)
        (fun _ h => by cases h)
    · rw [taum_swap23]
      have := heval (a1 := y1) (a2 := y3) (a3 := y2) (a4 := 2) (a5 := 2) (a6 := 63 / 25)
        (sub252_of_qr box_nliLp_3636849632_face_3d_LLH (by decide +kernel))
        cert_nliLp_3636849632_face_3d_LLH (by
          have hm := memVec6_qr_s box_nliLp_3636849632_face_3d_LLH y1 y3 y2 2 2 (63 / 25)
            ⟨109, 49⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨2, 0⟩ ⟨2,
              0⟩ ⟨63, 24⟩ (by decide +kernel)
          simp only [qr2_eq_s, qr109_eq_s, qr252_eq_s] at hm; exact hm hy1 hy3 hy2 ⟨le_rfl, le_rfl⟩
            ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩)
        (fun _ h => by cases h)
      linarith
    · exact hwing (sub252_of_qr box_nliLp_3636849632_face_3d_LHH (by decide +kernel))
        cert_nliLp_3636849632_face_3d_LHH fun b2 b3 hb2 hb3 => by
          have hm := memVec6_qr_s box_nliLp_3636849632_face_3d_LHH y1 b2 b3 2 (63 / 25) (63 / 25)
            ⟨109, 49⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨2, 0⟩
              ⟨63, 24⟩ ⟨63, 24⟩ (by decide +kernel)
          simp only [qr2_eq_s, qr109_eq_s, qr252_eq_s] at hm; exact hm hy1 hb2 hb3 ⟨le_rfl, le_rfl⟩
            ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    · exact hwing (sub252_of_qr box_nliLp_3636849632_face_3d_HLL (by decide +kernel))
        cert_nliLp_3636849632_face_3d_HLL fun b2 b3 hb2 hb3 => by
          have hm := memVec6_qr_s box_nliLp_3636849632_face_3d_HLL y1 b2 b3 (63 / 25) 2 2
            ⟨109, 49⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨63, 24⟩ ⟨2,
              0⟩ ⟨2, 0⟩ (by decide +kernel)
          simp only [qr2_eq_s, qr109_eq_s, qr252_eq_s] at hm; exact hm hy1 hb2 hb3 ⟨le_rfl, le_rfl⟩
            ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    · exact heval (sub252_of_qr box_nliLp_3636849632_face_3d_HLH (by decide +kernel))
        cert_nliLp_3636849632_face_3d_HLH (by
          have hm := memVec6_qr_s box_nliLp_3636849632_face_3d_HLH y1 y2 y3 (63 / 25) 2 (63 / 25)
            ⟨109, 49⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨63, 24⟩
              ⟨2, 0⟩ ⟨63, 24⟩ (by decide +kernel)
          simp only [qr2_eq_s, qr109_eq_s, qr252_eq_s] at hm; exact hm hy1 hy2 hy3 ⟨le_rfl, le_rfl⟩
            ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩)
        (fun _ h => by cases h)
    · rw [taum_swap23]
      have := heval (a1 := y1) (a2 := y3) (a3 := y2) (a4 := 63 / 25) (a5 := 2) (a6 := 63 / 25)
        (sub252_of_qr box_nliLp_3636849632_face_3d_HLH (by decide +kernel))
        cert_nliLp_3636849632_face_3d_HLH (by
          have hm := memVec6_qr_s box_nliLp_3636849632_face_3d_HLH y1 y3 y2 (63 / 25) 2 (63 / 25)
            ⟨109, 49⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨63, 24⟩
              ⟨2, 0⟩ ⟨63, 24⟩ (by decide +kernel)
          simp only [qr2_eq_s, qr109_eq_s, qr252_eq_s] at hm; exact hm hy1 hy3 hy2 ⟨le_rfl, le_rfl⟩
            ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩)
        (fun _ h => by cases h)
      linarith
    · exact hwing (sub252_of_qr box_nliLp_3636849632_face_3d_HHH (by decide +kernel))
        cert_nliLp_3636849632_face_3d_HHH fun b2 b3 hb2 hb3 => by
          have hm := memVec6_qr_s box_nliLp_3636849632_face_3d_HHH y1 b2 b3 (63 / 25) (63 / 25) (63
            / 25)
            ⟨109, 49⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨109, 49⟩ ⟨109, 49⟩ ⟨63, 24⟩
              ⟨63, 24⟩ ⟨63, 24⟩ (by decide +kernel)
          simp only [qr2_eq_s, qr109_eq_s, qr252_eq_s] at hm; exact hm hy1 hb2 hb3 ⟨le_rfl, le_rfl⟩
            ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩

end Kepler.Nli.LpCompact.CloseW1
