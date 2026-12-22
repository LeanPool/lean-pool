/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.SharedW2
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.NliRestPEMKWU
public import LeanPool.Kepler.Nli.Certs.Rqwuddu.Close

/-!
# Close W2

Kepler.Nli.RestCompact.CloseW2 — Unconditional True-Standard-Three Closure
of ALL 4 W2 (`Rest-gamma23`) Debts:

1. `nliRestTXQTPVC : bank_TXQTPVC`
2. `nliRestTEWNSCJ : bank_TEWNSCJ`
3. `nliRestQITNPEAv24003532128 : bank_QITNPEAv24003532128`
4. `nliRestPEMKWU : bank_PEMKWU`

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW2

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ qrToQ_def cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.SharedW2
open Kepler.Nli.Rqwuddu (rqwudduClosed)


/-! ## 0. Helper Lemmas & Verified `cos` Lower Bounds -/

private theorem eta_symm (a b c : ℝ) : etaAtEdgeLengths a c b ^ 2 = etaAtEdgeLengths a b c ^ 2 := by
  unfold etaAtEdgeLengths etaY etaX upsX; ring_nf

private theorem cos_1066_ge_thr : (4836291807001 : ℝ) / 10000000000000 ≤ Real.cos (1.066 : ℝ) := by
  refine cos_ge_of_3doublings (u := 533 / 4000)
    (c0 := 4955676734056573 / 5000000000000000)
    (c1 := 9646985513975697 / 10000000000000000)
    (c2 := 2153216475342847 / 2500000000000000)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  unfold Kepler.Nli.Engines.LpCompact.cosPoly10; norm_num

private theorem cos_10165_ge_thr : (421076094101 : ℝ) / 800000000000 ≤ Real.cos (1.0165 : ℝ) := by
  refine cos_ge_of_3doublings (u := 2033 / 16000)
    (c0 := 1983876830833701 / 2000000000000000)
    (c1 := 1935767279918769 / 2000000000000000)
    (c2 := 2183993702505137 / 2500000000000000)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  unfold Kepler.Nli.Engines.LpCompact.cosPoly10; norm_num

private theorem cos_885_ge_thr : (63328950148839 : ℝ) / 100000000000000 ≤ Real.cos (0.885 : ℝ) := by
  refine cos_ge_of_3doublings (u := 177 / 1600)
    (c0 := 2484718230977741 / 2500000000000000)
    (c1 := 4878119499765047 / 5000000000000000)
    (c2 := 9036839883190393 / 10000000000000000)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  unfold Kepler.Nli.Engines.LpCompact.cosPoly10; norm_num

private theorem cosDih_v4_inv_gt_local (thr : ℝ) (p : Fin 6 → Fin 6)
    (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) (z : Fin 6 → ℝ) :
    cosDihCmpTarget thr true (permAct p z) = cosDihCmpTarget thr true z := by
  unfold cosDihCmpTarget permAct deltaX4 upsX
  rcases hp with rfl | rfl | rfl <;> simp only [cOxIdx1, cOxIdx2, cOxIdx3, vec6] <;> ring_nf

private theorem mk3D_dom_w2 (y1 y2 y6 : ℝ) (h1l : 2.4635 ≤ y1) (h1h : y1 ≤ 2.6508)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ Real.sqrt 8) (h6l : 2 ≤ y6) (h6h : y6 ≤ Real.sqrt 8) :
    RestCornerDom (vec6 y1 y2 2 2 2 y6) := by
  have hs := Kepler.Nli.Engines.RestCompact.sqrt8_bounds
  refine restCornerDom_of_bounds (by simpa [vec6] using h1l) (by simpa [vec6] using h1h) (fun i =>
    ?_)
  fin_cases i <;> simp only [vec6] <;> constructor <;> linarith

/-! ## 1. `nliRestTXQTPVC` -/

theorem nliRestTXQTPVC : bankTXQTPVC := by
  unfold bankTXQTPVC
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  by_cases hall : y2 ≤ 2.02 ∧ y3 ≤ 2.02 ∧ y5 ≤ 2.02 ∧ y6 ≤ 2.02
  · rcases sh_dihY_gt_2089 (vec6 y1 y2 y3 y4 y5 y6) h1l h1h h2l hall.1 h3l hall.2.1 h4l h4h
      h5l hall.2.2.1 h6l hall.2.2.2 with hd | hr
    · exact Or.inr (Or.inr (Or.inl hd))
    · exact Or.inr (Or.inl hr)
  · by_cases hdl : dihY y1 y2 y3 y4 y5 y6 < 1.946
    · exact Or.inr (Or.inr (Or.inr (Or.inl hdl)))
    · have hdg : 1.946 ≤ dihY y1 y2 y3 y4 y5 y6 := le_of_not_gt hdl
      rcases sh_g3fun_pos y1 y2 y6 h1l h1h h2l h2h h6l h6h with hg126 | he126
      · rcases sh_g3fun_pos y1 y3 y5 h1l h1h h3l h3h h5l h5h with hg135 | he135
        · have hbig : g3Fun y1 y2 y6 > 0.0026 ∨ g3Fun y1 y3 y5 > 0.0026 ∨
              etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2 ∨
                etaAtEdgeLengths y1 y3 y5 ^ 2 > 1.34 ^ 2 := by
            by_cases h2 : 2.02 ≤ y2
            · rcases sh_g3fun_ge202 y1 y2 y6 h1l h1h h2 h2h h6l h6h with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inl h))
            · by_cases h6 : 2.02 ≤ y6
              · rcases sh_g3fun_ge202 y1 y6 y2 h1l h1h h6 h6h h2l h2h with h | h
                · exact Or.inl (by rw [← g3Fun_symm]; exact h)
                · exact Or.inr (Or.inr (Or.inl (by rw [← eta_symm]; exact h)))
              · by_cases h3 : 2.02 ≤ y3
                · rcases sh_g3fun_ge202 y1 y3 y5 h1l h1h h3 h3h h5l h5h with h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inr h))
                · have h5 : 2.02 ≤ y5 := by
                    by_contra h5n
                    exact hall ⟨le_of_not_ge h2, le_of_not_ge h3, le_of_not_ge h5n, le_of_not_ge h6⟩
                  rcases sh_g3fun_ge202 y1 y5 y3 h1l h1h h5 h5h h3l h3h with h | h
                  · exact Or.inr (Or.inl (by rw [← g3Fun_symm]; exact h))
                  · exact Or.inr (Or.inr (Or.inr (by rw [← eta_symm]; exact h)))
          rcases hbig with hb1 | hb2 | he1 | he2
          · left; rw [gamma23Full8_eq_g3Fun]; linarith
          · left; rw [gamma23Full8_eq_g3Fun]; linarith
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he1))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he135))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he126))))

/-! ## 2. `nliRestTEWNSCJ` -/

theorem nliRestTEWNSCJ : bankTEWNSCJ := by
  unfold bankTEWNSCJ
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rcases sh_g3fun_pos y1 y2 y6 h1l h1h h2l h2h h6l h6h with hg126 | he126
  · rcases sh_g3fun_pos y1 y3 y5 h1l h1h h3l h3h h5l h5h with hg135 | he135
    · rcases sh_dihY_gt_107 (vec6 y1 y2 y3 y4 y5 y6) h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
      with hd | hr | he1 | he2
      · left; simp only [vec6] at hd; rw [gamma23Full8_eq_g3Fun]; unfold aSpine5 bSpine5; linarith
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl he1))
      · exact Or.inr (Or.inr (Or.inr he2))
    · exact Or.inr (Or.inr (Or.inr he135))
  · exact Or.inr (Or.inr (Or.inl he126))

/-! ## 4. `nliRestPEMKWU` -/

private theorem pem_g3_ge208 (y1 y2 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2.08 ≤ y2) (h2h : y2 ≤ 2.15) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2.15) :
    g3Fun y1 y2 y6 > 0.0095 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestPEMKWU in
  have hdom := mk3D_dom_w2 y1 y2 y6 (by linarith [two_hminus_lo_rat]) (by linarith [two_hplus_eq])
    (by linarith) (by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]) h6l (by linarith
      [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
  have hc : (qrToQ ⟨(-19 : Int), 1999⟩ : ℝ) = -0.0095 := by simp only [qrToQ_def]; norm_num
  by_cases hm : y1 ≤ 2 * h0
  · have hx : (tBox pemG3Ge208M1Box).mem (vec6 y1 y2 2 2 2 y6) := fun i => by
      fin_cases i <;> simp only [pemG3Ge208M1Box,
        vec6, tBox, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_h0_eq]
    have hr := eval_g3fun_tree true ⟨(-19 : Int), 1999⟩ .id (Or.inl rfl)
      pemG3Ge208M1Box pemG3Ge208M1Tree pem_g3_ge208_m1_ok_any
      (by unfold pemG3Ge208M1Box vec6; simp only [qrToQ_def]; norm_num)
      (by unfold pemG3Ge208M1Box vec6; simp only [qrToQ_def]; norm_num)
      (fun i => by fin_cases i <;> (unfold pemG3Ge208M1Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun i => by fin_cases i <;> (unfold pemG3Ge208M1Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun y hy => by
        have h := (hy 0).2
        simp only [tBox, pemG3Ge208M1Box, vec6, SharedW0.qrToQ_toR] at h
        norm_num at h
        simp only [↓reduceIte]
        linarith [two_h0_eq])
      (by unfold pemG3Ge208M1Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (by unfold pemG3Ge208M1Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (vec6 y1 y2 2 2 2 y6) hx hdom
    rcases hr with hp | he
    · left; simp only [vec6] at hp; norm_num at hp; linarith
    · right; exact he
  · have hge : 2 * h0 ≤ y1 := le_of_not_ge hm
    have hx : (tBox pemG3Ge208M0Box).mem (vec6 y1 y2 2 2 2 y6) := fun i => by
      fin_cases i <;> simp only [pemG3Ge208M0Box, vec6, tBox, qrToQ_toR] <;> constructor <;>
        linarith [two_h0_eq, two_hplus_eq]
    have hr := eval_g3fun_tree false ⟨(-19 : Int), 1999⟩ .id (Or.inl rfl)
      pemG3Ge208M0Box pemG3Ge208M0Tree pem_g3_ge208_m0_ok_any
      (by unfold pemG3Ge208M0Box vec6; simp only [qrToQ_def]; norm_num)
      (by unfold pemG3Ge208M0Box vec6; simp only [qrToQ_def]; norm_num)
      (fun i => by fin_cases i <;> (unfold pemG3Ge208M0Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun i => by fin_cases i <;> (unfold pemG3Ge208M0Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun y hy => by
        have h := (hy 0).1
        simp only [tBox, pemG3Ge208M0Box, vec6, SharedW0.qrToQ_toR] at h
        norm_num at h
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [two_h0_eq])
      (by unfold pemG3Ge208M0Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (by unfold pemG3Ge208M0Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (vec6 y1 y2 2 2 2 y6) hx hdom
    rcases hr with hp | he
    · left; simp only [vec6] at hp; norm_num at hp; linarith
    · right; exact he

private theorem pem_g3_ge215 (y1 y2 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2.15 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    g3Fun y1 y2 y6 > 0.0161 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestPEMKWU in
  have hdom := mk3D_dom_w2 y1 y2 y6 (by linarith [two_hminus_lo_rat]) (by linarith [two_hplus_eq])
    (by linarith) (le_trans h2h two_hminus_le_sqrt8) h6l (le_trans h6h two_hminus_le_sqrt8)
  have hc : (qrToQ ⟨(-161 : Int), 9999⟩ : ℝ) = -0.0161 := by simp only [qrToQ_def]; norm_num
  by_cases hm : y1 ≤ 2 * h0
  · have hx : (tBox pemG3Ge215M1Box).mem (vec6 y1 y2 2 2 2 y6) := fun i => by
      fin_cases i <;> simp only [pemG3Ge215M1Box, vec6, tBox, qrToQ_toR] <;> constructor <;>
        linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_eq]
    have hr := eval_g3fun_tree true ⟨(-161 : Int), 9999⟩ .id (Or.inl rfl)
      pemG3Ge215M1Box pemG3Ge215M1Tree pem_g3_ge215_m1_ok_any
      (by unfold pemG3Ge215M1Box vec6; simp only [qrToQ_def]; norm_num)
      (by unfold pemG3Ge215M1Box vec6; simp only [qrToQ_def]; norm_num)
      (fun i => by fin_cases i <;> (unfold pemG3Ge215M1Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun i => by fin_cases i <;> (unfold pemG3Ge215M1Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun y hy => by
        have h := (hy 0).2
        simp only [tBox, pemG3Ge215M1Box, vec6, SharedW0.qrToQ_toR] at h
        norm_num at h
        simp only [↓reduceIte]
        linarith [two_h0_eq])
      (by unfold pemG3Ge215M1Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (by unfold pemG3Ge215M1Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (vec6 y1 y2 2 2 2 y6) hx hdom
    rcases hr with hp | he
    · left; simp only [vec6] at hp; norm_num at hp; linarith
    · right; exact he
  · have hge : 2 * h0 ≤ y1 := le_of_not_ge hm
    have hx : (tBox pemG3Ge215M0Box).mem (vec6 y1 y2 2 2 2 y6) := fun i => by
      fin_cases i <;> simp only [pemG3Ge215M0Box, vec6, tBox, qrToQ_toR] <;> constructor <;>
        linarith [two_hminus_hi_rat, two_h0_eq, two_hplus_eq]
    have hr := eval_g3fun_tree false ⟨(-161 : Int), 9999⟩ .id (Or.inl rfl)
      pemG3Ge215M0Box pemG3Ge215M0Tree pem_g3_ge215_m0_ok_any
      (by unfold pemG3Ge215M0Box vec6; simp only [qrToQ_def]; norm_num)
      (by unfold pemG3Ge215M0Box vec6; simp only [qrToQ_def]; norm_num)
      (fun i => by fin_cases i <;> (unfold pemG3Ge215M0Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun i => by fin_cases i <;> (unfold pemG3Ge215M0Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun y hy => by
        have h := (hy 0).1
        simp only [tBox, pemG3Ge215M0Box, vec6, SharedW0.qrToQ_toR] at h
        norm_num at h
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [two_h0_eq])
      (by unfold pemG3Ge215M0Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (by unfold pemG3Ge215M0Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (vec6 y1 y2 2 2 2 y6) hx hdom
    rcases hr with hp | he
    · left; simp only [vec6] at hp; norm_num at hp; linarith
    · right; exact he

private theorem pem_eval_cos (ang : ℝ) (hang0 : 0 ≤ ang) (hangpi : ang ≤ Real.pi)
    (thr : OxI.QR) (hcos : (qrToQ thr : ℝ) ≤ Real.cos ang)
    (sym : SymGroupKind) (hsym : sym = .id ∨ sym = .z2_15_24)
    (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAnalytic56 ([RestDagSpec.cosDih thr true].map RestDagSpec.toAnalytic)
      [.rad2Lt2, .eta126Gt2, .eta126Lt, .eta135Gt] [] sym box tree = true)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ)) (h0h : (qrToQ (box.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 22627417 / 8000000)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) (hdom : RestCornerDom x) :
    dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > ang ∨
      yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < 2 ∨
      etaAtEdgeLengths (x 0) (x 1) (x 5) ^ 2 > 2 ∨
        etaAtEdgeLengths (x 0) (x 1) (x 5) ^ 2 < 1.34 ^ 2 ∨
      etaAtEdgeLengths (x 0) (x 2) (x 4) ^ 2 > 1.34 ^ 2 := by
  have hsymG : SymInvariant sym (RestTreeGoal ([RestDagSpec.cosDih thr true].map RestDagSpec.target)
      [.rad2Lt2, .eta126Gt2, .eta126Lt, .eta135Gt] []) := by
    rcases hsym with rfl | rfl
    · trivial
    · intro z hz
      rcases hz with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF; subst hF
        exact Or.inl ⟨(RestDagSpec.cosDih thr true).target, by simp,
          by dsimp only [RestDagSpec.target] at hFp ⊢; rwa [cosDih_v4_inv_gt_local _ cOxIdx3 (Or.inr
            (Or.inr rfl)) z] at hFp⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
        rcases hcg with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨.rad2Lt2, by simp, by dsimp only [cornerGuardProp] at hcgp ⊢; rwa
          [(v4_perm_invariants cOxIdx3 (Or.inr (Or.inr rfl)) z).2.1] at hcgp⟩)
        · exact Or.inr (Or.inl ⟨.eta126Gt2, by simp, by
            change etaAtEdgeLengths (z 0) (z 1) (z 5) ^ 2 > 2
            have : etaAtEdgeLengths (permAct cOxIdx3 z 0) (permAct cOxIdx3 z 1)
              (permAct cOxIdx3 z 5) ^ 2 =
                etaAtEdgeLengths (z 0) (z 1) (z 5) ^ 2 := by
                  unfold permAct cOxIdx3 vec6; exact eta_symm _ _ _
            dsimp only [cornerGuardProp] at hcgp; linarith [hcgp]⟩)
        · exact Or.inr (Or.inl ⟨.eta126Lt, by simp, by
            change etaAtEdgeLengths (z 0) (z 1) (z 5) ^ 2 < 1.34 ^ 2
            have : etaAtEdgeLengths (permAct cOxIdx3 z 0) (permAct cOxIdx3 z 1)
              (permAct cOxIdx3 z 5) ^ 2 =
                etaAtEdgeLengths (z 0) (z 1) (z 5) ^ 2 := by
                  unfold permAct cOxIdx3 vec6; exact eta_symm _ _ _
            dsimp only [cornerGuardProp] at hcgp; linarith [hcgp]⟩)
        · exact Or.inr (Or.inl ⟨.eta135Gt, by simp, by
            change etaAtEdgeLengths (z 0) (z 2) (z 4) ^ 2 > 1.34 ^ 2
            have : etaAtEdgeLengths (permAct cOxIdx3 z 0) (permAct cOxIdx3 z 2)
              (permAct cOxIdx3 z 4) ^ 2 =
                etaAtEdgeLengths (z 0) (z 2) (z 4) ^ 2 := by
                  unfold permAct cOxIdx3 vec6; exact eta_symm _ _ _
            dsimp only [cornerGuardProp] at hcgp; linarith [hcgp]⟩)
      · cases ho
  have hr := eval_cosDih_gt_tree ang hang0 hangpi thr hcos
    [.rad2Lt2, .eta126Gt2, .eta126Lt, .eta135Gt] sym box tree hok h0l h0h hlo hhi hsymG x hx (fun _
      => hdom)
  rcases hr with hd | ⟨cg, hcg, hcgp⟩
  · exact Or.inl hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
    rcases hcg with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl hcgp)
    · exact Or.inr (Or.inr (Or.inl hcgp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hcgp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hcgp)))

/-- Core proof of `PEMKWU` under `y5 ≤ y3` (the general case reduces here via `cOxIdx3`). -/
private theorem pemkwu_ordered (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ Real.sqrt 8) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ Real.sqrt 8) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ Real.sqrt 8) (h5le3 : y5 ≤ y3) :
    yOfX (gamma23Keep135X (h0cut y1)) y1 y2 y3 y4 y5 y6 >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 < 2 ∨ dihY y1 y2 y3 y4 y5 y6 > 1.074 ∨
      etaAtEdgeLengths y1 y2 y6 ^ 2 > 2 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 < 1.34 ^ 2 ∨
      etaAtEdgeLengths y1 y3 y5 ^ 2 > 1.34 ^ 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestPEMKWU in
  have hdom : RestCornerDom (vec6 y1 y2 y3 y4 y5 y6) :=
    restCornerDom_of_hminus (by simpa [vec6] using h1l) (by simpa [vec6] using h1h) (fun i => by
      fin_cases i <;> simp only [vec6] <;> constructor <;>
        linarith [two_hminus_lo_rat, two_hminus_le_sqrt8, two_hplus_le_sqrt8])
  by_cases hA : y3 ≤ 2.02
  · have h5le : y5 ≤ 2.02 := le_trans h5le3 hA
    have hgA : g3Fun y1 y3 y5 > 0.00018 ∨ etaAtEdgeLengths y1 y3 y5 ^ 2 > 1.34 ^ 2 := by
      by_cases ha : y1 ≤ 2.515
      · rcases sh_g3fun_lo_202 y1 y3 y5 h1l ha h3l hA h5l h5le with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr h
      · by_cases hb : y1 ≤ 2.526
        · exact sh_g3fun_md_202 y1 y3 y5 (le_of_not_ge ha) hb h3l hA h5l h5le
        · rcases sh_g3fun_hi_202 y1 y3 y5 (le_of_not_ge hb) h1h h3l hA h5l h5le with h | h
          · exact Or.inl (by linarith)
          · exact Or.inr h
    rcases hgA with hg | he135
    · have hthr : (qrToQ ⟨(4836291807001 : Int), 9999999999999⟩ : ℝ) ≤ Real.cos (1.066 : ℝ) := by
        have hq : (qrToQ ⟨(4836291807001 : Int), 9999999999999⟩ : ℝ) = (4836291807001 : ℝ) /
          10000000000000 := by rw [qrToQ_toR]; norm_num
        rw [hq]; exact cos_1066_ge_thr
      have hx : (tBox pemCosBandABox).mem (vec6 y1 y2 y3 y4 y5 y6) := fun i => by
        fin_cases i <;> simp only [pemCosBandABox,
          vec6, tBox, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hplus_eq,
            sqrt8_le_rat]
      rcases pem_eval_cos 1.066 (by norm_num) (by linarith [Real.pi_gt_three])
          ⟨(4836291807001 : Int), 9999999999999⟩ hthr .z2_15_24 (Or.inr rfl)
          pemCosBandABox pemCosBandATree pem_cos_bandA_ok
          (by unfold pemCosBandABox vec6; simp only [qrToQ_def]; norm_num)
          (by unfold pemCosBandABox vec6; simp only [qrToQ_def]; norm_num)
          (fun i => by fin_cases i <;> (unfold pemCosBandABox vec6; simp only [qrToQ_def]) <;>
            norm_num)
          (fun i => by fin_cases i <;> (unfold pemCosBandABox vec6; simp only [qrToQ_def]) <;>
            norm_num)
          (vec6 y1 y2 y3 y4 y5 y6) hx hdom with hd | hr | he1 | he2 | he3
      · left; simp only [vec6] at *; rw [gamma23Keep135_eq_g3Fun]; unfold aSpine5 bSpine5; linarith
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inr (Or.inl he1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he2))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he3))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he135))))
  · have h3ge202 : 2.02 ≤ y3 := le_of_not_ge hA
    by_cases hB : y3 ≤ 2.08
    · have h5le : y5 ≤ 2.08 := le_trans h5le3 hB
      rcases sh_g3fun_ge202 y1 y3 y5 h1l h1h h3ge202 h3h h5l h5h with hg | he135
      · have hthr : (qrToQ ⟨(421076094101 : Int), 799999999999⟩ : ℝ) ≤ Real.cos (1.0165 : ℝ) := by
          have hq : (qrToQ ⟨(421076094101 : Int), 799999999999⟩ : ℝ) = (421076094101 : ℝ) /
            800000000000 := by rw [qrToQ_toR]; norm_num
          rw [hq]; exact cos_10165_ge_thr
        have hx : (tBox pemCosBandBBox).mem (vec6 y1 y2 y3 y4 y5 y6) := fun i => by
          fin_cases i <;> simp only [pemCosBandBBox,
            vec6, tBox, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hplus_eq,
              sqrt8_le_rat]
        rcases pem_eval_cos 1.0165 (by norm_num) (by linarith [Real.pi_gt_three])
            ⟨(421076094101 : Int), 799999999999⟩ hthr .id (Or.inl rfl)
            pemCosBandBBox pemCosBandBTree pem_cos_bandB_ok
            (by unfold pemCosBandBBox vec6; simp only [qrToQ_def]; norm_num)
            (by unfold pemCosBandBBox vec6; simp only [qrToQ_def]; norm_num)
            (fun i => by fin_cases i <;> (unfold pemCosBandBBox vec6; simp only [qrToQ_def]) <;>
              norm_num)
            (fun i => by fin_cases i <;> (unfold pemCosBandBBox vec6; simp only [qrToQ_def]) <;>
              norm_num)
            (vec6 y1 y2 y3 y4 y5 y6) hx hdom with hd | hr | he1 | he2 | he3
        · left; simp only [vec6] at *; rw [gamma23Keep135_eq_g3Fun]; unfold aSpine5 bSpine5;
          linarith
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr (Or.inr (Or.inl he1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he135))))
    · have h3ge208 : 2.08 ≤ y3 := le_of_not_ge hB
      by_cases hC : y3 ≤ 2.15
      · have h5le : y5 ≤ 2.15 := le_trans h5le3 hC
        rcases pem_g3_ge208 y1 y3 y5 h1l h1h h3ge208 hC h5l h5le with hg | he135
        · have hthr : (qrToQ ⟨(63328950148839 : Int), 99999999999999⟩ : ℝ) ≤ Real.cos (0.885 : ℝ) :=
          by
            have hq : (qrToQ ⟨(63328950148839 : Int), 99999999999999⟩ : ℝ) = (63328950148839 : ℝ) /
              100000000000000 := by rw [qrToQ_toR]; norm_num
            rw [hq]; exact cos_885_ge_thr
          have hx : (tBox pemCosBandCBox).mem (vec6 y1 y2 y3 y4 y5 y6) := fun i => by
            fin_cases i <;> simp only [pemCosBandCBox,
              vec6, tBox, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hplus_eq,
                sqrt8_le_rat]
          rcases pem_eval_cos 0.885 (by norm_num) (by linarith [Real.pi_gt_three])
              ⟨(63328950148839 : Int), 99999999999999⟩ hthr .id (Or.inl rfl)
              pemCosBandCBox pemCosBandCTree pem_cos_bandC_ok
              (by unfold pemCosBandCBox vec6; simp only [qrToQ_def]; norm_num)
              (by unfold pemCosBandCBox vec6; simp only [qrToQ_def]; norm_num)
              (fun i => by fin_cases i <;> (unfold pemCosBandCBox vec6; simp only [qrToQ_def])
                <;> norm_num)
              (fun i => by fin_cases i <;> (unfold pemCosBandCBox vec6; simp only [qrToQ_def])
                <;> norm_num)
              (vec6 y1 y2 y3 y4 y5 y6) hx hdom with hd | hr | he1 | he2 | he3
          · left; simp only [vec6] at *; rw [gamma23Keep135_eq_g3Fun]; unfold aSpine5 bSpine5;
            linarith
          · exact Or.inr (Or.inl hr)
          · exact Or.inr (Or.inr (Or.inr (Or.inl he1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he2))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he3))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he135))))
      · have h3ge215 : 2.15 ≤ y3 := le_of_not_ge hC
        rcases pem_g3_ge215 y1 y3 y5 h1l h1h h3ge215 h3h h5l h5h with hg | he135
        · rcases rqwudduClosed y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
              h3l (le_trans h3h two_hminus_le_sqrt8) h4l h4h
              h5l (le_trans h5h two_hminus_le_sqrt8) h6l h6h with hd | he126 | he135'
          · left; rw [gamma23Keep135_eq_g3Fun]; unfold aSpine5 bSpine5; linarith
          · exact Or.inr (Or.inr (Or.inr (Or.inl he126)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he135))))

theorem nliRestPEMKWU : bankPEMKWU := by
  unfold bankPEMKWU
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  by_cases h53 : y5 ≤ y3
  · exact pemkwu_ordered y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h h53
  · have h35 : y3 ≤ y5 := le_of_not_ge h53
    have hinv := v4_perm_invariants cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 y4 y5 y6)
    have hp : permAct cOxIdx3 (vec6 y1 y2 y3 y4 y5 y6) = vec6 y1 y6 y5 y4 y3 y2 := by
      funext i
      fin_cases i <;> rfl
    rw [hp] at hinv; simp only [vec6] at hinv
    have hdih : dihY y1 y6 y5 y4 y3 y2 = dihY y1 y2 y3 y4 y5 y6 := hinv.2.2.1
    have hrad : yOfX rad2X y1 y6 y5 y4 y3 y2 = yOfX rad2X y1 y2 y3 y4 y5 y6 := hinv.2.1
    have hg : yOfX (gamma23Keep135X (h0cut y1)) y1 y6 y5 y4 y3 y2 =
        yOfX (gamma23Keep135X (h0cut y1)) y1 y2 y3 y4 y5 y6 := by
      rw [gamma23Keep135_eq_g3Fun, gamma23Keep135_eq_g3Fun, g3Fun_symm, hdih]
    rcases pemkwu_ordered y1 y6 y5 y4 y3 y2 h1l h1h h6l h6h h5l h5h h4l h4h h3l h3h h2l h2h h35 with
      h | h | h | h | h | h
    · left; rw [hg, hdih] at h; exact h
    · exact Or.inr (Or.inl (by rwa [hrad] at h))
    · exact Or.inr (Or.inr (Or.inl (by rwa [hdih] at h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rwa [eta_symm] at h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rwa [eta_symm] at h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rwa [eta_symm] at h)))))

end Kepler.Nli.RestCompact.CloseW2
