/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0B
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.NliRestGLFVCVK4
public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Bridge

/-!
# Close W1BPart C

Kepler.Nli.RestCompact.CloseW1BPartC — Part C (`0011` and `0110` 3-Axis Cubes) for
`nliRestGLFVCVK4`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW1BPartC

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0
open Kepler.Nli.RestCompact.CloseW0B


private theorem two_le_two_hminus : (2 : ℝ) ≤ 2 * hminus := by
  linarith [nb17_two_hminus_bounds.1]

private theorem two_hminus_le_sqrt8 : 2 * hminus ≤ Real.sqrt 8 := by
  linarith [nb17_two_hminus_bounds.2, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]

private theorem two_hplus_le_sqrt8 : 2 * hplus ≤ Real.sqrt 8 := by
  linarith [two_hplus_eq, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]

private theorem two_h0_le_sqrt8 : 2 * h0 ≤ Real.sqrt 8 := by
  linarith [two_h0_eq, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]

private noncomputable def cfgG (b0 b1 b2 b3 b4 b5 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 b0 b1 b2 b3 b4 b5, ⟨0, 0⟩, ⟨0, 0⟩, false⟩

private theorem cfgG_eq (b0 b1 b2 b3 b4 b5 : Bool) (x : Fin 6 → ℝ) :
    restGamma4F (cfgG b0 b1 b2 b3 b4 b5) x = gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun :=
      by
  unfold restGamma4F cfgG; simp [qrToQ_toR]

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
        subst hcg
        exact hcgp
      · cases ho)
    trivial (fun _ _ _ hFs => by cases hFs) x hx (fun _ => hdom)
  exact h

/-! ### 2C. Bool Box & Cube Helpers + Part C (`0011` and `0110`) -/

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
            have hbound := ratLeQr_sound (by norm_num) (h.2 i (List.mem_finRange i)).1
            norm_num at hbound
            linarith,
          fun i => qrLeRat_sound (by norm_num) (h.2 i (List.mem_finRange i)).2⟩

private def checkBoxLm (lm : Fin 6 → Bool) (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => if lm i then qrLeRat (b.hi i) 63 25 else ratLeQr 63 25 (b.lo i)

private theorem boxLmOK_of_check {cfg : RestFormulaCfg} {b : CBox6}
    (h : checkBoxLm cfg.lmMask b = true) : BoxLmOK cfg b := fun x hx i => by
  simp only [checkBoxLm, List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  have hxi := hx i; dsimp only [tBox] at hxi
  cases hm : cfg.lmMask i <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · have h1 := ratLeQr_sound (by norm_num) hi; norm_num at h1; linarith [two_h0_rat, hxi.1]
  · have h1 := qrLeRat_sound (by norm_num) hi; norm_num at h1; linarith [two_h0_rat, hxi.2]

private inductive BandKind | two_2hm | hm2_2h0 | h02_hp2 | h02_s8

private noncomputable def bandLo : BandKind → ℝ
  | .two_2hm => 2
  | .hm2_2h0 => 2 * hminus
  | .h02_hp2 => 2 * h0
  | .h02_s8 => 2 * h0

private noncomputable def bandHi : BandKind → ℝ
  | .two_2hm => 2 * hminus
  | .hm2_2h0 => 2 * h0
  | .h02_hp2 => 2 * hplus
  | .h02_s8 => Real.sqrt 8

private def bandLoN : BandKind → Int
  | .two_2hm => 2
  | .hm2_2h0 => 4927
  | .h02_hp2 => 63
  | .h02_s8 => 63
private def bandLoD : BandKind → Nat
  | .two_2hm => 1
  | .hm2_2h0 => 2000
  | .h02_hp2 => 25
  | .h02_s8 => 25
private def bandHiN : BandKind → Int
  | .two_2hm => 15397
  | .hm2_2h0 => 63
  | .h02_hp2 => 6627
  | .h02_s8 => 22627417
private def bandHiD : BandKind → Nat
  | .two_2hm => 6250
  | .hm2_2h0 => 25
  | .h02_hp2 => 2500
  | .h02_s8 => 8000000
private def bandLm : BandKind → Bool
  | .two_2hm => true
  | .hm2_2h0 => true
  | .h02_hp2 => false
  | .h02_s8 => false

private theorem band_props (k : BandKind) {v : ℝ} (hlo : bandLo k ≤ v) (hhi : v ≤ bandHi k) :
    ((bandLoN k : ℝ) / bandLoD k ≤ v ∧ v ≤ (bandHiN k : ℝ) / bandHiD k) ∧
    (2 ≤ v ∧ v ≤ Real.sqrt 8) ∧
    (if bandLm k then v ≤ 2 * h0 else 2 * h0 ≤ v) := by
  cases k <;> simp only [bandLo, bandHi, bandLoN, bandLoD, bandHiN, bandHiD, bandLm, ↓reduceIte,
    Bool.false_eq_true] at hlo hhi ⊢
  · refine ⟨⟨by norm_num; linarith, by linarith [two_hminus_hi_rat]⟩,
            ⟨hlo, le_trans hhi two_hminus_le_sqrt8⟩, le_trans hhi (le_of_lt two_hminus_lt_two_h0)⟩
  · refine ⟨⟨le_trans two_hminus_lo_rat hlo, by linarith [two_h0_rat]⟩,
            ⟨le_trans two_le_two_hminus hlo, le_trans hhi two_h0_le_sqrt8⟩, hhi⟩
  · refine ⟨⟨by linarith [two_h0_rat], by linarith [two_hplus_rat]⟩,
            ⟨le_trans two_le_two_hminus (le_trans (le_of_lt two_hminus_lt_two_h0) hlo),
             le_trans hhi two_hplus_le_sqrt8⟩, hlo⟩
  · refine ⟨⟨by linarith [two_h0_rat], le_trans hhi sqrt8_le_rat⟩,
            ⟨le_trans two_le_two_hminus (le_trans (le_of_lt two_hminus_lt_two_h0) hlo), hhi⟩, hlo⟩

private def checkFaceBox (lm : Fin 6 → Bool) (bk : Fin 6 → BandKind)
    (pinMask freeMask : Fin 6 → Bool) (pinAx : Option (Fin 6)) (b : CBox6) : Bool :=
  checkBoxOK b && checkBoxLm lm b &&
  (match pinAx with | none => true | some a => qrLeRat (b.hi a) 2 1) &&
  (List.finRange 6).all fun i =>
    if pinMask i then qrLeRat (b.lo i) 2 1 && ratLeQr 2 1 (b.hi i)
    else if freeMask i then qrLeRat (b.lo i) 2 1 && ratLeQr 15397 6250 (b.hi i)
    else qrLeRat (b.lo i) (bandLoN (bk i)) (bandLoD (bk i)) &&
         ratLeQr (bandHiN (bk i)) (bandHiD (bk i)) (b.hi i)

private theorem checkFaceBox_mem {lm : Fin 6 → Bool} {bk : Fin 6 → BandKind}
    {pinMask freeMask : Fin 6 → Bool} {pinAx : Option (Fin 6)} {b : CBox6}
    (h : checkFaceBox lm bk pinMask freeMask pinAx b = true)
    {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6,
      if pinMask i then x i = 2
      else if freeMask i then 2 ≤ x i ∧ x i ≤ 2 * hminus
      else bandLo (bk i) ≤ x i ∧ x i ≤ bandHi (bk i)) :
    (tBox b).mem x := by
  simp only [checkFaceBox, Bool.and_eq_true, List.all_eq_true] at h
  intro i
  change (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ)
  have hc := h.2 i (List.mem_finRange i)
  have hxi := hx i
  by_cases hp : pinMask i
  · simp only [hp, ↓reduceIte, Bool.and_eq_true] at hc hxi
    exact ⟨by have h1 := qrLeRat_sound (by norm_num) hc.1; norm_num at h1; linarith,
           by have h1 := ratLeQr_sound (by norm_num) hc.2; norm_num at h1; linarith⟩
  · by_cases hf : freeMask i
    · simp only [hp, hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc hxi
      have hb := (band_props .two_2hm hxi.1 hxi.2).1
      simp only [bandLoN, bandLoD, bandHiN, bandHiD] at hb
      exact ⟨le_trans (qrLeRat_sound (by norm_num) hc.1) (by simpa using hb.1),
             le_trans (by simpa using hb.2) (ratLeQr_sound (by norm_num) hc.2)⟩
    · simp only [hp, hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc hxi
      have hb := (band_props (bk i) hxi.1 hxi.2).1
      have hloD : 0 < bandLoD (bk i) := by cases bk i <;> decide
      have hhiD : 0 < bandHiD (bk i) := by cases bk i <;> decide
      exact ⟨le_trans (qrLeRat_sound hloD hc.1) hb.1,
             le_trans hb.2 (ratLeQr_sound hhiD hc.2)⟩

private theorem checkFaceBox_ok {lm : Fin 6 → Bool} {bk : Fin 6 → BandKind}
    {pinMask freeMask : Fin 6 → Bool} {pinAx : Option (Fin 6)} {b : CBox6}
    (h : checkFaceBox lm bk pinMask freeMask pinAx b = true) : BoxOK b := by
  simp only [checkFaceBox, Bool.and_eq_true] at h; exact boxOK_of_check h.1.1.1

private theorem checkFaceBox_lm {cfg : RestFormulaCfg} {bk : Fin 6 → BandKind}
    {pinMask freeMask : Fin 6 → Bool} {pinAx : Option (Fin 6)} {b : CBox6}
    (h : checkFaceBox cfg.lmMask bk pinMask freeMask pinAx b = true) : BoxLmOK cfg b := by
  simp only [checkFaceBox, Bool.and_eq_true] at h; exact boxLmOK_of_check h.1.1.2

private theorem checkFaceBox_pin {lm : Fin 6 → Bool} {bk : Fin 6 → BandKind}
    {pinMask freeMask : Fin 6 → Bool} {a : Fin 6} {b : CBox6}
    (h : checkFaceBox lm bk pinMask freeMask (some a) b = true) : (qrToQ (b.hi a) : ℝ) ≤ 2 := by
  simp only [checkFaceBox, Bool.and_eq_true] at h
  have h1 := qrLeRat_sound (by norm_num) h.1.2; norm_num at h1; exact h1

private theorem hs_deriv1 {k : Fin 6} {S : Finset (Fin 6)} (hk : k ∈ S) (cfg : RestFormulaCfg) :
    ∀ s ∈ [RestDagSpec.deriv k cfg], (∃ j ∈ S, s = .deriv j cfg) ∨ s = .gamma4 cfg := by
  intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact Or.inl ⟨k, hk, rfl⟩

private theorem hs_deriv2 {k1 k2 : Fin 6} {S : Finset (Fin 6)}
    (hk1 : k1 ∈ S) (hk2 : k2 ∈ S) (cfg : RestFormulaCfg) :
    ∀ s ∈ [RestDagSpec.deriv k1 cfg, RestDagSpec.deriv k2 cfg],
      (∃ j ∈ S, s = .deriv j cfg) ∨ s = .gamma4 cfg := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact Or.inl ⟨k1, hk1, rfl⟩
  · exact Or.inl ⟨k2, hk2, rfl⟩

private theorem hs_deriv_g4 {k : Fin 6} {S : Finset (Fin 6)} (hk : k ∈ S) (cfg : RestFormulaCfg) :
    ∀ s ∈ [RestDagSpec.deriv k cfg, RestDagSpec.gamma4 cfg],
      (∃ j ∈ S, s = .deriv j cfg) ∨ s = .gamma4 cfg := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact Or.inl ⟨k, hk, rfl⟩
  · exact Or.inr rfl

private theorem eval_gamma4_sym_rad2_analytic (cfg : RestFormulaCfg) (sym : SymGroupKind)
    (b : CBox6) (t : RestTree)
    (hok : checkRestTreeAnalytic56 [.gamma4 cfg] [.rad2Gt2] [] sym b t = true)
    (hb : BoxOK b) (hlm : BoxLmOK cfg b)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x) (hdom : RestCornerDom x) :
    0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have hsym : SymInvariant sym (RestTreeGoal [restGamma4F cfg] [.rad2Gt2] []) := by
    have hp : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
        ∀ z, RestTreeGoal [restGamma4F cfg] [.rad2Gt2] [] (permAct p z) →
          RestTreeGoal [restGamma4F cfg] [.rad2Gt2] [] z := fun p hp z hz => by
      rcases hz with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF
        exact Or.inl ⟨_, List.mem_singleton.mpr rfl, by rwa [restGamma4F_perm_V4 cfg p hp z] at hFp⟩
      · simp only [List.mem_singleton] at hcg; subst hcg
        exact Or.inr (Or.inl ⟨.rad2Gt2, List.mem_singleton.mpr rfl,
          by dsimp only [cornerGuardProp] at hcgp ⊢; rwa [(v4_perm_invariants p hp z).2.1] at hcgp⟩)
      · cases ho
    cases sym with
    | id => trivial
    | v4 => exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr
      (Or.inr rfl))⟩
    | z2_12_45 => exact hp cOxIdx1 (Or.inl rfl)
    | z2_14_25 => exact hp cOxIdx2 (Or.inr (Or.inl rfl))
    | z2_15_24 => exact hp cOxIdx3 (Or.inr (Or.inr rfl))
  have h := restGamma4_tree_sound_analytic cfg [.rad2Gt2] [] sym b t hok
    (fun _ => restBoxDom_of_rat hb.1 hb.2.2.1) (tBox_pos_of_ge2 hb.2.2.1)
    (tBox_del_of_wide8001 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2) hlm hsym x hx (fun _ => hdom)
  rcases h with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact Or.inl hFp
  · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr hcgp
  · cases ho

private theorem fermat_sym_rad2_face_eval_analytic (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (symGrp : SymGroupKind) (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) [.rad2Gt2] [] symGrp root
      tree = true)
    (hpin : ∀ p : Fin 6 → Fin 6,
      ((symGrp = .z2_12_45 ∧ p = cOxIdx1) ∨
       (symGrp = .z2_14_25 ∧ p = cOxIdx2) ∨
       (symGrp = .z2_15_24 ∧ p = cOxIdx3) ∨
       (symGrp = .v4 ∧ (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3))) →
      (∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i) ∧
      (∀ k ∈ S, p k ∉ S → (qrToQ (root.hi (p k)) : ℝ) ≤ 2))
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (root.lo 0) : ℝ))
    (h0h : (qrToQ (root.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (root.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (root.hi i) : ℝ) ≤ 22627417 / 8000000)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x → RestCornerDom x → (∀ k ∈ S, 2 < x k) →
      (0 < restGamma4F cfg x ∨
       (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
       yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) := by
  let Goal : (Fin 6 → ℝ) → Prop := fun x =>
    (∃ k ∈ S, x k ≤ 2) ∨
    (0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨ yOfX rad2X (x 0) (x 1) (x 2)
      (x 3) (x 4) (x 5) > 2)
  have hsym_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      (∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i) →
      (∀ k ∈ S, p k ∉ S → (qrToQ (root.hi (p k)) : ℝ) ≤ 2) →
      ∀ x : Fin 6 → ℝ, (tBox root).mem x → (tBox root).mem (permAct p x) → Goal (permAct p x) → Goal
        x := by
    intro p hp hlm_p hpin_p x _ hpx hGp
    by_cases hpres : ∀ k ∈ S, p k ∈ S
    · rcases hGp with ⟨k, hkS, hle⟩ | hF | ⟨k, hkS, hD⟩ | hrad
      · exact Or.inl ⟨p k, hpres k hkS, hle⟩
      · exact Or.inr (Or.inl (by rwa [restGamma4F_perm_V4 cfg p hp x] at hF))
      · exact Or.inr (Or.inr (Or.inl ⟨p k, hpres k hkS, by rwa [restDerivTarget_perm_V4_all k cfg p
        hp hlm_p x] at hD⟩))
      · exact Or.inr (Or.inr (Or.inr (by rwa [(v4_perm_invariants p hp x).2.1] at hrad)))
    · push Not at hpres; obtain ⟨k, hkS, hpk_not⟩ := hpres
      have hp_invol : ∀ i : Fin 6, p (p i) = i := fun i => by rcases hp with rfl | rfl | rfl <;>
        fin_cases i <;> rfl
      have hpx_pk := (hpx (p k)).2
      rw [show permAct p x (p k) = x k by unfold permAct; rw [hp_invol k]] at hpx_pk
      exact Or.inl ⟨k, hkS, le_trans hpx_pk (hpin_p k hkS hpk_not)⟩
  have hsymOn : SymInvariantOn symGrp (tBox root).mem Goal := by
    cases symGrp with
    | id => trivial
    | z2_12_45 =>
      have h := hpin cOxIdx1 (Or.inl ⟨rfl, rfl⟩)
      exact hsym_p cOxIdx1 (Or.inl rfl) h.1 h.2
    | z2_14_25 =>
      have h := hpin cOxIdx2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact hsym_p cOxIdx2 (Or.inr (Or.inl rfl)) h.1 h.2
    | z2_15_24 =>
      have h := hpin cOxIdx3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      exact hsym_p cOxIdx3 (Or.inr (Or.inr rfl)) h.1 h.2
    | v4 =>
      have h1 := hpin cOxIdx1 (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
      have h2 := hpin cOxIdx2 (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)))
      have h3 := hpin cOxIdx3 (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩)))
      exact ⟨hsym_p cOxIdx1 (Or.inl rfl) h1.1 h1.2, hsym_p cOxIdx2 (Or.inr (Or.inl rfl)) h2.1 h2.2,
             hsym_p cOxIdx3 (Or.inr (Or.inr rfl)) h3.1 h3.2⟩
  have hmain := restSpec_tree_sound_goal_analytic specs [.rad2Gt2] [] symGrp root tree Goal hchk
    (fun _ => restBoxDom_of_rat h0l hlo) (tBox_pos_of_ge2 hlo) (tBox_del_of_wide8001 h0l h0h hlo
      hhi)
    (fun s hs => by
      have := hlm_root s hs
      cases s with
      | gamma4 _ => exact this
      | deriv _ _ => trivial
      | _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h)
    (fun x _ htg => by
      rcases htg with ⟨F, hFmem, hFpos⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, hp, _⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hFmem
        rcases hspecs_ok s hs with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨k, hkS, hFpos⟩))
        · exact Or.inr (Or.inl hFpos)
      · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr (Or.inr (Or.inr hcgp))
      · cases hp)
    hsymOn (fun _ _ _ _ hc => by cases hc)
  intro x hx hdom hgt
  rcases hmain x hx (fun _ => hdom) with ⟨k, hkS, hle⟩ | hrest
  · exact absurd (hgt k hkS) (not_lt.mpr hle)
  · exact hrest

private theorem cube3_dom_pt_c {ax1 ax2 ax3 : Fin 6} {base : Fin 6 → ℝ}
    (hdom_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤
      x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) → RestCornerDom x)
    {x : Fin 6 → ℝ} (hfix : ∀ i, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i)
    (h1l : 2 ≤ x ax1) (h1h : x ax1 ≤ 2 * hminus) (h2l : 2 ≤ x ax2) (h2h : x ax2 ≤ 2 * hminus)
    (h3l : 2 ≤ x ax3) (h3h : x ax3 ≤ 2 * hminus) : RestCornerDom x :=
  hdom_all x fun i => by
    by_cases h1 : i = ax1; · subst h1; simp [h1l, h1h]
    by_cases h2 : i = ax2; · subst h2; simp [h2l, h2h]
    by_cases h3 : i = ax3; · subst h3; simp [h3l, h3h]
    simp [h1, h2, h3, hfix i h1 h2 h3]

private theorem v4_dom_perm_c {p : Fin 6 → Fin 6} (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    {x : Fin 6 → ℝ} (hd : RestCornerDom x) : RestCornerDom (permAct p x) := by
  have hinv := restCornerDom_symInv_all .v4
  have hx_eq : x = permAct p (permAct p x) := by funext i; rcases hp with rfl | rfl | rfl <;>
    fin_cases i <;> rfl
  rcases hp with rfl | rfl | rfl
  · exact hinv.1 _ (by rwa [← hx_eq])
  · exact hinv.2.1 _ (by rwa [← hx_eq])
  · exact hinv.2.2 _ (by rwa [← hx_eq])

private theorem close_cube3_id_band_analytic (cfg : RestFormulaCfg) (ax1 ax2 ax3 : Fin 6)
    (h12 : ax1 ≠ ax2) (h13 : ax1 ≠ ax3) (h23 : ax2 ≠ ax3)
    (hlm123 : cfg.lmMask ax1 = true ∧ cfg.lmMask ax2 = true ∧ cfg.lmMask ax3 = true)
    (base : Fin 6 → ℝ)
    (hdom_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤
      x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) → RestCornerDom x)
    (hlm_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤
      x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) →
      ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (b000 : CBox6) (t000 : RestTree)
    (ok000 : checkRestTreeAnalytic56 [.gamma4 cfg] [.rad2Gt2] [] .id b000 t000 = true)
    (hb000 : BoxOK b000) (hlm000 : BoxLmOK cfg b000)
    (hsub000 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → x ax1 =
      2 → x ax2 = 2 → x ax3 = 2 → (tBox b000).mem x)
    (s100 : List RestDagSpec) (b100 : CBox6) (t100 : RestTree)
    (ok100 : checkRestTreeAnalytic56 (s100.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b100 t100 =
      true)
    (hs100 : ∀ s ∈ s100, (∃ k ∈ ({ax1} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb100 : BoxOK b100) (hlm100 : BoxLmOK cfg b100)
    (hsub100 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → 2 ≤ x
      ax1 → x ax1 ≤ 2 * hminus → x ax2 = 2 → x ax3 = 2 → (tBox b100).mem x)
    (s010 : List RestDagSpec) (b010 : CBox6) (t010 : RestTree)
    (ok010 : checkRestTreeAnalytic56 (s010.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b010 t010 =
      true)
    (hs010 : ∀ s ∈ s010, (∃ k ∈ ({ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb010 : BoxOK b010) (hlm010 : BoxLmOK cfg b010)
    (hsub010 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → x ax1 =
      2 → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 → (tBox b010).mem x)
    (s001 : List RestDagSpec) (b001 : CBox6) (t001 : RestTree)
    (ok001 : checkRestTreeAnalytic56 (s001.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b001 t001 =
      true)
    (hs001 : ∀ s ∈ s001, (∃ k ∈ ({ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb001 : BoxOK b001) (hlm001 : BoxLmOK cfg b001)
    (hsub001 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → x ax1 =
      2 → x ax2 = 2 → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b001).mem x)
    (s110 : List RestDagSpec) (b110 : CBox6) (t110 : RestTree)
    (ok110 : checkRestTreeAnalytic56 (s110.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b110 t110 =
      true)
    (hs110 : ∀ s ∈ s110, (∃ k ∈ ({ax1, ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb110 : BoxOK b110) (hlm110 : BoxLmOK cfg b110)
    (hsub110 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → 2 ≤ x
      ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 → (tBox b110).mem x)
    (s101 : List RestDagSpec) (b101 : CBox6) (t101 : RestTree)
    (ok101 : checkRestTreeAnalytic56 (s101.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b101 t101 =
      true)
    (hs101 : ∀ s ∈ s101, (∃ k ∈ ({ax1, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb101 : BoxOK b101) (hlm101 : BoxLmOK cfg b101)
    (hsub101 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → 2 ≤ x
      ax1 → x ax1 ≤ 2 * hminus → x ax2 = 2 → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b101).mem x)
    (s011 : List RestDagSpec) (b011 : CBox6) (t011 : RestTree)
    (ok011 : checkRestTreeAnalytic56 (s011.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b011 t011 =
      true)
    (hs011 : ∀ s ∈ s011, (∃ k ∈ ({ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb011 : BoxOK b011) (hlm011 : BoxLmOK cfg b011)
    (hsub011 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → x ax1 =
      2 → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b011).mem x)
    (s111 : List RestDagSpec) (b111 : CBox6) (t111 : RestTree)
    (ok111 : checkRestTreeAnalytic56 (s111.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b111 t111 =
      true)
    (hs111 : ∀ s ∈ s111, (∃ k ∈ ({ax1, ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4
      cfg)
    (hb111 : BoxOK b111) (hlm111 : BoxLmOK cfg b111)
    (hsub111 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → 2 ≤ x
      ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus →
      (tBox b111).mem x) :
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus →
      2 ≤ x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have hev := fun (S : Finset (Fin 6)) (specs : List RestDagSpec) (b : CBox6) (t : RestTree)
      (hok : checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b t =
        true)
      (hs : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
      (hb : BoxOK b) (hlm : BoxLmOK cfg b) =>
    fermat_sym_rad2_face_eval_analytic cfg S .id specs b t hok
      (fun _ hp => by rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h)
      hs hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (fun s hsm => by
        rcases hs s hsm with ⟨_, _, rfl⟩ | rfl
        · trivial
        · exact hlm)
  have h1s := fun {a : Fin 6} {x : Fin 6 → ℝ} (r : 0 < restGamma4F cfg x ∨ (∃ k ∈ ({a} : Finset (Fin
    6)), 0 < restDerivTarget k cfg x) ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) =>
    r.imp id (Or.imp (fun ⟨_, hk, hD⟩ => by rw [Finset.mem_singleton.mp hk] at hD; exact hD) id)
  refine fermat_cube3_rad2 cfg ax1 ax2 ax3 h12 h13 h23 hlm123 base hdom_all hlm_all
    (fun x hfix h1 h2 h3 => eval_gamma4_sym_rad2_analytic cfg .id b000 t000 ok000 hb000 hlm000 x
      (hsub000 x hfix h1 h2 h3)
      (cube3_dom_pt_c hdom_all hfix (by linarith) (by linarith [two_le_two_hminus]) (by linarith)
        (by linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus])))
    (fun x hfix h1l h1h h2 h3 => h1s <| hev {ax1} s100 b100 t100 ok100 hs100 hb100 hlm100 x
      (hsub100 x hfix h1l.le h1h h2 h3) (cube3_dom_pt_c hdom_all hfix h1l.le h1h (by linarith) (by
        linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus]))
      (fun k hk => by simp only [Finset.mem_singleton] at hk; subst hk; exact h1l))
    (fun x hfix h1 h2l h2h h3 => h1s <| hev {ax2} s010 b010 t010 ok010 hs010 hb010 hlm010 x
      (hsub010 x hfix h1 h2l.le h2h h3) (cube3_dom_pt_c hdom_all hfix (by linarith) (by linarith
        [two_le_two_hminus]) h2l.le h2h (by linarith) (by linarith [two_le_two_hminus]))
      (fun k hk => by simp only [Finset.mem_singleton] at hk; subst hk; exact h2l))
    (fun x hfix h1 h2 h3l h3h => h1s <| hev {ax3} s001 b001 t001 ok001 hs001 hb001 hlm001 x
      (hsub001 x hfix h1 h2 h3l.le h3h) (cube3_dom_pt_c hdom_all hfix (by linarith) (by linarith
        [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus]) h3l.le h3h)
      (fun k hk => by simp only [Finset.mem_singleton] at hk; subst hk; exact h3l))
    (fun x hfix h1l h1h h2l h2h h3 => hev {ax1, ax2} s110 b110 t110 ok110 hs110 hb110 hlm110 x
      (hsub110 x hfix h1l.le h1h h2l.le h2h h3) (cube3_dom_pt_c hdom_all hfix h1l.le h1h h2l.le h2h
        (by linarith) (by linarith [two_le_two_hminus]))
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption))
    (fun x hfix h1l h1h h2 h3l h3h => hev {ax1, ax3} s101 b101 t101 ok101 hs101 hb101 hlm101 x
      (hsub101 x hfix h1l.le h1h h2 h3l.le h3h) (cube3_dom_pt_c hdom_all hfix h1l.le h1h (by
        linarith) (by linarith [two_le_two_hminus]) h3l.le h3h)
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption))
    (fun x hfix h1 h2l h2h h3l h3h => hev {ax2, ax3} s011 b011 t011 ok011 hs011 hb011 hlm011 x
      (hsub011 x hfix h1 h2l.le h2h h3l.le h3h) (cube3_dom_pt_c hdom_all hfix (by linarith) (by
        linarith [two_le_two_hminus]) h2l.le h2h h3l.le h3h)
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption))
    (fun x hfix h1l h1h h2l h2h h3l h3h => hev {ax1, ax2, ax3} s111 b111 t111 ok111 hs111 hb111
      hlm111 x
      (hsub111 x hfix h1l.le h1h h2l.le h2h h3l.le h3h) (cube3_dom_pt_c hdom_all hfix h1l.le h1h
        h2l.le h2h h3l.le h3h)
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> assumption))


/-- A band symmetry is one of the `V4` permutations and keeps the three axes apart from the rest. -/
private theorem close_cube3_z2_band_analytic_perm {sym : SymGroupKind} {p : Fin 6 → Fin 6}
    (hp_sym : (sym = .z2_12_45 ∧ p = cOxIdx1) ∨ (sym = .z2_14_25 ∧ p = cOxIdx2))
    {ax1 ax2 ax3 : Fin 6} (hp_ax : p ax1 = ax2 ∧ p ax2 = ax1 ∧ p ax3 = ax3) :
    (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) ∧
      ∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → p i ≠ ax1 ∧ p i ≠ ax2 ∧ p i ≠ ax3 := by
  have hp_v4 : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3 := by
    rcases hp_sym with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hp_invol : ∀ i : Fin 6, p (p i) = i := fun i => by rcases hp_sym with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    fin_cases i <;> rfl
  have hp_ne_ax : ∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → p i ≠ ax1 ∧ p i ≠ ax2 ∧ p i ≠ ax3 :=
    fun i h1 h2 h3 =>
    ⟨fun heq => h2 (by rw [← hp_invol i, heq, hp_ax.1]), fun heq => h1 (by rw [← hp_invol i, heq,
        hp_ax.2.1]),
     fun heq => h3 (by rw [← hp_invol i, heq, hp_ax.2.2])⟩
  exact ⟨hp_v4, hp_ne_ax⟩

/-- Evaluation of one checked tree on the face where the axes in `S` exceed `2`. -/
private theorem close_cube3_z2_band_analytic_eval (cfg : RestFormulaCfg)
    (sym : SymGroupKind) (p : Fin 6 → Fin 6)
    (hp_sym : (sym = .z2_12_45 ∧ p = cOxIdx1) ∨ (sym = .z2_14_25 ∧ p = cOxIdx2))
    (hlm_p : ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i)
    (S : Finset (Fin 6)) (specs : List RestDagSpec) (b : CBox6) (t : RestTree)
    (hok : checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b t = true)
    (hpinS : ∀ k ∈ S, p k ∉ S → (qrToQ (b.hi (p k)) : ℝ) ≤ 2)
    (hs : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb : BoxOK b) (hlm : BoxLmOK cfg b) :
    ∀ x : Fin 6 → ℝ, (tBox b).mem x → RestCornerDom x → (∀ k ∈ S, 2 < x k) →
      (0 < restGamma4F cfg x ∨
       (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
       yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) :=
  fermat_sym_rad2_face_eval_analytic cfg S sym specs b t hok
    (fun q hq => by
      have hqp : q = p := by
        rcases hp_sym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ <;> cases h1 <;> exact h2
      subst hqp; exact ⟨hlm_p, hpinS⟩)
    hs hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (fun s hsm => by
      rcases hs s hsm with ⟨_, _, rfl⟩ | rfl
      · trivial
      · exact hlm)

private theorem close_cube3_z2_band_analytic (cfg : RestFormulaCfg)
    (sym : SymGroupKind) (p : Fin 6 → Fin 6)
    (hp_sym : (sym = .z2_12_45 ∧ p = cOxIdx1) ∨ (sym = .z2_14_25 ∧ p = cOxIdx2))
    (ax1 ax2 ax3 : Fin 6)
    (h12 : ax1 ≠ ax2) (h13 : ax1 ≠ ax3) (h23 : ax2 ≠ ax3)
    (hp_ax : p ax1 = ax2 ∧ p ax2 = ax1 ∧ p ax3 = ax3)
    (hlm_p : ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i)
    (hlm123 : cfg.lmMask ax1 = true ∧ cfg.lmMask ax2 = true ∧ cfg.lmMask ax3 = true)
    (base : Fin 6 → ℝ)
    (hdom_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤
      x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) → RestCornerDom x)
    (hlm_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤
      x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) →
      ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (b000 : CBox6) (t000 : RestTree)
    (ok000 : checkRestTreeAnalytic56 [.gamma4 cfg] [.rad2Gt2] [] sym b000 t000 = true)
    (hb000 : BoxOK b000) (hlm000 : BoxLmOK cfg b000)
    (hsub000 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → x ax1 =
      2 → x ax2 = 2 → x ax3 = 2 → (tBox b000).mem x)
    (s010 : List RestDagSpec) (b010 : CBox6) (t010 : RestTree) (ok010 : checkRestTreeAnalytic56
      (s010.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b010 t010 = true) (hs010 : ∀ s ∈ s010, (∃
      k ∈ ({ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg) (hb010 : BoxOK b010)
      (hlm010 : BoxLmOK cfg b010) (hpin010 : (qrToQ (b010.hi ax1) : ℝ) ≤ 2) (hsub010 : ∀ x : Fin 6 →
      ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → (x i = base i ∨ x i = base (p i))) → x ax1 = 2
      → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 → (tBox b010).mem x) (s001 : List RestDagSpec)
      (b001 : CBox6) (t001 : RestTree) (ok001 : checkRestTreeAnalytic56 (s001.map
      RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b001 t001 = true) (hs001 : ∀ s ∈ s001, (∃ k ∈ ({ax3}
      : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg) (hb001 : BoxOK b001) (hlm001 : BoxLmOK
      cfg b001) (hsub001 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base
      i) → x ax1 = 2 → x ax2 = 2 → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b001).mem x) (s110 : List
      RestDagSpec) (b110 : CBox6) (t110 : RestTree) (ok110 : checkRestTreeAnalytic56 (s110.map
      RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b110 t110 = true) (hs110 : ∀ s ∈ s110, (∃ k ∈ ({ax1,
      ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg) (hb110 : BoxOK b110) (hlm110 :
      BoxLmOK cfg b110) (hsub110 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i
      = base i) → 2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 →
      (tBox b110).mem x) (s011 : List RestDagSpec) (b011 : CBox6) (t011 : RestTree) (ok011 :
      checkRestTreeAnalytic56 (s011.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b011 t011 = true)
      (hs011 : ∀ s ∈ s011, (∃ k ∈ ({ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4
      cfg) (hb011 : BoxOK b011) (hlm011 : BoxLmOK cfg b011) (hpin011 : (qrToQ (b011.hi ax1) : ℝ) ≤
      2) (hsub011 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → (x i = base i ∨ x i
      = base (p i))) → x ax1 = 2 → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus →
      (tBox b011).mem x) (s111 : List RestDagSpec) (b111 : CBox6) (t111 : RestTree) (ok111 :
      checkRestTreeAnalytic56 (s111.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b111 t111 = true)
      (hs111 : ∀ s ∈ s111, (∃ k ∈ ({ax1, ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s =
      .gamma4 cfg) (hb111 : BoxOK b111) (hlm111 : BoxLmOK cfg b111) (hsub111 : ∀ x : Fin 6 → ℝ, (∀ i
      : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → 2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x
      ax2 → x ax2 ≤ 2 * hminus → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b111).mem x) :
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus →
      2 ≤ x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  obtain ⟨hp_v4, hp_ne_ax⟩ := close_cube3_z2_band_analytic_perm hp_sym hp_ax
  have hev := close_cube3_z2_band_analytic_eval cfg sym p hp_sym hlm_p
  have h1s := fun {a : Fin 6} {x : Fin 6 → ℝ} (r : 0 < restGamma4F cfg x ∨ (∃ k ∈ ({a} : Finset (Fin
    6)), 0 < restDerivTarget k cfg x) ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) =>
    r.imp id (Or.imp (fun ⟨_, hk, hD⟩ => by rw [Finset.mem_singleton.mp hk] at hD; exact hD) id)
  refine fermat_cube3_rad2 cfg ax1 ax2 ax3 h12 h13 h23 hlm123 base hdom_all hlm_all
    (fun x hfix h1 h2 h3 => eval_gamma4_sym_rad2_analytic cfg sym b000 t000 ok000 hb000 hlm000 x
      (hsub000 x hfix h1 h2 h3)
      (cube3_dom_pt_c hdom_all hfix (by linarith) (by linarith [two_le_two_hminus]) (by linarith)
        (by linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus])))
    (fun x hfix h1l h1h h2 h3 => by
      have hr := hev {ax2} s010 b010 t010 ok010 (fun k hk _ => by
          simp only [Finset.mem_singleton] at hk
          subst hk
          rwa [hp_ax.2.1]) hs010 hb010 hlm010
        (permAct p x)
        (hsub010 (permAct p x) (fun i hi1 hi2 hi3 => Or.inr (by
          have hn := hp_ne_ax i hi1 hi2 hi3
          exact hfix (p i) hn.1 hn.2.1 hn.2.2))
          (by unfold permAct; rw [hp_ax.1]; exact h2) (by unfold permAct; rw [hp_ax.2.1]; exact
            h1l.le)
          (by unfold permAct; rw [hp_ax.2.1]; exact h1h) (by unfold permAct; rw [hp_ax.2.2]; exact
            h3))
        (v4_dom_perm_c hp_v4 (cube3_dom_pt_c hdom_all hfix h1l.le h1h (by linarith) (by linarith
          [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus])))
        (fun k hk => by
          simp only [Finset.mem_singleton] at hk
          subst hk
          unfold permAct
          rw [hp_ax.2.1]
          exact h1l)
      rcases hr with hF | ⟨k, hk, hD⟩ | hR
      · rw [restGamma4F_perm_V4 cfg p hp_v4 x] at hF; exact Or.inl hF
      · simp only [Finset.mem_singleton] at hk
        subst k
        rw [restDerivTarget_perm_V4_all ax2 cfg p hp_v4 hlm_p x, hp_ax.2.1] at hD
        exact Or.inr (Or.inl hD)
      · rw [(v4_perm_invariants p hp_v4 x).2.1] at hR; exact Or.inr (Or.inr hR))
    (fun x hfix h1 h2l h2h h3 => h1s <| hev {ax2} s010 b010 t010 ok010
      (fun k hk _ => by
        simp only [Finset.mem_singleton] at hk
        subst k
        rwa [hp_ax.2.1])
      hs010 hb010 hlm010 x
      (hsub010 x (fun i hi1 hi2 hi3 => Or.inl (hfix i hi1 hi2 hi3)) h1 h2l.le h2h h3)
      (cube3_dom_pt_c hdom_all hfix (by linarith) (by linarith [two_le_two_hminus]) h2l.le h2h (by
        linarith) (by linarith [two_le_two_hminus]))
      (fun k hk => by simp only [Finset.mem_singleton] at hk; subst hk; exact h2l))
    (fun x hfix h1 h2 h3l h3h => h1s <| hev {ax3} s001 b001 t001 ok001
      (fun k hk hnk => by
        simp only [Finset.mem_singleton] at hk
        subst k
        rw [hp_ax.2.2] at hnk
        exact absurd (by simp) hnk)
      hs001 hb001 hlm001 x
      (hsub001 x hfix h1 h2 h3l.le h3h)
      (cube3_dom_pt_c hdom_all hfix (by linarith) (by linarith [two_le_two_hminus]) (by linarith)
        (by linarith [two_le_two_hminus]) h3l.le h3h)
      (fun k hk => by simp only [Finset.mem_singleton] at hk; subst hk; exact h3l))
    (fun x hfix h1l h1h h2l h2h h3 => hev {ax1, ax2} s110 b110 t110 ok110
      (fun k hk hnk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · rw [hp_ax.1] at hnk
          exact absurd (by simp) hnk
        · rw [hp_ax.2.1] at hnk
          exact absurd (by simp) hnk)
      hs110 hb110 hlm110 x (hsub110 x hfix h1l.le h1h h2l.le h2h h3)
      (cube3_dom_pt_c hdom_all hfix h1l.le h1h h2l.le h2h (by linarith) (by linarith
        [two_le_two_hminus]))
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption))
    (fun x hfix h1l h1h h2 h3l h3h => by
      have hr := hev {ax2, ax3} s011 b011 t011 ok011
        (fun k hk hnk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · rwa [hp_ax.2.1]
          · rw [hp_ax.2.2] at hnk
            exact absurd (by simp) hnk)
        hs011 hb011 hlm011 (permAct p x)
        (hsub011 (permAct p x) (fun i hi1 hi2 hi3 => Or.inr (by
          have hn := hp_ne_ax i hi1 hi2 hi3
          exact hfix (p i) hn.1 hn.2.1 hn.2.2))
          (by unfold permAct; rw [hp_ax.1]; exact h2) (by unfold permAct; rw [hp_ax.2.1]; exact
            h1l.le)
          (by unfold permAct; rw [hp_ax.2.1]; exact h1h) (by unfold permAct; rw [hp_ax.2.2]; exact
            h3l.le)
          (by unfold permAct; rw [hp_ax.2.2]; exact h3h))
        (v4_dom_perm_c hp_v4 (cube3_dom_pt_c hdom_all hfix h1l.le h1h (by linarith) (by linarith
          [two_le_two_hminus]) h3l.le h3h))
        (fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · unfold permAct
            rw [hp_ax.2.1]
            exact h1l
          · unfold permAct
            rw [hp_ax.2.2]
            exact h3l)
      rcases hr with hF | ⟨k, hk, hD⟩ | hR
      · rw [restGamma4F_perm_V4 cfg p hp_v4 x] at hF; exact Or.inl hF
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with hk | hk
        · rw [hk] at hD; rw [restDerivTarget_perm_V4_all ax2 cfg p hp_v4 hlm_p x, hp_ax.2.1] at hD;
          exact Or.inr (Or.inl ⟨ax1, by simp, hD⟩)
        · rw [hk] at hD; rw [restDerivTarget_perm_V4_all ax3 cfg p hp_v4 hlm_p x, hp_ax.2.2] at hD;
          exact Or.inr (Or.inl ⟨ax3, by simp, hD⟩)
      · rw [(v4_perm_invariants p hp_v4 x).2.1] at hR; exact Or.inr (Or.inr hR))
    (fun x hfix h1 h2l h2h h3l h3h => hev {ax2, ax3} s011 b011 t011 ok011
      (fun k hk hnk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · rwa [hp_ax.2.1]
        · rw [hp_ax.2.2] at hnk
          exact absurd (by simp) hnk)
      hs011 hb011 hlm011 x (hsub011 x (fun i hi1 hi2 hi3 => Or.inl (hfix i hi1 hi2 hi3)) h1 h2l.le
        h2h h3l.le h3h)
      (cube3_dom_pt_c hdom_all hfix (by linarith) (by linarith [two_le_two_hminus]) h2l.le h2h
        h3l.le h3h)
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption))
    (fun x hfix h1l h1h h2l h2h h3l h3h => hev {ax1, ax2, ax3} s111 b111 t111 ok111
      (fun k hk hnk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · rw [hp_ax.1] at hnk
          exact absurd (by simp) hnk
        · rw [hp_ax.2.1] at hnk
          exact absurd (by simp) hnk
        · rw [hp_ax.2.2] at hnk
          exact absurd (by simp) hnk)
      hs111 hb111 hlm111 x (hsub111 x hfix h1l.le h1h h2l.le h2h h3l.le h3h)
      (cube3_dom_pt_c hdom_all hfix h1l.le h1h h2l.le h2h h3l.le h3h)
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> assumption))


private theorem close_partC_z2 (cfg : RestFormulaCfg) (sym : SymGroupKind) (p : Fin 6 → Fin 6)
    (hp_sym : (sym = .z2_12_45 ∧ p = cOxIdx1) ∨ (sym = .z2_14_25 ∧ p = cOxIdx2))
    (ax1 ax2 ax3 : Fin 6) (h12 : ax1 ≠ ax2) (h13 : ax1 ≠ ax3) (h23 : ax2 ≠ ax3)
    (hp_ax : p ax1 = ax2 ∧ p ax2 = ax1 ∧ p ax3 = ax3)
    (bk : Fin 6 → BandKind) (hbk0 : bk 0 = .hm2_2h0 ∨ bk 0 = .h02_hp2)
    (hbk_ax : bk ax1 = .two_2hm ∧ bk ax2 = .two_2hm ∧ bk ax3 = .two_2hm)
    (hbk_p : ∀ i : Fin 6, bk (p i) = bk i)
    (hcfg : cfg.lmMask = fun i => bandLm (bk i))
    (base : Fin 6 → ℝ) (hbase : ∀ i : Fin 6, bandLo (bk i) ≤ base i ∧ base i ≤ bandHi (bk i))
    (b000 : CBox6) (t000 : RestTree)
    (ok000 : checkRestTreeAnalytic56 [.gamma4 cfg] [.rad2Gt2] [] sym b000 t000 = true)
    (hc000 : checkFaceBox cfg.lmMask bk (fun i => i == ax1 || i == ax2 || i == ax3) (fun _ => false)
      none b000 = true)
    (s010 : List RestDagSpec) (b010 : CBox6) (t010 : RestTree)
    (ok010 : checkRestTreeAnalytic56 (s010.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b010 t010 =
      true)
    (hs010 : ∀ s ∈ s010, (∃ k ∈ ({ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hc010 : checkFaceBox cfg.lmMask bk (fun i => i == ax1 || i == ax3) (fun i => i == ax2) (some
      ax1) b010 = true)
    (s001 : List RestDagSpec) (b001 : CBox6) (t001 : RestTree)
    (ok001 : checkRestTreeAnalytic56 (s001.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b001 t001 =
      true)
    (hs001 : ∀ s ∈ s001, (∃ k ∈ ({ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hc001 : checkFaceBox cfg.lmMask bk (fun i => i == ax1 || i == ax2) (fun i => i == ax3) none
      b001 = true)
    (s110 : List RestDagSpec) (b110 : CBox6) (t110 : RestTree)
    (ok110 : checkRestTreeAnalytic56 (s110.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b110 t110 =
      true)
    (hs110 : ∀ s ∈ s110, (∃ k ∈ ({ax1, ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hc110 : checkFaceBox cfg.lmMask bk (fun i => i == ax3) (fun i => i == ax1 || i == ax2) none
      b110 = true)
    (s011 : List RestDagSpec) (b011 : CBox6) (t011 : RestTree)
    (ok011 : checkRestTreeAnalytic56 (s011.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b011 t011 =
      true)
    (hs011 : ∀ s ∈ s011, (∃ k ∈ ({ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hc011 : checkFaceBox cfg.lmMask bk (fun i => i == ax1) (fun i => i == ax2 || i == ax3) (some
      ax1) b011 = true)
    (s111 : List RestDagSpec) (b111 : CBox6) (t111 : RestTree)
    (ok111 : checkRestTreeAnalytic56 (s111.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b111 t111 =
      true)
    (hs111 : ∀ s ∈ s111, (∃ k ∈ ({ax1, ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4
      cfg)
    (hc111 : checkFaceBox cfg.lmMask bk (fun _ => false) (fun i => i == ax1 || i == ax2 || i == ax3)
      none b111 = true) :
    0 < restGamma4F cfg base ∨ yOfX rad2X (base 0) (base 1) (base 2) (base 3) (base 4) (base 5) > 2
      := by
  have hmem : ∀ {x : Fin 6 → ℝ} {pin free : Fin 6 → Bool} {pa : Option (Fin 6)} {b : CBox6},
      checkFaceBox cfg.lmMask bk pin free pa b = true →
      (∀ i, if pin i then x i = 2 else if free i then 2 ≤ x i ∧ x i ≤ 2 * hminus
        else bandLo (bk i) ≤ x i ∧ x i ≤ bandHi (bk i)) → (tBox b).mem x :=
    fun hc hx => checkFaceBox_mem hc hx
  have hcube_bnd : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base
    i) ≤ x i ∧
      x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) →
      ∀ i : Fin 6, bandLo (bk i) ≤ x i ∧ x i ≤ bandHi (bk i) := fun x hx i => by
    have hi := hx i
    by_cases hc : i = ax1 ∨ i = ax2 ∨ i = ax3
    · simp only [hc, ↓reduceIte] at hi
      rcases hc with rfl | rfl | rfl <;> [rw [hbk_ax.1]; rw [hbk_ax.2.1]; rw [hbk_ax.2.2]] <;> exact
        hi
    · simp only [hc, ↓reduceIte] at hi; rw [le_antisymm hi.2 hi.1]; exact hbase i
  have hres := close_cube3_z2_band_analytic cfg sym p hp_sym ax1 ax2 ax3 h12 h13 h23 hp_ax
    (fun i => by simp only [hcfg, hbk_p]) (by
      rw [hcfg]
      dsimp only
      rw [hbk_ax.1, hbk_ax.2.1, hbk_ax.2.2]
      exact ⟨rfl, rfl, rfl⟩) base
    (fun x hx => restCornerDom_of_bounds
      (by
        have hb0 := hcube_bnd x hx 0
        rcases hbk0 with h | h <;> rw [h] at hb0 <;> simp only [bandLo] at hb0
        · linarith [nb17_two_hminus_bounds.1]
        · linarith [two_h0_eq])
      (by
        have hb0 := hcube_bnd x hx 0
        rcases hbk0 with h | h <;> rw [h] at hb0 <;> simp only [bandHi] at hb0
        · linarith [two_h0_eq, two_hplus_eq]
        · linarith [two_hplus_eq])
      (fun i => let hb := hcube_bnd x hx i; (band_props (bk i) hb.1 hb.2).2.1))
    (fun x hx i => by simp only [hcfg]; exact (band_props (bk i) (hcube_bnd x hx i).1 (hcube_bnd x
      hx i).2).2.2)
    b000 t000 ok000 (checkFaceBox_ok hc000) (checkFaceBox_lm hc000)
    (fun x hfix h1 h2 h3 => hmem hc000 fun i => by
      by_cases h1e : i = ax1
      · subst h1e
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte,
          h1]
      by_cases h2e : i = ax2
      · subst h2e
        simp only [beq_self_eq_true, Bool.true_or, Bool.or_true,
          ↓reduceIte, h2]
      by_cases h3e : i = ax3
      · subst h3e
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte,
          h3]
      simp only [Bool.or_eq_true, beq_iff_eq, h1e, h2e, h3e, or_self, ↓reduceIte]; rw [hfix i h1e
        h2e h3e]; exact hbase i)
    s010 b010 t010 ok010 hs010 (checkFaceBox_ok hc010) (checkFaceBox_lm hc010) (checkFaceBox_pin
      hc010)
    (fun x hfix h1 h2l h2h h3 => hmem hc010 fun i => by
      by_cases h1e : i = ax1
      · subst h1e
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte,
          h1]
      by_cases h3e : i = ax3
      · subst h3e
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte,
          h3]
      by_cases h2e : i = ax2
      · subst h2e
        simp only [Bool.or_eq_true, beq_iff_eq, h1e, h3e,
          or_self, ↓reduceIte, beq_self_eq_true]
        exact ⟨h2l, h2h⟩
      simp only [Bool.or_eq_true, beq_iff_eq, h1e, h3e, h2e, or_self, ↓reduceIte]
      rcases hfix i h1e h2e h3e with h | h <;> rw [h]
      · exact hbase i
      · rw [← hbk_p i]
        exact hbase (p i))
    s001 b001 t001 ok001 hs001 (checkFaceBox_ok hc001) (checkFaceBox_lm hc001)
    (fun x hfix h1 h2 h3l h3h => hmem hc001 fun i => by
      by_cases h1e : i = ax1
      · subst h1e
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte,
          h1]
      by_cases h2e : i = ax2
      · subst h2e
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte,
          h2]
      by_cases h3e : i = ax3
      · subst h3e
        simp only [Bool.or_eq_true, beq_iff_eq, h1e, h2e,
          or_self, ↓reduceIte, beq_self_eq_true]
        exact ⟨h3l, h3h⟩
      simp only [Bool.or_eq_true, beq_iff_eq, h1e, h2e, h3e, or_self, ↓reduceIte]; rw [hfix i h1e
        h2e h3e]; exact hbase i)
    s110 b110 t110 ok110 hs110 (checkFaceBox_ok hc110) (checkFaceBox_lm hc110)
    (fun x hfix h1l h1h h2l h2h h3 => hmem hc110 fun i => by
      by_cases h3e : i = ax3
      · subst h3e
        simp only [beq_self_eq_true, ↓reduceIte, h3]
      by_cases h1e : i = ax1
      · subst h1e
        simp only [beq_iff_eq, h3e, ↓reduceIte, beq_self_eq_true,
          Bool.true_or]
        exact ⟨h1l, h1h⟩
      by_cases h2e : i = ax2
      · subst h2e
        simp only [beq_iff_eq, h3e, ↓reduceIte, beq_self_eq_true,
          Bool.or_true]
        exact ⟨h2l, h2h⟩
      simp only [Bool.or_eq_true, beq_iff_eq, h3e, h1e, h2e, or_self, ↓reduceIte]; rw [hfix i h1e
        h2e h3e]; exact hbase i)
    s011 b011 t011 ok011 hs011 (checkFaceBox_ok hc011) (checkFaceBox_lm hc011) (checkFaceBox_pin
      hc011)
    (fun x hfix h1 h2l h2h h3l h3h => hmem hc011 fun i => by
      by_cases h1e : i = ax1
      · subst h1e
        simp only [beq_self_eq_true, ↓reduceIte, h1]
      by_cases h2e : i = ax2
      · subst h2e
        simp only [beq_iff_eq, h1e, ↓reduceIte, beq_self_eq_true,
          Bool.true_or]
        exact ⟨h2l, h2h⟩
      by_cases h3e : i = ax3
      · subst h3e
        simp only [beq_iff_eq, h1e, ↓reduceIte, beq_self_eq_true,
          Bool.or_true]
        exact ⟨h3l, h3h⟩
      simp only [Bool.or_eq_true, beq_iff_eq, h1e, h2e, h3e, or_self, ↓reduceIte]
      rcases hfix i h1e h2e h3e with h | h <;> rw [h]
      · exact hbase i
      · rw [← hbk_p i]
        exact hbase (p i))
    s111 b111 t111 ok111 hs111 (checkFaceBox_ok hc111) (checkFaceBox_lm hc111)
    (fun x hfix h1l h1h h2l h2h h3l h3h => hmem hc111 fun i => by
      by_cases h1e : i = ax1
      · subst h1e
        simp only [Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Bool.true_or]
        exact ⟨h1l, h1h⟩
      by_cases h2e : i = ax2
      · subst h2e
        simp only [Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Bool.true_or, Bool.or_true]
        exact ⟨h2l, h2h⟩
      by_cases h3e : i = ax3
      · subst h3e
        simp only [Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Bool.or_true]
        exact ⟨h3l, h3h⟩
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, h1e, h2e, h3e,
        or_self]; rw [hfix i h1e h2e h3e]; exact hbase i)
    base (fun _ _ _ _ => rfl)
    (by have := (hbase ax1).1; rwa [hbk_ax.1] at this) (by have := (hbase ax1).2; rwa [hbk_ax.1] at
      this)
    (by have := (hbase ax2).1; rwa [hbk_ax.2.1] at this) (by have := (hbase ax2).2; rwa [hbk_ax.2.1]
      at this)
    (by have := (hbase ax3).1; rwa [hbk_ax.2.2] at this) (by have := (hbase ax3).2; rwa [hbk_ax.2.2]
      at this)
  exact hres

private theorem close_partC_id (cfg : RestFormulaCfg) (ax1 ax2 ax3 : Fin 6) (h12 : ax1 ≠ ax2)
    (h13 : ax1 ≠ ax3) (h23 : ax2 ≠ ax3) (bk : Fin 6 → BandKind)
    (hbk0 : bk 0 = .hm2_2h0 ∨ bk 0 = .h02_hp2)
    (hbk_ax : bk ax1 = .two_2hm ∧ bk ax2 = .two_2hm ∧ bk ax3 = .two_2hm)
    (hcfg : cfg.lmMask = fun i => bandLm (bk i)) (base : Fin 6 → ℝ)
    (hbase : ∀ i : Fin 6, bandLo (bk i) ≤ base i ∧ base i ≤ bandHi (bk i)) (b000 : CBox6)
    (t000 : RestTree)
    (ok000 : checkRestTreeAnalytic56 [.gamma4 cfg] [.rad2Gt2] [] .id b000 t000 = true) (hc000 :
    checkFaceBox cfg.lmMask bk (fun i => i == ax1 || i == ax2 || i == ax3) (fun _ => false) none
    b000 = true) (s100 : List RestDagSpec) (b100 : CBox6) (t100 : RestTree) (ok100 :
    checkRestTreeAnalytic56 (s100.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b100 t100 = true)
    (hs100 : ∀ s ∈ s100, (∃ k ∈ ({ax1} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hc100 : checkFaceBox cfg.lmMask bk (fun i => i == ax2 || i == ax3) (fun i => i == ax1) none
    b100 = true) (s010 : List RestDagSpec) (b010 : CBox6) (t010 : RestTree) (ok010 :
    checkRestTreeAnalytic56 (s010.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b010 t010 = true)
    (hs010 : ∀ s ∈ s010, (∃ k ∈ ({ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hc010 : checkFaceBox cfg.lmMask bk (fun i => i == ax1 || i == ax3) (fun i => i == ax2) none
    b010 = true) (s001 : List RestDagSpec) (b001 : CBox6) (t001 : RestTree) (ok001 :
    checkRestTreeAnalytic56 (s001.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b001 t001 = true)
    (hs001 : ∀ s ∈ s001, (∃ k ∈ ({ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hc001 : checkFaceBox cfg.lmMask bk (fun i => i == ax1 || i == ax2) (fun i => i == ax3) none
    b001 = true) (s110 : List RestDagSpec) (b110 : CBox6) (t110 : RestTree) (ok110 :
    checkRestTreeAnalytic56 (s110.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b110 t110 = true)
    (hs110 : ∀ s ∈ s110, (∃ k ∈ ({ax1, ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4
    cfg) (hc110 : checkFaceBox cfg.lmMask bk (fun i => i == ax3) (fun i => i == ax1 || i == ax2)
    none b110 = true) (s101 : List RestDagSpec) (b101 : CBox6) (t101 : RestTree) (ok101 :
    checkRestTreeAnalytic56 (s101.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b101 t101 = true)
    (hs101 : ∀ s ∈ s101, (∃ k ∈ ({ax1, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4
    cfg) (hc101 : checkFaceBox cfg.lmMask bk (fun i => i == ax2) (fun i => i == ax1 || i == ax3)
    none b101 = true) (s011 : List RestDagSpec) (b011 : CBox6) (t011 : RestTree) (ok011 :
    checkRestTreeAnalytic56 (s011.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b011 t011 = true)
    (hs011 : ∀ s ∈ s011, (∃ k ∈ ({ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4
    cfg) (hc011 : checkFaceBox cfg.lmMask bk (fun i => i == ax1) (fun i => i == ax2 || i == ax3)
    none b011 = true) (s111 : List RestDagSpec) (b111 : CBox6) (t111 : RestTree) (ok111 :
    checkRestTreeAnalytic56 (s111.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b111 t111 = true)
    (hs111 : ∀ s ∈ s111, (∃ k ∈ ({ax1, ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s =
    .gamma4 cfg) (hc111 : checkFaceBox cfg.lmMask bk (fun _ => false)
    (fun i => i == ax1 || i == ax2 || i == ax3) none b111 = true) : 0 < restGamma4F cfg base ∨
    yOfX rad2X (base 0) (base 1) (base 2) (base 3) (base 4) (base 5) > 2 := by
  have hmem : ∀ {x : Fin 6 → ℝ} {pin free : Fin 6 → Bool} {b : CBox6},
      checkFaceBox cfg.lmMask bk pin free none b = true →
      (∀ i, if pin i then x i = 2 else if free i then 2 ≤ x i ∧ x i ≤ 2 * hminus
        else bandLo (bk i) ≤ x i ∧ x i ≤ bandHi (bk i)) → (tBox b).mem x :=
    fun hc hx => checkFaceBox_mem hc hx
  have hcube_bnd : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base
    i) ≤ x i ∧ x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) →
      ∀ i : Fin 6, bandLo (bk i) ≤ x i ∧ x i ≤ bandHi (bk i) := fun x hx i => by
    have hi := hx i
    by_cases hc : i = ax1 ∨ i = ax2 ∨ i = ax3
    · simp only [hc, ↓reduceIte] at hi
      rcases hc with rfl | rfl | rfl <;> [rw [hbk_ax.1]; rw [hbk_ax.2.1]; rw [hbk_ax.2.2]] <;> exact
        hi
    · simp only [hc, ↓reduceIte] at hi; rw [le_antisymm hi.2 hi.1]; exact hbase i
  have hres := close_cube3_id_band_analytic cfg ax1 ax2 ax3 h12 h13 h23
    (by rw [hcfg]; dsimp only; rw [hbk_ax.1, hbk_ax.2.1, hbk_ax.2.2]; exact ⟨rfl, rfl, rfl⟩) base
    (fun x hx => restCornerDom_of_bounds (by
        have hb0 := hcube_bnd x hx 0
        rcases hbk0 with h | h <;> rw [h] at hb0 <;> simp only [bandLo] at hb0
        · linarith [nb17_two_hminus_bounds.1]
        · linarith [two_h0_eq])
      (by
        have hb0 := hcube_bnd x hx 0
        rcases hbk0 with h | h <;> rw [h] at hb0 <;> simp only [bandHi] at hb0
        · linarith [two_h0_eq, two_hplus_eq]
        · linarith [two_hplus_eq])
      (fun i => let hb := hcube_bnd x hx i; (band_props (bk i) hb.1 hb.2).2.1))
    (fun x hx i => by simp only [hcfg]; exact (band_props (bk i) (hcube_bnd x hx i).1 (hcube_bnd x
      hx i).2).2.2)
    b000 t000 ok000 (checkFaceBox_ok hc000) (checkFaceBox_lm hc000)
    (fun x hfix h1 h2 h3 => hmem hc000 fun i => by
      by_cases h1e : i = ax1
      · subst h1e
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, h1]
      by_cases h2e : i = ax2
      · subst h2e
        simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, h2]
      by_cases h3e : i = ax3
      · subst h3e
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, h3]
      simp only [Bool.or_eq_true, beq_iff_eq, h1e, h2e, h3e, or_self, ↓reduceIte]; rw [hfix i h1e
        h2e h3e]; exact hbase i)
    s100 b100 t100 ok100 hs100 (checkFaceBox_ok hc100) (checkFaceBox_lm hc100)
    (fun x hfix h1l h1h h2 h3 => hmem hc100 fun i => by
      by_cases h2e : i = ax2
      · subst h2e
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, h2]
      by_cases h3e : i = ax3
      · subst h3e
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, h3]
      by_cases h1e : i = ax1
      · subst h1e
        simp only [Bool.or_eq_true, beq_iff_eq, h2e, h3e, or_self, ↓reduceIte, beq_self_eq_true]
        exact ⟨h1l, h1h⟩
      simp only [Bool.or_eq_true, beq_iff_eq, h2e, h3e, h1e, or_self, ↓reduceIte]; rw [hfix i h1e
        h2e h3e]; exact hbase i)
    s010 b010 t010 ok010 hs010 (checkFaceBox_ok hc010) (checkFaceBox_lm hc010)
    (fun x hfix h1 h2l h2h h3 => hmem hc010 fun i => by
      by_cases h1e : i = ax1
      · subst h1e
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, h1]
      by_cases h3e : i = ax3
      · subst h3e
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, h3]
      by_cases h2e : i = ax2
      · subst h2e
        simp only [Bool.or_eq_true, beq_iff_eq, h1e, h3e, or_self, ↓reduceIte, beq_self_eq_true]
        exact ⟨h2l, h2h⟩
      simp only [Bool.or_eq_true, beq_iff_eq, h1e, h3e, h2e, or_self, ↓reduceIte]; rw [hfix i h1e
        h2e h3e]; exact hbase i)
    s001 b001 t001 ok001 hs001 (checkFaceBox_ok hc001) (checkFaceBox_lm hc001)
    (fun x hfix h1 h2 h3l h3h => hmem hc001 fun i => by
      by_cases h1e : i = ax1
      · subst h1e
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, h1]
      by_cases h2e : i = ax2
      · subst h2e
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, h2]
      by_cases h3e : i = ax3
      · subst h3e
        simp only [Bool.or_eq_true, beq_iff_eq, h1e, h2e, or_self, ↓reduceIte, beq_self_eq_true]
        exact ⟨h3l, h3h⟩
      simp only [Bool.or_eq_true, beq_iff_eq, h1e, h2e, h3e, or_self, ↓reduceIte]; rw [hfix i h1e
        h2e h3e]; exact hbase i)
    s110 b110 t110 ok110 hs110 (checkFaceBox_ok hc110) (checkFaceBox_lm hc110)
    (fun x hfix h1l h1h h2l h2h h3 => hmem hc110 fun i => by
      by_cases h3e : i = ax3
      · subst h3e
        simp only [beq_self_eq_true, ↓reduceIte, h3]
      by_cases h1e : i = ax1
      · subst h1e
        simp only [beq_iff_eq, h3e, ↓reduceIte, beq_self_eq_true, Bool.true_or]
        exact ⟨h1l, h1h⟩
      by_cases h2e : i = ax2
      · subst h2e
        simp only [beq_iff_eq, h3e, ↓reduceIte, beq_self_eq_true, Bool.or_true]
        exact ⟨h2l, h2h⟩
      simp only [Bool.or_eq_true, beq_iff_eq, h3e, h1e, h2e, or_self, ↓reduceIte]; rw [hfix i h1e
        h2e h3e]; exact hbase i)
    s101 b101 t101 ok101 hs101 (checkFaceBox_ok hc101) (checkFaceBox_lm hc101)
    (fun x hfix h1l h1h h2 h3l h3h => hmem hc101 fun i => by
      by_cases h2e : i = ax2
      · subst h2e
        simp only [beq_self_eq_true, ↓reduceIte, h2]
      by_cases h1e : i = ax1
      · subst h1e
        simp only [beq_iff_eq, h2e, ↓reduceIte, beq_self_eq_true, Bool.true_or]
        exact ⟨h1l, h1h⟩
      by_cases h3e : i = ax3
      · subst h3e
        simp only [beq_iff_eq, h2e, ↓reduceIte, beq_self_eq_true, Bool.or_true]
        exact ⟨h3l, h3h⟩
      simp only [Bool.or_eq_true, beq_iff_eq, h2e, h1e, h3e, or_self, ↓reduceIte]; rw [hfix i h1e
        h2e h3e]; exact hbase i)
    s011 b011 t011 ok011 hs011 (checkFaceBox_ok hc011) (checkFaceBox_lm hc011)
    (fun x hfix h1 h2l h2h h3l h3h => hmem hc011 fun i => by
      by_cases h1e : i = ax1
      · subst h1e
        simp only [beq_self_eq_true, ↓reduceIte, h1]
      by_cases h2e : i = ax2
      · subst h2e
        simp only [beq_iff_eq, h1e, ↓reduceIte, beq_self_eq_true, Bool.true_or]
        exact ⟨h2l, h2h⟩
      by_cases h3e : i = ax3
      · subst h3e
        simp only [beq_iff_eq, h1e, ↓reduceIte, beq_self_eq_true, Bool.or_true]
        exact ⟨h3l, h3h⟩
      simp only [Bool.or_eq_true, beq_iff_eq, h1e, h2e, h3e, or_self, ↓reduceIte]; rw [hfix i h1e
        h2e h3e]; exact hbase i)
    s111 b111 t111 ok111 hs111 (checkFaceBox_ok hc111) (checkFaceBox_lm hc111)
    (fun x hfix h1l h1h h2l h2h h3l h3h => hmem hc111 fun i => by
      by_cases h1e : i = ax1
      · subst h1e
        simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or]
        exact ⟨h1l, h1h⟩
      by_cases h2e : i = ax2
      · subst h2e
        simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or, Bool.or_true]
        exact ⟨h2l, h2h⟩
      by_cases h3e : i = ax3
      · subst h3e
        simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_true]
        exact ⟨h3l, h3h⟩
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, h1e, h2e, h3e]; rw
        [hfix i h1e h2e h3e]; exact hbase i)
    base (fun _ _ _ _ => rfl)
    (by have := (hbase ax1).1; rwa [hbk_ax.1] at this) (by have := (hbase ax1).2; rwa [hbk_ax.1] at
      this)
    (by have := (hbase ax2).1; rwa [hbk_ax.2.1] at this) (by have := (hbase ax2).2; rwa [hbk_ax.2.1]
      at this)
    (by have := (hbase ax3).1; rwa [hbk_ax.2.2] at this) (by have := (hbase ax3).2; rwa [hbk_ax.2.2]
      at this)
  exact hres

private theorem partC_0011_m1_0 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 * hminus ≤ y2) (h2h : y2 ≤ 2 * h0) (h3l : 2 * hminus ≤ y3) (h3h : y3 ≤ 2 * h0)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6)
      (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG true true true true true true
  let bk := vec6 BandKind.hm2_2h0 .hm2_2h0 .hm2_2h0 .two_2hm .two_2hm .two_2hm
  have hres := close_partC_z2 cfg .z2_12_45 cOxIdx1 (Or.inl ⟨rfl, rfl⟩) 4 5 3
    (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ bk
    (Or.inl rfl) ⟨rfl, rfl, rfl⟩ (fun i => by fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl) (vec6 y1 y2 y3 y4 y5 y6)
    (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩)
    Shards.nliRestGLFVCVK4.partCI4At0At0011M1At0P456FbaseBox
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At0P456FbaseTree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_0_p456_fbase_ok (by decide)
    [RestDagSpec.deriv 5 cfg, RestDagSpec.gamma4 cfg]
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At0P45F6Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At0P45F6Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_0_p45_f6_ok (hs_deriv_g4 (by decide) cfg) (by
      decide)
    [RestDagSpec.deriv 3 cfg, RestDagSpec.gamma4 cfg]
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At0P56F4Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At0P56F4Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_0_p56_f4_ok (hs_deriv_g4 (by decide) cfg) (by
      decide)
    [RestDagSpec.deriv 4 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At0P4F56Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At0P4F56Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_0_p4_f56_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg, RestDagSpec.deriv 5 cfg]
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At0P5F46Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At0P5F46Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_0_p5_f46_ok (hs_deriv2 (by decide) (by decide) cfg)
      (by decide)
    [RestDagSpec.deriv 3 cfg, RestDagSpec.deriv 4 cfg]
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At0PnoneF456Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At0PnoneF456Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_0_pnone_f456_ok (hs_deriv2 (by decide) (by decide)
      cfg) (by decide)
  rw [cfgG_eq] at hres; simpa [vec6] using hres

private theorem partC_0011_m1_1 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 * hminus ≤ y2) (h2h : y2 ≤ 2 * h0) (h3l : 2 * h0 ≤ y3) (h3h : y3 ≤ Real.sqrt 8)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6)
      (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG true true false true true true
  let bk := vec6 BandKind.hm2_2h0 .hm2_2h0 .h02_s8 .two_2hm .two_2hm .two_2hm
  have hres := close_partC_id cfg 3 4 5 (by decide) (by decide) (by decide) bk
    (Or.inl rfl) ⟨rfl, rfl, rfl⟩ (by funext i; fin_cases i <;> rfl) (vec6 y1 y2 y3 y4 y5 y6)
    (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩)
    Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P456FbaseBox
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P456FbaseTree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_1_p456_fbase_ok (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P56F4Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P56F4Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_1_p56_f4_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 4 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P46F5Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P46F5Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_1_p46_f5_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 5 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P45F6Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P45F6Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_1_p45_f6_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P6F45Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P6F45Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_1_p6_f45_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P5F46Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P5F46Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_1_p5_f46_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 4 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P4F56Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1P4F56Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_1_p4_f56_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1PnoneF456Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At1PnoneF456Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_1_pnone_f456_ok (hs_deriv1 (by decide) cfg) (by
      decide)
  rw [cfgG_eq] at hres; simpa [vec6] using hres

private theorem partC_0011_m1_2 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 * h0 ≤ y2) (h2h : y2 ≤ Real.sqrt 8) (h3l : 2 * h0 ≤ y3) (h3h : y3 ≤ Real.sqrt 8)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6)
      (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG true false false true true true
  let bk := vec6 BandKind.hm2_2h0 .h02_s8 .h02_s8 .two_2hm .two_2hm .two_2hm
  have hres := close_partC_z2 cfg .z2_12_45 cOxIdx1 (Or.inl ⟨rfl, rfl⟩) 4 5 3
    (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ bk
    (Or.inl rfl) ⟨rfl, rfl, rfl⟩ (fun i => by fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl) (vec6 y1 y2 y3 y4 y5 y6)
    (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩)
    Shards.nliRestGLFVCVK4.partCI4At0At0011M1At2P456FbaseBox
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At2P456FbaseTree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_2_p456_fbase_ok (by decide)
    [RestDagSpec.deriv 5 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At2P45F6Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At2P45F6Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_2_p45_f6_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At2P56F4Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At2P56F4Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_2_p56_f4_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 4 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At2P4F56Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At2P4F56Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_2_p4_f56_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 5 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At2P5F46Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At2P5F46Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_2_p5_f46_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 4 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M1At2PnoneF456Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M1At2PnoneF456Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m1_2_pnone_f456_ok (hs_deriv1 (by decide) cfg) (by
      decide)
  rw [cfgG_eq] at hres; simpa [vec6] using hres

private theorem partC_0011_m0_0 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * h0 ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 * hminus ≤ y2) (h2h : y2 ≤ 2 * h0) (h3l : 2 * hminus ≤ y3) (h3h : y3 ≤ 2 * h0)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6)
      (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG false true true true true true
  let bk := vec6 BandKind.h02_hp2 .hm2_2h0 .hm2_2h0 .two_2hm .two_2hm .two_2hm
  have hres := close_partC_z2 cfg .z2_12_45 cOxIdx1 (Or.inl ⟨rfl, rfl⟩) 4 5 3
    (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ bk
    (Or.inr rfl) ⟨rfl, rfl, rfl⟩ (fun i => by fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl) (vec6 y1 y2 y3 y4 y5 y6)
    (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩)
    Shards.nliRestGLFVCVK4.partCI4At0At0011M0At0P456FbaseBox
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At0P456FbaseTree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_0_p456_fbase_ok (by decide)
    [RestDagSpec.deriv 5 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M0At0P45F6Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At0P45F6Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_0_p45_f6_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M0At0P56F4Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At0P56F4Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_0_p56_f4_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 4 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M0At0P4F56Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At0P4F56Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_0_p4_f56_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M0At0P5F46Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At0P5F46Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_0_p5_f46_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M0At0PnoneF456Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At0PnoneF456Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_0_pnone_f456_ok (hs_deriv1 (by decide) cfg) (by
      decide)
  rw [cfgG_eq] at hres; simpa [vec6] using hres

private theorem partC_0011_m0_1 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * h0 ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 * hminus ≤ y2) (h2h : y2 ≤ 2 * h0) (h3l : 2 * h0 ≤ y3) (h3h : y3 ≤ Real.sqrt 8)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6)
      (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG false true false true true true
  let bk := vec6 BandKind.h02_hp2 .hm2_2h0 .h02_s8 .two_2hm .two_2hm .two_2hm
  have hres := close_partC_id cfg 3 4 5 (by decide) (by decide) (by decide) bk
    (Or.inr rfl) ⟨rfl, rfl, rfl⟩ (by funext i; fin_cases i <;> rfl) (vec6 y1 y2 y3 y4 y5 y6)
    (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩)
    Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P456FbaseBox
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P456FbaseTree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_1_p456_fbase_ok (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P56F4Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P56F4Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_1_p56_f4_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 4 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P46F5Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P46F5Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_1_p46_f5_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 5 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P45F6Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P45F6Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_1_p45_f6_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P6F45Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P6F45Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_1_p6_f45_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P5F46Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P5F46Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_1_p5_f46_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 4 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P4F56Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1P4F56Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_1_p4_f56_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 5 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1PnoneF456Box
      Shards.nliRestGLFVCVK4.partCI4At0At0011M0At1PnoneF456Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_1_pnone_f456_ok (hs_deriv1 (by decide) cfg) (by
      decide)
  rw [cfgG_eq] at hres; simpa [vec6] using hres

theorem partC_0011 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 * hminus ≤ y2) (h2h : y2 ≤ Real.sqrt 8) (h3l : 2 * hminus ≤ y3) (h3h : y3 ≤ Real.sqrt
      8)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6)
      (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  by_cases h1m : y1 ≤ 2 * h0
  · by_cases h2m : y2 ≤ 2 * h0
    · by_cases h3m : y3 ≤ 2 * h0
      · exact partC_0011_m1_0 y1 y2 y3 y4 y5 y6 h1l h1m h2l h2m h3l h3m h4l h4h h5l h5h h6l h6h
      · exact partC_0011_m1_1 y1 y2 y3 y4 y5 y6 h1l h1m h2l h2m
          (le_of_not_ge h3m) h3h h4l h4h h5l h5h h6l h6h
    · by_cases h3m : y3 ≤ 2 * h0
      · exact gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
          simpa [permAct, cOxIdx1, vec6] using partC_0011_m1_1 y1 y3 y2 y4 y6 y5 h1l h1m h3l h3m
            (le_of_not_ge h2m) h2h h4l h4h h6l h6h h5l h5h)
      · exact partC_0011_m1_2 y1 y2 y3 y4 y5 y6 h1l h1m (le_of_not_ge h2m) h2h (le_of_not_ge h3m)
          h3h h4l h4h h5l h5h h6l h6h
  · have h1g : 2 * h0 ≤ y1 := le_of_not_ge h1m
    by_cases h2m : y2 ≤ 2 * h0
    · by_cases h3m : y3 ≤ 2 * h0
      · exact partC_0011_m0_0 y1 y2 y3 y4 y5 y6 h1g h1h h2l h2m h3l h3m h4l h4h h5l h5h h6l h6h
      · exact partC_0011_m0_1 y1 y2 y3 y4 y5 y6 h1g h1h h2l h2m (le_of_not_ge h3m) h3h h4l h4h h5l
          h5h h6l h6h
    · by_cases h3m : y3 ≤ 2 * h0
      · exact gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
          simpa [permAct, cOxIdx1, vec6] using partC_0011_m0_1 y1 y3 y2 y4 y6 y5 h1g h1h h3l h3m
            (le_of_not_ge h2m) h2h h4l h4h h6l h6h h5l h5h)
      · right
        let bk := vec6 BandKind.h02_hp2 .h02_s8 .h02_s8 .two_2hm .two_2hm .two_2hm
        have hbox : checkFaceBox (fun i => bandLm (bk i)) bk (fun _ => false) (fun _ => false) none
            Shards.nliRestGLFVCVK4.partCI4At0At0011M0At2Box = true := by decide
        exact eval_partA_rad2
          Shards.nliRestGLFVCVK4.partCI4At0At0011M0At2Box
            Shards.nliRestGLFVCVK4.partCI4At0At0011M0At2Tree
          Shards.nliRestGLFVCVK4.partC_i4_0_0011_m0_2_ok
          (checkFaceBox_ok hbox) (vec6 y1 y2 y3 y4 y5 y6)
          (checkFaceBox_mem hbox fun i => by
            rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [Bool.false_eq_true, ↓reduceIte, bk, vec6, bandLo, bandHi]
            · exact ⟨h1g, h1h⟩
            · exact ⟨le_of_not_ge h2m, h2h⟩
            · exact ⟨le_of_not_ge h3m, h3h⟩
            · exact ⟨h4l, h4h⟩
            · exact ⟨h5l, h5h⟩
            · exact ⟨h6l, h6h⟩)
          (restCornerDom_of_bounds (by simp only [vec6]; linarith [two_h0_eq])
            (by simp only [vec6]; linarith [two_hplus_eq, h1h])
            (fun i => by
              rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6]
              · exact ⟨le_trans two_le_two_hminus (le_trans (le_of_lt two_hminus_lt_two_h0) h1g),
                le_trans h1h two_hplus_le_sqrt8⟩
              · exact ⟨le_trans two_le_two_hminus (le_trans (le_of_lt two_hminus_lt_two_h0)
                (le_of_not_ge h2m)), h2h⟩
              · exact ⟨le_trans two_le_two_hminus (le_trans (le_of_lt two_hminus_lt_two_h0)
                (le_of_not_ge h3m)), h3h⟩
              · exact ⟨h4l, le_trans h4h two_hminus_le_sqrt8⟩
              · exact ⟨h5l, le_trans h5h two_hminus_le_sqrt8⟩
              · exact ⟨h6l, le_trans h6h two_hminus_le_sqrt8⟩))

private theorem partC_0110_m1_0 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 * hminus ≤ y2) (h2h : y2 ≤ 2 * h0) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 * hminus ≤ y5) (h5h : y5 ≤ 2 * h0) (h6l : 2 ≤
      y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG true true true true true true
  let bk := vec6 BandKind.hm2_2h0 .hm2_2h0 .two_2hm .two_2hm .hm2_2h0 .two_2hm
  have hres := close_partC_z2 cfg .z2_14_25 cOxIdx2 (Or.inr ⟨rfl, rfl⟩) 2 5 3
    (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ bk
    (Or.inl rfl) ⟨rfl, rfl, rfl⟩ (fun i => by fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl) (vec6 y1 y2 y3 y4 y5 y6)
    (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩)
    Shards.nliRestGLFVCVK4.partCI4At0At0110M1At0P346FbaseBox
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At0P346FbaseTree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_0_p346_fbase_ok (by decide)
    [RestDagSpec.deriv 5 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M1At0P34F6Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At0P34F6Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_0_p34_f6_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M1At0P36F4Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At0P36F4Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_0_p36_f4_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 2 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M1At0P4F36Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At0P4F36Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_0_p4_f36_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M1At0P3F46Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At0P3F46Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_0_p3_f46_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg, RestDagSpec.deriv 2 cfg]
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At0PnoneF346Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At0PnoneF346Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_0_pnone_f346_ok (hs_deriv2 (by decide) (by decide)
      cfg) (by decide)
  rw [cfgG_eq] at hres; simpa [vec6] using hres

private theorem partC_0110_m1_1 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 * hminus ≤ y2) (h2h : y2 ≤ 2 * h0) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 * h0 ≤ y5) (h5h : y5 ≤ Real.sqrt 8) (h6l : 2 ≤
      y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG true true true true false true
  let bk := vec6 BandKind.hm2_2h0 .hm2_2h0 .two_2hm .two_2hm .h02_s8 .two_2hm
  have hres := close_partC_id cfg 2 3 5 (by decide) (by decide) (by decide) bk
    (Or.inl rfl) ⟨rfl, rfl, rfl⟩ (by funext i; fin_cases i <;> rfl) (vec6 y1 y2 y3 y4 y5 y6)
    (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩)
    Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P346FbaseBox
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P346FbaseTree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_1_p346_fbase_ok (by decide)
    [RestDagSpec.deriv 2 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P46F3Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P46F3Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_1_p46_f3_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P36F4Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P36F4Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_1_p36_f4_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 5 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P34F6Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P34F6Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_1_p34_f6_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 2 cfg, RestDagSpec.deriv 3 cfg]
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P6F34Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P6F34Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_1_p6_f34_ok (hs_deriv2 (by decide) (by decide) cfg)
      (by decide)
    [RestDagSpec.deriv 2 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P4F36Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P4F36Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_1_p4_f36_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg, RestDagSpec.deriv 5 cfg]
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P3F46Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1P3F46Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_1_p3_f46_ok (hs_deriv2 (by decide) (by decide) cfg)
      (by decide)
    [RestDagSpec.deriv 2 cfg, RestDagSpec.deriv 3 cfg]
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1PnoneF346Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At1PnoneF346Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_1_pnone_f346_ok (hs_deriv2 (by decide) (by decide)
      cfg) (by decide)
  rw [cfgG_eq] at hres; simpa [vec6] using hres

private theorem partC_0110_m1_2 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 * h0 ≤ y2) (h2h : y2 ≤ Real.sqrt 8) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 * h0 ≤ y5) (h5h : y5 ≤ Real.sqrt 8) (h6l : 2 ≤
      y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG true false true true false true
  let bk := vec6 BandKind.hm2_2h0 .h02_s8 .two_2hm .two_2hm .h02_s8 .two_2hm
  have hres := close_partC_z2 cfg .z2_14_25 cOxIdx2 (Or.inr ⟨rfl, rfl⟩) 2 5 3
    (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ bk
    (Or.inl rfl) ⟨rfl, rfl, rfl⟩ (fun i => by fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl) (vec6 y1 y2 y3 y4 y5 y6)
    (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩)
    Shards.nliRestGLFVCVK4.partCI4At0At0110M1At2P346FbaseBox
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At2P346FbaseTree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_2_p346_fbase_ok (by decide)
    [RestDagSpec.deriv 5 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M1At2P34F6Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At2P34F6Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_2_p34_f6_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M1At2P36F4Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At2P36F4Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_2_p36_f4_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 2 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M1At2P4F36Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At2P4F36Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_2_p4_f36_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg, RestDagSpec.deriv 5 cfg]
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At2P3F46Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At2P3F46Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_2_p3_f46_ok (hs_deriv2 (by decide) (by decide) cfg)
      (by decide)
    [RestDagSpec.deriv 2 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M1At2PnoneF346Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M1At2PnoneF346Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m1_2_pnone_f346_ok (hs_deriv1 (by decide) cfg) (by
      decide)
  rw [cfgG_eq] at hres; simpa [vec6] using hres

private theorem partC_0110_m0_0 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * h0 ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 * hminus ≤ y2) (h2h : y2 ≤ 2 * h0) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 * hminus ≤ y5) (h5h : y5 ≤ 2 * h0) (h6l : 2 ≤
      y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG false true true true true true
  let bk := vec6 BandKind.h02_hp2 .hm2_2h0 .two_2hm .two_2hm .hm2_2h0 .two_2hm
  have hres := close_partC_z2 cfg .z2_14_25 cOxIdx2 (Or.inr ⟨rfl, rfl⟩) 2 5 3
    (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ bk
    (Or.inr rfl) ⟨rfl, rfl, rfl⟩ (fun i => by fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl) (vec6 y1 y2 y3 y4 y5 y6)
    (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩)
    Shards.nliRestGLFVCVK4.partCI4At0At0110M0At0P346FbaseBox
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At0P346FbaseTree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_0_p346_fbase_ok (by decide)
    [RestDagSpec.deriv 5 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At0P34F6Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At0P34F6Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_0_p34_f6_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At0P36F4Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At0P36F4Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_0_p36_f4_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 2 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At0P4F36Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At0P4F36Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_0_p4_f36_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At0P3F46Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At0P3F46Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_0_p3_f46_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 2 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At0PnoneF346Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At0PnoneF346Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_0_pnone_f346_ok (hs_deriv1 (by decide) cfg) (by
      decide)
  rw [cfgG_eq] at hres; simpa [vec6] using hres

private theorem partC_0110_m0_1 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * h0 ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 * hminus ≤ y2) (h2h : y2 ≤ 2 * h0) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 * h0 ≤ y5) (h5h : y5 ≤ Real.sqrt 8) (h6l : 2 ≤
      y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG false true true true false true
  let bk := vec6 BandKind.h02_hp2 .hm2_2h0 .two_2hm .two_2hm .h02_s8 .two_2hm
  have hres := close_partC_id cfg 2 3 5 (by decide) (by decide) (by decide) bk
    (Or.inr rfl) ⟨rfl, rfl, rfl⟩ (by funext i; fin_cases i <;> rfl) (vec6 y1 y2 y3 y4 y5 y6)
    (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩)
    Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P346FbaseBox
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P346FbaseTree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_1_p346_fbase_ok (by decide)
    [RestDagSpec.deriv 2 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P46F3Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P46F3Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_1_p46_f3_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P36F4Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P36F4Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_1_p36_f4_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 5 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P34F6Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P34F6Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_1_p34_f6_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P6F34Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P6F34Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_1_p6_f34_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 2 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P4F36Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P4F36Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_1_p4_f36_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P3F46Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1P3F46Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_1_p3_f46_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1PnoneF346Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At1PnoneF346Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_1_pnone_f346_ok (hs_deriv1 (by decide) cfg) (by
      decide)
  rw [cfgG_eq] at hres; simpa [vec6] using hres

private theorem partC_0110_m0_2 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * h0 ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 * h0 ≤ y2) (h2h : y2 ≤ Real.sqrt 8) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 * h0 ≤ y5) (h5h : y5 ≤ Real.sqrt 8) (h6l : 2 ≤
      y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG false false true true false true
  let bk := vec6 BandKind.h02_hp2 .h02_s8 .two_2hm .two_2hm .h02_s8 .two_2hm
  have hres := close_partC_z2 cfg .z2_14_25 cOxIdx2 (Or.inr ⟨rfl, rfl⟩) 2 5 3
    (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ bk
    (Or.inr rfl) ⟨rfl, rfl, rfl⟩ (fun i => by fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl) (vec6 y1 y2 y3 y4 y5 y6)
    (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩)
    Shards.nliRestGLFVCVK4.partCI4At0At0110M0At2P346FbaseBox
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At2P346FbaseTree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_2_p346_fbase_ok (by decide)
    [RestDagSpec.deriv 5 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At2P34F6Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At2P34F6Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_2_p34_f6_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At2P36F4Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At2P36F4Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_2_p36_f4_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 2 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At2P4F36Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At2P4F36Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_2_p4_f36_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 3 cfg] Shards.nliRestGLFVCVK4.partCI4At0At0110M0At2P3F46Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At2P3F46Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_2_p3_f46_ok (hs_deriv1 (by decide) cfg) (by decide)
    [RestDagSpec.deriv 2 cfg, RestDagSpec.deriv 3 cfg]
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At2PnoneF346Box
      Shards.nliRestGLFVCVK4.partCI4At0At0110M0At2PnoneF346Tree
      Shards.nliRestGLFVCVK4.partC_i4_0_0110_m0_2_pnone_f346_ok (hs_deriv2 (by decide) (by decide)
      cfg) (by decide)
  rw [cfgG_eq] at hres; simpa [vec6] using hres

theorem partC_0110 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 * hminus ≤ y2) (h2h : y2 ≤ Real.sqrt 8) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 * hminus ≤ y5) (h5h : y5 ≤ Real.sqrt 8) (h6l : 2
      ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  by_cases h1m : y1 ≤ 2 * h0
  · by_cases h2m : y2 ≤ 2 * h0
    · by_cases h5m : y5 ≤ 2 * h0
      · exact partC_0110_m1_0 y1 y2 y3 y4 y5 y6 h1l h1m h2l h2m h3l h3h h4l h4h h5l h5m h6l h6h
      · exact partC_0110_m1_1 y1 y2 y3 y4 y5 y6 h1l h1m h2l h2m h3l h3h h4l h4h (le_of_not_ge h5m)
          h5h h6l h6h
    · by_cases h5m : y5 ≤ 2 * h0
      · exact gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
          simpa [permAct, cOxIdx2, vec6] using partC_0110_m1_1 y1 y5 y6 y4 y2 y3 h1l h1m h5l h5m h6l
            h6h h4l h4h (le_of_not_ge h2m) h2h h3l h3h)
      · exact partC_0110_m1_2 y1 y2 y3 y4 y5 y6 h1l h1m (le_of_not_ge h2m) h2h h3l h3h h4l h4h
          (le_of_not_ge h5m) h5h h6l h6h
  · have h1g : 2 * h0 ≤ y1 := le_of_not_ge h1m
    by_cases h2m : y2 ≤ 2 * h0
    · by_cases h5m : y5 ≤ 2 * h0
      · exact partC_0110_m0_0 y1 y2 y3 y4 y5 y6 h1g h1h h2l h2m h3l h3h h4l h4h h5l h5m h6l h6h
      · exact partC_0110_m0_1 y1 y2 y3 y4 y5 y6 h1g h1h h2l h2m h3l h3h h4l h4h (le_of_not_ge h5m)
          h5h h6l h6h
    · by_cases h5m : y5 ≤ 2 * h0
      · exact gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
          simpa [permAct, cOxIdx2, vec6] using partC_0110_m0_1 y1 y5 y6 y4 y2 y3 h1g h1h h5l h5m h6l
            h6h h4l h4h (le_of_not_ge h2m) h2h h3l h3h)
      · exact partC_0110_m0_2 y1 y2 y3 y4 y5 y6 h1g h1h (le_of_not_ge h2m) h2h h3l h3h h4l h4h
          (le_of_not_ge h5m) h5h h6l h6h


end Kepler.Nli.RestCompact.CloseW1BPartC
