/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0A1
public import LeanPool.Kepler.Nli.Masters.RM1RestQ6
public import LeanPool.Kepler.Nli.Masters.RM2RestHQB0
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.NliRestQITNPEA2134082733
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.NliRestBIXPCGW7274157868a

/-!
# Close W0A2

Kepler.Nli.RestCompact.CloseW0A2 — Unconditional True-Standard-Three Closure
of W0 Group A2 (`nliRestQITNPEA2134082733`, `nliRestBIXPCGW7274157868a`,
`nliRestFHBVYXZb`, `nliRestZTGIJCF4_0_1_0_0`).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW0A2

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0
open Kepler.Nli.RestCompact.CloseW0A1


/-! ## 0. Decidable Box & Sub-Box Checkers -/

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

private def checkBoxWide (b : CBox6) (hiN : Int) (hiD : Nat) : Bool :=
  ratLeQr 24635 10000 (b.lo 0) && qrLeRat (b.hi 0) 26508 10000 &&
  (List.finRange 6).all fun i => ratLeQr 2 1 (b.lo i) && qrLeRat (b.hi i) hiN hiD

private theorem checkBoxWide_sound {b : CBox6} {hiN : Int} {hiD : Nat} (hD : 0 < hiD)
    (h : checkBoxWide b hiN hiD = true) :
    (2.4635 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ) ∧ (qrToQ (b.hi 0) : ℝ) ≤ 2.6508 ∧
    (∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ)) ∧
    (∀ i : Fin 6, (qrToQ (b.hi i) : ℝ) ≤ (hiN : ℝ) / hiD) := by
  simp only [checkBoxWide, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨by have := ratLeQr_sound (by norm_num) h.1.1; norm_num at this; linarith,
         by have := qrLeRat_sound (by norm_num) h.1.2; norm_num at this; linarith,
         fun i => by
           have hbound := ratLeQr_sound (by norm_num) (h.2 i (List.mem_finRange i)).1
           norm_num at hbound
           linarith,
         fun i => qrLeRat_sound hD (h.2 i (List.mem_finRange i)).2⟩

private def checkBoxLm (lm : Fin 6 → Bool) (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => if lm i then qrLeRat (b.hi i) 63 25 else ratLeQr 63 25 (b.lo i)

private theorem checkBoxLm_sound {cfg : RestFormulaCfg} {b : CBox6} (h : checkBoxLm cfg.lmMask b =
  true) :
    ∀ x : Fin 6 → ℝ, (tBox b).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x
      i := fun x hx i => by
  simp only [checkBoxLm, List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  have hxi := hx i; simp only [tBox] at hxi
  cases hm : cfg.lmMask i <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · have h1 := ratLeQr_sound (by norm_num) hi; norm_num at h1; linarith [two_h0_rat]
  · have h1 := qrLeRat_sound (by norm_num) hi; norm_num at h1; linarith [two_h0_rat]

private def checkSubBox (b : CBox6) (loN : Fin 6 → Int) (loD : Fin 6 → Nat)
    (hiN : Fin 6 → Int) (hiD : Fin 6 → Nat) : Bool :=
  (List.finRange 6).all fun i => qrLeRat (b.lo i) (loN i) (loD i) && ratLeQr (hiN i) (hiD i) (b.hi
    i)

private theorem tBox_mem_of_check {b : CBox6} {loN hiN : Fin 6 → Int} {loD hiD : Fin 6 → Nat}
    (hD : ∀ i, 0 < loD i ∧ 0 < hiD i) (h : checkSubBox b loN loD hiN hiD = true)
    {x : Fin 6 → ℝ} (hx : ∀ i, (loN i : ℝ) / loD i ≤ x i ∧ x i ≤ (hiN i : ℝ) / hiD i) : (tBox b).mem
      x := by
  simp only [checkSubBox, List.all_eq_true, Bool.and_eq_true] at h
  intro i
  exact ⟨le_trans (qrLeRat_sound (hD i).1 (h i (List.mem_finRange i)).1) (hx i).1,
         le_trans (hx i).2 (ratLeQr_sound (hD i).2 (h i (List.mem_finRange i)).2)⟩

private theorem vec6_eq_of_pin {k : Fin 6} {a b y : Fin 6 → ℝ}
    (hy : ∀ i, a i ≤ y i ∧ y i ≤ b i) (hfix : ∀ i, i ≠ k → a i = b i) :
    y = Function.update a k (y k) := by
  funext i; by_cases hik : i = k
  · subst hik; simp
  · simp only [Function.update_of_ne hik]
    exact le_antisymm ((hy i).2.trans_eq (hfix i hik).symm) (hy i).1

/-! ## 6. `nliRestQITNPEA2134082733` -/

private noncomputable def cfg2134 (b0 b3 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 1⟩, vec6 b0 true true b3 true true, ⟨59741, 499999⟩, ⟨-218849, 999999⟩, false⟩

private theorem cfg2134_eq (b0 b3 : Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfg2134 b0 b3) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb - 0.213849 +
        0.119482 * dihY y1 y2 y3 y4 y5 y6 := by
  unfold restGamma4F cfg2134 betaBumpLb
  simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

private theorem qitnCornerDomain : ∀ a1 a2 a3 a4 a5 a6 : ℝ, 4927 / 2000 ≤ a1 → a1 ≤ 2 * hplus →
    2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
    4927 / 2000 ≤ a4 → a4 ≤ Real.sqrt 8 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
    RestCornerDom (vec6 a1 a2 a3 a4 a5 a6) := fun a1 a2 a3 a4 a5 a6 ha1l ha1h ha2l ha2h ha3l ha3h
      ha4l ha4h ha5l ha5h ha6l ha6h =>
  restCornerDom_of_bounds (by simp only [vec6]; linarith) (by simp only [vec6]; linarith
    [two_hplus_eq]) fun i => by
    fin_cases i <;> simp only [vec6] <;>
      first | exact ⟨by linarith, le_trans ha1h two_hplus_le_sqrt8⟩
            | exact ⟨by linarith, ha4h⟩
            | exact ⟨by assumption, le_trans (by assumption) two_hminus_le_sqrt8⟩

private theorem qitnLowerEdgeBand : ∀ a1 a2 a3 a5 a6 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * h0 →
    2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
    2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
    0 < restGamma4F (cfg2134 true true) (vec6 a1 a2 a3 (4927 / 2000) a5 a6) ∨
      yOfX rad2X a1 a2 a3 (4927 / 2000) a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestQITNPEA2134082733 in
  intro a1 a2 a3 a5 a6 ha1l ha1h ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h
  have ha1_r : (4927 / 2000 : ℝ) ≤ a1 := le_trans two_hminus_lo_rat ha1l
  have ha1_hp : a1 ≤ 2 * hplus := le_trans ha1h (le_of_lt two_h0_lt_two_hplus)
  have h4_s8 : (4927 / 2000 : ℝ) ≤ Real.sqrt 8 := by linarith
    [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]
  have hrun : ∀ (S : Finset (Fin 6)) (specs : List RestDagSpec) (box : CBox6) (tree : RestTree),
      checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .v4 box tree = true
        →
      (∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) →
      ((List.finRange 6).all fun i => if (i == 1 || i == 2 || i == 4 || i == 5) && !(i ∈ S) then
        qrLeRat (box.hi i) 2 1 else true) = true →
      (∀ s ∈ specs, (∃ k ∈ S, s = .deriv k (cfg2134 true true)) ∨ s = .gamma4 (cfg2134 true true))
        →
      checkBoxWide box 63 25 = true →
      checkSubBox box (vec6 4927 2 2 4927 2 2) (vec6 2000 1 1 2000 1 1)
        (vec6 63 (if (1 : Fin 6) ∈ S then 15397 else 2) (if (2 : Fin 6) ∈ S then 15397 else 2)
          4927
          (if (4 : Fin 6) ∈ S then 15397 else 2) (if (5 : Fin 6) ∈ S then 15397 else 2))
        (vec6 25 (if (1 : Fin 6) ∈ S then 6250 else 1) (if (2 : Fin 6) ∈ S then 6250 else 1) 2000
          (if (4 : Fin 6) ∈ S then 6250 else 1) (if (5 : Fin 6) ∈ S then 6250 else 1)) = true →
      ∀ (b2 b3 b5 b6 : ℝ),
      (if (1 : Fin 6) ∈ S then 2 < b2 ∧ b2 ≤ 2 * hminus else b2 = 2) →
      (if (2 : Fin 6) ∈ S then 2 < b3 ∧ b3 ≤ 2 * hminus else b3 = 2) →
      (if (4 : Fin 6) ∈ S then 2 < b5 ∧ b5 ≤ 2 * hminus else b5 = 2) →
      (if (5 : Fin 6) ∈ S then 2 < b6 ∧ b6 ≤ 2 * hminus else b6 = 2) →
      0 < restGamma4F (cfg2134 true true) (vec6 a1 b2 b3 (4927 / 2000) b5 b6) + 0 ∨
        (∃ k ∈ S, 0 < restDerivTarget k (cfg2134 true true) (vec6 a1 b2 b3 (4927 / 2000) b5 b6)) ∨
        (true = true ∧ yOfX rad2X a1 b2 b3 (4927 / 2000) b5 b6 > 2) := by
    intro S specs box tree hok hS hpinC hs hbw hsub b2 b3 b5 b6 hb2 hb3 hb5 hb6
    obtain ⟨h0l', h0h', hlo', hhi'⟩ := checkBoxWide_sound (by norm_num) hbw
    have hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (box.hi i) : ℝ) ≤ 2
      := fun i hi hni => by
      simp only [List.all_eq_true] at hpinC
      have hc := hpinC i (List.mem_finRange i)
      have hbw' : ((i == 1 || i == 2 || i == 4 || i == 5) && !decide (i ∈ S)) = true := by
        rcases hi with rfl | rfl | rfl | rfl <;> simp [hni]
      simp only [hbw', ↓reduceIte] at hc
      have hbound := qrLeRat_sound (by norm_num) hc
      norm_num at hbound
      linarith
    have hbd : ∀ {v : ℝ} {i : Fin 6}, (if i ∈ S then 2 < v ∧ v ≤ 2 * hminus else v = 2) →
        2 ≤ v ∧ v ≤ 2 * hminus ∧ ((2 : Int) : ℝ) / (1 : Nat) ≤ v ∧
        v ≤ ((if i ∈ S then (15397 : Int) else 2 : Int) : ℝ) / ((if i ∈ S then (6250 : Nat) else 1
          : Nat) : ℝ) := by
      intro v i hv; by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte] at hv ⊢
      · exact ⟨hv.1.le, hv.2, by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
      · subst hv; exact ⟨le_rfl, two_le_two_hminus, by norm_num, by norm_num⟩
    have h2 := hbd hb2; have h3 := hbd hb3; have h5 := hbd hb5; have h6 := hbd hb6
    have hmem : (tBox box).mem (vec6 a1 b2 b3 (4927 / 2000) b5 b6) :=
      tBox_mem_of_check (fun i => by
        fin_cases i <;> simp only [vec6] <;>
          first
          | split_ifs <;> norm_num
          | norm_num) hsub fun i => by
        fin_cases i <;> simp only [vec6]
        · exact ⟨by push_cast; linarith, by push_cast; linarith [two_h0_rat]⟩
        · exact ⟨h2.2.2.1, h2.2.2.2⟩
        · exact ⟨h3.2.2.1, h3.2.2.2⟩
        · norm_num
        · exact ⟨h5.2.2.1, h5.2.2.2⟩
        · exact ⟨h6.2.2.1, h6.2.2.2⟩
    have hev := fermat_v4_rad2_face_eval_a56 (cfg2134 true true) S specs box tree hok hS hpin
      ⟨rfl, rfl, rfl, rfl⟩ hs h0l' h0h' hlo' (fun i => le_trans (hhi' i) (by norm_num))
      (fun s hsm => by
        rcases hs s hsm with ⟨_, _, rfl⟩ | rfl
        · trivial
        · intro z hz i
          have hi : (cfg2134 true true).lmMask i = true := by fin_cases i <;> rfl
          simp only [hi, ↓reduceIte]
          exact le_trans (hz i).2 (le_trans (hhi' i) (by norm_num; linarith [two_h0_rat])))
      (vec6 a1 b2 b3 (4927 / 2000) b5 b6) hmem
      (qitnCornerDomain a1 b2 b3
        (4927 / 2000) b5 b6 ha1_r ha1_hp h2.1 h2.2.1 h3.1 h3.2.1 le_rfl h4_s8
        h5.1 h5.2.1 h6.1 h6.2.1)
      (fun k hk => by rcases hS k hk with rfl | rfl | rfl | rfl <;> simp only [vec6, hk,
        ↓reduceIte] at hb2 hb3 hb5 hb6 ⊢ <;> first | exact hb2.1 | exact hb3.1 | exact hb5.1 |
        exact hb6.1)
    rcases hev with ⟨_, hF⟩ | hD | hR
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl hD)
    · exact Or.inr (Or.inr ⟨rfl, hR⟩)
  have hbase : 0 < restGamma4F (cfg2134 true true) (vec6 a1 2 2 (4927 / 2000) 2 2) + 0 ∨
      (true = true ∧ yOfX rad2X a1 2 2 (4927 / 2000) 2 2 > 2) := by
    obtain ⟨h0l', h0h', hlo', hhi'⟩ := checkBoxWide_sound (by norm_num) (show checkBoxWide
      m1_y4lo_p2356_fbase_box 22627417 8000000 = true by decide)
    have hsym : SymInvariant .v4 (RestTreeGoal [restGamma4F (cfg2134 true true)] [.rad2Gt2] []) :=
      by
      have hp : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
          ∀ z, RestTreeGoal [restGamma4F (cfg2134 true true)] [.rad2Gt2] [] (permAct p z) →
            RestTreeGoal [restGamma4F (cfg2134 true true)] [.rad2Gt2] [] z := fun p hp z hz => by
        rcases hz with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
        · simp only [List.mem_singleton] at hF; subst hF
          exact Or.inl ⟨_, List.mem_singleton.mpr rfl, by rwa [restGamma4F_perm_V4 _ p hp z] at
            hFp⟩
        · simp only [List.mem_singleton] at hcg; subst hcg
          exact Or.inr (Or.inl ⟨.rad2Gt2, List.mem_singleton.mpr rfl, by
            dsimp only [cornerGuardProp] at hcgp ⊢
            rwa [(v4_perm_invariants p hp z).2.1] at hcgp⟩)
        · cases ho
      exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr (Or.inr
        rfl))⟩
    have hev := restGamma4_tree_sound_analytic (cfg2134 true true) [.rad2Gt2] [] .v4
      m1_y4lo_p2356_fbase_box m1_y4lo_p2356_fbase_tree m1_y4lo_p2356_fbase_ok
      (fun _ => restBoxDom_of_rat h0l' hlo') (tBox_pos_of_ge2 hlo') (tBox_del_of_wide8001 h0l'
        h0h' hlo' hhi')
      (checkBoxLm_sound (by decide)) hsym (vec6 a1 2 2 (4927 / 2000) 2 2)
      (tBox_mem_of_check (fun i => by fin_cases i <;> simp [vec6]) (show checkSubBox
        m1_y4lo_p2356_fbase_box
        (vec6 4927 2 2 4927 2 2) (vec6 2000 1 1 2000 1 1) (vec6 63 2 2 4927 2 2) (vec6 25 1 1 2000
          1 1) = true by decide)
        fun i => by fin_cases i <;> simp only [vec6] <;> exact ⟨by push_cast; linarith, by
          push_cast; linarith [two_h0_rat]⟩)
      (fun _ => qitnCornerDomain a1 2 2
        (4927 / 2000) 2 2 ha1_r ha1_hp le_rfl two_le_two_hminus le_rfl
        two_le_two_hminus le_rfl h4_s8 le_rfl two_le_two_hminus le_rfl two_le_two_hminus)
    rcases hev with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
    · simp only [List.mem_singleton] at hF; subst hF; exact Or.inl (by linarith)
    · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr ⟨rfl, hcgp⟩
    · cases ho
  have hcas := v4_fermat_cascade_4 (cfg2134 true true) true (fun _ _ => 0) a1 (4927 / 2000)
    (by linarith) (by linarith [two_h0_eq]) (by norm_num) h4_s8
    (by simpa only [cfg2134, vec6, ↓reduceIte] using ha1h)
    (by simp [cfg2134, vec6]; linarith [two_h0_eq])
    ⟨rfl, rfl, rfl, rfl⟩ hbase
    (fun b6 hb6l hb6h =>
      (hrun {5} [.deriv 5 (cfg2134 true true), .gamma4 (cfg2134 true true)] m1_y4lo_p235_f6_box
        m1_y4lo_p235_f6_tree m1_y4lo_p235_f6_ok
        (by decide) (by decide) (fun s hs => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact Or.inl ⟨5, by decide, rfl⟩
          · exact Or.inr rfl)
        (by decide) (by decide) 2 2 2 b6 (by simp) (by simp) (by simp) (by simpa using ⟨hb6l,
          hb6h⟩)).imp id
        (Or.imp (fun ⟨_, hk, hD⟩ => by
          simp only [Finset.mem_singleton] at hk
          subst hk
          exact hD) id))
    (fun b5 b6 hb5l hb5h hb6l hb6h =>
      hrun {4, 5} [.deriv 4 (cfg2134 true true)] m1_y4lo_p23_f56_box m1_y4lo_p23_f56_tree
        m1_y4lo_p23_f56_ok
        (by decide) (by decide) (fun s hs => by
          simp only [List.mem_singleton] at hs
          subst s
          exact Or.inl ⟨4, by decide, rfl⟩)
        (by decide) (by decide) 2 2 b5 b6 (by simp) (by simp) (by simpa using ⟨hb5l, hb5h⟩) (by
          simpa using ⟨hb6l, hb6h⟩))
    (fun b3 b6 hb3l hb3h hb6l hb6h =>
      hrun {2, 5} [.deriv 2 (cfg2134 true true), .gamma4 (cfg2134 true true)] m1_y4lo_p25_f36_box
        m1_y4lo_p25_f36_tree m1_y4lo_p25_f36_ok
        (by decide) (by decide) (fun s hs => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact Or.inl ⟨2, by decide, rfl⟩
          · exact Or.inr rfl)
        (by decide) (by decide) 2 b3 2 b6 (by simp) (by simpa using ⟨hb3l, hb3h⟩) (by simp) (by
          simpa using ⟨hb6l, hb6h⟩))
    (fun b3 b5 hb3l hb3h hb5l hb5h =>
      hrun {2, 4} [.deriv 2 (cfg2134 true true), .gamma4 (cfg2134 true true)] m1_y4lo_p26_f35_box
        m1_y4lo_p26_f35_tree m1_y4lo_p26_f35_ok
        (by decide) (by decide) (fun s hs => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact Or.inl ⟨2, by decide, rfl⟩
          · exact Or.inr rfl)
        (by decide) (by decide) 2 b3 b5 2 (by simp) (by simpa using ⟨hb3l, hb3h⟩) (by simpa using
          ⟨hb5l, hb5h⟩) (by simp))
    (fun b3 b5 b6 hb3l hb3h hb5l hb5h hb6l hb6h =>
      hrun {2, 4, 5} [.deriv 2 (cfg2134 true true), .deriv 4 (cfg2134 true true), .deriv 5
        (cfg2134 true true)]
        m1_y4lo_p2_f356_box m1_y4lo_p2_f356_tree m1_y4lo_p2_f356_ok
        (by decide) (by decide) (fun s hs => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl
          · exact Or.inl ⟨2, by decide, rfl⟩
          · exact Or.inl ⟨4, by decide, rfl⟩
          · exact Or.inl ⟨5, by decide, rfl⟩)
        (by decide) (by decide) 2 b3 b5 b6 (by simp) (by simpa using ⟨hb3l, hb3h⟩) (by simpa using
          ⟨hb5l, hb5h⟩) (by simpa using ⟨hb6l, hb6h⟩))
    (fun b2 b3 b5 b6 hb2l hb2h hb3l hb3h hb5l hb5h hb6l hb6h =>
      hrun {1, 2, 4, 5} [.deriv 1 (cfg2134 true true), .deriv 2 (cfg2134 true true)]
        m1_y4lo_pnone_f2356_box m1_y4lo_pnone_f2356_tree m1_y4lo_pnone_f2356_ok
        (by decide) (by decide) (fun s hs => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact Or.inl ⟨1, by decide, rfl⟩
          · exact Or.inl ⟨2, by decide, rfl⟩)
        (by decide) (by decide) b2 b3 b5 b6 (by simpa using ⟨hb2l, hb2h⟩) (by simpa using ⟨hb3l,
          hb3h⟩) (by simpa using ⟨hb5l, hb5h⟩) (by simpa using ⟨hb6l, hb6h⟩))
    a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h
  exact hcas.imp (fun hF => by simpa only [add_zero] using hF) And.right

theorem nliRestQITNPEA2134082733 : bank_QITNPEA2134082733 := by
  open Kepler.Nli.RestCompact.Shards.nliRestQITNPEA2134082733 in
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  -- Step 2: all y1 ∈ [2*hminus, 2*hplus] at y4 = 4927/2000 (pin y1 ↓ 2*h0 via m0_y4lo_d1)
  have hy4_lo : ∀ a1 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * hplus →
      gamma4fgcy a1 y2 y3 (4927 / 2000) y5 y6 lmfun / 2 + betaBumpLb - 0.213849 +
        0.119482 * dihY a1 y2 y3 (4927 / 2000) y5 y6 > 0 ∨
      yOfX rad2X a1 y2 y3 (4927 / 2000) y5 y6 > 2 := by
    intro a1 ha1l ha1h
    by_cases h1m : a1 ≤ 2 * h0
    · exact (qitnLowerEdgeBand a1 y2 y3
        y5 y6 ha1l h1m h2l h2h h3l h3h h5l h5h h6l h6h).imp (fun hF => by rwa
      [cfg2134_eq] at hF) id
    · have hvec0 : ∀ w, (∀ i, vec6 (2 * h0) y2 y3 (4927 / 2000) y5 y6 i ≤ w i ∧ w i ≤ vec6 (2 *
      hplus) y2 y3 (4927 / 2000) y5 y6 i) →
          w = vec6 (w 0) y2 y3 (4927 / 2000) y5 y6 := fun w hw => by
        rw [vec6_eq_of_pin (k := 0) hw (fun i hi => by fin_cases i <;> simp [vec6] at hi ⊢)]
        funext i; fin_cases i <;> rfl
      have hdom0 : ∀ w, (∀ i, vec6 (2 * h0) y2 y3 (4927 / 2000) y5 y6 i ≤ w i ∧ w i ≤ vec6 (2 *
        hplus) y2 y3 (4927 / 2000) y5 y6 i) → RestCornerDom w := fun w hw => by
        have hw0 := hw 0; simp only [vec6] at hw0; rw [hvec0 w hw]
        exact qitnCornerDomain (w 0) y2 y3 (4927 / 2000) y5 y6
          (by linarith [two_h0_eq]) hw0.2 h2l h2h h3l h3h le_rfl
          (by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]) h5l h5h h6l h6h
      obtain ⟨h0l', h0h', hlo', hhi'⟩ := checkBoxWide_sound (by norm_num) (show checkBoxWide
        m0_y4lo_d1_box 22627417 8000000 = true by decide)
      have hpin := pin_axis_down_left 0 (cfg2134 false true) (c_const := 0)
        (G := fun y => yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2)
        (a := vec6 (2 * h0) y2 y3 (4927 / 2000) y5 y6) (b := vec6 (2 * hplus) y2 y3 (4927 / 2000) y5
          y6)
        (fun y hy i => by linarith [((hdom0 y hy).2.2.1 i).1])
        (fun y hy => (hdom0 y hy).2.2.2)
        (fun y hy i => by have h1' := (hy i).1; have h2' := (hy i).2; fin_cases i <;> simp [cfg2134,
          vec6] at h1' h2' ⊢ <;> linarith [two_h0_eq, two_hminus_lt_two_h0])
        (fun _ _ hlt _ => by simpa [vec6] using hlt)
        (fun y z hzy hyb _ hGz => rad2Gt2_downward (hdom0 y fun i => ⟨le_trans (hzy i).1 (hzy i).2,
          hyb i⟩)
          (hdom0 z fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩) (fun i => (hzy i).2) hGz)
        (fun y hy hy0 => by
          rw [hvec0 y hy, hy0, add_zero, cfg2134_eq]
          exact (qitnLowerEdgeBand (2 * h0) y2 y3 y5 y6
            (le_of_lt two_hminus_lt_two_h0) le_rfl h2l h2h h3l h3h h5l h5h h6l h6h).imp
            (fun hF => by rwa [cfg2134_eq] at hF) id)
        (fun y hy _ => by
          have hy0 := hy 0; simp only [vec6] at hy0
          rcases eval_deriv_v4_rad2_a56 0 (Or.inl rfl) (cfg2134 false true) ⟨rfl, rfl, rfl, rfl⟩
            m0_y4lo_d1_box m0_y4lo_d1_tree m0_y4lo_d1_ok h0l' h0h' hlo' hhi' y
            (by rw [hvec0 y hy]; exact tBox_mem_of_check (fun i => by fin_cases i <;> simp [vec6])
                  (show checkSubBox m0_y4lo_d1_box (vec6 63 2 2 4927 2 2) (vec6 25 1 1 2000 1 1)
                    (vec6 6627 15397 15397 4927 15397 15397) (vec6 2500 6250 6250 2000 6250 6250) =
                      true by decide)
                  fun i => by fin_cases i <;> simp only [vec6] <;>
                    first | exact ⟨by push_cast; linarith [two_h0_rat], by push_cast; linarith
                      [two_hplus_rat]⟩
                          | exact ⟨by norm_num; linarith, by push_cast; linarith
                            [two_hminus_hi_rat]⟩)
            (hdom0 y hy) with hD | hR
          · exact Or.inr (Or.inr hD)
          · exact Or.inr (Or.inl hR))
        (vec6 a1 y2 y3 (4927 / 2000) y5 y6) (fun i => by
          fin_cases i <;> simp only [vec6] <;> first
            | exact ⟨le_of_not_ge h1m, ha1h⟩
            | exact ⟨le_rfl, le_rfl⟩)
      exact hpin.imp (fun hF => by rwa [add_zero, cfg2134_eq] at hF) id
  -- Step 3: pin y4 ↓ 4927/2000 in 2 bands ([4927/2000, 2*h0] then [2*h0, √8])
  have hpin_d4 : ∀ (b0 b3 : Bool) (lo4 hi4 : ℝ) (box : CBox6) (tree : RestTree),
      (if b0 then 2 * hminus ≤ y1 ∧ y1 ≤ 2 * h0 else 2 * h0 ≤ y1 ∧ y1 ≤ 2 * hplus) →
      (if b3 then lo4 = 4927 / 2000 ∧ hi4 = 2 * h0 else lo4 = 2 * h0 ∧ hi4 = Real.sqrt 8) →
      checkRestTreeAnalytic56 [.deriv 3 (cfg2134 b0 b3)] [.rad2Gt2] [] .v4 box tree = true →
      checkBoxWide box 22627417 8000000 = true →
      checkSubBox box
        (vec6 (if b0 then 4927 else 63) 2 2 (if b3 then 4927 else 63) 2 2)
        (vec6 (if b0 then 2000 else 25) 1 1 (if b3 then 2000 else 25) 1 1)
        (vec6 (if b0 then 63 else 6627) 15397 15397 (if b3 then 63 else 22627417) 15397 15397)
        (vec6 (if b0 then 25 else 2500) 6250 6250 (if b3 then 25 else 8000000) 6250 6250) = true →
      (gamma4fgcy y1 y2 y3 lo4 y5 y6 lmfun / 2 + betaBumpLb - 0.213849 +
          0.119482 * dihY y1 y2 y3 lo4 y5 y6 > 0 ∨ yOfX rad2X y1 y2 y3 lo4 y5 y6 > 2) →
      ∀ t, lo4 ≤ t → t ≤ hi4 →
        gamma4fgcy y1 y2 y3 t y5 y6 lmfun / 2 + betaBumpLb - 0.213849 +
          0.119482 * dihY y1 y2 y3 t y5 y6 > 0 ∨ yOfX rad2X y1 y2 y3 t y5 y6 > 2 := by
    intro b0 b3 lo4 hi4 box tree hb0 hb3 hok hbw hsub hlo_ok t htl hth
    obtain ⟨h0l', h0h', hlo', hhi'⟩ := checkBoxWide_sound (by norm_num) hbw
    have hlo_ge : (4927 / 2000 : ℝ) ≤ lo4 := by cases b3 <;> simp at hb3 <;> linarith [two_h0_eq]
    have hhi_le : hi4 ≤ Real.sqrt 8 := by cases b3 <;> simp at hb3 <;> linarith [two_h0_eq,
      Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]
    have hvec3 : ∀ w, (∀ i, vec6 y1 y2 y3 lo4 y5 y6 i ≤ w i ∧ w i ≤ vec6 y1 y2 y3 hi4 y5 y6 i) →
        w = vec6 y1 y2 y3 (w 3) y5 y6 := fun w hw => by
      rw [vec6_eq_of_pin (k := 3) hw (fun i hi => by fin_cases i <;> simp [vec6] at hi ⊢)]
      funext i; fin_cases i <;> rfl
    have hdom3 : ∀ w, (∀ i, vec6 y1 y2 y3 lo4 y5 y6 i ≤ w i ∧ w i ≤ vec6 y1 y2 y3 hi4 y5 y6 i) →
      RestCornerDom w := fun w hw => by
      rw [hvec3 w hw]; exact qitnCornerDomain y1 y2 y3
        (w 3) y5 y6 (le_trans two_hminus_lo_rat h1l) h1h h2l
        h2h h3l h3h
        (le_trans hlo_ge (by simpa [vec6] using (hw 3).1)) (le_trans (by simpa [vec6] using (hw
          3).2) hhi_le) h5l h5h h6l h6h
    have hpin := pin_axis_down_left 3 (cfg2134 b0 b3) (c_const := 0)
      (G := fun y => yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2)
      (a := vec6 y1 y2 y3 lo4 y5 y6) (b := vec6 y1 y2 y3 hi4 y5 y6)
      (fun y hy i => by linarith [((hdom3 y hy).2.2.1 i).1]) (fun y hy => (hdom3 y hy).2.2.2)
      (fun y hy i => by
        have h1' := (hy i).1; have h2' := (hy i).2
        fin_cases i <;> simp only [cfg2134, vec6, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Fin.reduceFinMk, ↓reduceIte] at h1' h2' ⊢ <;>
          first | (cases b0 <;> simp at hb0 ⊢ <;> linarith) | (cases b3 <;> simp at hb3 ⊢ <;>
            linarith) | linarith [two_hminus_lt_two_h0])
      (fun _ _ hlt hb3f => by
        have hlo2 : lo4 = 2 * h0 := by
          cases b3
          · exact hb3.1
          · simp [cfg2134, vec6] at hb3f
        simpa [vec6, hlo2] using hlt)
      (fun y z hzy hyb _ hGz => rad2Gt2_downward (hdom3 y fun i => ⟨le_trans (hzy i).1 (hzy i).2,
        hyb i⟩)
        (hdom3 z fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩) (fun i => (hzy i).2) hGz)
      (fun y hy hy3 => by rw [hvec3 y hy, hy3, add_zero, cfg2134_eq]; exact hlo_ok)
      (fun y hy _ => by
        have hy3 := hy 3; simp only [vec6] at hy3
        rcases eval_deriv_v4_rad2_a56 3 (Or.inr rfl) (cfg2134 b0 b3) ⟨rfl, rfl, rfl, rfl⟩ box tree
          hok h0l' h0h' hlo' hhi' y
          (by rw [hvec3 y hy]; exact tBox_mem_of_check
                (fun i => by fin_cases i <;> simp only [vec6] <;> first | (split_ifs <;> norm_num) |
                  norm_num) hsub fun i => by
                fin_cases i <;> simp only [vec6]
                · cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb0 ⊢ <;>
                    refine ⟨by push_cast; linarith [two_hminus_lo_rat, two_h0_rat], ?_⟩ <;>
                    push_cast <;> linarith [two_h0_rat, two_hplus_rat]
                · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
                · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
                · cases b3 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb3 ⊢ <;>
                    exact ⟨by push_cast; linarith [two_h0_rat], by push_cast; linarith [two_h0_rat,
                      sqrt8_le_rat]⟩
                · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
                · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩)
          (hdom3 y hy) with hD | hR
        · exact Or.inr (Or.inr hD)
        · exact Or.inr (Or.inl hR))
      (vec6 y1 y2 y3 t y5 y6) (fun i => by
        fin_cases i <;> simp only [vec6] <;> first
          | exact ⟨htl, hth⟩
          | exact ⟨le_rfl, le_rfl⟩)
    exact hpin.imp (fun hF => by rwa [add_zero, cfg2134_eq] at hF) id
  by_cases hy1 : y1 ≤ 2 * h0
  · have hband1 := hpin_d4 true true (4927 / 2000) (2 * h0) d4_lm11_box d4_lm11_tree ⟨h1l, hy1⟩
      ⟨rfl, rfl⟩ d4_lm11_ok (by decide) (by decide) (hy4_lo y1 h1l h1h)
    by_cases hy4 : y4 ≤ 2 * h0
    · exact hband1 y4 (le_trans two_hminus_lo_rat h4l) hy4
    · exact hpin_d4 true false (2 * h0) (Real.sqrt 8) d4_lm10_box d4_lm10_tree ⟨h1l, hy1⟩ ⟨rfl, rfl⟩
        d4_lm10_ok (by decide) (by decide) (hband1 (2 * h0) (by linarith [two_h0_eq]) le_rfl)
        y4 (le_of_not_ge hy4) h4h
  · have hband1 := hpin_d4 false true (4927 / 2000) (2 * h0) d4_lm01_box d4_lm01_tree ⟨le_of_not_ge
    hy1, h1h⟩ ⟨rfl, rfl⟩ d4_lm01_ok (by decide) (by decide) (hy4_lo y1 h1l h1h)
    by_cases hy4 : y4 ≤ 2 * h0
    · exact hband1 y4 (le_trans two_hminus_lo_rat h4l) hy4
    · exact hpin_d4 false false (2 * h0) (Real.sqrt 8) d4_lm00_box d4_lm00_tree ⟨le_of_not_ge hy1,
      h1h⟩ ⟨rfl, rfl⟩ d4_lm00_ok (by decide) (by decide) (hband1 (2 * h0) (by linarith [two_h0_eq])
      le_rfl) y4 (le_of_not_ge hy4) h4h

/-! ## 7. `nliRestBIXPCGW7274157868a` -/

private noncomputable def cfg7274 : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 false true true false true true, ⟨0, 0⟩, ⟨-57, 9999⟩, false⟩

private theorem cfg7274_eq (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F cfg7274 (vec6 y1 y2 y3 y4 y5 y6) = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.0057 := by
  unfold restGamma4F cfg7274; simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num;
    ring

private theorem upsX_pos_of_tri {a b c : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (ha' : a ≤ 6627 / 2500) (hb' : b ≤ 15397 / 6250) (hc' : c ≤ 15397 / 6250) : 0 < upsX (a * a) (b
      * b) (c * c) := by
  rw [show upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) by
    unfold upsX; ring]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private theorem bixpcgwDihedralLowerBand
    (y1 y2 y3 y4 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (hy1 : y1 ≤ 2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    dihY y1 y2 y3 y4 y5 y6 < 2.3 := by
  open Kepler.Nli.RestCompact.Shards.nliRestBIXPCGW7274157868a in
  let thr : OxI.QR := ⟨-3331380106399, 4999999999999⟩
  have hsym_p : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ z, RestTreeGoal [cosDihCmpTarget (qrToQ thr : ℝ) false] [] [] (permAct p z) →
        RestTreeGoal [cosDihCmpTarget (qrToQ thr : ℝ) false] [] [] z := fun p hp z hz => by
    rcases hz with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
    · simp only [List.mem_singleton] at hF; subst hF
      have hEq : cosDihCmpTarget (qrToQ thr : ℝ) false (permAct p z) = cosDihCmpTarget (qrToQ thr
        : ℝ) false z := by
        unfold cosDihCmpTarget
        have hu : upsX (permAct p z 0 * permAct p z 0) (permAct p z 1 * permAct p z 1) (permAct p
          z 5 * permAct p z 5) *
            upsX (permAct p z 0 * permAct p z 0) (permAct p z 2 * permAct p z 2) (permAct p z 4 *
              permAct p z 4) =
            upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) * upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4) :=
              by
          rcases hp with rfl | rfl | rfl <;> simp [permAct, cOxIdx1, cOxIdx2, cOxIdx3, vec6, upsX]
            <;> ring
        have hd4 : deltaX4 (permAct p z 0 * permAct p z 0) (permAct p z 1 * permAct p z 1)
            (permAct p z 2 * permAct p z 2) (permAct p z 3 * permAct p z 3)
            (permAct p z 4 * permAct p z 4) (permAct p z 5 * permAct p z 5) =
            deltaX4 (z 0 * z 0) (z 1 * z 1) (z 2 * z 2) (z 3 * z 3) (z 4 * z 4) (z 5 * z 5) := by
          rcases hp with rfl | rfl | rfl <;> simp [permAct, cOxIdx1, cOxIdx2, cOxIdx3, vec6,
            deltaX4] <;> ring
        simp only [Bool.false_eq_true, ↓reduceIte, hu, hd4]
      exact Or.inl ⟨_, List.mem_singleton.mpr rfl, by rwa [hEq] at hFp⟩
    · cases hc
    · cases ho
  obtain ⟨h0l', h0h', hlo', hhi'⟩ := checkBoxWide_sound (by norm_num) (show checkBoxWide
    m1_cos_dih_lt23_box 22627417 8000000 = true by decide)
  have hcos := restSpec_tree_sound_goal_analytic [.cosDih thr false] [] [] .v4 m1_cos_dih_lt23_box
    m1_cos_dih_lt23_tree
    (RestTreeGoal ([RestDagSpec.cosDih thr false].map RestDagSpec.target) [] [])
      m1_cos_dih_lt23_ok
    (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo') (tBox_del_of_wide8001 h0l' h0h' hlo' hhi')
    (fun s hs => by
      simp only [List.mem_singleton] at hs
      subst s
      trivial)
    (fun _ _ h => h)
    (SymInvariant.toOn ⟨hsym_p cOxIdx1 (Or.inl rfl), hsym_p cOxIdx2 (Or.inr (Or.inl rfl)), hsym_p
      cOxIdx3 (Or.inr (Or.inr rfl))⟩)
    (fun F x y hFs _ _ _ _ hle hy => by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hFs; subst F
      rcases hy with ⟨F', hF', hp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF'; subst hF'
        exact Or.inl ⟨_, List.mem_singleton.mpr rfl, lt_of_lt_of_le hp hle⟩
      · cases hc
      · cases ho)
    (vec6 y1 y2 y3 y4 y5 y6)
    (tBox_mem_of_check (fun i => by fin_cases i <;> simp [vec6])
      (show checkSubBox m1_cos_dih_lt23_box (vec6 4927 2 2 6627 2 2) (vec6 2000 1 1 2500 1 1)
        (vec6 63 15397 15397 22627417 15397 15397) (vec6 25 6250 6250 8000000 6250 6250) = true by
          decide)
      fun i => by fin_cases i <;> simp only [vec6] <;>
        first | exact ⟨by push_cast; linarith [two_hminus_lo_rat], by push_cast; linarith
          [two_h0_rat]⟩
              | exact ⟨by push_cast; linarith [two_hplus_rat], by push_cast; linarith
                [sqrt8_le_rat]⟩
              | exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩)
    (fun h => absurd rfl h)
  rcases hcos with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF; subst hF
    have hdpos := dX_box_pos_wide8001 (x := vec6 y1 y2 y3 y4 y5 y6)
      (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith
        [two_h0_eq])
      (fun i => by fin_cases i <;> simp only [vec6] <;> exact ⟨by linarith
        [nb17_two_hminus_bounds.1, two_hplus_eq], by linarith [two_h0_eq, two_hminus_hi_rat,
        sqrt8_le_rat]⟩)
    dsimp only [RestDagSpec.target] at hFp; rw [SharedW0.qrToQ_toR] at hFp
    have hFp' : 0 < cosDihCmpTarget ((-3331380106399 : ℝ) / 5000000000000) false (vec6 y1 y2 y3 y4
      y5 y6) := by convert hFp using 2; norm_num
    have hres := dihY_lt_of_cosDihCmp_pos (c := (2.3 : ℝ)) (cCos := (-3331380106399 : ℝ) /
      5000000000000) (x := vec6 y1 y2 y3 y4 y5 y6)
      (by norm_num) (by linarith [Real.pi_gt_three]) cos_23_le_thr (by simp only [vec6]; linarith
        [nb17_two_hminus_bounds.1]) hdpos
      (upsX_pos_of_tri (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1])
        (by simpa only [vec6]) (by simpa only [vec6])
        (by simp only [vec6]; linarith [two_h0_eq])
        (by simp only [vec6]; linarith [two_hminus_hi_rat])
        (by simp only [vec6]; linarith [two_hminus_hi_rat]))
      (upsX_pos_of_tri (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1])
        (by simpa only [vec6]) (by simpa only [vec6])
        (by simp only [vec6]; linarith [two_h0_eq])
        (by simp only [vec6]; linarith [two_hminus_hi_rat])
        (by simp only [vec6]; linarith [two_hminus_hi_rat]))
        hFp'
    simpa only [vec6] using hres
  · cases hc
  · cases ho

private theorem bixpcgwScorePerm (y4 : ℝ) :
    ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) → ∀ a2 a3 a5 a6,
    0 < restGamma4F cfg7274 (permAct p (vec6 (2 * h0) a2 a3 y4 a5 a6)) →
    0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := fun p hp _ _ _ _ h => by rwa
      [restGamma4F_perm_V4 cfg7274 p hp _] at h

private theorem bixpcgwEvaluateFace (y4 : ℝ)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8) :
    ∀ (sym : SymGroupKind) (b2 b3 b5 b6 : Bool) (box : CBox6) (tree : RestTree),
    checkRestTreeAnalytic56 [.gamma4 cfg7274] [] [] sym box tree = true →
    checkBoxWide box 22627417 8000000 = true → checkBoxLm cfg7274.lmMask box = true →
    checkSubBox box
      (vec6 63 (if b2 then 56 else 2) (if b3 then 56 else 2) 6627 (if b5 then 56 else 2) (if b6
        then 56 else 2))
      (vec6 25 (if b2 then 25 else 1) (if b3 then 25 else 1) 2500 (if b5 then 25 else 1) (if b6
        then 25 else 1))
      (vec6 63 (if b2 then 15397 else 2) (if b3 then 15397 else 2) 22627417 (if b5 then 15397
        else 2) (if b6 then 15397 else 2))
      (vec6 25 (if b2 then 6250 else 1) (if b3 then 6250 else 1) 8000000 (if b5 then 6250 else
        1) (if b6 then 6250 else 1)) = true →
    ∀ a2 a3 a5 a6, (if b2 then 56 / 25 ≤ a2 ∧ a2 ≤ 2 * hminus else a2 = 2) →
      (if b3 then 56 / 25 ≤ a3 ∧ a3 ≤ 2 * hminus else a3 = 2) →
      (if b5 then 56 / 25 ≤ a5 ∧ a5 ≤ 2 * hminus else a5 = 2) →
      (if b6 then 56 / 25 ≤ a6 ∧ a6 ≤ 2 * hminus else a6 = 2) →
      0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := by
  intro sym b2 b3 b5 b6 box tree hok hbw hlm hsub a2 a3 a5 a6 ha2 ha3 ha5 ha6
  obtain ⟨h0l', h0h', hlo', hhi'⟩ := checkBoxWide_sound (by norm_num) hbw
  have hwing : ∀ {b : Bool} {a : ℝ}, (if b then 56 / 25 ≤ a ∧ a ≤ 2 * hminus else a = 2) →
      ((if b then (56 : Int) else 2 : Int) : ℝ) / ((if b then (25 : Nat) else 1 : Nat) : ℝ) ≤ a
        ∧
      a ≤ ((if b then (15397 : Int) else 2 : Int) : ℝ) / ((if b then (6250 : Nat) else 1 : Nat)
        : ℝ) := by
    intro b a ha; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢
    · subst ha; norm_num
    · exact ⟨by push_cast; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
  exact eval_gamma4_sym_norad2_a56 cfg7274 sym box tree hok h0l' h0h' hlo' hhi'
    (checkBoxLm_sound hlm) _
    (tBox_mem_of_check (fun i => by
      fin_cases i <;> simp only [vec6] <;>
        first
        | split_ifs <;> norm_num
        | norm_num) hsub fun i => by
      fin_cases i <;> simp only [vec6]
      · exact ⟨by push_cast; linarith [two_h0_rat], by push_cast; linarith [two_h0_rat]⟩
      · exact hwing ha2
      · exact hwing ha3
      · exact ⟨by push_cast; linarith [two_hplus_rat], by push_cast; linarith [sqrt8_le_rat]⟩
      · exact hwing ha5
      · exact hwing ha6)

private theorem bixpcgwBoundaryFaces (y4 : ℝ)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8) : ∀ a2 a3 a5 a6 : ℝ,
    (a2 = 2 ∨ (56 / 25 ≤ a2 ∧ a2 ≤ 2 * hminus)) → (a3 = 2 ∨ (56 / 25 ≤ a3 ∧ a3 ≤ 2 * hminus)) →
    (a5 = 2 ∨ (56 / 25 ≤ a5 ∧ a5 ≤ 2 * hminus)) → (a6 = 2 ∨ (56 / 25 ≤ a6 ∧ a6 ≤ 2 * hminus)) →
    0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := by
  open Kepler.Nli.RestCompact.Shards.nliRestBIXPCGW7274157868a in
  have hf0000 := bixpcgwEvaluateFace y4 h4l h4h
    .v4 false false false false m0_y1eq252_f0000_box m0_y1eq252_f0000_tree
    m0_y1eq252_f0000_ok (by decide) (by decide) (by decide) 2 2 2 2 rfl rfl rfl rfl
  have hf0001 := fun a6 h6 => bixpcgwEvaluateFace y4 h4l h4h
    .id false false false true m0_y1eq252_f0001_box
    m0_y1eq252_f0001_tree m0_y1eq252_f0001_ok (by decide) (by decide) (by decide) 2 2 2 a6 rfl
    rfl rfl h6
  have hf0011 := fun a5 a6 h5 h6 => bixpcgwEvaluateFace y4 h4l h4h
    .z2_12_45 false false true true m0_y1eq252_f0011_box
    m0_y1eq252_f0011_tree m0_y1eq252_f0011_ok (by decide) (by decide) (by decide) 2 2 a5 a6 rfl
    rfl h5 h6
  have hf0101 := fun a3 a6 h3 h6 => bixpcgwEvaluateFace y4 h4l h4h
    .z2_14_25 false true false true m0_y1eq252_f0101_box
    m0_y1eq252_f0101_tree m0_y1eq252_f0101_ok (by decide) (by decide) (by decide) 2 a3 2 a6 rfl
    h3 rfl h6
  have hf0110 := fun a3 a5 h3 h5 => bixpcgwEvaluateFace y4 h4l h4h
    .z2_15_24 false true true false m0_y1eq252_f0110_box
    m0_y1eq252_f0110_tree m0_y1eq252_f0110_ok (by decide) (by decide) (by decide) 2 a3 a5 2 rfl
    h3 h5 rfl
  have hf0111 := fun a3 a5 a6 h3 h5 h6 => bixpcgwEvaluateFace y4 h4l h4h
    .id false true true true m0_y1eq252_f0111_box
    m0_y1eq252_f0111_tree m0_y1eq252_f0111_ok (by decide) (by decide) (by decide) 2 a3 a5 a6 rfl
    h3 h5 h6
  have hf1111 := fun a2 a3 a5 a6 h2 h3 h5 h6 => bixpcgwEvaluateFace y4 h4l h4h
    .v4 true true true true
    m0_y1eq252_f1111_box m0_y1eq252_f1111_tree m0_y1eq252_f1111_ok (by decide) (by decide) (by
    decide) a2 a3 a5 a6 h2 h3 h5 h6
  intro a2 a3 a5 a6 ha2 ha3 ha5 ha6
  rcases ha2 with rfl | ha2 <;> rcases ha3 with rfl | ha3 <;> rcases ha5 with rfl | ha5 <;>
    rcases ha6 with rfl | ha6
  · exact hf0000
  · exact hf0001 a6 ha6
  · exact bixpcgwScorePerm y4 cOxIdx1 (Or.inl rfl) _ _ _ _ (by
      rw [permAct_cOxIdx1_vec6]
      exact hf0001 a5 ha5)
  · exact hf0011 a5 a6 ha5 ha6
  · exact bixpcgwScorePerm y4 cOxIdx2 (Or.inr (Or.inl rfl)) _ _ _ _ (by
      rw [permAct_cOxIdx2_vec6]
      exact hf0001 a3 ha3)
  · exact hf0101 a3 a6 ha3 ha6
  · exact hf0110 a3 a5 ha3 ha5
  · exact hf0111 a3 a5 a6 ha3 ha5 ha6
  · exact bixpcgwScorePerm y4 cOxIdx3 (Or.inr (Or.inr rfl)) _ _ _ _ (by
      rw [permAct_cOxIdx3_vec6]
      exact hf0001 a2 ha2)
  · exact bixpcgwScorePerm y4 cOxIdx1 (Or.inl rfl) _ _ _ _ (by
      rw [permAct_cOxIdx1_vec6]
      exact hf0110 a2 a6 ha2 ha6)
  · exact bixpcgwScorePerm y4 cOxIdx1 (Or.inl rfl) _ _ _ _ (by
      rw [permAct_cOxIdx1_vec6]
      exact hf0101 a2 a5 ha2 ha5)
  · exact bixpcgwScorePerm y4 cOxIdx1 (Or.inl rfl) _ _ _ _ (by
      rw [permAct_cOxIdx1_vec6]
      exact hf0111 a2 a6 a5 ha2 ha6 ha5)
  · exact bixpcgwScorePerm y4 cOxIdx2 (Or.inr (Or.inl rfl)) _ _ _ _ (by
      rw [permAct_cOxIdx2_vec6]
      exact hf0011 a2 a3 ha2 ha3)
  · exact bixpcgwScorePerm y4 cOxIdx2 (Or.inr (Or.inl rfl)) _ _ _ _ (by
      rw [permAct_cOxIdx2_vec6]
      exact hf0111 a6 a2 a3 ha6 ha2 ha3)
  · exact bixpcgwScorePerm y4 cOxIdx3 (Or.inr (Or.inr rfl)) _ _ _ _ (by
      rw [permAct_cOxIdx3_vec6]
      exact hf0111 a5 a3 a2 ha5 ha3 ha2)
  · exact hf1111 a2 a3 a5 a6 ha2 ha3 ha5 ha6

theorem nliRestBIXPCGW7274157868a : bank_BIXPCGW7274157868a := by
  open Kepler.Nli.RestCompact.Shards.nliRestBIXPCGW7274157868a in
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  by_cases hy1 : y1 ≤ 2 * h0
  · exact Or.inr (bixpcgwDihedralLowerBand y1 y2 y3 y4 y5 y6 h1l hy1
      h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h)
  · left
    have hd2_pos : ∀ a2 a3 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 56 / 25 →
        2 ≤ a3 → a3 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
        0 < restDerivTarget 1 cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := by
      obtain ⟨h0l', h0h', hlo', hhi'⟩ := checkBoxWide_sound (by norm_num) (show checkBoxWide
        m0_y1eq252_d2_box 22627417 8000000 = true by decide)
      intro a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h
      have h := restDeriv_tree_sound_analytic 1 cfg7274 [] [] .id m0_y1eq252_d2_box
        m0_y1eq252_d2_tree m0_y1eq252_d2_ok
        (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo') (tBox_del_of_wide8001 h0l' h0h' hlo' hhi')
          trivial (vec6 (2 * h0) a2 a3 y4 a5 a6)
        (tBox_mem_of_check (fun i => by fin_cases i <;> simp [vec6])
          (show checkSubBox m0_y1eq252_d2_box (vec6 63 2 2 6627 2 2) (vec6 25 1 1 2500 1 1)
            (vec6 63 56 15397 22627417 15397 15397) (vec6 25 25 6250 8000000 6250 6250) = true by
              decide)
          fun i => by fin_cases i <;> simp only [vec6] <;>
            first | exact ⟨by push_cast; linarith [two_h0_rat], by push_cast; linarith [two_h0_rat]⟩
                  | exact ⟨by push_cast; linarith [two_hplus_rat], by push_cast; linarith
                    [sqrt8_le_rat]⟩
                  | exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩)
        (fun h => absurd rfl h)
      rcases h with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF; exact hFp
      · cases hc
      · cases ho
    have hpin_w1 : ∀ a2 a3 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
        2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus → a2 ≤ 56 / 25 →
        0 < restGamma4F cfg7274 (vec6 (2 * h0) 2 a3 y4 a5 a6) → 0 < restGamma4F cfg7274 (vec6 (2 *
          h0) a2 a3 y4 a5 a6) := by
      intro a2 a3 a5 a6 ha2l _ ha3l ha3h ha5l ha5h ha6l ha6h hle hface
      have hvec1 : ∀ w, (∀ i, vec6 (2 * h0) 2 a3 y4 a5 a6 i ≤ w i ∧ w i ≤ vec6 (2 * h0) (56 / 25) a3
        y4 a5 a6 i) →
          w = vec6 (2 * h0) (w 1) a3 y4 a5 a6 := fun w hw => by
        rw [vec6_eq_of_pin (k := 1) hw (fun i hi => by fin_cases i <;> simp [vec6] at hi ⊢)]
        funext i; fin_cases i <;> rfl
      have hpin := pin_axis_down_left 1 cfg7274 (c_const := 0) (G := fun _ => False)
        (a := vec6 (2 * h0) 2 a3 y4 a5 a6) (b := vec6 (2 * h0) (56 / 25) a3 y4 a5 a6)
        (fun y hy i => by have h1' := (hy i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl
          | rfl <;> simp only [vec6] at h1' <;> linarith [two_h0_eq, two_hplus_eq])
        (fun y hy => by
          have hlo : (2.4635 : ℝ) ≤ y 0 := by
            have hbound : 2 * h0 ≤ y 0 := (hy 0).1
            linarith only [hbound, two_h0_eq]
          have hhi : y 0 ≤ 2.6508 := by
            have hbound : y 0 ≤ 2 * h0 := (hy 0).2
            linarith only [hbound, two_h0_eq]
          refine dX_box_pos_wide8001 hlo hhi fun i => ?_
          have h1' := (hy i).1
          have h2' := (hy i).2
          rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [vec6] at h1' h2' <;>
            exact ⟨by linarith [two_h0_eq, two_hplus_eq], by linarith [two_h0_eq,
              two_hminus_hi_rat, sqrt8_le_rat]⟩)
        (fun y hy i => by have h1' := (hy i).1; have h2' := (hy i).2; fin_cases i <;> simp [cfg7274,
          vec6] at h1' h2' ⊢ <;> linarith [two_h0_eq, two_h0_lt_two_hplus, two_hminus_lt_two_h0])
        (fun _ _ _ h => by simp [cfg7274, vec6] at h) (fun _ _ _ _ _ h => False.elim h)
        (fun y hy hy1' => by rw [hvec1 y hy, hy1', add_zero]; exact Or.inl hface)
        (fun y hy _ => by rw [hvec1 y hy]; exact Or.inr (Or.inr (hd2_pos (y 1) a3 a5 a6 (by simpa
          [vec6] using (hy 1).1) (by simpa [vec6] using (hy 1).2) ha3l ha3h ha5l ha5h ha6l ha6h)))
        (vec6 (2 * h0) a2 a3 y4 a5 a6) (fun i => by
          fin_cases i <;> simp only [vec6] <;> first
            | exact ⟨ha2l, hle⟩
            | exact ⟨le_rfl, le_rfl⟩)
      simpa only [add_zero] using hpin.resolve_right id
    have hreduce : ∀ a2 a3 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
        2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
        0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := by
      have hbd : ∀ {a : ℝ}, (a = 2 ∨ (56 / 25 ≤ a ∧ a ≤ 2 * hminus)) → 2 ≤ a ∧ a ≤ 2 * hminus := fun
        hc => by
        rcases hc with rfl | ⟨h1', h2'⟩
        · exact ⟨le_rfl, two_le_two_hminus⟩
        · exact ⟨by linarith, h2'⟩
      have step3 : ∀ a2 a3 a5 a6, 2 ≤ a2 → a2 ≤ 2 * hminus → (a3 = 2 ∨ (56 / 25 ≤ a3 ∧ a3 ≤ 2 *
        hminus)) →
          (a5 = 2 ∨ (56 / 25 ≤ a5 ∧ a5 ≤ 2 * hminus)) → (a6 = 2 ∨ (56 / 25 ≤ a6 ∧ a6 ≤ 2 * hminus))
            →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := fun a2 a3 a5 a6 ha2l ha2h h3c
            h5c h6c => by
        by_cases hle : a2 ≤ 56 / 25
        · exact hpin_w1 a2 a3 a5 a6 ha2l ha2h (hbd h3c).1 (hbd h3c).2 (hbd h5c).1 (hbd h5c).2 (hbd
          h6c).1 (hbd h6c).2 hle (bixpcgwBoundaryFaces y4 h4l h4h
            2 a3 a5 a6 (Or.inl rfl) h3c h5c h6c)
        · exact bixpcgwBoundaryFaces y4 h4l h4h
            a2 a3 a5 a6 (Or.inr ⟨le_of_not_ge hle, ha2h⟩) h3c h5c h6c
      have step2 : ∀ a2 a3 a5 a6, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
          (a5 = 2 ∨ (56 / 25 ≤ a5 ∧ a5 ≤ 2 * hminus)) → (a6 = 2 ∨ (56 / 25 ≤ a6 ∧ a6 ≤ 2 * hminus))
            →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := fun a2 a3 a5 a6 ha2l ha2h ha3l
            ha3h h5c h6c => by
        by_cases hle : a3 ≤ 56 / 25
        · refine bixpcgwScorePerm y4 cOxIdx1 (Or.inl rfl) _ _ _ _ (by
            rw [permAct_cOxIdx1_vec6]
            refine hpin_w1 a3 a2 a6 a5 ha3l ha3h ha2l ha2h (hbd h6c).1 (hbd h6c).2 (hbd h5c).1 (hbd
              h5c).2 hle ?_
            rw [← permAct_cOxIdx1_vec6, restGamma4F_perm_V4 cfg7274 cOxIdx1 (Or.inl rfl)]
            exact step3 a2 2 a5 a6 ha2l ha2h (Or.inl rfl) h5c h6c)
        · exact step3 a2 a3 a5 a6 ha2l ha2h (Or.inr ⟨le_of_not_ge hle, ha3h⟩) h5c h6c
      have step1 : ∀ a2 a3 a5 a6, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
          2 ≤ a5 → a5 ≤ 2 * hminus → (a6 = 2 ∨ (56 / 25 ≤ a6 ∧ a6 ≤ 2 * hminus)) →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := fun a2 a3 a5 a6 ha2l ha2h ha3l
            ha3h ha5l ha5h h6c => by
        by_cases hle : a5 ≤ 56 / 25
        · refine bixpcgwScorePerm y4 cOxIdx2 (Or.inr (Or.inl rfl)) _ _ _ _ (by
            rw [permAct_cOxIdx2_vec6]
            refine hpin_w1 a5 a6 a2 a3 ha5l ha5h (hbd h6c).1 (hbd h6c).2 ha2l ha2h ha3l ha3h hle ?_
            rw [← permAct_cOxIdx2_vec6, restGamma4F_perm_V4 cfg7274 cOxIdx2 (Or.inr (Or.inl rfl))]
            exact step2 a2 a3 2 a6 ha2l ha2h ha3l ha3h (Or.inl rfl) h6c)
        · exact step2 a2 a3 a5 a6 ha2l ha2h ha3l ha3h (Or.inr ⟨le_of_not_ge hle, ha5h⟩) h6c
      intro a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h
      by_cases hle : a6 ≤ 56 / 25
      · refine bixpcgwScorePerm y4 cOxIdx3 (Or.inr (Or.inr rfl)) _ _ _ _ (by
          rw [permAct_cOxIdx3_vec6]
          refine hpin_w1 a6 a5 a3 a2 ha6l ha6h ha5l ha5h ha3l ha3h ha2l ha2h hle ?_
          rw [← permAct_cOxIdx3_vec6, restGamma4F_perm_V4 cfg7274 cOxIdx3 (Or.inr (Or.inr rfl))]
          exact step1 a2 a3 a5 2 ha2l ha2h ha3l ha3h ha5l ha5h (Or.inl rfl))
      · exact step1 a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h (Or.inr ⟨le_of_not_ge hle, ha6h⟩)
    -- Pin y1 ∈ [2*h0, 2*hplus] down to 2*h0 via m0_y1pin_d1!
    obtain ⟨h0l', h0h', hlo', hhi'⟩ := checkBoxWide_sound (by norm_num) (show checkBoxWide
      m0_y1pin_d1_box 22627417 8000000 = true by decide)
    have hvec0 : ∀ w, (∀ i, vec6 (2 * h0) y2 y3 y4 y5 y6 i ≤ w i ∧ w i ≤ vec6 (2 * hplus) y2 y3 y4
      y5 y6 i) →
        w = vec6 (w 0) y2 y3 y4 y5 y6 := fun w hw => by
      rw [vec6_eq_of_pin (k := 0) hw (fun i hi => by fin_cases i <;> simp [vec6] at hi ⊢)]
      funext i; fin_cases i <;> rfl
    have hpin := pin_axis_down_left 0 cfg7274 (c_const := 0) (G := fun _ => False)
      (a := vec6 (2 * h0) y2 y3 y4 y5 y6) (b := vec6 (2 * hplus) y2 y3 y4 y5 y6)
      (fun y hy i => by have h1' := (hy i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl |
        rfl <;> simp only [vec6] at h1' <;> linarith [two_h0_eq, two_hplus_eq])
      (fun y hy => dX_box_pos_wide8001 (by have := (hy 0).1; simp [vec6] at this; linarith
        [two_h0_eq])
        (by have := (hy 0).2; simp [vec6] at this; linarith [two_hplus_eq]) fun i => by
          have h1' := (hy i).1; have h2' := (hy i).2
          rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at h1' h2'
            <;>
            exact ⟨by linarith [two_h0_eq, two_hplus_eq], by linarith [two_hplus_eq,
              two_hminus_hi_rat, sqrt8_le_rat]⟩)
      (fun y hy i => by have h1' := (hy i).1; have h2' := (hy i).2; fin_cases i <;> simp [cfg7274,
        vec6] at h1' h2' ⊢ <;> linarith [two_h0_lt_two_hplus, two_hminus_lt_two_h0])
      (fun _ _ hlt _ => by simpa [vec6] using hlt) (fun _ _ _ _ _ h => False.elim h)
      (fun y hy hy0 => by rw [hvec0 y hy, hy0, add_zero]; exact Or.inl (hreduce y2 y3 y5 y6 h2l h2h
        h3l h3h h5l h5h h6l h6h))
      (fun y hy _ => by
        have hy0 := hy 0; simp only [vec6] at hy0
        exact Or.inr (Or.inr (eval_deriv_v4_norad2_a56 0 (Or.inl rfl) cfg7274 ⟨rfl, rfl, rfl, rfl⟩
          m0_y1pin_d1_box m0_y1pin_d1_tree m0_y1pin_d1_ok h0l' h0h' hlo' hhi' y
          (by rw [hvec0 y hy]; exact tBox_mem_of_check (fun i => by fin_cases i <;> simp [vec6])
                (show checkSubBox m0_y1pin_d1_box (vec6 63 2 2 6627 2 2) (vec6 25 1 1 2500 1 1)
                  (vec6 6627 15397 15397 22627417 15397 15397) (vec6 2500 6250 6250 8000000 6250
                    6250) = true by decide)
                fun i => by fin_cases i <;> simp only [vec6] <;>
                  first | exact ⟨by push_cast; linarith [two_h0_rat], by push_cast; linarith
                    [two_hplus_rat]⟩
                        | exact ⟨by push_cast; linarith [two_hplus_rat], by push_cast; linarith
                          [sqrt8_le_rat]⟩
                        | exact ⟨by norm_num; linarith, by push_cast; linarith
                          [two_hminus_hi_rat]⟩))))
      (vec6 y1 y2 y3 y4 y5 y6) (fun i => by
        fin_cases i <;> simp only [vec6] <;> first
          | exact ⟨le_of_not_ge hy1, h1h⟩
          | exact ⟨le_rfl, le_rfl⟩)
    have hF := hpin.resolve_right id; rw [add_zero, cfg7274_eq] at hF; linarith

/-! ## 8–11. Group A L0 Algebraic / Convex-Combo Debts -/

theorem nliRestFHBVYXZb : bank_FHBVYXZb := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hg4 := Kepler.Nli.Masters.RM1_RestQ6.nliRestBIXPCGW9455898160_proved y1 y2 y3 y4 y5 y6 h1l
    h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact (sh_GAMMA3F_0090 y1 y2 y6 h1l h1h h2l h2h h6l h6h).imp (fun hg3 => by linarith) Or.inr

theorem nliRestZTGIJCF4_0_1_0_0 : bank_ZTGIJCF4_0_1_0_0 := by
  unfold bank_ZTGIJCF4_0_1_0_0 bank_ZTGIJCF4tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, bankGenMid, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide] at h3l h3h h4l h4h h5l h5h h6l h6h ⊢
  rcases nliRestQITNPEA2134082733 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
    with hA | hrad
  · have hg4pos : gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
      by_cases hy4 : y4 ≤ 2 * hplus
      · rcases Kepler.Nli.Masters.RM2_RestHQB0.nliRestGLFVCVK4a8328676778_proved
          y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l hy4 h5l h5h h6l h6h with h1 | hr1
        · rcases Kepler.Nli.Masters.RM2_RestHQB0.nliRestGLFVCVK4a8328676778_proved
            y4 y2 y6 y1 y5 y3 h4l hy4 h2l h2h h6l h6h h1l h1h h5l h5h h3l h3h with h2 | hr2
          · rw [gamma4fgcy_s4Swap14, betaBumpForceY_s4Swap14] at h2; exact Or.inl (by linarith)
          · rw [rad2X_s4Swap14] at hr2; exact Or.inr hr2
        · exact Or.inr hr1
      · have hdih := Kepler.NliBanks8.nliRestGCKBQEA y1 y2 y3 y4 y5 y6 h1l h1h h2l (le_trans h2h
        two_hminus_le_sqrt8)
          h3l (le_trans h3h two_hminus_le_sqrt8) (by linarith [two_le_two_hminus]) h4h
          h5l (le_trans h5h two_hminus_le_sqrt8) h6l (le_trans h6h two_hminus_le_sqrt8)
        exact (nliRestQITNPEA9939613598 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h (le_of_not_ge hy4)
          h4h h5l h5h h6l h6h).imp (fun h99 => by linarith) id
    exact hg4pos.imp (fun hg4 => by
      norm_num [aSpine5, bSpine5, betaBumpLb] at hA ⊢
      linarith) id
  · exact Or.inr hrad

end Kepler.Nli.RestCompact.CloseW0A2
