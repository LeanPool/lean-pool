/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.CombinatorsW0
public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Bridge
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.NliRestQITNPEA111
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.NliRestZTGIJCF41000

/-!
# Close W0B

Kepler.Nli.RestCompact.CloseW0B — Unconditional True-Standard-Three Closure
of W0 Group B (`nliRestQITNPEA1_1_1` + `nliRestZTGIJCF4_1_0_0_0` + 3-axis cube helpers).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW0B

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0


/-! ## 0. Shared Helpers & Decidable Box Checkers (`cgs = [.rad2Gt2]`) -/

private theorem two_le_two_hminus : (2 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]

/-- Universal box-bound checker for `CBox6` with `y1 ∈ [2.4635, 2.6508]` and `y_i ∈ [2,
22627417/8000000]`. -/
def BoxOK (b : CBox6) : Prop :=
  (2.4635 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ) ∧
  (qrToQ (b.hi 0) : ℝ) ≤ 2.6508 ∧
  (∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ)) ∧
  (∀ i : Fin 6, (qrToQ (b.hi i) : ℝ) ≤ 22627417 / 8000000)

/-- Universal `lmMask` checker on a `CBox6`. -/
def BoxLmOK (cfg : RestFormulaCfg) (b : CBox6) : Prop :=
  ∀ x : Fin 6 → ℝ, (tBox b).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i

theorem boxOK_of_decide (b : CBox6)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ))
    (h0h : (qrToQ (b.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (b.hi i) : ℝ) ≤ 22627417 / 8000000) : BoxOK b :=
  ⟨h0l, h0h, hlo, hhi⟩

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
          (fun i => by
            have hi := ratLeQr_sound (by norm_num) (h.2 i (List.mem_finRange i)).1
            norm_num at hi
            linarith),
          fun i => by exact qrLeRat_sound (by norm_num) (h.2 i (List.mem_finRange i)).2⟩

private def checkBoxLm (lm : Fin 6 → Bool) (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => if lm i then qrLeRat (b.hi i) 63 25 else ratLeQr 63 25 (b.lo i)

private theorem boxLmOK_of_check {cfg : RestFormulaCfg} {b : CBox6}
    (h : checkBoxLm cfg.lmMask b = true) : BoxLmOK cfg b := fun x hx i => by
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

private theorem cube3_dom_pt {ax1 ax2 ax3 : Fin 6} {base : Fin 6 → ℝ}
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

private theorem v4_dom_perm {p : Fin 6 → Fin 6} (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    {x : Fin 6 → ℝ} (hd : RestCornerDom x) : RestCornerDom (permAct p x) := by
  have hinv := restCornerDom_symInv_all .v4
  have hx_eq : x = permAct p (permAct p x) := by funext i; rcases hp with rfl | rfl | rfl <;>
    fin_cases i <;> rfl
  rcases hp with rfl | rfl | rfl
  · exact hinv.1 _ (by rwa [← hx_eq])
  · exact hinv.2.1 _ (by rwa [← hx_eq])
  · exact hinv.2.2 _ (by rwa [← hx_eq])

/-! ## 0b. Analytic56 Helpers (`*_a56`, preserving legacy public API above) -/

theorem eval_gamma4_sym_rad2_a56 (cfg : RestFormulaCfg) (sym : SymGroupKind)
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

private theorem fermat_sym_rad2_face_eval_a56 (cfg : RestFormulaCfg) (S : Finset (Fin 6))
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
      have hval : permAct p x (p k) = x k := by
        unfold permAct; rcases hp with rfl | rfl | rfl <;> fin_cases k <;> rfl
      exact Or.inl ⟨k, hkS, le_trans (hval ▸ (hpx (p k)).2) (hpin_p k hkS hpk_not)⟩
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
      | cosDih _ _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h)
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

private theorem pin_one_id_a56 (cfg : RestFormulaCfg) (k : Fin 6) (hlmk : cfg.lmMask k = true)
    (specs : List RestDagSpec) (b : CBox6) (t : RestTree)
    (hok : checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b t = true)
    (hs : ∀ s ∈ specs, s = .deriv k cfg ∨ s = .gamma4 cfg)
    (hb : BoxOK b) (hlm_b : BoxLmOK cfg b)
    (x : Fin 6 → ℝ) (hxk : 2 ≤ x k ∧ x k ≤ 2 * hminus)
    (hdom_line : ∀ v, 2 ≤ v → v ≤ 2 * hminus → RestCornerDom (Function.update x k v))
    (hlm_line : ∀ v, 2 ≤ v → v ≤ 2 * hminus → ∀ i : Fin 6,
      if cfg.lmMask i then Function.update x k v i ≤ 2 * h0 else 2 * h0 ≤ Function.update x k v i)
    (hsub_line : ∀ v, 2 ≤ v → v ≤ 2 * hminus → (tBox b).mem (Function.update x k v))
    (hface : 0 < restGamma4F cfg (Function.update x k 2) ∨
      yOfX rad2X (Function.update x k 2 0) (Function.update x k 2 1) (Function.update x k 2 2)
        (Function.update x k 2 3) (Function.update x k 2 4) (Function.update x k 2 5) > 2) :
    0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  let a : Fin 6 → ℝ := Function.update x k 2
  let hi : Fin 6 → ℝ := Function.update x k (2 * hminus)
  have hupd : ∀ y, (∀ i, a i ≤ y i ∧ y i ≤ hi i) → y = Function.update x k (y k) := fun y hy => by
    funext i; by_cases hik : i = k
    · subst hik; simp
    · simp only [Function.update_of_ne hik]; have h1 := (hy i).1; have h2 := (hy i).2
      simp only [a, hi, Function.update_of_ne hik] at h1 h2; exact le_antisymm h2 h1
  have hev := fermat_sym_rad2_face_eval_a56 cfg {k} .id specs b t hok
    (fun _ hp => by rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h)
    (fun s hsm => by
      rcases hs s hsm with h | h
      · exact Or.inl ⟨k, Finset.mem_singleton_self k, h⟩
      · exact Or.inr h)
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    (fun s hsm => by
      rcases hs s hsm with rfl | rfl
      · trivial
      · exact hlm_b)
  have hres := pin_axis_down_left k cfg (c_const := 0) (a := a) (b := hi)
    (G := fun y => yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2)
    (fun y hy i => by
      rw [hupd y hy]
      have hdom := hdom_line (y k) (by simpa [a] using (hy k).1) (by simpa [hi] using (hy k).2)
      linarith [(hdom.2.2.1 i).1])
    (fun y hy => by
      rw [hupd y hy]
      exact (hdom_line (y k) (by simpa [a] using (hy k).1) (by simpa [hi] using (hy k).2)).2.2.2)
    (fun y hy => by
      rw [hupd y hy]
      exact hlm_line (y k) (by simpa [a] using (hy k).1) (by simpa [hi] using (hy k).2))
    (fun _ _ _ h => by rw [hlmk] at h; cases h)
    (fun y z hzy hyb _ hGz =>
      rad2Gt2_downward
        (by rw [hupd y (fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩)]; exact hdom_line (y k) (by
          simpa [a] using le_trans (hzy k).1 (hzy k).2) (by simpa [hi] using hyb k))
        (by
          rw [hupd z (fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)]
          exact hdom_line (z k) (by simpa [a] using (hzy k).1)
            (by simpa [hi] using le_trans (hzy k).2 (hyb k)))
        (fun i => (hzy i).2) hGz)
    (fun y hy hyk => by rw [hupd y hy, show y k = 2 by simpa [a] using hyk, add_zero]; exact hface)
    (fun y hy hltk => by
      have hgt : ∀ j ∈ ({k} : Finset (Fin 6)), 2 < y j := fun j hj => by
        rw [Finset.mem_singleton.mp hj]
        simpa [a] using hltk
      have hky_l : 2 ≤ y k := by simpa [a] using (hy k).1
      have hky_h : y k ≤ 2 * hminus := by simpa [hi] using (hy k).2
      have hsub_y : (tBox b).mem y := by
        rw [hupd y hy]
        exact hsub_line (y k) hky_l hky_h
      have hdom_y : RestCornerDom y := by
        rw [hupd y hy]
        exact hdom_line (y k) hky_l hky_h
      rcases hev y hsub_y hdom_y hgt with hF | ⟨j, hj, hD⟩ | hR
      · exact Or.inl (by simpa only [add_zero] using hF)
      · exact Or.inr (Or.inr (by rw [Finset.mem_singleton.mp hj] at hD; exact hD))
      · exact Or.inr (Or.inl hR))
    x (fun i => by
      by_cases hik : i = k
      · subst hik
        simpa [a, hi] using hxk
      · simp [a, hi, Function.update_of_ne hik])
  simpa only [add_zero] using hres

/-- Universal 3-axis `.id` cube band closer (8 trees, `cgs = [.rad2Gt2]`, `sym = .id`). -/
theorem close_cube3_id_band_a56 (cfg : RestFormulaCfg) (ax1 ax2 ax3 : Fin 6)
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
    fermat_sym_rad2_face_eval_a56 cfg S .id specs b t hok
      (fun _ hp => by rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h)
      hs hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (fun s hsm => by
        rcases hs s hsm with ⟨_, _, rfl⟩ | rfl
        · trivial
        · exact hlm)
  have h1s := fun {a : Fin 6} {x : Fin 6 → ℝ} (r : 0 < restGamma4F cfg x ∨ (∃ k ∈ ({a} : Finset (Fin
    6)), 0 < restDerivTarget k cfg x) ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) =>
    r.imp id (Or.imp (fun ⟨_, hk, hD⟩ => by rw [Finset.mem_singleton.mp hk] at hD; exact hD) id)
  refine fermat_cube3_rad2 cfg ax1 ax2 ax3 h12 h13 h23 hlm123 base hdom_all hlm_all
    (fun x hfix h1 h2 h3 => eval_gamma4_sym_rad2_a56 cfg .id b000 t000 ok000 hb000 hlm000 x (hsub000
      x hfix h1 h2 h3)
      (cube3_dom_pt hdom_all hfix (by linarith) (by linarith [two_le_two_hminus]) (by linarith) (by
        linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus])))
    (fun x hfix h1l h1h h2 h3 => h1s <| hev {ax1} s100 b100 t100 ok100 hs100 hb100 hlm100 x
      (hsub100 x hfix h1l.le h1h h2 h3) (cube3_dom_pt hdom_all hfix h1l.le h1h (by linarith) (by
        linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus]))
      (fun k hk => by simp only [Finset.mem_singleton] at hk; subst hk; exact h1l))
    (fun x hfix h1 h2l h2h h3 => h1s <| hev {ax2} s010 b010 t010 ok010 hs010 hb010 hlm010 x
      (hsub010 x hfix h1 h2l.le h2h h3) (cube3_dom_pt hdom_all hfix (by linarith) (by linarith
        [two_le_two_hminus]) h2l.le h2h (by linarith) (by linarith [two_le_two_hminus]))
      (fun k hk => by simp only [Finset.mem_singleton] at hk; subst hk; exact h2l))
    (fun x hfix h1 h2 h3l h3h => h1s <| hev {ax3} s001 b001 t001 ok001 hs001 hb001 hlm001 x
      (hsub001 x hfix h1 h2 h3l.le h3h) (cube3_dom_pt hdom_all hfix (by linarith) (by linarith
        [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus]) h3l.le h3h)
      (fun k hk => by simp only [Finset.mem_singleton] at hk; subst hk; exact h3l))
    (fun x hfix h1l h1h h2l h2h h3 => hev {ax1, ax2} s110 b110 t110 ok110 hs110 hb110 hlm110 x
      (hsub110 x hfix h1l.le h1h h2l.le h2h h3) (cube3_dom_pt hdom_all hfix h1l.le h1h h2l.le h2h
        (by linarith) (by linarith [two_le_two_hminus]))
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption))
    (fun x hfix h1l h1h h2 h3l h3h => hev {ax1, ax3} s101 b101 t101 ok101 hs101 hb101 hlm101 x
      (hsub101 x hfix h1l.le h1h h2 h3l.le h3h) (cube3_dom_pt hdom_all hfix h1l.le h1h (by linarith)
        (by linarith [two_le_two_hminus]) h3l.le h3h)
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption))
    (fun x hfix h1 h2l h2h h3l h3h => hev {ax2, ax3} s011 b011 t011 ok011 hs011 hb011 hlm011 x
      (hsub011 x hfix h1 h2l.le h2h h3l.le h3h) (cube3_dom_pt hdom_all hfix (by linarith) (by
        linarith [two_le_two_hminus]) h2l.le h2h h3l.le h3h)
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption))
    (fun x hfix h1l h1h h2l h2h h3l h3h => hev {ax1, ax2, ax3} s111 b111 t111 ok111 hs111 hb111
      hlm111 x
      (hsub111 x hfix h1l.le h1h h2l.le h2h h3l.le h3h) (cube3_dom_pt hdom_all hfix h1l.le h1h
        h2l.le h2h h3l.le h3h)
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> assumption))

/-- A band symmetry is one of the `V4` permutations and keeps the three axes apart from the rest. -/
private theorem close_cube3_z2_band_a56_perm {sym : SymGroupKind} {p : Fin 6 → Fin 6}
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
private theorem close_cube3_z2_band_a56_eval (cfg : RestFormulaCfg)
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
  fermat_sym_rad2_face_eval_a56 cfg S sym specs b t hok
    (fun q hq => by
      have hqp : q = p := by
        rcases hp_sym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ <;> cases h1 <;> exact h2
      subst hqp; exact ⟨hlm_p, hpinS⟩)
    hs hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (fun s hsm => by
      rcases hs s hsm with ⟨_, _, rfl⟩ | rfl
      · trivial
      · exact hlm)

/-- Universal 3-axis `Z2`-symmetric cube band closer (6 trees, `cgs = [.rad2Gt2]`). -/
theorem close_cube3_z2_band_a56 (cfg : RestFormulaCfg)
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
    (s010 : List RestDagSpec) (b010 : CBox6) (t010 : RestTree)
    (ok010 : checkRestTreeAnalytic56 (s010.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b010 t010 =
      true)
    (hs010 : ∀ s ∈ s010, (∃ k ∈ ({ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb010 : BoxOK b010) (hlm010 : BoxLmOK cfg b010) (hpin010 : (qrToQ (b010.hi ax1) : ℝ) ≤ 2)
    (hsub010 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → (x i = base i ∨ x i =
      base (p i))) →
      x ax1 = 2 → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 → (tBox b010).mem x)
    (s001 : List RestDagSpec) (b001 : CBox6) (t001 : RestTree)
    (ok001 : checkRestTreeAnalytic56 (s001.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b001 t001 =
      true)
    (hs001 : ∀ s ∈ s001, (∃ k ∈ ({ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb001 : BoxOK b001) (hlm001 : BoxLmOK cfg b001)
    (hsub001 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → x ax1 =
      2 → x ax2 = 2 → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b001).mem x)
    (s110 : List RestDagSpec) (b110 : CBox6) (t110 : RestTree)
    (ok110 : checkRestTreeAnalytic56 (s110.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b110 t110 =
      true)
    (hs110 : ∀ s ∈ s110, (∃ k ∈ ({ax1, ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb110 : BoxOK b110) (hlm110 : BoxLmOK cfg b110)
    (hsub110 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → 2 ≤ x
      ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 → (tBox b110).mem x)
    (s011 : List RestDagSpec) (b011 : CBox6) (t011 : RestTree)
    (ok011 : checkRestTreeAnalytic56 (s011.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b011 t011 =
      true)
    (hs011 : ∀ s ∈ s011, (∃ k ∈ ({ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb011 : BoxOK b011) (hlm011 : BoxLmOK cfg b011) (hpin011 : (qrToQ (b011.hi ax1) : ℝ) ≤ 2)
    (hsub011 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → (x i = base i ∨ x i =
      base (p i))) →
      x ax1 = 2 → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b011).mem
        x)
    (s111 : List RestDagSpec) (b111 : CBox6) (t111 : RestTree)
    (ok111 : checkRestTreeAnalytic56 (s111.map RestDagSpec.toAnalytic) [.rad2Gt2] [] sym b111 t111 =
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
  obtain ⟨hp_v4, hp_ne_ax⟩ := close_cube3_z2_band_a56_perm hp_sym hp_ax
  have hev := close_cube3_z2_band_a56_eval cfg sym p hp_sym hlm_p
  have h1s := fun {a : Fin 6} {x : Fin 6 → ℝ} (r : 0 < restGamma4F cfg x ∨ (∃ k ∈ ({a} : Finset (Fin
    6)), 0 < restDerivTarget k cfg x) ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) =>
    r.imp id (Or.imp (fun ⟨_, hk, hD⟩ => by rw [Finset.mem_singleton.mp hk] at hD; exact hD) id)
  refine fermat_cube3_rad2 cfg ax1 ax2 ax3 h12 h13 h23 hlm123 base hdom_all hlm_all
    (fun x hfix h1 h2 h3 => eval_gamma4_sym_rad2_a56 cfg sym b000 t000 ok000 hb000 hlm000 x (hsub000
      x hfix h1 h2 h3)
      (cube3_dom_pt hdom_all hfix (by linarith) (by linarith [two_le_two_hminus]) (by linarith) (by
        linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus])))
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
        (v4_dom_perm hp_v4 (cube3_dom_pt hdom_all hfix h1l.le h1h (by linarith) (by linarith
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
        subst hk
        rwa [hp_ax.2.1]) hs010 hb010 hlm010 x
      (hsub010 x (fun i hi1 hi2 hi3 => Or.inl (hfix i hi1 hi2 hi3)) h1 h2l.le h2h h3)
      (cube3_dom_pt hdom_all hfix (by linarith) (by linarith [two_le_two_hminus]) h2l.le h2h (by
        linarith) (by linarith [two_le_two_hminus]))
      (fun k hk => by simp only [Finset.mem_singleton] at hk; subst hk; exact h2l))
    (fun x hfix h1 h2 h3l h3h => h1s <| hev {ax3} s001 b001 t001 ok001
      (fun k hk hnk => by
        simp only [Finset.mem_singleton] at hk
        subst hk
        rw [hp_ax.2.2] at hnk
        exact absurd (by simp) hnk)
        hs001 hb001 hlm001 x
      (hsub001 x hfix h1 h2 h3l.le h3h)
      (cube3_dom_pt hdom_all hfix (by linarith) (by linarith [two_le_two_hminus]) (by linarith) (by
        linarith [two_le_two_hminus]) h3l.le h3h)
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
      (cube3_dom_pt hdom_all hfix h1l.le h1h h2l.le h2h (by linarith) (by linarith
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
        (v4_dom_perm hp_v4 (cube3_dom_pt hdom_all hfix h1l.le h1h (by linarith) (by linarith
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
      (cube3_dom_pt hdom_all hfix (by linarith) (by linarith [two_le_two_hminus]) h2l.le h2h h3l.le
        h3h)
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption))
    (fun x hfix h1l h1h h2l h2h h3l h3h => hev {ax1, ax2, ax3} s111 b111 t111 ok111
      (fun k hk hnk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · rw [hp_ax.1] at hnk; exact absurd (by simp) hnk
        · rw [hp_ax.2.1] at hnk; exact absurd (by simp) hnk
        · rw [hp_ax.2.2] at hnk; exact absurd (by simp) hnk)
      hs111 hb111 hlm111 x (hsub111 x hfix h1l.le h1h h2l.le h2h h3l.le h3h)
      (cube3_dom_pt hdom_all hfix h1l.le h1h h2l.le h2h h3l.le h3h)
      (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> assumption))

/-! ## 1. `nliRestQITNPEA1_1_1` (6 bands × 3 sequential 1D pins + `s4Swap14b`) -/

private noncomputable def cfgQ1 (d : Nat) (lm : Fin 6 → Bool) : RestFormulaCfg :=
  ⟨⟨1, d⟩, lm, ⟨0, 0⟩, ⟨-57, 9999⟩, false⟩

private theorem cfgQ1_eq (d : Nat) (lm : Fin 6 → Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfgQ1 d lm) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / ((d + 1 : Nat) : ℝ) - 0.0057 := by
  unfold restGamma4F cfgQ1; simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num;
    ring

private theorem upd_vec6_1 (a b c d e f v : ℝ) : Function.update (vec6 a b c d e f) 1 v = vec6 a v c
  d e f := by funext i; fin_cases i <;> rfl
private theorem upd_vec6_3 (a b c d e f v : ℝ) : Function.update (vec6 a b c d e f) 3 v = vec6 a b c
  v e f := by funext i; fin_cases i <;> rfl
private theorem upd_vec6_4 (a b c d e f v : ℝ) : Function.update (vec6 a b c d e f) 4 v = vec6 a b c
  d v f := by funext i; fin_cases i <;> rfl
private theorem upd_vec6_5 (a b c d e f v : ℝ) : Function.update (vec6 a b c d e f) 5 v = vec6 a b c
  d e v := by funext i; fin_cases i <;> rfl

/-- Compact rational interval code for decidable sub-box membership checks. -/
private def rngLoN : Bool → Int | true => 4927 | false => 63
private def rngLoD : Bool → Nat | true => 2000 | false => 25
private def rngHiN (s8 : Bool) : Bool → Int | true => 63 | false => if s8 then 22627417 else 6627
private def rngHiD (s8 : Bool) : Bool → Nat | true => 25 | false => if s8 then 8000000 else 2500
private theorem rngLoD_pos (b : Bool) : 0 < rngLoD b := by cases b <;> decide
private theorem rngHiD_pos (e b : Bool) : 0 < rngHiD e b := by cases e <;> cases b <;> decide

private theorem rng_bounds (s8 b : Bool) {a : ℝ}
    (h : if b then 2 * hminus ≤ a ∧ a ≤ 2 * h0 else 2 * h0 ≤ a ∧ a ≤ (if s8 then Real.sqrt 8 else 2
      * hplus)) :
    (rngLoN b : ℝ) / rngLoD b ≤ a ∧ a ≤ (rngHiN s8 b : ℝ) / rngHiD s8 b := by
  cases b <;> cases s8 <;> simp only [rngLoN, rngLoD, rngHiN, rngHiD, Bool.false_eq_true,
    ↓reduceIte] at h ⊢ <;>
    exact ⟨by linarith [two_hminus_lo_rat, two_h0_rat], by linarith [two_h0_rat, two_hplus_rat,
      sqrt8_le_rat]⟩

private theorem qitnpea_band : ∀ (b0 b2 b3 : Bool) (a1 a2 a3 a4 a5 a6 : ℝ),
      (if b0 then 2 * hminus ≤ a1 ∧ a1 ≤ 2 * h0 else 2 * h0 ≤ a1 ∧ a1 ≤ 2 * hplus) →
      (if b2 then 2 * hminus ≤ a3 ∧ a3 ≤ 2 * h0 else 2 * h0 ≤ a3 ∧ a3 ≤ 2 * hplus) →
      (if b3 then 2 * hminus ≤ a4 ∧ a4 ≤ 2 * h0 else 2 * h0 ≤ a4 ∧ a4 ≤ 2 * hplus) →
      2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      ∀ (b_d2 : CBox6) (t_d2 : RestTree) (b_d5 : CBox6) (t_d5 : RestTree)
        (b_d6 : CBox6) (t_d6 : RestTree) (b_3d : CBox6) (t_3d : RestTree),
      let cfg := cfgQ1 2 (vec6 b0 true b2 b3 true true)
      checkRestTreeAnalytic56 ([.deriv 1 cfg].map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b_d2
        t_d2 = true →
      checkRestTreeAnalytic56 ([.deriv 4 cfg].map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b_d5
        t_d5 = true →
      checkRestTreeAnalytic56 ([.deriv 5 cfg].map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b_d6
        t_d6 = true →
      checkRestTreeAnalytic56 [.gamma4 cfg] [.rad2Gt2] [] .id b_3d t_3d = true →
      checkBoxOK b_d2 = true → checkBoxLm cfg.lmMask b_d2 = true →
      checkBoxOK b_d5 = true → checkBoxLm cfg.lmMask b_d5 = true →
      checkBoxOK b_d6 = true → checkBoxLm cfg.lmMask b_d6 = true →
      checkBoxOK b_3d = true → checkBoxLm cfg.lmMask b_3d = true →
      checkSubBox b_d2 (vec6 (rngLoN b0) 2 (rngLoN b2) (rngLoN b3) 2 2) (vec6 (rngLoD b0) 1 (rngLoD
        b2) (rngLoD b3) 1 1)
        (vec6 (rngHiN false b0) 15397 (rngHiN false b2) (rngHiN false b3) 15397 15397) (vec6 (rngHiD
          false b0) 6250 (rngHiD false b2) (rngHiD false b3) 6250 6250) = true →
      checkSubBox b_d5 (vec6 (rngLoN b0) 2 (rngLoN b2) (rngLoN b3) 2 2) (vec6 (rngLoD b0) 1 (rngLoD
        b2) (rngLoD b3) 1 1)
        (vec6 (rngHiN false b0) 2 (rngHiN false b2) (rngHiN false b3) 15397 15397) (vec6 (rngHiD
          false b0) 1 (rngHiD false b2) (rngHiD false b3) 6250 6250) = true →
      checkSubBox b_d6 (vec6 (rngLoN b0) 2 (rngLoN b2) (rngLoN b3) 2 2) (vec6 (rngLoD b0) 1 (rngLoD
        b2) (rngLoD b3) 1 1)
        (vec6 (rngHiN false b0) 2 (rngHiN false b2) (rngHiN false b3) 2 15397) (vec6 (rngHiD false
          b0) 1 (rngHiD false b2) (rngHiD false b3) 1 6250) = true →
      checkSubBox b_3d (vec6 (rngLoN b0) 2 (rngLoN b2) (rngLoN b3) 2 2) (vec6 (rngLoD b0) 1 (rngLoD
        b2) (rngLoD b3) 1 1)
        (vec6 (rngHiN false b0) 2 (rngHiN false b2) (rngHiN false b3) 2 2) (vec6 (rngHiD false b0) 1
          (rngHiD false b2) (rngHiD false b3) 1 1) = true →
      gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun / (1 + 1 + 1) > 0.0057 ∨ yOfX rad2X a1 a2 a3 a4 a5 a6 > 2
        := by
  intro b0 b2 b3 a1 a2 a3 a4 a5 a6 hb0 hb2 hb3 ha2l ha2h ha5l ha5h ha6l ha6h
    b_d2 t_d2 b_d5 t_d5 b_d6 t_d6 b_3d t_3d cfg ok2 ok5 ok6 ok3
    hb2' hlm2 hb5' hlm5 hb6' hlm6 hb3' hlm3 hsub2 hsub5 hsub6 hsub3
  have ha1_r := rng_bounds false b0 (by simpa using hb0)
  have ha3_r := rng_bounds false b2 (by simpa using hb2)
  have ha4_r := rng_bounds false b3 (by simpa using hb3)
  have ha1_rng : 2 * hminus ≤ a1 ∧ a1 ≤ 2 * hplus := by cases b0 <;> simp at hb0 <;> exact ⟨by
    linarith [two_hminus_lt_two_h0], by linarith [two_h0_lt_two_hplus]⟩
  have ha3_rng : 2 * hminus ≤ a3 ∧ a3 ≤ 2 * hplus := by cases b2 <;> simp at hb2 <;> exact ⟨by
    linarith [two_hminus_lt_two_h0], by linarith [two_h0_lt_two_hplus]⟩
  have ha4_rng : 2 * hminus ≤ a4 ∧ a4 ≤ 2 * hplus := by cases b3 <;> simp at hb3 <;> exact ⟨by
    linarith [two_hminus_lt_two_h0], by linarith [two_h0_lt_two_hplus]⟩
  have hdom_mk : ∀ c2 c5 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2
    * hminus →
      RestCornerDom (vec6 a1 c2 a3 a4 c5 c6) := fun c2 c5 c6 hc2l hc2h hc5l hc5h hc6l hc6h =>
    restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by
      simp only [vec6]
      linarith [two_hplus_eq]) fun i => by
      fin_cases i <;> simp only [vec6] <;>
        first | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans ha1_rng.2
          two_hplus_le_sqrt8⟩
              | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans ha3_rng.2
                two_hplus_le_sqrt8⟩
              | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans ha4_rng.2
                two_hplus_le_sqrt8⟩
              | exact ⟨by assumption, le_trans (by assumption) two_hminus_le_sqrt8⟩
  have hlm_mk : ∀ c2 c5 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2
    * hminus →
      ∀ i, if cfg.lmMask i then vec6 a1 c2 a3 a4 c5 c6 i ≤ 2 * h0 else 2 * h0 ≤ vec6 a1 c2 a3 a4
        c5 c6 i :=
    fun c2 c5 c6 hc2l hc2h hc5l hc5h hc6l hc6h i => by
      fin_cases i <;> simp [cfg, cfgQ1, vec6]
      · cases b0 <;> simp at hb0 ⊢ <;> linarith
      · linarith [two_hminus_lt_two_h0]
      · cases b2 <;> simp at hb2 ⊢ <;> linarith
      · cases b3 <;> simp at hb3 ⊢ <;> linarith
      · linarith [two_hminus_lt_two_h0]
      · linarith [two_hminus_lt_two_h0]
  have hD_pos : ∀ {d2 d5 d6 : Nat}, 0 < d2 → 0 < d5 → 0 < d6 →
      ∀ i : Fin 6, 0 < vec6 (rngLoD b0) 1 (rngLoD b2) (rngLoD b3) 1 1 i ∧
        0 < vec6 (rngHiD false b0) d2 (rngHiD false b2) (rngHiD false b3) d5 d6 i := fun h2 h5 h6
          i => by
    fin_cases i <;> simp only [vec6] <;>
      first | exact ⟨rngLoD_pos _, rngHiD_pos _ _⟩ | exact ⟨by norm_num, by omega⟩
  have h3 := eval_gamma4_sym_rad2_a56 cfg .id b_3d t_3d ok3 (boxOK_of_check hb3')
    (boxLmOK_of_check hlm3)
    (vec6 a1 2 a3 a4 2 2)
    (tBox_mem_of_check (hD_pos (by norm_num) (by norm_num) (by norm_num)) hsub3 fun i => by
      fin_cases i <;> simp only [vec6] <;> first | exact ha1_r | exact ha3_r | exact ha4_r |
        norm_num)
    (hdom_mk 2 2 2 le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl two_le_two_hminus)
  have h6 := pin_one_id_a56 cfg 5 rfl [.deriv 5 cfg] b_d6 t_d6 ok6
    (fun _ hs => Or.inl (List.mem_singleton.mp hs))
    (boxOK_of_check hb6') (boxLmOK_of_check hlm6) (vec6 a1 2 a3 a4 2 a6) ⟨ha6l, ha6h⟩
    (fun v hvl hvh => by
      rw [upd_vec6_5]
      exact hdom_mk 2 2 v le_rfl two_le_two_hminus le_rfl
        two_le_two_hminus hvl hvh)
    (fun v hvl hvh => by
      rw [upd_vec6_5]
      exact hlm_mk 2 2 v le_rfl two_le_two_hminus le_rfl
        two_le_two_hminus hvl hvh)
    (fun v hvl hvh => by
      rw [upd_vec6_5]
      exact tBox_mem_of_check (hD_pos (by norm_num) (by norm_num) (by norm_num)) hsub6 fun i => by
        fin_cases i <;> simp only [vec6] <;> first | exact ha1_r | exact ha3_r | exact ha4_r |
          exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩ | norm_num)
    (by rw [upd_vec6_5]; exact h3)
  have h5 := pin_one_id_a56 cfg 4 rfl [.deriv 4 cfg] b_d5 t_d5 ok5
    (fun _ hs => Or.inl (List.mem_singleton.mp hs))
    (boxOK_of_check hb5') (boxLmOK_of_check hlm5) (vec6 a1 2 a3 a4 a5 a6) ⟨ha5l, ha5h⟩
    (fun v hvl hvh => by
      rw [upd_vec6_4]
      exact hdom_mk 2 v a6 le_rfl two_le_two_hminus hvl hvh
        ha6l ha6h)
    (fun v hvl hvh => by
      rw [upd_vec6_4]
      exact hlm_mk 2 v a6 le_rfl two_le_two_hminus hvl hvh
        ha6l ha6h)
    (fun v hvl hvh => by
      rw [upd_vec6_4]
      exact tBox_mem_of_check (hD_pos (by norm_num) (by norm_num) (by norm_num)) hsub5 fun i => by
        fin_cases i <;> simp only [vec6] <;> first | exact ha1_r | exact ha3_r | exact ha4_r |
          exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩ | norm_num)
    (by rw [upd_vec6_4]; exact h6)
  have h2 := pin_one_id_a56 cfg 1 rfl [.deriv 1 cfg] b_d2 t_d2 ok2
    (fun _ hs => Or.inl (List.mem_singleton.mp hs))
    (boxOK_of_check hb2') (boxLmOK_of_check hlm2) (vec6 a1 a2 a3 a4 a5 a6) ⟨ha2l, ha2h⟩
    (fun v hvl hvh => by
      rw [upd_vec6_1]
      exact hdom_mk v a5 a6 hvl hvh ha5l ha5h ha6l ha6h)
        (fun v hvl hvh => by rw [upd_vec6_1]; exact hlm_mk v a5 a6 hvl hvh ha5l ha5h ha6l ha6h)
    (fun v hvl hvh => by
      rw [upd_vec6_1]
      exact tBox_mem_of_check (hD_pos (by norm_num) (by norm_num) (by norm_num)) hsub2 fun i => by
        fin_cases i <;> simp only [vec6] <;> first | exact ha1_r | exact ha3_r | exact ha4_r |
          exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩)
    (by rw [upd_vec6_1]; exact h5)
  rcases h2 with hF | hR
  · rw [cfgQ1_eq] at hF; left; norm_num at hF ⊢; linarith
  · exact Or.inr hR

theorem nliRestQITNPEA1At1At1 : bank_QITNPEA1_1_1 := by
  open Kepler.Nli.RestCompact.Shards.nliRestQITNPEA1At1At1 in
  unfold bank_QITNPEA1_1_1 bankQITNPEA1tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bankQITNPEA1lo, bankQITNPEA1hi, bankGenMid, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
    at h3l h3h h4l h4h ⊢
  have hb110 : ∀ a1 a2 a3 a4 a5 a6, 2 * hminus ≤ a1 → a1 ≤ 2 * h0 → 2 * hminus ≤ a3 → a3 ≤ 2 * h0 →
      2 * h0 ≤ a4 → a4 ≤ 2 * hplus → 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 →
        a6 ≤ 2 * hminus →
      gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun / (1 + 1 + 1) > 0.0057 ∨ yOfX rad2X a1 a2 a3 a4 a5 a6 > 2
        :=
    fun a1 a2 a3 a4 a5 a6 ha1l ha1h ha3l ha3h ha4l ha4h ha2l ha2h ha5l ha5h ha6l ha6h =>
      qitnpea_band true true false a1 a2 a3 a4 a5 a6
        ⟨ha1l, ha1h⟩ ⟨ha3l, ha3h⟩ ⟨ha4l, ha4h⟩ ha2l ha2h ha5l
        ha5h ha6l ha6h
        b110D2FBox b110D2FTree b110D5FBox b110D5FTree b110D6FBox b110D6FTree
          b110At3DFBox b110At3DFTree
        b110_d2F_ok b110_d5F_ok b110_d6F_ok b110_3D_F_ok
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide)
        (by decide) (by decide) (by decide) (by decide)
  have hb100 : ∀ a1 a2 a3 a4 a5 a6, 2 * hminus ≤ a1 → a1 ≤ 2 * h0 → 2 * h0 ≤ a3 → a3 ≤ 2 * hplus →
      2 * h0 ≤ a4 → a4 ≤ 2 * hplus → 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 →
        a6 ≤ 2 * hminus →
      gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun / (1 + 1 + 1) > 0.0057 ∨ yOfX rad2X a1 a2 a3 a4 a5 a6 > 2
        :=
    fun a1 a2 a3 a4 a5 a6 ha1l ha1h ha3l ha3h ha4l ha4h ha2l ha2h ha5l ha5h ha6l ha6h =>
      qitnpea_band true false false a1 a2 a3 a4 a5 a6
        ⟨ha1l, ha1h⟩ ⟨ha3l, ha3h⟩ ⟨ha4l, ha4h⟩ ha2l ha2h ha5l
        ha5h ha6l ha6h
        b100D2FBox b100D2FTree b100D5FBox b100D5FTree b100D6FBox b100D6FTree
          b100At3DFBox b100At3DFTree
        b100_d2F_ok b100_d5F_ok b100_d6F_ok b100_3D_F_ok
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide)
        (by decide) (by decide) (by decide) (by decide)
  by_cases hy1 : y1 ≤ 2 * h0
  · by_cases hy3 : y3 ≤ 2 * h0
    · by_cases hy4 : y4 ≤ 2 * h0
      · exact qitnpea_band true true true y1 y2 y3 y4 y5 y6 ⟨h1l, hy1⟩ ⟨h3l, hy3⟩ ⟨h4l, hy4⟩ h2l h2h
          h5l h5h h6l h6h
          b111D2FBox b111D2FTree b111D5FBox b111D5FTree b111D6FBox b111D6FTree
            b111At3DFBox b111At3DFTree
          b111_d2F_ok b111_d5F_ok b111_d6F_ok b111_3D_F_ok
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
            decide)
          (by decide) (by decide) (by decide) (by decide)
      · exact hb110 y1 y2 y3 y4 y5 y6 h1l hy1 h3l hy3 (le_of_not_ge hy4) h4h h2l h2h h5l h5h h6l h6h
    · by_cases hy4 : y4 ≤ 2 * h0
      · exact qitnpea_band true false true y1 y2 y3 y4 y5 y6
          ⟨h1l, hy1⟩ ⟨le_of_not_ge hy3, h3h⟩ ⟨h4l, hy4⟩ h2l h2h h5l h5h h6l h6h
          b101D2FBox b101D2FTree b101D5FBox b101D5FTree b101D6FBox b101D6FTree
            b101At3DFBox b101At3DFTree
          b101_d2F_ok b101_d5F_ok b101_d6F_ok b101_3D_F_ok
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
            decide)
          (by decide) (by decide) (by decide) (by decide)
      · exact hb100 y1 y2 y3 y4 y5 y6 h1l hy1 (le_of_not_ge hy3) h3h (le_of_not_ge hy4) h4h h2l h2h
          h5l h5h h6l h6h
  · by_cases hy3 : y3 ≤ 2 * h0
    · by_cases hy4 : y4 ≤ 2 * h0
      · have hr := hb110 y4 y5 y3 y1 y2 y6 h4l hy4 h3l hy3 (le_of_not_ge hy1) h1h h5l h5h h2l h2h
            h6l h6h
        rwa [gamma4fgcy_s4Swap14b, rad2X_s4Swap14b] at hr
      · exact qitnpea_band false true false y1 y2 y3 y4 y5 y6 ⟨le_of_not_ge hy1, h1h⟩ ⟨h3l, hy3⟩
          ⟨le_of_not_ge hy4, h4h⟩ h2l h2h h5l h5h h6l h6h
          b010D2FBox b010D2FTree b010D5FBox b010D5FTree b010D6FBox b010D6FTree
            b010At3DFBox b010At3DFTree
          b010_d2F_ok b010_d5F_ok b010_d6F_ok b010_3D_F_ok
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
            decide)
          (by decide) (by decide) (by decide) (by decide)
    · by_cases hy4 : y4 ≤ 2 * h0
      · have hr := hb100 y4 y5 y3 y1 y2 y6 h4l hy4 (le_of_not_ge hy3) h3h (le_of_not_ge hy1) h1h h5l
            h5h h2l h2h h6l h6h
        rwa [gamma4fgcy_s4Swap14b, rad2X_s4Swap14b] at hr
      · exact qitnpea_band false false false y1 y2 y3 y4 y5 y6
          ⟨le_of_not_ge hy1, h1h⟩ ⟨le_of_not_ge hy3, h3h⟩ ⟨le_of_not_ge hy4, h4h⟩
          h2l h2h h5l h5h h6l h6h
          b000D2FBox b000D2FTree b000D5FBox b000D5FTree b000D6FBox b000D6FTree
            b000At3DFBox b000At3DFTree
          b000_d2F_ok b000_d5F_ok b000_d6F_ok b000_3D_F_ok
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
            decide)
          (by decide) (by decide) (by decide) (by decide)

/-! ## 2. `nliRestZTGIJCF4_1_0_0_0` (4 bands × 4 sequential 1D pins `d4 → d2 → d5 → d6 → 2D_F`) -/

/-- Configure the W0B residual at coefficient one over the given denominator and the selected
length branches. -/
noncomputable def cfgZ (d : Nat) (lm : Fin 6 → Bool) : RestFormulaCfg :=
  ⟨⟨1, d⟩, lm, ⟨445813, 9999999⟩, ⟨-112061, 1999999⟩, false⟩

theorem cfgZ_eq (d : Nat) (lm : Fin 6 → Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfgZ d lm) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / ((d + 1 : Nat) : ℝ) -
        (aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6) := by
  unfold restGamma4F cfgZ aSpine5 bSpine5
  simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

theorem nliRestZTGIJCF4At1At0At0At0 : bankZTGIJCF4At1At0At0At0 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4At1At0At0At0 in
  unfold bankZTGIJCF4At1At0At0At0 bankZTGIJCF4tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bankZTGIJCF4lo, bankZTGIJCF4hi, bankGenMid, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide] at h3l h3h h4l h4h h5l h5h h6l h6h ⊢
  have hband : ∀ (b0 b2 : Bool)
      (b_d4 : CBox6) (t_d4 : RestTree) (b_d2 : CBox6) (t_d2 : RestTree)
      (b_d5 : CBox6) (t_d5 : RestTree) (b_d6 : CBox6) (t_d6 : RestTree)
      (b_2d : CBox6) (t_2d : RestTree),
      (if b0 then 2 * hminus ≤ y1 ∧ y1 ≤ 2 * h0 else 2 * h0 ≤ y1 ∧ y1 ≤ 2 * hplus) →
      (if b2 then 2 * hminus ≤ y3 ∧ y3 ≤ 2 * h0 else 2 * h0 ≤ y3 ∧ y3 ≤ Real.sqrt 8) →
      let cfg := cfgZ 1 (vec6 b0 true b2 true true true)
      checkRestTreeAnalytic56 ([.deriv 3 cfg].map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b_d4
        t_d4 = true →
      checkRestTreeAnalytic56 ([.deriv 1 cfg].map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b_d2
        t_d2 = true →
      checkRestTreeAnalytic56 ([.deriv 4 cfg, .gamma4 cfg].map RestDagSpec.toAnalytic) [.rad2Gt2] []
        .id b_d5 t_d5 = true →
      checkRestTreeAnalytic56 ([.deriv 5 cfg, .gamma4 cfg].map RestDagSpec.toAnalytic) [.rad2Gt2] []
        .id b_d6 t_d6 = true →
      checkRestTreeAnalytic56 [.gamma4 cfg] [.rad2Gt2] [] .id b_2d t_2d = true →
      checkBoxOK b_d4 = true → checkBoxLm cfg.lmMask b_d4 = true →
      checkBoxOK b_d2 = true → checkBoxLm cfg.lmMask b_d2 = true →
      checkBoxOK b_d5 = true → checkBoxLm cfg.lmMask b_d5 = true →
      checkBoxOK b_d6 = true → checkBoxLm cfg.lmMask b_d6 = true →
      checkBoxOK b_2d = true → checkBoxLm cfg.lmMask b_2d = true →
      checkSubBox b_d4 (vec6 (rngLoN b0) 2 (rngLoN b2) 2 2 2) (vec6 (rngLoD b0) 1 (rngLoD b2) 1 1 1)
        (vec6 (rngHiN false b0) 15397 (rngHiN true b2) 15397 15397 15397) (vec6 (rngHiD false b0)
          6250 (rngHiD true b2) 6250 6250 6250) = true →
      checkSubBox b_d2 (vec6 (rngLoN b0) 2 (rngLoN b2) 2 2 2) (vec6 (rngLoD b0) 1 (rngLoD b2) 1 1 1)
        (vec6 (rngHiN false b0) 15397 (rngHiN true b2) 2 15397 15397) (vec6 (rngHiD false b0) 6250
          (rngHiD true b2) 1 6250 6250) = true →
      checkSubBox b_d5 (vec6 (rngLoN b0) 2 (rngLoN b2) 2 2 2) (vec6 (rngLoD b0) 1 (rngLoD b2) 1 1 1)
        (vec6 (rngHiN false b0) 2 (rngHiN true b2) 2 15397 15397) (vec6 (rngHiD false b0) 1 (rngHiD
          true b2) 1 6250 6250) = true →
      checkSubBox b_d6 (vec6 (rngLoN b0) 2 (rngLoN b2) 2 2 2) (vec6 (rngLoD b0) 1 (rngLoD b2) 1 1 1)
        (vec6 (rngHiN false b0) 2 (rngHiN true b2) 2 2 15397) (vec6 (rngHiD false b0) 1 (rngHiD true
          b2) 1 1 6250) = true →
      checkSubBox b_2d (vec6 (rngLoN b0) 2 (rngLoN b2) 2 2 2) (vec6 (rngLoD b0) 1 (rngLoD b2) 1 1 1)
        (vec6 (rngHiN false b0) 2 (rngHiN true b2) 2 2 2) (vec6 (rngHiD false b0) 1 (rngHiD true b2)
          1 1 1) = true →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (1 + 1 + 0 + 0 + 0) +
        (if 1 + 1 + 0 + 0 + 0 = (2 : ℝ) ∧ False then 1 else 0) * betaBumpLb >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
    intro b0 b2 b_d4 t_d4 b_d2 t_d2 b_d5 t_d5 b_d6 t_d6 b_2d t_2d hb0 hb2 cfg
      ok4 ok2 ok5 ok6 ok2d hb4 hlm4 hb2' hlm2 hb5 hlm5 hb6 hlm6 hb2d hlm2d
      hsub4 hsub2 hsub5 hsub6 hsub2d
    have hy1_r := rng_bounds false b0 (by simpa using hb0)
    have hy3_r := rng_bounds true b2 (by simpa using hb2)
    have hdom_mk : ∀ c2 c4 c5 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c4 → c4 ≤ 2 * hminus →
        2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus → RestCornerDom (vec6 y1 c2 y3 c4 c5 c6)
          :=
      fun c2 c4 c5 c6 hc2l hc2h hc4l hc4h hc5l hc5h hc6l hc6h =>
        restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by
        simp only [vec6]
        linarith [two_hplus_eq]) fun i => by
          fin_cases i <;> simp only [vec6] <;>
            first | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans h1h two_hplus_le_sqrt8⟩
                  | exact ⟨by linarith [nb17_two_hminus_bounds.1], h3h⟩
                  | exact ⟨by assumption, le_trans (by assumption) two_hminus_le_sqrt8⟩
    have hlm_mk : ∀ c2 c4 c5 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c4 → c4 ≤ 2 * hminus →
        2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus →
        ∀ i, if cfg.lmMask i then vec6 y1 c2 y3 c4 c5 c6 i ≤ 2 * h0 else 2 * h0 ≤ vec6 y1 c2 y3 c4
          c5 c6 i :=
      fun c2 c4 c5 c6 hc2l hc2h hc4l hc4h hc5l hc5h hc6l hc6h i => by
        fin_cases i <;> simp [cfg, cfgZ, vec6]
        · cases b0 <;> simp at hb0 ⊢ <;> linarith
        · linarith [two_hminus_lt_two_h0]
        · cases b2 <;> simp at hb2 ⊢ <;> linarith
        · linarith [two_hminus_lt_two_h0]
        · linarith [two_hminus_lt_two_h0]
        · linarith [two_hminus_lt_two_h0]
    have hD_pos : ∀ {d2 d4 d5 d6 : Nat}, 0 < d2 → 0 < d4 → 0 < d5 → 0 < d6 →
        ∀ i : Fin 6, 0 < vec6 (rngLoD b0) 1 (rngLoD b2) 1 1 1 i ∧
          0 < vec6 (rngHiD false b0) d2 (rngHiD true b2) d4 d5 d6 i := fun h2 h4 h5 h6 i => by
      fin_cases i <;> simp only [vec6] <;>
        first | exact ⟨rngLoD_pos _, rngHiD_pos _ _⟩ | exact ⟨by norm_num, by omega⟩
    have hf := eval_gamma4_sym_rad2_a56 cfg .id b_2d t_2d ok2d (boxOK_of_check hb2d)
      (boxLmOK_of_check hlm2d)
      (vec6 y1 2 y3 2 2 2)
      (tBox_mem_of_check (hD_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hsub2d fun
        i => by
        fin_cases i <;> simp only [vec6] <;> first | exact hy1_r | exact hy3_r | norm_num)
      (hdom_mk 2 2 2 2 le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl two_le_two_hminus
        le_rfl two_le_two_hminus)
    have h6 := pin_one_id_a56 cfg 5 rfl [.deriv 5 cfg, .gamma4 cfg] b_d6 t_d6 ok6 (fun _ hs => by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hs)
      (boxOK_of_check hb6) (boxLmOK_of_check hlm6) (vec6 y1 2 y3 2 2 y6) ⟨h6l, h6h⟩
      (fun v hvl hvh => by
        rw [upd_vec6_5]
        exact hdom_mk 2 2 2 v le_rfl two_le_two_hminus le_rfl
          two_le_two_hminus le_rfl two_le_two_hminus hvl hvh)
      (fun v hvl hvh => by
        rw [upd_vec6_5]
        exact hlm_mk 2 2 2 v le_rfl two_le_two_hminus le_rfl
          two_le_two_hminus le_rfl two_le_two_hminus hvl hvh)
      (fun v hvl hvh => by
        rw [upd_vec6_5]
        exact tBox_mem_of_check (hD_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          hsub6 fun i => by
          fin_cases i <;> simp only [vec6] <;> first | exact hy1_r | exact hy3_r | exact ⟨by
            norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩ | norm_num)
      (by rw [upd_vec6_5]; exact hf)
    have h5 := pin_one_id_a56 cfg 4 rfl [.deriv 4 cfg, .gamma4 cfg] b_d5 t_d5 ok5 (fun _ hs => by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hs)
      (boxOK_of_check hb5) (boxLmOK_of_check hlm5) (vec6 y1 2 y3 2 y5 y6) ⟨h5l, h5h⟩
      (fun v hvl hvh => by
        rw [upd_vec6_4]
        exact hdom_mk 2 2 v y6 le_rfl two_le_two_hminus le_rfl
          two_le_two_hminus hvl hvh h6l h6h)
      (fun v hvl hvh => by
        rw [upd_vec6_4]
        exact hlm_mk 2 2 v y6 le_rfl two_le_two_hminus le_rfl
          two_le_two_hminus hvl hvh h6l h6h)
      (fun v hvl hvh => by
        rw [upd_vec6_4]
        exact tBox_mem_of_check (hD_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          hsub5 fun i => by
          fin_cases i <;> simp only [vec6] <;> first | exact hy1_r | exact hy3_r | exact ⟨by
            norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩ | norm_num)
      (by rw [upd_vec6_4]; exact h6)
    have h2 := pin_one_id_a56 cfg 1 rfl [.deriv 1 cfg] b_d2 t_d2 ok2
      (fun _ hs => Or.inl (List.mem_singleton.mp hs))
      (boxOK_of_check hb2') (boxLmOK_of_check hlm2) (vec6 y1 y2 y3 2 y5 y6) ⟨h2l, h2h⟩
      (fun v hvl hvh => by
        rw [upd_vec6_1]
        exact hdom_mk v 2 y5 y6 hvl hvh le_rfl two_le_two_hminus
          h5l h5h h6l h6h)
      (fun v hvl hvh => by
        rw [upd_vec6_1]
        exact hlm_mk v 2 y5 y6 hvl hvh le_rfl two_le_two_hminus
          h5l h5h h6l h6h)
      (fun v hvl hvh => by
        rw [upd_vec6_1]
        exact tBox_mem_of_check (hD_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          hsub2 fun i => by
          fin_cases i <;> simp only [vec6] <;> first | exact hy1_r | exact hy3_r | exact ⟨by
            norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩ | norm_num)
      (by rw [upd_vec6_1]; exact h5)
    have h4 := pin_one_id_a56 cfg 3 rfl [.deriv 3 cfg] b_d4 t_d4 ok4
      (fun _ hs => Or.inl (List.mem_singleton.mp hs))
      (boxOK_of_check hb4) (boxLmOK_of_check hlm4) (vec6 y1 y2 y3 y4 y5 y6) ⟨h4l, h4h⟩
      (fun v hvl hvh => by
        rw [upd_vec6_3]
        exact hdom_mk y2 v y5 y6 h2l h2h hvl hvh h5l h5h h6l
          h6h)
      (fun v hvl hvh => by rw [upd_vec6_3]; exact hlm_mk y2 v y5 y6 h2l h2h hvl hvh h5l h5h h6l h6h)
      (fun v hvl hvh => by
        rw [upd_vec6_3]
        exact tBox_mem_of_check (hD_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          hsub4 fun i => by
          fin_cases i <;> simp only [vec6] <;> first | exact hy1_r | exact hy3_r | exact ⟨by
            norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩)
      (by rw [upd_vec6_3]; exact h2)
    rcases h4 with hF | hR
    · rw [cfgZ_eq] at hF; left; norm_num at hF ⊢; linarith
    · exact Or.inr hR
  by_cases hy1 : y1 ≤ 2 * h0
  · by_cases hy3 : y3 ≤ 2 * h0
    · exact hband true true b11D4FBox b11D4FTree b11D2FBox b11D2FTree
        b11D5FBox b11D5FTree b11D6FBox b11D6FTree b11At2DFBox b11At2DFTree ⟨h1l, hy1⟩
          ⟨h3l, hy3⟩
        b11_d4F_ok b11_d2F_ok b11_d5F_ok b11_d6F_ok b11_2D_F_ok
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hband true false b10D4FBox b10D4FTree b10D2FBox b10D2FTree
        b10D5FBox b10D5FTree b10D6FBox b10D6FTree b10At2DFBox b10At2DFTree ⟨h1l, hy1⟩
          ⟨le_of_not_ge hy3, h3h⟩
        b10_d4F_ok b10_d2F_ok b10_d5F_ok b10_d6F_ok b10_2D_F_ok
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
  · by_cases hy3 : y3 ≤ 2 * h0
    · exact hband false true b01D4FBox b01D4FTree b01D2FBox b01D2FTree
        b01D5FBox b01D5FTree b01D6FBox b01D6FTree b01At2DFBox b01At2DFTree ⟨le_of_not_ge
          hy1, h1h⟩ ⟨h3l, hy3⟩
        b01_d4F_ok b01_d2F_ok b01_d5F_ok b01_d6F_ok b01_2D_F_ok
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hband false false b00D4FBox b00D4FTree b00D2FBox b00D2FTree
        b00D5FBox b00D5FTree b00D6FBox b00D6FTree b00At2DFBox b00At2DFTree ⟨le_of_not_ge
          hy1, h1h⟩ ⟨le_of_not_ge hy3, h3h⟩
        b00_d4F_ok b00_d2F_ok b00_d5F_ok b00_d6F_ok b00_2D_F_ok
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)

end Kepler.Nli.RestCompact.CloseW0B
