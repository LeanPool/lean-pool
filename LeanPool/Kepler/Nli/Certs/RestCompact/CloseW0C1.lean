/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0B
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.NliRestZTGIJCF41100

/-!
# Close W0C1

Kepler.Nli.RestCompact.CloseW0C1 — Unconditional True-Standard-Three Closure
of `nliRestZTGIJCF4_1_1_0_0` (8 bands x 8 `.id` cube trees on `{1, 4, 5}`)
+ 5 Group-B/C L0 `V4`-symmetry closures:
- `nliRestGLFVCVK4y4crit` (`cOxIdx1` of `QITNPEA1_1_1`)
- `nliRestZTGIJCF4_0_0_0_1` (`cOxIdx2` of `ZTGIJCF4_1_0_0_0`)
- `nliRestZTGIJCF4_0_0_1_0` (`cOxIdx3` of `ZTGIJCF4_1_0_0_0`)
- `nliRestZTGIJCF4_0_1_0_1` (`cOxIdx2` of `ZTGIJCF4_1_1_0_0`)
- `nliRestZTGIJCF4_0_1_1_0` (`cOxIdx3` of `ZTGIJCF4_1_1_0_0`)

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW0C1

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0
open Kepler.Nli.RestCompact.CloseW0B


private def qrLeRat (q : OxI.QR) (num : Int) (den : Nat) : Bool :=
  decide (q.n * den ≤ num * (q.d + 1))

private def ratLeQr (num : Int) (den : Nat) (q : OxI.QR) : Bool :=
  decide (num * (q.d + 1) ≤ q.n * den)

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

private theorem boxLmOK_of_check {cfg : RestFormulaCfg} {lm : Fin 6 → Bool} (hlm : cfg.lmMask = lm)
    {b : CBox6} (h : checkBoxLm lm b = true) : BoxLmOK cfg b := fun x hx i => by
  subst hlm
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

private def ztgLoN (b0 b2 b3 : Bool) : Fin 6 → Int
  | 0 => if b0 then 4927 else 63
  | 1 => 2
  | 2 => if b2 then 4927 else 63
  | 3 => if b3 then 4927 else 63
  | 4 => 2
  | 5 => 2

private def ztgLoD (b0 b2 b3 : Bool) : Fin 6 → Nat
  | 0 => if b0 then 2000 else 25
  | 1 => 1
  | 2 => if b2 then 2000 else 25
  | 3 => if b3 then 2000 else 25
  | 4 => 1
  | 5 => 1

private def ztgHiN (b0 b2 b3 p1 p4 p5 : Bool) : Fin 6 → Int
  | 0 => if b0 then 63 else 6627
  | 1 => if p1 then 2 else 15397
  | 2 => if b2 then 63 else 22627417
  | 3 => if b3 then 63 else 22627417
  | 4 => if p4 then 2 else 15397
  | 5 => if p5 then 2 else 15397

private def ztgHiD (b0 b2 b3 p1 p4 p5 : Bool) : Fin 6 → Nat
  | 0 => if b0 then 25 else 2500
  | 1 => if p1 then 1 else 6250
  | 2 => if b2 then 25 else 8000000
  | 3 => if b3 then 25 else 8000000
  | 4 => if p4 then 1 else 6250
  | 5 => if p5 then 1 else 6250

private theorem ztg_dens_pos (b0 b2 b3 p1 p4 p5 : Bool) (i : Fin 6) :
    0 < ztgLoD b0 b2 b3 i ∧ 0 < ztgHiD b0 b2 b3 p1 p4 p5 i := by
  fin_cases i <;> cases b0 <;> cases b2 <;> cases b3 <;> cases p1 <;> cases p4 <;> cases p5 <;>
    decide

private theorem ztg_mem_of_bounds {y1 y3 y4 : ℝ} {b0 b2 b3 p1 p4 p5 : Bool}
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h3l : 2 * hminus ≤ y3) (h3h : y3 ≤ Real.sqrt 8)
    (h4l : 2 * hminus ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (hb0 : if b0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hb2 : if b2 then y3 ≤ 2 * h0 else 2 * h0 ≤ y3)
    (hb3 : if b3 then y4 ≤ 2 * h0 else 2 * h0 ≤ y4)
    {b : CBox6}
    (hsub : checkSubBox b (ztgLoN b0 b2 b3) (ztgLoD b0 b2 b3)
      (ztgHiN b0 b2 b3 p1 p4 p5) (ztgHiD b0 b2 b3 p1 p4 p5) = true)
    {x : Fin 6 → ℝ}
    (hfix : ∀ i : Fin 6, i ≠ 1 → i ≠ 4 → i ≠ 5 → x i = vec6 y1 2 y3 y4 2 2 i)
    (hx1 : if p1 then x 1 = 2 else 2 ≤ x 1 ∧ x 1 ≤ 2 * hminus)
    (hx4 : if p4 then x 4 = 2 else 2 ≤ x 4 ∧ x 4 ≤ 2 * hminus)
    (hx5 : if p5 then x 5 = 2 else 2 ≤ x 5 ∧ x 5 ≤ 2 * hminus) :
    (tBox b).mem x := by
  refine tBox_mem_of_check (ztg_dens_pos b0 b2 b3 p1 p4 p5) hsub fun i => ?_
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hfix 0 (by decide) (by decide) (by decide)]; dsimp [vec6]
    cases b0 <;> simp [ztgLoN, ztgLoD, ztgHiN, ztgHiD] at hb0 ⊢ <;>
      constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, two_hplus_rat]
  · cases p1 <;> simp [ztgLoN, ztgLoD, ztgHiN, ztgHiD] at hx1 ⊢ <;>
      constructor <;> linarith [two_hminus_hi_rat]
  · rw [hfix 2 (by decide) (by decide) (by decide)]; dsimp [vec6]
    cases b2 <;> simp [ztgLoN, ztgLoD, ztgHiN, ztgHiD] at hb2 ⊢ <;>
      constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, sqrt8_le_rat]
  · rw [hfix 3 (by decide) (by decide) (by decide)]; dsimp [vec6]
    cases b3 <;> simp [ztgLoN, ztgLoD, ztgHiN, ztgHiD] at hb3 ⊢ <;>
      constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, sqrt8_le_rat]
  · cases p4 <;> simp [ztgLoN, ztgLoD, ztgHiN, ztgHiD] at hx4 ⊢ <;>
      constructor <;> linarith [two_hminus_hi_rat]
  · cases p5 <;> simp [ztgLoN, ztgLoD, ztgHiN, ztgHiD] at hx5 ⊢ <;>
      constructor <;> linarith [two_hminus_hi_rat]

private def checkZtgLeaf (lm : Fin 6 → Bool) (b0 b2 b3 p1 p4 p5 : Bool)
    (b : CBox6) (allowed ks : List (Fin 6)) : Bool :=
  checkBoxOK b && checkBoxLm lm b &&
  checkSubBox b (ztgLoN b0 b2 b3) (ztgLoD b0 b2 b3)
    (ztgHiN b0 b2 b3 p1 p4 p5) (ztgHiD b0 b2 b3 p1 p4 p5) &&
  ks.all (fun k => allowed.contains k)

private def checkZtgCube (b0 b2 b3 : Bool)
    (b000 b100 b010 b001 b110 b101 b011 b111 : CBox6)
    (k100 k010 k001 k110 k101 k011 k111 : List (Fin 6)) : Bool :=
  let lm := vec6 b0 true b2 b3 true true
  checkZtgLeaf lm b0 b2 b3 true  true  true  b000 []        []   &&
  checkZtgLeaf lm b0 b2 b3 false true  true  b100 [1]       k100 &&
  checkZtgLeaf lm b0 b2 b3 true  false true  b010 [4]       k010 &&
  checkZtgLeaf lm b0 b2 b3 true  true  false b001 [5]       k001 &&
  checkZtgLeaf lm b0 b2 b3 false false true  b110 [1, 4]    k110 &&
  checkZtgLeaf lm b0 b2 b3 false true  false b101 [1, 5]    k101 &&
  checkZtgLeaf lm b0 b2 b3 true  false false b011 [4, 5]    k011 &&
  checkZtgLeaf lm b0 b2 b3 false false false b111 [1, 4, 5] k111

private theorem hs_of_check {cfg : RestFormulaCfg} {allowed ks : List (Fin 6)} {S : Finset (Fin 6)}
    (hS : ∀ k ∈ allowed, k ∈ S)
    (h : ks.all (fun k => allowed.contains k) = true) :
    ∀ s ∈ ks.map (fun k => RestDagSpec.deriv k cfg), (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg
      := by
  intro s hs
  rw [List.mem_map] at hs
  rcases hs with ⟨k, hk, rfl⟩
  simp only [List.all_eq_true, List.contains_iff_mem] at h
  exact Or.inl ⟨k, hS k (h k hk), rfl⟩

private theorem close_ztg_branch (y1 y2 y3 y4 y5 y6 : ℝ) (b0 b2 b3 : Bool)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 * hminus ≤ y3) (h3h : y3 ≤ Real.sqrt 8)
    (h4l : 2 * hminus ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hb0 : if b0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hb2 : if b2 then y3 ≤ 2 * h0 else 2 * h0 ≤ y3)
    (hb3 : if b3 then y4 ≤ 2 * h0 else 2 * h0 ≤ y4)
    (b000 : CBox6) (t000 : RestTree)
    (ok000 : checkRestTreeAnalytic56 [.gamma4 (cfgZ 2 (vec6 b0 true b2 b3 true true))] [.rad2Gt2] []
      .id b000 t000 = true)
    (k100 : List (Fin 6)) (b100 : CBox6) (t100 : RestTree)
    (ok100 : checkRestTreeAnalytic56 ((k100.map (fun k => RestDagSpec.deriv k (cfgZ 2 (vec6 b0 true
      b2 b3 true true)))).map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b100 t100 = true)
    (k010 : List (Fin 6)) (b010 : CBox6) (t010 : RestTree)
    (ok010 : checkRestTreeAnalytic56 ((k010.map (fun k => RestDagSpec.deriv k (cfgZ 2 (vec6 b0 true
      b2 b3 true true)))).map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b010 t010 = true)
    (k001 : List (Fin 6)) (b001 : CBox6) (t001 : RestTree)
    (ok001 : checkRestTreeAnalytic56 ((k001.map (fun k => RestDagSpec.deriv k (cfgZ 2 (vec6 b0 true
      b2 b3 true true)))).map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b001 t001 = true)
    (k110 : List (Fin 6)) (b110 : CBox6) (t110 : RestTree)
    (ok110 : checkRestTreeAnalytic56 ((k110.map (fun k => RestDagSpec.deriv k (cfgZ 2 (vec6 b0 true
      b2 b3 true true)))).map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b110 t110 = true)
    (k101 : List (Fin 6)) (b101 : CBox6) (t101 : RestTree)
    (ok101 : checkRestTreeAnalytic56 ((k101.map (fun k => RestDagSpec.deriv k (cfgZ 2 (vec6 b0 true
      b2 b3 true true)))).map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b101 t101 = true)
    (k011 : List (Fin 6)) (b011 : CBox6) (t011 : RestTree)
    (ok011 : checkRestTreeAnalytic56 ((k011.map (fun k => RestDagSpec.deriv k (cfgZ 2 (vec6 b0 true
      b2 b3 true true)))).map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b011 t011 = true)
    (k111 : List (Fin 6)) (b111 : CBox6) (t111 : RestTree)
    (ok111 : checkRestTreeAnalytic56 ((k111.map (fun k => RestDagSpec.deriv k (cfgZ 2 (vec6 b0 true
      b2 b3 true true)))).map RestDagSpec.toAnalytic) [.rad2Gt2] [] .id b111 t111 = true)
    (hchk : checkZtgCube b0 b2 b3 b000 b100 b010 b001 b110 b101 b011 b111
      k100 k010 k001 k110 k101 k011 k111 = true) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (1 + 1 + 1 + 0 + 0) +
      (if 1 + 1 + 1 + 0 + 0 = (2 : ℝ) ∧ True then 1 else 0) * betaBumpLb >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  simp only [checkZtgCube, checkZtgLeaf, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩
  have hdom_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = (1 : Fin 6) ∨ i = 4 ∨ i = 5 then 2 else
    vec6 y1 2 y3 y4 2 2 i) ≤ x i ∧
      x i ≤ (if i = (1 : Fin 6) ∨ i = 4 ∨ i = 5 then 2 * hminus else vec6 y1 2 y3 y4 2 2 i)) →
        RestCornerDom x := by
    intro x hx
    have h0e : x 0 = y1 := le_antisymm (by simpa [vec6] using (hx 0).2) (by simpa [vec6] using (hx
      0).1)
    have h2e : x 2 = y3 := le_antisymm (by simpa [vec6] using (hx 2).2) (by simpa [vec6] using (hx
      2).1)
    have h3e : x 3 = y4 := le_antisymm (by simpa [vec6] using (hx 3).2) (by simpa [vec6] using (hx
      3).1)
    refine restCornerDom_of_bounds (by linarith [nb17_two_hminus_bounds.1]) (by linarith
      [two_hplus_eq]) (fun i => ?_)
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by linarith [nb17_two_hminus_bounds.1], by
        rw [h0e]
        exact le_trans h1h two_hplus_le_sqrt8⟩
    · have h : 2 ≤ x 1 ∧ x 1 ≤ 2 * hminus := hx 1
      exact ⟨h.1, le_trans h.2 two_hminus_le_sqrt8⟩
    · exact ⟨by linarith [nb17_two_hminus_bounds.1], by rw [h2e]; exact h3h⟩
    · exact ⟨by linarith [nb17_two_hminus_bounds.1], by rw [h3e]; exact h4h⟩
    · have h : 2 ≤ x 4 ∧ x 4 ≤ 2 * hminus := hx 4
      exact ⟨h.1, le_trans h.2 two_hminus_le_sqrt8⟩
    · have h : 2 ≤ x 5 ∧ x 5 ≤ 2 * hminus := hx 5
      exact ⟨h.1, le_trans h.2 two_hminus_le_sqrt8⟩
  have hlm_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = (1 : Fin 6) ∨ i = 4 ∨ i = 5 then 2 else vec6
    y1 2 y3 y4 2 2 i) ≤ x i ∧
      x i ≤ (if i = (1 : Fin 6) ∨ i = 4 ∨ i = 5 then 2 * hminus else vec6 y1 2 y3 y4 2 2 i)) →
      ∀ i : Fin 6, if (cfgZ 2 (vec6 b0 true b2 b3 true true)).lmMask i then x i ≤ 2 * h0 else 2 * h0
        ≤ x i := by
    intro x hx i
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · have h0e : x 0 = y1 := le_antisymm (by simpa [vec6] using (hx 0).2) (by simpa [vec6] using (hx
      0).1)
      rw [h0e]; cases b0 <;> simpa [cfgZ, vec6] using hb0
    · have h := (hx 1).2; simp at h; simp [cfgZ, vec6]; linarith [two_hminus_lt_two_h0]
    · have h2e : x 2 = y3 := le_antisymm (by simpa [vec6] using (hx 2).2) (by simpa [vec6] using (hx
      2).1)
      rw [h2e]; cases b2 <;> simpa [cfgZ, vec6] using hb2
    · have h3e : x 3 = y4 := le_antisymm (by simpa [vec6] using (hx 3).2) (by simpa [vec6] using (hx
      3).1)
      rw [h3e]; cases b3 <;> simpa [cfgZ, vec6] using hb3
    · have h := (hx 4).2; simp at h; simp [cfgZ, vec6]; linarith [two_hminus_lt_two_h0]
    · have h := (hx 5).2; simp at h; simp [cfgZ, vec6]; linarith [two_hminus_lt_two_h0]
  have hmain := close_cube3_id_band_a56 (cfgZ 2 (vec6 b0 true b2 b3 true true)) 1 4 5
    (by decide) (by decide) (by decide) ⟨rfl, rfl, rfl⟩ (vec6 y1 2 y3 y4 2 2) hdom_all hlm_all
    b000 t000 ok000 (boxOK_of_check c0.1.1.1) (boxLmOK_of_check rfl c0.1.1.2)
    (fun x hfix ha1 ha4 ha5 => ztg_mem_of_bounds h1l h1h h3l h3h h4l h4h hb0 hb2 hb3 c0.1.2 hfix ha1
      ha4 ha5)
    (k100.map (fun k => .deriv k _)) b100 t100 ok100 (hs_of_check (by decide) c1.2)
    (boxOK_of_check c1.1.1.1) (boxLmOK_of_check rfl c1.1.1.2)
    (fun x hfix ha1l ha1h ha4 ha5 => ztg_mem_of_bounds h1l h1h h3l h3h h4l h4h hb0 hb2 hb3 c1.1.2
      hfix ⟨ha1l, ha1h⟩ ha4 ha5)
    (k010.map (fun k => .deriv k _)) b010 t010 ok010 (hs_of_check (by decide) c2.2)
    (boxOK_of_check c2.1.1.1) (boxLmOK_of_check rfl c2.1.1.2)
    (fun x hfix ha1 ha4l ha4h ha5 => ztg_mem_of_bounds h1l h1h h3l h3h h4l h4h hb0 hb2 hb3 c2.1.2
      hfix ha1 ⟨ha4l, ha4h⟩ ha5)
    (k001.map (fun k => .deriv k _)) b001 t001 ok001 (hs_of_check (by decide) c3.2)
    (boxOK_of_check c3.1.1.1) (boxLmOK_of_check rfl c3.1.1.2)
    (fun x hfix ha1 ha4 ha5l ha5h => ztg_mem_of_bounds h1l h1h h3l h3h h4l h4h hb0 hb2 hb3 c3.1.2
      hfix ha1 ha4 ⟨ha5l, ha5h⟩)
    (k110.map (fun k => .deriv k _)) b110 t110 ok110 (hs_of_check (by decide) c4.2)
    (boxOK_of_check c4.1.1.1) (boxLmOK_of_check rfl c4.1.1.2)
    (fun x hfix ha1l ha1h ha4l ha4h ha5 => ztg_mem_of_bounds h1l h1h h3l h3h h4l h4h hb0 hb2 hb3
      c4.1.2 hfix ⟨ha1l, ha1h⟩ ⟨ha4l, ha4h⟩ ha5)
    (k101.map (fun k => .deriv k _)) b101 t101 ok101 (hs_of_check (by decide) c5.2)
    (boxOK_of_check c5.1.1.1) (boxLmOK_of_check rfl c5.1.1.2)
    (fun x hfix ha1l ha1h ha4 ha5l ha5h => ztg_mem_of_bounds h1l h1h h3l h3h h4l h4h hb0 hb2 hb3
      c5.1.2 hfix ⟨ha1l, ha1h⟩ ha4 ⟨ha5l, ha5h⟩)
    (k011.map (fun k => .deriv k _)) b011 t011 ok011 (hs_of_check (by decide) c6.2)
    (boxOK_of_check c6.1.1.1) (boxLmOK_of_check rfl c6.1.1.2)
    (fun x hfix ha1 ha4l ha4h ha5l ha5h => ztg_mem_of_bounds h1l h1h h3l h3h h4l h4h hb0 hb2 hb3
      c6.1.2 hfix ha1 ⟨ha4l, ha4h⟩ ⟨ha5l, ha5h⟩)
    (k111.map (fun k => .deriv k _)) b111 t111 ok111 (hs_of_check (by decide) c7.2)
    (boxOK_of_check c7.1.1.1) (boxLmOK_of_check rfl c7.1.1.2)
    (fun x hfix ha1l ha1h ha4l ha4h ha5l ha5h => ztg_mem_of_bounds h1l h1h h3l h3h h4l h4h hb0 hb2
      hb3 c7.1.2 hfix ⟨ha1l, ha1h⟩ ⟨ha4l, ha4h⟩ ⟨ha5l, ha5h⟩)
    (vec6 y1 y2 y3 y4 y5 y6) (fun i hi1 hi4 hi5 => by fin_cases i <;> simp at hi1 hi4 hi5 <;> rfl)
      h2l h2h h5l h5h h6l h6h
  rcases hmain with hF | hR
  · rw [cfgZ_eq] at hF; left; norm_num at hF ⊢; linarith
  · exact Or.inr hR

theorem nliRestZTGIJCF4_1_1_0_0 : bank_ZTGIJCF4_1_1_0_0 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_1_1_0_0 in
  unfold bank_ZTGIJCF4_1_1_0_0 bank_ZTGIJCF4tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, bankGenMid, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide] at h3l h3h h4l h4h h5l h5h h6l h6h ⊢
  by_cases hy1 : y1 ≤ 2 * h0
  · by_cases hy3 : y3 ≤ 2 * h0
    · by_cases hy4 : y4 ≤ 2 * h0
      · exact close_ztg_branch y1 y2 y3 y4 y5 y6 true true true h1l h1h h2l h2h h3l h3h h4l h4h h5l
          h5h h6l h6h hy1 hy3 hy4
          b111_p256_fbase_box b111_p256_fbase_tree b111_p256_fbase_ok
          [1] b111_p56_f2_box b111_p56_f2_tree b111_p56_f2_ok
          [4] b111_p26_f5_box b111_p26_f5_tree b111_p26_f5_ok
          [5] b111_p25_f6_box b111_p25_f6_tree b111_p25_f6_ok
          [1, 4] b111_p6_f25_box b111_p6_f25_tree b111_p6_f25_ok
          [1] b111_p5_f26_box b111_p5_f26_tree b111_p5_f26_ok
          [4, 5] b111_p2_f56_box b111_p2_f56_tree b111_p2_f56_ok
          [5, 1, 4] b111_pnone_f256_box b111_pnone_f256_tree b111_pnone_f256_ok
          (by decide)
      · exact close_ztg_branch y1 y2 y3 y4 y5 y6 true true false h1l h1h h2l h2h h3l h3h h4l h4h h5l
          h5h h6l h6h hy1 hy3 (le_of_not_ge hy4)
          b110_p256_fbase_box b110_p256_fbase_tree b110_p256_fbase_ok
          [1] b110_p56_f2_box b110_p56_f2_tree b110_p56_f2_ok
          [4] b110_p26_f5_box b110_p26_f5_tree b110_p26_f5_ok
          [5] b110_p25_f6_box b110_p25_f6_tree b110_p25_f6_ok
          [1] b110_p6_f25_box b110_p6_f25_tree b110_p6_f25_ok
          [1, 5] b110_p5_f26_box b110_p5_f26_tree b110_p5_f26_ok
          [4, 5] b110_p2_f56_box b110_p2_f56_tree b110_p2_f56_ok
          [5, 1] b110_pnone_f256_box b110_pnone_f256_tree b110_pnone_f256_ok
          (by decide)
    · by_cases hy4 : y4 ≤ 2 * h0
      · exact close_ztg_branch y1 y2 y3 y4 y5 y6 true false true h1l h1h h2l h2h h3l h3h h4l h4h h5l
          h5h h6l h6h hy1 (le_of_not_ge hy3) hy4
          b101_p256_fbase_box b101_p256_fbase_tree b101_p256_fbase_ok
          [1] b101_p56_f2_box b101_p56_f2_tree b101_p56_f2_ok
          [4] b101_p26_f5_box b101_p26_f5_tree b101_p26_f5_ok
          [5] b101_p25_f6_box b101_p25_f6_tree b101_p25_f6_ok
          [1] b101_p6_f25_box b101_p6_f25_tree b101_p6_f25_ok
          [5, 1] b101_p5_f26_box b101_p5_f26_tree b101_p5_f26_ok
          [5, 4] b101_p2_f56_box b101_p2_f56_tree b101_p2_f56_ok
          [5, 1] b101_pnone_f256_box b101_pnone_f256_tree b101_pnone_f256_ok
          (by decide)
      · exact close_ztg_branch y1 y2 y3 y4 y5 y6 true false false h1l h1h h2l h2h h3l h3h h4l h4h
          h5l h5h h6l h6h hy1 (le_of_not_ge hy3) (le_of_not_ge hy4)
          b100_p256_fbase_box b100_p256_fbase_tree b100_p256_fbase_ok
          [1] b100_p56_f2_box b100_p56_f2_tree b100_p56_f2_ok
          [4] b100_p26_f5_box b100_p26_f5_tree b100_p26_f5_ok
          [5] b100_p25_f6_box b100_p25_f6_tree b100_p25_f6_ok
          [1] b100_p6_f25_box b100_p6_f25_tree b100_p6_f25_ok
          [5, 1] b100_p5_f26_box b100_p5_f26_tree b100_p5_f26_ok
          [4] b100_p2_f56_box b100_p2_f56_tree b100_p2_f56_ok
          [5, 1] b100_pnone_f256_box b100_pnone_f256_tree b100_pnone_f256_ok
          (by decide)
  · by_cases hy3 : y3 ≤ 2 * h0
    · by_cases hy4 : y4 ≤ 2 * h0
      · exact close_ztg_branch y1 y2 y3 y4 y5 y6 false true true h1l h1h h2l h2h h3l h3h h4l h4h h5l
          h5h h6l h6h (le_of_not_ge hy1) hy3 hy4
          b011_p256_fbase_box b011_p256_fbase_tree b011_p256_fbase_ok
          [1] b011_p56_f2_box b011_p56_f2_tree b011_p56_f2_ok
          [4] b011_p26_f5_box b011_p26_f5_tree b011_p26_f5_ok
          [5] b011_p25_f6_box b011_p25_f6_tree b011_p25_f6_ok
          [1] b011_p6_f25_box b011_p6_f25_tree b011_p6_f25_ok
          [1] b011_p5_f26_box b011_p5_f26_tree b011_p5_f26_ok
          [4, 5] b011_p2_f56_box b011_p2_f56_tree b011_p2_f56_ok
          [1, 5] b011_pnone_f256_box b011_pnone_f256_tree b011_pnone_f256_ok
          (by decide)
      · exact close_ztg_branch y1 y2 y3 y4 y5 y6 false true false h1l h1h h2l h2h h3l h3h h4l h4h
          h5l h5h h6l h6h (le_of_not_ge hy1) hy3 (le_of_not_ge hy4)
          b010_p256_fbase_box b010_p256_fbase_tree b010_p256_fbase_ok
          [1] b010_p56_f2_box b010_p56_f2_tree b010_p56_f2_ok
          [4] b010_p26_f5_box b010_p26_f5_tree b010_p26_f5_ok
          [5] b010_p25_f6_box b010_p25_f6_tree b010_p25_f6_ok
          [1] b010_p6_f25_box b010_p6_f25_tree b010_p6_f25_ok
          [1] b010_p5_f26_box b010_p5_f26_tree b010_p5_f26_ok
          [5, 4] b010_p2_f56_box b010_p2_f56_tree b010_p2_f56_ok
          [1] b010_pnone_f256_box b010_pnone_f256_tree b010_pnone_f256_ok
          (by decide)
    · by_cases hy4 : y4 ≤ 2 * h0
      · exact close_ztg_branch y1 y2 y3 y4 y5 y6 false false true h1l h1h h2l h2h h3l h3h h4l h4h
          h5l h5h h6l h6h (le_of_not_ge hy1) (le_of_not_ge hy3) hy4
          b001_p256_fbase_box b001_p256_fbase_tree b001_p256_fbase_ok
          [1] b001_p56_f2_box b001_p56_f2_tree b001_p56_f2_ok
          [4] b001_p26_f5_box b001_p26_f5_tree b001_p26_f5_ok
          [5] b001_p25_f6_box b001_p25_f6_tree b001_p25_f6_ok
          [1] b001_p6_f25_box b001_p6_f25_tree b001_p6_f25_ok
          [5] b001_p5_f26_box b001_p5_f26_tree b001_p5_f26_ok
          [5, 4] b001_p2_f56_box b001_p2_f56_tree b001_p2_f56_ok
          [5, 1] b001_pnone_f256_box b001_pnone_f256_tree b001_pnone_f256_ok
          (by decide)
      · exact close_ztg_branch y1 y2 y3 y4 y5 y6 false false false h1l h1h h2l h2h h3l h3h h4l h4h
          h5l h5h h6l h6h (le_of_not_ge hy1) (le_of_not_ge hy3) (le_of_not_ge hy4)
          b000_p256_fbase_box b000_p256_fbase_tree b000_p256_fbase_ok
          [1] b000_p56_f2_box b000_p56_f2_tree b000_p56_f2_ok
          [4] b000_p26_f5_box b000_p26_f5_tree b000_p26_f5_ok
          [5] b000_p25_f6_box b000_p25_f6_tree b000_p25_f6_ok
          [1] b000_p6_f25_box b000_p6_f25_tree b000_p6_f25_ok
          [1, 5] b000_p5_f26_box b000_p5_f26_tree b000_p5_f26_ok
          [4] b000_p2_f56_box b000_p2_f56_tree b000_p2_f56_ok
          [1, 5] b000_pnone_f256_box b000_pnone_f256_tree b000_pnone_f256_ok
          (by decide)

/-! ## 4 L0 `V4`-Symmetry Closures -/

theorem nliRestZTGIJCF4_0_0_0_1 : bank_ZTGIJCF4_0_0_0_1 := by
  unfold bank_ZTGIJCF4_0_0_0_1 bank_ZTGIJCF4tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, bankGenMid, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide] at h3l h3h h4l h4h h5l h5h h6l h6h ⊢
  have hr := nliRestZTGIJCF4_1_0_0_0 y1 y5 y6 y4 y2 y3 h1l h1h h5l h5h
    (by simpa [bank_ZTGIJCF4lo] using h6l) (by simpa [bank_ZTGIJCF4hi] using h6h)
    (by simpa [bank_ZTGIJCF4lo] using h4l) (by simpa [bank_ZTGIJCF4hi] using h4h)
    (by simpa [bank_ZTGIJCF4lo] using h2l) (by simpa [bank_ZTGIJCF4hi] using h2h)
    (by simpa [bank_ZTGIJCF4lo] using h3l) (by simpa [bank_ZTGIJCF4hi] using h3h)
  simp only [bankGenMid, ↓reduceIte, show (0 : Nat) ≠ 1 by decide] at hr
  have hinv := v4_perm_invariants cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6)
  have hp : permAct cOxIdx2 (vec6 y1 y2 y3 y4 y5 y6) = vec6 y1 y5 y6 y4 y2 y3 := by
    funext i
    fin_cases i <;> rfl
  rw [hp] at hinv; simp only [vec6] at hinv
  rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2.1] at hr
  rcases hr with hg | hrad
  · left; norm_num at hg ⊢; linarith
  · exact Or.inr hrad

theorem nliRestZTGIJCF4_0_0_1_0 : bank_ZTGIJCF4_0_0_1_0 := by
  unfold bank_ZTGIJCF4_0_0_1_0 bank_ZTGIJCF4tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, bankGenMid, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide] at h3l h3h h4l h4h h5l h5h h6l h6h ⊢
  have hr := nliRestZTGIJCF4_1_0_0_0 y1 y6 y5 y4 y3 y2 h1l h1h h6l h6h
    (by simpa [bank_ZTGIJCF4lo] using h5l) (by simpa [bank_ZTGIJCF4hi] using h5h)
    (by simpa [bank_ZTGIJCF4lo] using h4l) (by simpa [bank_ZTGIJCF4hi] using h4h)
    (by simpa [bank_ZTGIJCF4lo] using h3l) (by simpa [bank_ZTGIJCF4hi] using h3h)
    (by simpa [bank_ZTGIJCF4lo] using h2l) (by simpa [bank_ZTGIJCF4hi] using h2h)
  simp only [bankGenMid, ↓reduceIte, show (0 : Nat) ≠ 1 by decide] at hr
  have hinv := v4_perm_invariants cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 y4 y5 y6)
  have hp : permAct cOxIdx3 (vec6 y1 y2 y3 y4 y5 y6) = vec6 y1 y6 y5 y4 y3 y2 := by
    funext i
    fin_cases i <;> rfl
  rw [hp] at hinv; simp only [vec6] at hinv
  rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2.1] at hr
  rcases hr with hg | hrad
  · left; norm_num at hg ⊢; linarith
  · exact Or.inr hrad

theorem nliRestZTGIJCF4_0_1_0_1 : bank_ZTGIJCF4_0_1_0_1 := by
  unfold bank_ZTGIJCF4_0_1_0_1 bank_ZTGIJCF4tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, bankGenMid, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide] at h3l h3h h4l h4h h5l h5h h6l h6h ⊢
  have hr := nliRestZTGIJCF4_1_1_0_0 y1 y5 y6 y4 y2 y3 h1l h1h h5l h5h
    (by simpa [bank_ZTGIJCF4lo] using h6l) (by simpa [bank_ZTGIJCF4hi] using h6h)
    (by simpa [bank_ZTGIJCF4lo] using h4l) (by simpa [bank_ZTGIJCF4hi] using h4h)
    (by simpa [bank_ZTGIJCF4lo] using h2l) (by simpa [bank_ZTGIJCF4hi] using h2h)
    (by simpa [bank_ZTGIJCF4lo] using h3l) (by simpa [bank_ZTGIJCF4hi] using h3h)
  simp only [bankGenMid, ↓reduceIte, show (0 : Nat) ≠ 1 by decide] at hr
  have hinv := v4_perm_invariants cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6)
  have hp : permAct cOxIdx2 (vec6 y1 y2 y3 y4 y5 y6) = vec6 y1 y5 y6 y4 y2 y3 := by
    funext i
    fin_cases i <;> rfl
  rw [hp] at hinv; simp only [vec6] at hinv
  rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2.1] at hr
  rcases hr with hg | hrad
  · left; norm_num at hg ⊢; linarith
  · exact Or.inr hrad

theorem nliRestZTGIJCF4_0_1_1_0 : bank_ZTGIJCF4_0_1_1_0 := by
  unfold bank_ZTGIJCF4_0_1_1_0 bank_ZTGIJCF4tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, bankGenMid, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide] at h3l h3h h4l h4h h5l h5h h6l h6h ⊢
  have hr := nliRestZTGIJCF4_1_1_0_0 y1 y6 y5 y4 y3 y2 h1l h1h h6l h6h
    (by simpa [bank_ZTGIJCF4lo] using h5l) (by simpa [bank_ZTGIJCF4hi] using h5h)
    (by simpa [bank_ZTGIJCF4lo] using h4l) (by simpa [bank_ZTGIJCF4hi] using h4h)
    (by simpa [bank_ZTGIJCF4lo] using h3l) (by simpa [bank_ZTGIJCF4hi] using h3h)
    (by simpa [bank_ZTGIJCF4lo] using h2l) (by simpa [bank_ZTGIJCF4hi] using h2h)
  simp only [bankGenMid, ↓reduceIte, show (0 : Nat) ≠ 1 by decide] at hr
  have hinv := v4_perm_invariants cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 y4 y5 y6)
  have hp : permAct cOxIdx3 (vec6 y1 y2 y3 y4 y5 y6) = vec6 y1 y6 y5 y4 y3 y2 := by
    funext i
    fin_cases i <;> rfl
  rw [hp] at hinv; simp only [vec6] at hinv
  rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2.1] at hr
  rcases hr with hg | hrad
  · left; norm_num at hg ⊢; linarith
  · exact Or.inr hrad

end Kepler.Nli.RestCompact.CloseW0C1
