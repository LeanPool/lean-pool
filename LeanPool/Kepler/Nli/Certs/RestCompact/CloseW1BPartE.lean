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
# Close W1BPart E

Kepler.Nli.RestCompact.CloseW1BPartE — Part E1 (Inner Ball) & Part E2 (Outer 5D/V4) for
`nliRestGLFVCVK4`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW1BPartE

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0
open Kepler.Nli.RestCompact.CloseW0B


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

private theorem boxOK_of_check (b : CBox6) (h : checkBoxOK b = true) : BoxOK b := by
  simp only [checkBoxOK, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨by have := ratLeQr_sound (by norm_num) h.1.1; norm_num at this ⊢; exact this,
          by have := qrLeRat_sound (by norm_num) h.1.2; norm_num at this ⊢; exact this,
    fun i => by
      have hbound := ratLeQr_sound (by norm_num) (h.2 i (List.mem_finRange i)).1
      norm_num at hbound
      exact hbound,
    fun i => qrLeRat_sound (by norm_num) (h.2 i (List.mem_finRange i)).2⟩

private def checkBoxLm (lm : Fin 6 → Bool) (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => if lm i then qrLeRat (b.hi i) 63 25 else ratLeQr 63 25 (b.lo i)

private theorem boxLmOK_of_check {cfg : RestFormulaCfg} {b : CBox6} (h : checkBoxLm cfg.lmMask b =
  true) :
    BoxLmOK cfg b := fun x hx i => by
  simp only [checkBoxLm, List.all_eq_true] at h
  have hi := h i (List.mem_finRange i); have hxi := hx i; simp only [tBox] at hxi
  cases hm : cfg.lmMask i <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · have := ratLeQr_sound (by norm_num) hi; norm_num at this; linarith [two_h0_rat]
  · have := qrLeRat_sound (by norm_num) hi; norm_num at this; linarith [two_h0_rat]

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

private theorem fin6_cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

private theorem two_le_two_hminus : (2 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
private theorem two_hminus_le_sqrt8 : 2 * hminus ≤ Real.sqrt 8 := by linarith
  [nb17_two_hminus_bounds.2, sqrt8_bounds.1]
private theorem two_hplus_le_sqrt8 : 2 * hplus ≤ Real.sqrt 8 := by linarith [two_hplus_eq,
  sqrt8_bounds.1]
private theorem two_h0_le_sqrt8 : 2 * h0 ≤ Real.sqrt 8 := by linarith [two_h0_eq, sqrt8_bounds.1]

theorem two_hminus_ge_t18 : (246350884418000923 : ℝ) / 100000000000000000 ≤ 2 * hminus := by
  have hs_lo : (1.4142135623730950 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs_hi : Real.sqrt 2 < 1.4142135623730952 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨h12, _, hspec⟩ := mi_hminus_prop
  by_contra hlt; push Not at hlt
  have hD : (0 : ℝ) < (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by
    rw [hplus]; exact mul_pos (mul_pos (sub_pos.mpr (by linarith only [hs_lo])) (by norm_num)) (by
      norm_num)
  have hDge : (1.4142135623730950 - 1) * 5 * (hplus - 1) ≤ (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by
    rw [hplus]; nlinarith only [hs_lo]
  have hB : (0 : ℝ) < hplus - hminus := by rw [hplus]; linarith
  have hC : (0 : ℝ) < 17 * hminus - 9 * hminus ^ 2 - 3 := by
    have hmul := mul_nonneg (show (0 : ℝ) ≤ hminus - 1.2 by linarith only [h12])
      (show (0 : ℝ) ≤ 1.231754422090004615 - hminus by linarith only [hlt])
    nlinarith only [hmul, h12, hlt]
  have hE : (0 : ℝ) < h0 - hminus := by rw [h0]; linarith
  have hE1 : (0 : ℝ) < h0 - 1 := by rw [h0]; norm_num
  have hmq : marchalQuartic hminus = (Real.sqrt 2 - hminus) * (hplus - hminus) * (17 * hminus - 9 *
    hminus ^ 2 - 3) /
      ((Real.sqrt 2 - 1) * 5 * (hplus - 1)) := by unfold marchalQuartic; ring
  have hlm : lmfun hminus = (h0 - hminus) / (h0 - 1) := by
    unfold lmfun; rw [ite_eq_left_iff]; intro h; rw [h0] at h; linarith
  have hkey : (0 : ℝ) < (h0 - hminus) * ((1.4142135623730950 - 1) * 5 * (hplus - 1)) -
      (1.4142135623730952 - hminus) * (hplus - hminus) * (17 * hminus - 9 * hminus ^ 2 - 3) * (h0 -
        1) := by
    rw [show h0 = (1.26 : ℝ) from rfl, show hplus = (1.3254 : ℝ) from rfl]
    let u : ℝ := 1.231754422090004615 - hminus
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have huT : u ≤ 0.031754422090004615 := by dsimp [u]; linarith
    have hpoly : (1.26 - hminus) * ((1.4142135623730950 - 1) * 5 * (1.3254 - 1)) -
        (1.4142135623730952 - hminus) * (1.3254 - hminus) * (17 * hminus - 9 * hminus ^ 2 - 3) *
          (1.26 - 1) =
        (1.26 - (1.231754422090004615 - u)) * ((1.4142135623730950 - 1) * 5 * (1.3254 - 1)) -
        (1.4142135623730952 - (1.231754422090004615 - u)) * (1.3254 - (1.231754422090004615 - u)) *
          (17 * (1.231754422090004615 - u) - 9 * (1.231754422090004615 - u) ^ 2 - 3) * (1.26 - 1) :=
            by dsimp [u]; ring
    have hu2 : u ^ 2 ≤ 0.031754422090004615 * u := by nlinarith only [hu0, huT]
    have hu3 : u ^ 3 ≤ 0.031754422090004615 ^ 2 * u := by nlinarith only [hu0, huT, hu2]
    have hu4 : (0 : ℝ) ≤ u ^ 4 := by positivity
    rw [hpoly]; nlinarith only [hu0, huT, hu2, hu3, hu4]
  have hmq_lt : marchalQuartic hminus < lmfun hminus := by
    rw [hmq, hlm, div_lt_div_iff₀ hD hE1]
    have hBCE : (0 : ℝ) < (hplus - hminus) * (17 * hminus - 9 * hminus ^ 2 - 3) * (h0 - 1) :=
      mul_pos (mul_pos hB hC) hE1
    linarith [mul_lt_mul_of_pos_right (show Real.sqrt 2 - hminus < 1.4142135623730952 - hminus by
      linarith) hBCE,
      mul_le_mul_of_nonneg_left hDge hE.le]
  linarith [hspec, hmq_lt]

private noncomputable def cfgG (b0 b1 b2 b3 b4 b5 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 b0 b1 b2 b3 b4 b5, ⟨0, 0⟩, ⟨0, 0⟩, false⟩

private theorem cfgG_eq (b0 b1 b2 b3 b4 b5 : Bool) (x : Fin 6 → ℝ) :
    restGamma4F (cfgG b0 b1 b2 b3 b4 b5) x = gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun :=
      by
  unfold restGamma4F cfgG; simp [qrToQ_toR]

private abbrev GoalE2 (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

private theorem gamma4_rad2_V4_goal (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p =
  cOxIdx3) (x : Fin 6 → ℝ)
    (h : GoalE2 (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3) (permAct p x 4)
      (permAct p x 5)) :
    GoalE2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have hinv := v4_perm_invariants p hp x; unfold GoalE2 at h ⊢; rw [hinv.2.2.2.1, hinv.2.1] at h;
    exact h

private theorem restCornerDom_m1 {y1 a2 a3 a4 a5 a6 : ℝ}
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus) (ha3l : 2 ≤ a3) (ha3h : a3 ≤ 2 * hminus)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus) (ha5l : 2 ≤ a5) (ha5h : a5 ≤ 2 * hminus)
    (ha6l : 2 ≤ a6) (ha6h : a6 ≤ 2 * hminus) : RestCornerDom (vec6 y1 a2 a3 a4 a5 a6) :=
  restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by
    simp only [vec6]
    linarith [two_h0_eq])
    (fun i => by fin_cases i <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus,
      two_h0_le_sqrt8, two_hminus_le_sqrt8])

private theorem qr_m1_vals :
    (qrToQ ⟨4927, 1999⟩ : ℝ) = 4927 / 2000 ∧
    (qrToQ ⟨246350884418000923, 99999999999999999⟩ : ℝ) = 246350884418000923 / 100000000000000000 ∧
    (qrToQ ⟨63, 24⟩ : ℝ) = 63 / 25 ∧ (qrToQ ⟨6627, 2499⟩ : ℝ) = 6627 / 2500 ∧
    (qrToQ ⟨2, 0⟩ : ℝ) = 2 ∧ (qrToQ ⟨103, 49⟩ : ℝ) = 103 / 50 ∧
    (qrToQ ⟨57, 24⟩ : ℝ) = 57 / 25 ∧ (qrToQ ⟨15397, 6249⟩ : ℝ) = 15397 / 6250 := by
  norm_num [qrToQ_toR]

/-! ### 2A. Part E1: Inner Ball Box `M × [2, 2.06]^5` -/

private theorem ball_step_mono (k : Fin 6) (hk0 : k ≠ 0) (cfg : RestFormulaCfg) (cBall : ℝ) (hlm_k :
  cfg.lmMask k = true)
    (x : Fin 6 → ℝ) (lo hi : ℝ) (hhi : lo ≤ hi) (hxk : x k = hi)
    (hpos : ∀ t, lo ≤ t → t ≤ hi → ∀ i : Fin 6, 0 < Function.update x k t i)
    (hdel : ∀ t, lo ≤ t → t ≤ hi → 0 < deltaXY (Function.update x k t))
    (hlm : ∀ t, lo ≤ t → t ≤ hi → ∀ i : Fin 6, if cfg.lmMask i then Function.update x k t i ≤ 2 * h0
      else 2 * h0 ≤ Function.update x k t i)
    (hderiv : ∀ t, lo ≤ t → t ≤ hi → 0 < restDerivBallTarget k cfg cBall (Function.update x k t)) :
    restGamma4BallTarget cfg cBall (Function.update x k lo) ≤ restGamma4BallTarget cfg cBall x := by
  rcases eq_or_lt_of_le hhi with rfl | _
  · rw [show Function.update x k lo = x by rw [← hxk]; simp]
  · suffices hε : ∀ ε : ℝ, 0 < ε →
        0 < restGamma4BallTarget cfg cBall x -
          restGamma4BallTarget cfg cBall (Function.update x k lo) + ε by
      by_contra hlt'; push Not at hlt'; linarith [hε ((restGamma4BallTarget cfg cBall
        (Function.update x k lo) - restGamma4BallTarget cfg cBall x) / 2) (by linarith)]
    intro ε hε; let a := Function.update x k lo
    have hab : ∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ x i) → z = Function.update x k (z k) ∧ lo ≤
      z k ∧ z k ≤ hi := fun z hz =>
      ⟨funext fun i => if h : i = k then by subst h; simp
          else by have hi' := hz i; simp only [a, Function.update_of_ne h] at hi' ⊢; exact
            le_antisymm hi'.2 hi'.1,
       by simpa [a] using (hz k).1, by simpa [hxk] using (hz k).2⟩
    let F : (Fin 6 → ℝ) → ℝ := fun z => restGamma4BallTarget cfg cBall z - restGamma4BallTarget cfg
      cBall a + ε
    refine (pos_of_downward_fermat_left (F := F) (G := fun _ => False) (a := a) (b := x) (S := {k})
      ((((restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (a i) (x i))
        (fun z hz => let ⟨heq, h1, h2⟩ := hab z fun i => hz i (Set.mem_univ i); heq ▸ hpos (z k) h1
          h2)
        (fun z hz => let ⟨heq, h1, h2⟩ := hab z fun i => hz i (Set.mem_univ i); heq ▸ hdel (z k) h1
          h2)).add (by fun_prop)).sub continuousOn_const).add continuousOn_const)
      (fun _ _ _ _ _ hG => hG)
      (fun j hj z hz hzj => by
        simp only [Finset.mem_singleton] at hj; subst j; obtain ⟨heq, _, _⟩ := hab z hz
        have : z = a := by rw [heq, show z k = lo by simpa [a] using hzj]
        dsimp only [F]; rw [this]; exact Or.inl (by linarith))
      (fun z hz _ => by
        obtain ⟨heq, hzl, hzh⟩ := hab z hz; right; right
        have hdel_z : 0 < deltaXY z := heq ▸ hdel (z k) hzl hzh
        have hdg := restGamma4F_hasDerivWithinAt_axis k cfg z (heq ▸ hpos (z k) hzl hzh) hdel_z (heq
          ▸ hlm (z k) hzl hzh) (fun h => by rw [hlm_k] at h; cases h)
        have hpen : HasDerivWithinAt (fun s : ℝ => -cBall * ((s - 2) * (s - 2))) (-cBall * (1 * (z k
          - 2) + (z k - 2) * 1)) (Set.Iic (z k)) (z k) :=
          ((((hasDerivAt_id (z k)).sub_const 2).mul ((hasDerivAt_id (z k)).sub_const 2)).const_mul
            (-cBall)).hasDerivWithinAt
        have hd_eq : restDerivTarget k cfg z / Real.sqrt (deltaXY z) + -cBall * (1 * (z k - 2) + (z
          k - 2) * 1) =
            restDerivBallTarget k cfg cBall z / Real.sqrt (deltaXY z) := by
          unfold restDerivBallTarget; field_simp [(Real.sqrt_pos.mpr hdel_z).ne']; ring
        let C : ℝ := F (Function.update z k 2) - restGamma4F cfg (Function.update z k 2)
        have hF_fun : (fun s => F (Function.update z k s)) = fun s => restGamma4F cfg
          (Function.update z k s) + (-cBall * ((s - 2) * (s - 2))) + C :=
          funext fun s => by dsimp only [F, C]; unfold restGamma4BallTarget; fin_cases k <;> (first
            | exact absurd rfl hk0 | (simp [Function.update]; ring))
        exact ⟨k, Finset.mem_singleton_self k, restDerivBallTarget k cfg cBall z / Real.sqrt
          (deltaXY z),
          by rw [hF_fun, ← hd_eq]; exact (hdg.add hpen).add_const C,
          div_pos (heq ▸ hderiv (z k) hzl hzh) (Real.sqrt_pos.mpr hdel_z)⟩)
      x (fun i => if h : i = k then by subst h; simp [a, hxk, hhi] else by simp [a,
        Function.update_of_ne h])).elim id False.elim

private theorem restDerivBallTarget_perm_V4 (cfg : RestFormulaCfg) (cBall : ℝ)
    (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (hlm_p : ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i) (x : Fin 6 → ℝ) :
    restDerivBallTarget 1 cfg cBall (permAct p x) = restDerivBallTarget (p 1) cfg cBall x := by
  unfold restDerivBallTarget
  rw [restDerivTarget_perm_V4_all 1 cfg p hp hlm_p x,
      show deltaXY (permAct p x) = deltaXY x by rcases hp with rfl | rfl | rfl <;> simp only
        [deltaXY, deltaX, permAct, cOxIdx1, cOxIdx2, cOxIdx3, vec6] <;> ring]; rfl

private noncomputable def e1Box (b0 w1 w2 w3 w4 w5 : Bool) : CBox6 :=
  ⟨vec6 (if b0 then ⟨246350884418000923, 99999999999999999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2,
      0⟩ ⟨2, 0⟩,
   vec6 (if b0 then ⟨63, 24⟩ else ⟨6627, 2499⟩) (if w1 then ⟨103, 49⟩ else ⟨2, 0⟩) (if w2 then ⟨103,
     49⟩ else ⟨2, 0⟩)
     (if w3 then ⟨103, 49⟩ else ⟨2, 0⟩) (if w4 then ⟨103, 49⟩ else ⟨2, 0⟩) (if w5 then ⟨103, 49⟩
       else ⟨2, 0⟩)⟩

private theorem e1Box_ok (b0 w1 w2 w3 w4 w5 : Bool) : BoxOK (e1Box b0 w1 w2 w3 w4 w5) :=
  boxOK_of_check _ (by
    revert b0 w1 w2 w3 w4 w5
    decide)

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

private theorem partE1_inner_band (b0 : Bool)
    (tH2 : RestTree) (okH2 : checkRestTreeAnalytic56 [.derivBall 1 (cfgG b0 true true true true
      true) ⟨17, 19⟩] [] [] .id (e1Box b0 true true true true true) tH2 = true)
    (tH4 : RestTree) (okH4 : checkRestTreeAnalytic56 [.derivBall 3 (cfgG b0 true true true true
      true) ⟨17, 19⟩] [] [] .id (e1Box b0 false false true false false) tH4 = true)
    (t1D : RestTree) (ok1D : checkRestTreeAnalytic56 [.gamma4Ball (cfgG b0 true true true true true)
      ⟨17, 19⟩] [] [] .id (e1Box b0 false false false false false) t1D = true)
    (y1 y2 y3 y4 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus) (h1_lm : if b0 then y1 ≤
      2 * h0 else 2 * h0 ≤ y1)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 103 / 50) (h3l : 2 ≤ y3) (h3h : y3 ≤ 103 / 50)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 103 / 50) (h5l : 2 ≤ y5) (h5h : y5 ≤ 103 / 50) (h6l : 2 ≤ y6) (h6h :
      y6 ≤ 103 / 50) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ norm2hh y1 y2 y3 y4 y5 y6 < (hplus - hminus) ^ 2 := by
  let cfg := cfgG b0 true true true true true
  obtain ⟨_, ht18, hh0, hhp, h2, h206, _, _⟩ := qr_m1_vals
  have hbH2 := e1Box_ok b0 true true true true true; have hbH4 := e1Box_ok b0 false false true false
    false; have hb1D := e1Box_ok b0 false false false false false
  have hlm1D : BoxLmOK cfg (e1Box b0 false false false false false) :=
    boxLmOK_of_check (by cases b0 <;> decide)
  have hy1_b : (qrToQ (if b0 then ⟨246350884418000923, 99999999999999999⟩ else ⟨63, 24⟩) : ℝ) ≤ y1 ∧
      y1 ≤ (qrToQ (if b0 then ⟨63, 24⟩ else ⟨6627, 2499⟩) : ℝ) := by
    cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte, ht18, hh0, hhp] at h1_lm ⊢ <;>
      exact ⟨by linarith [two_hminus_ge_t18, two_h0_rat], by linarith [two_h0_rat, two_hplus_rat]⟩
  have hdH2_box := ballDeriv_tree_sound_analytic 1 cfg ⟨17, 19⟩ _ tH2 okH2 (tBox_pos_of_ge2
    hbH2.2.2.1) (tBox_del_of_wide8001 hbH2.1 hbH2.2.1 hbH2.2.2.1 hbH2.2.2.2)
  have hdH4_box := ballDeriv_tree_sound_analytic 3 cfg ⟨17, 19⟩ _ tH4 okH4 (tBox_pos_of_ge2
    hbH4.2.2.1) (tBox_del_of_wide8001 hbH4.1 hbH4.2.1 hbH4.2.2.1 hbH4.2.2.2)
  have h1D_box := ballGamma4_tree_sound_analytic cfg ⟨17, 19⟩ _ t1D ok1D (tBox_pos_of_ge2
    hb1D.2.2.1) (tBox_del_of_wide8001 hb1D.1 hb1D.2.1 hb1D.2.2.1 hb1D.2.2.2) hlm1D
  have hmem_H2 : ∀ z : Fin 6 → ℝ, z 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ z i ∧ z i ≤ 103 / 50) → (tBox
    (e1Box b0 true true true true true)).mem z := fun z hz0 hzw i => by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [tBox, e1Box, vec6, hz0] using hy1_b
    · simpa [tBox, e1Box, vec6, h2, h206] using hzw 1 (by decide)
    · simpa [tBox, e1Box, vec6, h2, h206] using hzw 2 (by decide)
    · simpa [tBox, e1Box, vec6, h2, h206] using hzw 3 (by decide)
    · simpa [tBox, e1Box, vec6, h2, h206] using hzw 4 (by decide)
    · simpa [tBox, e1Box, vec6, h2, h206] using hzw 5 (by decide)
  have hlm_p : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) → ∀ i, cfg.lmMask (p i) = cfg.lmMask i
    := fun p hp i => by rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl
  have hd_perm : ∀ p (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) (z : Fin 6 → ℝ), z 0 = y1 → (∀
    i, i ≠ 0 → 2 ≤ z i ∧ z i ≤ 103 / 50) →
      0 < restDerivBallTarget (p 1) cfg (qrToQ ⟨17, 19⟩ : ℝ) z := fun p hp z hz0 hzw => by
    have h := hdH2_box (permAct p z) (hmem_H2 _ (by rcases hp with rfl | rfl | rfl <;> simpa
      [permAct, cOxIdx1, cOxIdx2, cOxIdx3, vec6] using hz0)
      (fun i hi => by
        have hpi : p i ≠ 0 := by
          rcases hp with rfl | rfl | rfl <;> fin_cases i <;> first | contradiction | decide
        exact hzw (p i) hpi))
    rwa [restDerivBallTarget_perm_V4 cfg _ p hp (hlm_p p hp) z] at h
  have hpos_mk : ∀ z : Fin 6 → ℝ, z 0 = y1 → (∀ i, i ≠ 0 → 2 ≤ z i ∧ z i ≤ 103 / 50) → ∀ i, 0 < z i
    := fun z hz0 hzw i =>
    if hi : i = 0 then by subst hi; rw [hz0]; linarith [two_le_two_hminus] else by linarith [(hzw i
      hi).1]
  have hdel_mk : ∀ z : Fin 6 → ℝ, z 0 = y1 → (∀ i, i ≠ 0 → 2 ≤ z i ∧ z i ≤ 103 / 50) → 0 < deltaXY z
    := fun z hz0 hzw =>
    dX_box_pos_wide8001 (by rw [hz0]; linarith [nb17_two_hminus_bounds.1]) (by rw [hz0]; linarith
      [two_hplus_eq]) fun i =>
      if hi : i = 0 then by subst hi; rw [hz0]; exact ⟨by linarith [two_le_two_hminus], by linarith
        [two_hplus_eq]⟩
      else ⟨(hzw i hi).1, by linarith [(hzw i hi).2]⟩
  have hlm_mk : ∀ z : Fin 6 → ℝ, z 0 = y1 → (∀ i, i ≠ 0 → 2 ≤ z i ∧ z i ≤ 103 / 50) → ∀ i, if
    cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := fun z hz0 hzw i => by
    by_cases hi : i = 0; · subst hi; simpa [cfg, cfgG, vec6, hz0] using h1_lm
    · have hzi := (hzw i hi).2
      fin_cases i <;>
        first
        | exact absurd rfl hi
        | simp only [cfg, cfgG, vec6, ↓reduceIte]; linarith [two_h0_eq]
  have hstep : ∀ (k : Fin 6), (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) → ∀ z : Fin 6 → ℝ, z 0 = y1 → (∀ i, i
    ≠ 0 → 2 ≤ z i ∧ z i ≤ 103 / 50) →
      restGamma4BallTarget cfg (qrToQ ⟨17, 19⟩ : ℝ) (Function.update z k 2) ≤ restGamma4BallTarget
        cfg (qrToQ ⟨17, 19⟩ : ℝ) z := fun k hk z hz0 hzw => by
    have hk0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have hzw_t : ∀ t, 2 ≤ t → t ≤ z k → ∀ i, i ≠ 0 → 2 ≤ Function.update z k t i ∧ Function.update z
      k t i ≤ 103 / 50 := fun t htl hth i hi =>
      if hik : i = k then by subst i; simp only [Function.update_self]; exact ⟨htl, le_trans hth
        (hzw k hk0).2⟩
      else by simp only [Function.update_of_ne hik]; exact hzw i hi
    exact ball_step_mono k hk0 cfg _ (by rcases hk with rfl | rfl | rfl | rfl <;> rfl) z 2 (z k)
      (hzw k hk0).1 rfl
      (fun t htl hth => hpos_mk _ (by simp [Function.update_of_ne hk0.symm, hz0]) (hzw_t t htl hth))
      (fun t htl hth => hdel_mk _ (by simp [Function.update_of_ne hk0.symm, hz0]) (hzw_t t htl hth))
      (fun t htl hth => hlm_mk _ (by simp [Function.update_of_ne hk0.symm, hz0]) (hzw_t t htl hth))
      (fun t htl hth => by
        rcases hk with rfl | rfl | rfl | rfl
        · exact hdH2_box _ (hmem_H2 _ (by simp [hz0]) (hzw_t t htl hth))
        · exact hd_perm cOxIdx1 (Or.inl rfl) _ (by simp [hz0]) (hzw_t t htl hth)
        · exact hd_perm cOxIdx2 (Or.inr (Or.inl rfl)) _ (by simp [hz0]) (hzw_t t htl hth)
        · exact hd_perm cOxIdx3 (Or.inr (Or.inr rfl)) _ (by simp [hz0]) (hzw_t t htl hth))
  have hs6 := hstep 5 (Or.inr (Or.inr (Or.inr rfl))) (vec6 y1 y2 y3 y4 y5 y6) rfl (fun i hi => by
    fin_cases i <;> first | exact absurd rfl hi | exact ⟨by assumption, by assumption⟩)
  have hupdate6 : Function.update (vec6 y1 y2 y3 y4 y5 y6) 5 2 = vec6 y1 y2 y3 y4 y5 2 := by
    funext i
    fin_cases i <;> simp [vec6, Function.update]
  rw [hupdate6] at hs6
  have hs5 := hstep 4 (Or.inr (Or.inr (Or.inl rfl))) (vec6 y1 y2 y3 y4 y5 2) rfl (fun i hi => by
    fin_cases i <;> first | exact absurd rfl hi | (simp only [vec6]; exact ⟨by linarith, by
    linarith⟩))
  have hupdate5 : Function.update (vec6 y1 y2 y3 y4 y5 2) 4 2 = vec6 y1 y2 y3 y4 2 2 := by
    funext i
    fin_cases i <;> simp [vec6, Function.update]
  rw [hupdate5] at hs5
  have hs3 := hstep 2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 2 2) rfl (fun i hi => by fin_cases i
    <;> first | exact absurd rfl hi | (simp only [vec6]; exact ⟨by linarith, by linarith⟩))
  have hupdate3 : Function.update (vec6 y1 y2 y3 y4 2 2) 2 2 = vec6 y1 y2 2 y4 2 2 := by
    funext i
    fin_cases i <;> simp [vec6, Function.update]
  rw [hupdate3] at hs3
  have hs2 := hstep 1 (Or.inl rfl) (vec6 y1 y2 2 y4 2 2) rfl (fun i hi => by
    fin_cases i <;> first
      | exact absurd rfl hi
      | simp only [vec6]
        exact ⟨by linarith, by linarith⟩)
  have hupdate2 : Function.update (vec6 y1 y2 2 y4 2 2) 1 2 = vec6 y1 2 2 y4 2 2 := by
    funext i
    fin_cases i <;> simp [vec6, Function.update]
  rw [hupdate2] at hs2
  have hs4 : restGamma4BallTarget cfg (qrToQ ⟨17, 19⟩ : ℝ) (vec6 y1 2 2 2 2 2) ≤
    restGamma4BallTarget cfg (qrToQ ⟨17, 19⟩ : ℝ) (vec6 y1 2 2 y4 2 2) := by
    rw [show vec6 y1 2 2 2 2 2 = Function.update (vec6 y1 2 2 y4 2 2) 3 2 by funext i; fin_cases i
      <;> simp [vec6, Function.update]]
    have hzw_t : ∀ t, 2 ≤ t → t ≤ y4 → ∀ i, i ≠ 0 → 2 ≤ Function.update (vec6 y1 2 2 y4 2 2) 3 t i ∧
      Function.update (vec6 y1 2 2 y4 2 2) 3 t i ≤ 103 / 50 :=
      fun t htl hth i hi => by
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
            Function.update_of_ne, Function.update_self] <;>
          first
          | exact absurd rfl hi
          | norm_num [vec6]
            done
          | exact ⟨htl, by linarith⟩
    exact ball_step_mono 3 (by decide) cfg _ rfl (vec6 y1 2 2 y4 2 2) 2 y4 h4l rfl
      (fun t htl hth => hpos_mk _ rfl (hzw_t t htl hth)) (fun t htl hth => hdel_mk _ rfl (hzw_t t
        htl hth))
      (fun t htl hth => hlm_mk _ rfl (hzw_t t htl hth))
      (fun t htl hth => hdH4_box _ fun i => by
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first
          | (simp [tBox, e1Box, vec6, Function.update, hy1_b]; done)
          | (simp [tBox, e1Box, vec6, Function.update, h2]; done)
          | simp only [tBox, e1Box, vec6, Function.update, h2, h206, ↓reduceIte, ↓reduceDIte]
            exact ⟨htl, by linarith⟩)
  have h1d_pos : 0 < restGamma4BallTarget cfg (qrToQ ⟨17, 19⟩ : ℝ) (vec6 y1 2 2 2 2 2) :=
    h1D_box _ fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tBox,
      e1Box, vec6, hy1_b]
  have hball_pos : 0 < restGamma4BallTarget cfg (qrToQ ⟨17, 19⟩ : ℝ) (vec6 y1 y2 y3 y4 y5 y6) := by
    linarith
  unfold restGamma4BallTarget at hball_pos; rw [cfgG_eq] at hball_pos; simp only [vec6] at hball_pos
  have hc_eq : (qrToQ ⟨17, 19⟩ : ℝ) = 17 / 20 := by norm_num [qrToQ_toR]
  rw [hc_eq] at hball_pos
  have hprod_le : (6627 / 2500 - y1) * (y1 - 15397 / 6250) ≤ (hplus - hminus) ^ 2 - (y1 - hminus -
    hplus) ^ 2 := by
    rw [show (hplus - hminus) ^ 2 - (y1 - hminus - hplus) ^ 2 = (2 * hplus - y1) * (y1 - 2 * hminus)
      by ring, ← two_hplus_rat]
    have hnonneg : 0 ≤ (6627 / 2500 : ℝ) - y1 := by linarith only [h1h, two_hplus_rat]
    nlinarith only [hnonneg, two_hminus_hi_rat]
  by_contra hcon; push Not at hcon; have hnorm_ge := hcon.2; unfold norm2hh at hnorm_ge
  have hy2sq : (y2 - 2) ^ 2 ≤ (3 / 50 : ℝ) ^ 2 := by nlinarith only [h2l, h2h]
  have hy3sq : (y3 - 2) ^ 2 ≤ (3 / 50 : ℝ) ^ 2 := by nlinarith only [h3l, h3h]
  have hy4sq : (y4 - 2) ^ 2 ≤ (3 / 50 : ℝ) ^ 2 := by nlinarith only [h4l, h4h]
  have hy5sq : (y5 - 2) ^ 2 ≤ (3 / 50 : ℝ) ^ 2 := by nlinarith only [h5l, h5h]
  have hy6sq : (y6 - 2) ^ 2 ≤ (3 / 50 : ℝ) ^ 2 := by nlinarith only [h6l, h6h]
  nlinarith only [hball_pos, hcon.1, hprod_le, hnorm_ge, hy2sq, hy3sq, hy4sq, hy5sq, hy6sq]

theorem partE1_inner (y1 y2 y3 y4 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 103 / 50) (h3l : 2 ≤ y3) (h3h : y3 ≤ 103 / 50)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 103 / 50) (h5l : 2 ≤ y5) (h5h : y5 ≤ 103 / 50) (h6l : 2 ≤ y6) (h6h :
      y6 ≤ 103 / 50) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ norm2hh y1 y2 y3 y4 y5 y6 < (hplus - hminus) ^ 2 := by
  by_cases h1m : y1 ≤ 2 * h0
  · exact partE1_inner_band true _ Shards.nliRestGLFVCVK4.partE1_m1_dH2_ok
      _ Shards.nliRestGLFVCVK4.partE1_m1_dH4_ok _ Shards.nliRestGLFVCVK4.partE1_m1_1D_ok
      y1 y2 y3 y4 y5 y6 h1l h1h (by simpa using h1m) h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  · push Not at h1m
    exact partE1_inner_band false _ Shards.nliRestGLFVCVK4.partE1_m0_dH2_ok _
      Shards.nliRestGLFVCVK4.partE1_m0_dH4_ok
      _ Shards.nliRestGLFVCVK4.partE1_m0_1D_ok y1 y2 y3 y4 y5 y6 h1l h1h
      (by simpa using le_of_lt h1m) h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-! ### 2B. Part E2: Outer `M × S^5 \ M × [2, 2.06]^5` -/

private theorem fermat_v4_rad2_face_eval5 (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) [.rad2Gt2] [] .v4 root tree =
      true)
    (hS_sub : ∀ k ∈ S, k ≠ 0)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (root.hi i) : ℝ) ≤ 2)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb : BoxOK root) (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => BoxLmOK cfg' root
      | _ => True) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x → RestCornerDom x → (∀ k ∈ S, (if k = 3 then (103 / 50 : ℝ)
      else 2) < x k) →
      (0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨ yOfX rad2X (x 0) (x 1) (x 2)
        (x 3) (x 4) (x 5) > 2) := by
  let Goal : (Fin 6 → ℝ) → Prop := fun x => (∃ k ∈ S, x k ≤ if k = 3 then (103 / 50 : ℝ) else 2) ∨
    (0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨ yOfX rad2X (x 0) (x 1) (x 2)
      (x 3) (x 4) (x 5) > 2)
  have hlm_p : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) → ∀ i, cfg.lmMask (p i) = cfg.lmMask i
    := fun p hp i => by
    rcases hp with rfl | rfl | rfl <;> fin_cases i <;> simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6,
      hlm_v4.1, hlm_v4.2.1, hlm_v4.2.2.1, hlm_v4.2.2.2]
  have hsym_step : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x, (tBox root).mem x → (tBox root).mem (permAct p x) → Goal (permAct p x) → Goal x := fun p
        hp x _ hpx hGp => by
    have hp_invol : ∀ i, p (p i) = i := fun i => by rcases hp with rfl | rfl | rfl <;> fin_cases i
      <;> rfl
    have hp_fix3 : p 3 = 3 := by rcases hp with rfl | rfl | rfl <;> rfl
    have hp_wing : ∀ i, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → (p i = 1 ∨ p i = 2 ∨ p i = 4 ∨ p i = 5) :=
      fun i hi => by
      rcases hp with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl <;> simp [cOxIdx1,
        cOxIdx2, cOxIdx3, vec6]
    by_cases hpres : ∀ k ∈ S, p k ∈ S
    · rcases hGp with ⟨k, hkS, hle⟩ | hF | ⟨k, hkS, hD⟩ | hrad
      · have h3iff : (p k = 3) ↔ (k = 3) := ⟨fun h => by rw [← hp_invol k, h, hp_fix3], fun h => by
        rw [h, hp_fix3]⟩
        exact Or.inl ⟨p k, hpres k hkS, by simpa [permAct, h3iff] using hle⟩
      · exact Or.inr (Or.inl (by rwa [restGamma4F_perm_V4 cfg p hp x] at hF))
      · exact Or.inr (Or.inr (Or.inl ⟨p k, hpres k hkS, by rwa [restDerivTarget_perm_V4_all k cfg p
        hp (hlm_p p hp) x] at hD⟩))
      · exact Or.inr (Or.inr (Or.inr (by rwa [(v4_perm_invariants p hp x).2.1] at hrad)))
    · push Not at hpres; obtain ⟨k, hkS, hpk_not⟩ := hpres
      have hk_ne3 : k ≠ 3 := fun h => by subst h; rw [hp_fix3] at hpk_not; exact hpk_not hkS
      have hk_wing : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 := by
        have := hS_sub k hkS
        rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl this
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hk_ne3
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      have hpx_pk := (hpx (p k)).2; rw [show permAct p x (p k) = x k by unfold permAct; rw [hp_invol
        k]] at hpx_pk
      exact Or.inl ⟨k, hkS, by
        simpa only [hk_ne3, ↓reduceIte] using le_trans hpx_pk (hpin (p k) (hp_wing k hk_wing)
          hpk_not)⟩
  have hmain := restSpec_tree_sound_goal_analytic specs [.rad2Gt2] [] .v4 root tree Goal hchk
    (fun _ => restBoxDom_of_rat hb.1 hb.2.2.1) (tBox_pos_of_ge2 hb.2.2.1) (tBox_del_of_wide8001 hb.1
      hb.2.1 hb.2.2.1 hb.2.2.2)
    (fun s hs => by
      have hroot := hlm_root s hs
      cases s with
      | gamma4 _ => exact hroot
      | deriv _ _ => trivial
      | _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h)
    (fun x _ htg => by
      rcases htg with ⟨F, hFmem, hFpos⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, hp, _⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hFmem; rcases hspecs_ok s hs with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨k, hkS, hFpos⟩))
        · exact Or.inr (Or.inl hFpos)
      · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr (Or.inr (Or.inr hcgp))
      · cases hp)
    ⟨hsym_step cOxIdx1 (Or.inl rfl), hsym_step cOxIdx2 (Or.inr (Or.inl rfl)), hsym_step cOxIdx3
      (Or.inr (Or.inr rfl))⟩ (fun _ _ _ _ hc => by cases hc)
  intro x hx hdom hgt; rcases hmain x hx (fun _ => hdom) with ⟨k, hkS, hle⟩ | hrest
  · exact absurd (hgt k hkS) (not_lt.mpr hle)
  · exact hrest

private noncomputable def loE2 (y1 : ℝ) : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i = 3 then
  103 / 50 else 2
private def inBoxE2 (y1 : ℝ) (S : Finset (Fin 6)) (x : Fin 6 → ℝ) : Prop :=
  x 0 = y1 ∧ ∀ i : Fin 6, i ≠ 0 → loE2 y1 i ≤ x i ∧ x i ≤ if i ∈ S then 2 * hminus else loE2 y1 i
private def isCanonWing (W : Finset (Fin 6)) : Prop :=
  W = ∅ ∨ W = {5} ∨ W = {4, 5} ∨ W = {2, 5} ∨ W = {2, 4} ∨ W = {2, 4, 5} ∨ W = {1, 2, 4, 5}

private theorem v4_to_canon (S : Finset (Fin 6)) (hS : ∀ k ∈ S, k ≠ 0) :
    isCanonWing (S.erase 3) ∨ ∃ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) ∧
      isCanonWing ((S.image p).erase 3) := by
  have hmem : ∀ W : Finset (Fin 6), (∀ k ∈ W, k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) →
      W = (if (1 : Fin 6) ∈ W then {1} else ∅) ∪ (if (2 : Fin 6) ∈ W then {2} else ∅) ∪
          (if (4 : Fin 6) ∈ W then {4} else ∅) ∪ (if (5 : Fin 6) ∈ W then {5} else ∅) := fun W hW =>
            by
    ext k; simp only [Finset.mem_union]
    exact ⟨fun hk => by rcases hW k hk with rfl | rfl | rfl | rfl <;> simp [hk],
           fun hk => by
             rcases hk with ((h | h) | h) | h <;> split_ifs at h with hm <;>
               [exact (Finset.mem_singleton.mp h) ▸ hm; simp at h;
                exact (Finset.mem_singleton.mp h) ▸ hm; simp at h;
                exact (Finset.mem_singleton.mp h) ▸ hm; simp at h;
                exact (Finset.mem_singleton.mp h) ▸ hm; simp at h]⟩
  have himg : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) → (S.image p).erase 3 =
    (S.erase 3).image p := fun p hp => by
    have hp3 : p 3 = 3 := by rcases hp with rfl | rfl | rfl <;> rfl
    have hpinv : ∀ i, p (p i) = i := fun i => by rcases hp with rfl | rfl | rfl <;> fin_cases i <;>
      rfl
    ext k; simp only [Finset.mem_erase, Finset.mem_image]
    exact ⟨fun ⟨hk3, j, hjS, hjk⟩ => ⟨j, ⟨fun h => hk3 (hjk ▸ h ▸ hp3), hjS⟩, hjk⟩,
           fun ⟨j, ⟨hj3, hjS⟩, hjk⟩ => ⟨fun h => hj3 (by rw [← hpinv j, hjk, h, hp3]), j, hjS, hjk⟩⟩
  have hW := hmem (S.erase 3) (fun k hk => by
    have h1 := (Finset.mem_erase.mp hk).1; have h0 := hS k (Finset.mem_erase.mp hk).2
    rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd rfl h1
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl)))
  by_cases h1 : (1 : Fin 6) ∈ S.erase 3 <;> by_cases h2 : (2 : Fin 6) ∈ S.erase 3 <;>
    by_cases h4 : (4 : Fin 6) ∈ S.erase 3 <;> by_cases h5 : (5 : Fin 6) ∈ S.erase 3 <;>
    ( simp only [h1, h2, h4, h5, ↓reduceIte, Finset.union_empty, Finset.empty_union] at hW
      first | exact Or.inl (by rw [hW]; unfold isCanonWing; decide)
            | exact Or.inr ⟨cOxIdx1, Or.inl rfl, by
                rw [himg _ (Or.inl rfl), hW]
                unfold isCanonWing
                decide⟩
            | exact Or.inr ⟨cOxIdx2, Or.inr (Or.inl rfl), by
                rw [himg _ (Or.inr (Or.inl rfl)), hW]
                unfold isCanonWing
                decide⟩
            | exact Or.inr ⟨cOxIdx3, Or.inr (Or.inr rfl), by
                rw [himg _ (Or.inr (Or.inr rfl)), hW]
                unfold isCanonWing
                decide⟩ )

private theorem v4_fermat_cascade_5_rad2_y4 (cfg : RestFormulaCfg) (y1 : ℝ) (h1l : 2 * hminus ≤ y1)
  (h1h : y1 ≤ 2 * h0)
    (hlm_all : ∀ i : Fin 6, cfg.lmMask i = true)
    (hfbase : ∀ x, inBoxE2 y1 ∅ x → 0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4)
      (x 5) > 2)
    (hcanon : ∀ S : Finset (Fin 6), (∀ k ∈ S, k ≠ 0) → S.Nonempty → isCanonWing (S.erase 3) →
      ∀ x, inBoxE2 y1 S x → (∀ k ∈ S, loE2 y1 k < x k) →
        0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨ yOfX rad2X (x 0) (x 1) (x
          2) (x 3) (x 4) (x 5) > 2) :
    ∀ x : Fin 6 → ℝ, inBoxE2 y1 {1, 2, 3, 4, 5} x → 0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1)
      (x 2) (x 3) (x 4) (x 5) > 2 := by
  let G : (Fin 6 → ℝ) → Prop := fun x => yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2
  have hlo_le : ∀ i : Fin 6, i ≠ 0 → 2 ≤ loE2 y1 i ∧ loE2 y1 i ≤ 2 * hminus := fun i hi => by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · dsimp only [loE2]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact ⟨le_rfl,
      two_le_two_hminus⟩
    · dsimp only [loE2]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact ⟨le_rfl,
      two_le_two_hminus⟩
    · dsimp only [loE2]; rw [ite_eq_right (by decide), ite_eq_left rfl]; exact ⟨by norm_num, by
      linarith [nb17_two_hminus_bounds.1]⟩
    · dsimp only [loE2]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact ⟨le_rfl,
      two_le_two_hminus⟩
    · dsimp only [loE2]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact ⟨le_rfl,
      two_le_two_hminus⟩
  have hdom_box : ∀ {S : Finset (Fin 6)} {z : Fin 6 → ℝ}, inBoxE2 y1 S z → RestCornerDom z := fun
    {S} {z} hz =>
    restCornerDom_of_bounds (by rw [hz.1]; linarith [nb17_two_hminus_bounds.1]) (by
      rw [hz.1]
      linarith [two_h0_eq]) fun i => by
      by_cases hi : i = 0; · subst hi; rw [hz.1]; exact ⟨by linarith [two_le_two_hminus], by
        linarith [two_h0_le_sqrt8]⟩
      · have hzi := hz.2 i hi; have hli := hlo_le i hi
        refine ⟨le_trans hli.1 hzi.1, le_trans hzi.2 (by
          split_ifs
          · exact two_hminus_le_sqrt8
          · exact le_trans hli.2 two_hminus_le_sqrt8)⟩
  have hstep_S : ∀ (S : Finset (Fin 6)), (∀ k ∈ S, k ≠ 0) →
      (∀ k ∈ S, ∀ z, inBoxE2 y1 (S.erase k) z → 0 < restGamma4F cfg z ∨ G z) →
      (∀ z, inBoxE2 y1 S z → (∀ k ∈ S, loE2 y1 k < z k) → 0 < restGamma4F cfg z ∨ (∃ k ∈ S, 0 <
        restDerivTarget k cfg z) ∨ G z) →
      ∀ x, inBoxE2 y1 S x → 0 < restGamma4F cfg x ∨ G x := fun S hS hfaces hbulk x hx => by
    let a := loE2 y1; let b : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i ∈ S then 2 * hminus
      else loE2 y1 i
    have hbox_in : ∀ z, (∀ i, a i ≤ z i ∧ z i ≤ b i) → inBoxE2 y1 S z := fun z hz =>
      ⟨le_antisymm (by simpa [b] using (hz 0).2) (by simpa [a, loE2] using (hz 0).1), fun i hi => by
        simpa [a, b, hi] using hz i⟩
    refine pos_of_downward_fermat_left (F := restGamma4F cfg) (G := G) (a := a) (b := b) (S := S)
      (restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (a i) (b i))
        (fun z hz i => by linarith [((hdom_box (hbox_in z fun j => hz j (Set.mem_univ j))).2.2.1
          i).1])
        (fun z hz => (hdom_box (hbox_in z fun j => hz j (Set.mem_univ j))).2.2.2))
      (fun y z hyz hyb _ hGz => rad2Gt2_downward (hdom_box (hbox_in y fun i => ⟨le_trans (hyz i).1
        (hyz i).2, hyb i⟩))
        (hdom_box (hbox_in z fun i => ⟨(hyz i).1, le_trans (hyz i).2 (hyb i)⟩)) (fun i => (hyz i).2)
          hGz)
      (fun k hk z hz hzk => hfaces k hk z ⟨(hbox_in z hz).1, fun i hi => by
        by_cases hik : i = k
        · subst hik; simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte];
          exact ⟨le_of_eq hzk.symm, le_of_eq hzk⟩
        · simpa [Finset.mem_erase, hik] using (hbox_in z hz).2 i hi⟩)
      (fun z hz hgt => by
        have hzin := hbox_in z hz; rcases hbulk z hzin hgt with hF | ⟨k, hk, hD⟩ | hR
        · exact Or.inl hF
        · right; right; have hd := hdom_box hzin
          have hlm_z : ∀ i, if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := fun i => by
            simp only [hlm_all i, ↓reduceIte]; by_cases hi : i = 0; · subst hi; rw [hzin.1]; exact
              h1h
            · have hu := le_trans (hzin.2 i hi).2 (by
                split_ifs
                · exact le_rfl
                · exact (hlo_le i hi).2)
              exact le_trans hu two_hminus_lt_two_h0.le
          exact ⟨k, hk, _, restGamma4F_hasDerivWithinAt_axis k cfg z (fun i => by linarith
            [(hd.2.2.1 i).1]) hd.2.2.2 hlm_z (by simp [hlm_all k]), div_pos hD (Real.sqrt_pos.mpr
            hd.2.2.2)⟩
        · exact Or.inr (Or.inl hR))
      x (fun i => by
        by_cases hi : i = 0
        · subst hi
          simp [a, b, loE2, hx.1]
        · simpa [a, b, hi] using hx.2 i hi)
  have hAll : ∀ n : Nat, ∀ S : Finset (Fin 6), (∀ k ∈ S, k ≠ 0) → S.card = n → ∀ x, inBoxE2 y1 S x →
    0 < restGamma4F cfg x ∨ G x := by
    intro n; induction n with
    | zero => intro S _ hcard x hx; rw [Finset.card_eq_zero.mp hcard] at hx; exact hfbase x hx
    | succ n ih =>
      have hC : ∀ S : Finset (Fin 6), (∀ k ∈ S, k ≠ 0) → S.card = n + 1 → isCanonWing (S.erase 3) →
          ∀ x, inBoxE2 y1 S x → 0 < restGamma4F cfg x ∨ G x := fun S hS hcard hc =>
        hstep_S S hS (fun k hk z hz => ih (S.erase k) (fun j hj => hS j (Finset.mem_of_mem_erase
          hj))
          (by rw [Finset.card_erase_of_mem hk, hcard]; omega) z hz) (hcanon S hS (Finset.card_pos.mp
            (by omega)) hc)
      intro S hS hcard x hx; rcases v4_to_canon S hS with hc | ⟨p, hp, hpc⟩
      · exact hC S hS hcard hc x hx
      · have hp0 : p 0 = 0 := by rcases hp with rfl | rfl | rfl <;> rfl
        have hpinv : ∀ i, p (p i) = i := fun i => by rcases hp with rfl | rfl | rfl <;> fin_cases i
          <;> rfl
        have hlo_p : ∀ i, loE2 y1 (p i) = loE2 y1 i := fun i => by rcases hp with rfl | rfl | rfl
          <;> fin_cases i <;> rfl
        have hS' : ∀ k ∈ S.image p, k ≠ 0 := by
          intro k hk h0
          obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hk
          exact hS j hjS (by rw [← hpinv j, h0, hp0])
        have hpx : inBoxE2 y1 (S.image p) (permAct p x) := by
          refine ⟨by simp [permAct, hp0, hx.1], ?_⟩
          intro i hi
          have hmem : i ∈ S.image p ↔ p i ∈ S := by
            constructor
            · intro h
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
              rwa [hpinv]
            · intro h
              exact Finset.mem_image.mpr ⟨p i, h, hpinv i⟩
          simpa [permAct, hlo_p i, hmem] using hx.2 (p i) (fun h => hi (by rw [← hpinv i, h, hp0]))
        exact (hC (S.image p) hS' (by rw [Finset.card_image_of_injective S
          (Function.LeftInverse.injective hpinv), hcard]) hpc (permAct p x) hpx).elim
          (fun hF => Or.inl (by rwa [restGamma4F_perm_V4 cfg p hp x] at hF)) (fun hR => Or.inr (by
            dsimp only [G] at hR ⊢; rwa [(v4_perm_invariants p hp x).2.1] at hR))
  exact hAll 5 {1, 2, 3, 4, 5} (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide) rfl

private noncomputable def e2FaceBox (s1 s2 s3 s4 s5 : Bool) : CBox6 :=
  ⟨vec6 ⟨4927, 1999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨103, 49⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨63, 24⟩ (if s1 then ⟨15397, 6249⟩ else ⟨2, 0⟩) (if s2 then ⟨15397, 6249⟩ else ⟨2, 0⟩)
     (if s3 then ⟨15397, 6249⟩ else ⟨103, 49⟩) (if s4 then ⟨15397, 6249⟩ else ⟨2, 0⟩) (if s5 then
       ⟨15397, 6249⟩ else ⟨2, 0⟩)⟩

private theorem e2FaceBox_ok (s1 s2 s3 s4 s5 : Bool) : BoxOK (e2FaceBox s1 s2 s3 s4 s5) ∧ BoxLmOK
  (cfgG true true true true true true) (e2FaceBox s1 s2 s3 s4 s5) :=
  ⟨boxOK_of_check _ (by revert s1 s2 s3 s4 s5; decide),
   boxLmOK_of_check (by revert s1 s2 s3 s4 s5; decide)⟩

private theorem partE2_m1_y4ge206 (y1 y2 y3 y4 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 *
  h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 103 / 50 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤
      y6) (h6h : y6 ≤ 2 * hminus) :
    GoalE2 y1 y2 y3 y4 y5 y6 := by
  let cfg := cfgG true true true true true true
  obtain ⟨hhml, _, hh0, _, h2, h206, _, hhmh⟩ := qr_m1_vals
  have hdom_in : ∀ {S : Finset (Fin 6)} {x : Fin 6 → ℝ}, inBoxE2 y1 S x → RestCornerDom x := fun {S}
    {x} hx => by
    have hxb : ∀ i : Fin 6, i ≠ 0 → 2 ≤ x i ∧ x i ≤ 2 * hminus := fun i hi => by
      have hxi := hx.2 i hi
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · dsimp only [loE2] at hxi; rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hxi;
        exact ⟨hxi.1, le_trans hxi.2 (by
          split_ifs
          · exact le_rfl
          · exact two_le_two_hminus)⟩
      · dsimp only [loE2] at hxi; rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hxi;
        exact ⟨hxi.1, le_trans hxi.2 (by
          split_ifs
          · exact le_rfl
          · exact two_le_two_hminus)⟩
      · dsimp only [loE2] at hxi; rw [ite_eq_right (by decide), ite_eq_left rfl] at hxi; exact ⟨by
        linarith, le_trans hxi.2 (by
          split_ifs
          · exact le_rfl
          · linarith [nb17_two_hminus_bounds.1])⟩
      · dsimp only [loE2] at hxi; rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hxi;
        exact ⟨hxi.1, le_trans hxi.2 (by
          split_ifs
          · exact le_rfl
          · exact two_le_two_hminus)⟩
      · dsimp only [loE2] at hxi; rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hxi;
        exact ⟨hxi.1, le_trans hxi.2 (by
          split_ifs
          · exact le_rfl
          · exact two_le_two_hminus)⟩
    rw [show x = vec6 y1 (x 1) (x 2) (x 3) (x 4) (x 5) by funext i; fin_cases i <;> simp [vec6,
      hx.1]]
    exact restCornerDom_m1 h1l h1h (hxb 1 (by decide)).1 (hxb 1 (by decide)).2 (hxb 2 (by decide)).1
      (hxb 2 (by decide)).2
      (hxb 3 (by decide)).1 (hxb 3 (by decide)).2 (hxb 4 (by decide)).1 (hxb 4 (by decide)).2 (hxb 5
        (by decide)).1 (hxb 5 (by decide)).2
  have hmem_face : ∀ {S : Finset (Fin 6)} {s1 s2 s3 s4 s5 : Bool} {x : Fin 6 → ℝ}, inBoxE2 y1 S x →
      ((1 : Fin 6) ∈ S ↔ s1 = true) → ((2 : Fin 6) ∈ S ↔ s2 = true) → ((3 : Fin 6) ∈ S ↔ s3 = true)
        →
      ((4 : Fin 6) ∈ S ↔ s4 = true) → ((5 : Fin 6) ∈ S ↔ s5 = true) → (tBox (e2FaceBox s1 s2 s3 s4
        s5)).mem x :=
    fun {S} {s1 s2 s3 s4 s5} {x} hx hm1 hm2 hm3 hm4 hm5 i => by
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [tBox, e2FaceBox, vec6, hhml, hh0, hx.1]; exact ⟨by linarith [two_hminus_lo_rat],
        by linarith [two_h0_rat]⟩
      · have hxi := hx.2 1 (by decide); simp only [loE2, Fin.reduceEq, ↓reduceIte, hm1] at hxi
        cases s1 <;>
          simp only [tBox, e2FaceBox, vec6, h2, hhmh, Bool.false_eq_true, ↓reduceIte] at hxi ⊢ <;>
          exact ⟨hxi.1, by linarith [two_hminus_hi_rat]⟩
      · have hxi := hx.2 2 (by decide); simp only [loE2, Fin.reduceEq, ↓reduceIte, hm2] at hxi
        cases s2 <;>
          simp only [tBox, e2FaceBox, vec6, h2, hhmh, Bool.false_eq_true, ↓reduceIte] at hxi ⊢ <;>
          exact ⟨hxi.1, by linarith [two_hminus_hi_rat]⟩
      · have hxi := hx.2 3 (by decide); simp only [loE2, Fin.reduceEq, ↓reduceIte, hm3] at hxi
        cases s3 <;> simp only [tBox, e2FaceBox, vec6, h206, hhmh, Bool.false_eq_true, ↓reduceIte]
          at hxi ⊢ <;> exact ⟨hxi.1, by linarith [two_hminus_hi_rat]⟩
      · have hxi := hx.2 4 (by decide); simp only [loE2, Fin.reduceEq, ↓reduceIte, hm4] at hxi
        cases s4 <;>
          simp only [tBox, e2FaceBox, vec6, h2, hhmh, Bool.false_eq_true, ↓reduceIte] at hxi ⊢ <;>
          exact ⟨hxi.1, by linarith [two_hminus_hi_rat]⟩
      · have hxi := hx.2 5 (by decide); simp only [loE2, Fin.reduceEq, ↓reduceIte, hm5] at hxi
        cases s5 <;>
          simp only [tBox, e2FaceBox, vec6, h2, hhmh, Bool.false_eq_true, ↓reduceIte] at hxi ⊢ <;>
          exact ⟨hxi.1, by linarith [two_hminus_hi_rat]⟩
  let runFace (S : Finset (Fin 6)) (s1 s2 s3 s4 s5 : Bool) (ks : List (Fin 6)) (useG : Bool) {t :
    RestTree}
      (hchk : checkRestTreeAnalytic56 ((ks.map (RestDagSpec.deriv · cfg) ++ if useG then
        [RestDagSpec.gamma4 cfg] else []).map RestDagSpec.toAnalytic)
        [.rad2Gt2] [] .v4 (e2FaceBox s1 s2 s3 s4 s5) t = true)
      (hS : ∀ k ∈ S, k ≠ 0)
      (hm : ((1 : Fin 6) ∈ S ↔ s1 = true) ∧ ((2 : Fin 6) ∈ S ↔ s2 = true) ∧ ((3 : Fin 6) ∈ S ↔ s3 =
        true) ∧
            ((4 : Fin 6) ∈ S ↔ s4 = true) ∧ ((5 : Fin 6) ∈ S ↔ s5 = true) := by decide)
      (hks : ∀ k ∈ ks, k ∈ S := by decide) :
      ∀ x, inBoxE2 y1 S x → (∀ k ∈ S, loE2 y1 k < x k) →
        0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨ yOfX rad2X (x 0) (x 1) (x
          2) (x 3) (x 4) (x 5) > 2 :=
    fun x hx hgt =>
      have hsp : ∀ s ∈ ks.map (RestDagSpec.deriv · cfg) ++ if useG then [.gamma4 cfg] else [], (∃ k
        ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg := fun s hs => by
        rcases List.mem_append.mp hs with h1 | h2
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1; exact Or.inl ⟨k, hks k hk, rfl⟩
        · cases useG
          · exact False.elim (List.not_mem_nil h2)
          · exact Or.inr (List.mem_singleton.mp h2)
      fermat_v4_rad2_face_eval5 cfg S _ (e2FaceBox s1 s2 s3 s4 s5) t hchk hS
        (fun i hi hni => by
          rcases hi with rfl | rfl | rfl | rfl
          · simp [e2FaceBox, vec6, Bool.eq_false_iff.mpr fun h => hni (hm.1.mpr h), h2]
          · simp [e2FaceBox, vec6, Bool.eq_false_iff.mpr fun h => hni (hm.2.1.mpr h), h2]
          · simp [e2FaceBox, vec6, Bool.eq_false_iff.mpr fun h => hni (hm.2.2.2.1.mpr h), h2]
          · simp [e2FaceBox, vec6, Bool.eq_false_iff.mpr fun h => hni (hm.2.2.2.2.mpr h), h2])
        ⟨rfl, rfl, rfl, rfl⟩ hsp (e2FaceBox_ok s1 s2 s3 s4 s5).1
        (fun s hs => by
          cases s with
          | gamma4 _ =>
            rcases hsp _ hs with ⟨_, _, h⟩ | h
            · cases h
            · cases h
              exact (e2FaceBox_ok s1 s2 s3 s4 s5).2
          | _ => trivial)
        x (hmem_face hx hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2) (hdom_in hx) (fun k hk => by
          have hk0 := hS k hk; simpa [loE2, hk0] using hgt k hk)
  have hres := v4_fermat_cascade_5_rad2_y4 cfg y1 h1l h1h (fun i => by fin_cases i <;> rfl)
    (fun x hx => eval_gamma4_sym_rad2_analytic cfg .v4 (e2FaceBox false false false false false) _
      Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23456_fbase_ok
      (e2FaceBox_ok false false false false false).1 (e2FaceBox_ok false false false false false).2
        x (hmem_face hx (by simp) (by simp) (by simp) (by simp) (by simp)) (hdom_in hx))
    (fun S hS hne hc => by
      have hS_eq : S = (if (3 : Fin 6) ∈ S then insert 3 (S.erase 3) else S.erase 3) := by by_cases
        h3 : (3 : Fin 6) ∈ S <;> simp [h3]
      by_cases h3 : (3 : Fin 6) ∈ S <;> simp only [h3, ↓reduceIte] at hS_eq <;>
        rcases hc with hW | hW | hW | hW | hW | hW | hW <;> rw [hW] at hS_eq <;> subst hS_eq
      · exact runFace {3} false false true false false [3] true
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2356_f4_ok hS
      · exact runFace {3, 5} false false true false true [3, 5] true
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p235_f46_ok hS
      · exact runFace {3, 4, 5} false false true true true [3, 4] false
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23_f456_ok hS
      · exact runFace {3, 2, 5} false true true false true [2, 3] false
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p25_f346_ok hS
      · exact runFace {3, 2, 4} false true true true false [2, 3] false
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p26_f345_ok hS
      · exact runFace {3, 2, 4, 5} false true true true true [3, 2, 4, 5] false
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2_f3456_ok hS
      · exact runFace {3, 1, 2, 4, 5} true true true true true [1, 2, 3, 5] false
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_pnone_f23456_ok hS
      · exact absurd hne (by simp)
      · exact runFace {5} false false false false true [5] true
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2345_f6_ok hS
      · exact runFace {4, 5} false false false true true [4] false
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p234_f56_ok hS
      · exact runFace {2, 5} false true false false true [2] true
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p245_f36_ok hS
      · exact runFace {2, 4} false true false true false [2] true
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p246_f35_ok hS
      · exact runFace {2, 4, 5} false true false true true [4, 2, 5] false
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p24_f356_ok hS
      · exact runFace {1, 2, 4, 5} true true false true true [1, 2, 5] false
          Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p4_f2356_ok hS)
    (vec6 y1 y2 y3 y4 y5 y6) ⟨rfl, fun i hi => by
      fin_cases i <;> first
        | exact absurd rfl hi
        | simp only [loE2, vec6, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Finset.mem_insert,
            Fin.reduceEq, Finset.mem_singleton, or_self, or_false, or_true, ↓reduceIte]
          exact ⟨by assumption, by assumption⟩⟩
  rw [cfgG_eq] at hres; simpa [vec6] using hres

private theorem pin_axis_rad2 (k : Fin 6) (x : Fin 6 → ℝ) (lo : ℝ) (hlo : lo ≤ x k) (h1h : x 0 ≤ 2 *
  h0) (hk0 : k ≠ 0)
    (hdom : ∀ t, lo ≤ t → t ≤ x k → RestCornerDom (Function.update x k t))
    (hupper : ∀ t, lo ≤ t → t ≤ x k → ∀ i : Fin 6, i ≠ 0 → Function.update x k t i ≤ 2 * hminus)
    (hd : ∀ t, lo ≤ t → t ≤ x k →
      0 < restDerivTarget k (cfgG true true true true true true) (Function.update x k t) ∨
        yOfX rad2X (Function.update x k t 0) (Function.update x k t 1) (Function.update x k t 2)
          (Function.update x k t 3) (Function.update x k t 4) (Function.update x k t 5) > 2)
    (hface : GoalE2 (Function.update x k lo 0) (Function.update x k lo 1) (Function.update x k lo 2)
        (Function.update x k lo 3) (Function.update x k lo 4) (Function.update x k lo 5)) :
    GoalE2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  let cfg := cfgG true true true true true true; let a := Function.update x k lo
  have hEq : ∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ x i) → z = Function.update x k (z k) ∧ lo ≤ z
    k ∧ z k ≤ x k := fun z hz =>
    ⟨funext fun i => by
        by_cases h : i = k
        · subst h
          simp
        · have hi' := hz i
          simp only [a, Function.update_of_ne h] at hi' ⊢
          exact le_antisymm hi'.2 hi'.1,
      by simpa [a] using (hz k).1, (hz k).2⟩
  have hres := pos_of_downward_fermat_left (F := restGamma4F cfg) (G := fun z => yOfX rad2X (z 0) (z
    1) (z 2) (z 3) (z 4) (z 5) > 2) (a := a) (b := x) (S := {k})
    (restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (a i) (x i))
      (fun z hz i => by
        obtain ⟨heq, h1, h2⟩ := hEq z fun j => hz j (Set.mem_univ j)
        have hdm : RestCornerDom z := heq ▸ hdom (z k) h1 h2
        linarith [(hdm.2.2.1 i).1])
      (fun z hz => let ⟨heq, h1, h2⟩ := hEq z fun j => hz j (Set.mem_univ j); heq ▸ (hdom (z k) h1
        h2).2.2.2))
    (fun y z hyz hyb _ hGz =>
      let ⟨hyE, hy1, hy2⟩ := hEq y fun i => ⟨le_trans (hyz i).1 (hyz i).2, hyb i⟩
      let ⟨hzE, hz1, hz2⟩ := hEq z fun i => ⟨(hyz i).1, le_trans (hyz i).2 (hyb i)⟩
      rad2Gt2_downward (hyE ▸ hdom (y k) hy1 hy2) (hzE ▸ hdom (z k) hz1 hz2) (fun i => (hyz i).2)
        hGz)
    (fun j hj z hz hzj => by
      simp only [Finset.mem_singleton] at hj
      subst j
      obtain ⟨heq, _, _⟩ := hEq z hz
      rw [cfgG_eq, heq, show z k = lo by simpa [a] using hzj]
      exact hface)
    (fun z hz _ => by
      obtain ⟨heq, hzl, hzh⟩ := hEq z hz; rcases hd (z k) hzl hzh with hD | hR
      · rw [← heq] at hD; have hdm : RestCornerDom z := heq ▸ hdom (z k) hzl hzh
        have hlm_z : ∀ i, if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := fun i => by
          have hm : cfg.lmMask i = true := by fin_cases i <;> rfl
          simp only [hm, ↓reduceIte]
          by_cases hi : i = 0
          · subst hi
            rw [heq, Function.update_of_ne hk0.symm]
            exact h1h
          · have hu := hupper (z k) hzl hzh i hi; rw [← heq] at hu; linarith [two_hminus_lt_two_h0]
        exact Or.inr (Or.inr ⟨k, by simp, _, restGamma4F_hasDerivWithinAt_axis k cfg z (fun i => by
          linarith [(hdm.2.2.1 i).1]) hdm.2.2.2 hlm_z
          (fun h => by
            have hk : cfg.lmMask k = true := by fin_cases k <;> rfl
            rw [hk] at h
            cases h), div_pos hD (Real.sqrt_pos.mpr hdm.2.2.2)⟩)
      · rw [← heq] at hR; exact Or.inr (Or.inl hR))
    x (fun i => if h : i = k then by subst h; simp [a, hlo] else by simp [a, Function.update_of_ne
      h])
  rw [cfgG_eq] at hres; exact hres

private theorem deriv_rad2_of_box (k : Fin 6) (sym : SymGroupKind) (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAnalytic56 [.deriv k (cfgG true true true true true true)] [.rad2Gt2] [] sym
      box tree = true)
    (hb : BoxOK box) (hsym : SymInvariant sym (RestTreeGoal [restDerivTarget k (cfgG true true true
      true true true)] [.rad2Gt2] []))
    (z : Fin 6 → ℝ) (hz : (tBox box).mem z) (hdom : RestCornerDom z) :
    0 < restDerivTarget k (cfgG true true true true true true) z ∨ yOfX rad2X (z 0) (z 1) (z 2) (z
      3) (z 4) (z 5) > 2 := by
  have h := restDeriv_tree_sound_analytic k (cfgG true true true true true true) [.rad2Gt2] [] sym
    box tree hok
    (fun _ => restBoxDom_of_rat hb.1 hb.2.2.1) (tBox_pos_of_ge2 hb.2.2.1) (tBox_del_of_wide8001 hb.1
      hb.2.1 hb.2.2.1 hb.2.2.2) hsym z hz (fun _ => hdom)
  rcases h with ⟨F, hFm, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hFm; subst hFm; exact Or.inl hFp
  · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr hcgp
  · cases ho

private theorem partE2_m1_pin_y4_to_2 (y1 y2 y3 y4 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2
  * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 103 / 50) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h
      : y6 ≤ 2 * hminus)
    (hface : GoalE2 y1 y2 y3 2 y5 y6) : GoalE2 y1 y2 y3 y4 y5 y6 := by
  let cfg := cfgG true true true true true true
  have hsym : SymInvariant .v4 (RestTreeGoal [restDerivTarget 3 cfg] [.rad2Gt2] []) := by
    have hp : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) → ∀ z,
        RestTreeGoal [restDerivTarget 3 cfg] [.rad2Gt2] [] (permAct p z) → RestTreeGoal
          [restDerivTarget 3 cfg] [.rad2Gt2] [] z := fun p hp z hz => by
      have hp3 : p 3 = 3 := by rcases hp with rfl | rfl | rfl <;> rfl
      have hlm_p : ∀ i, cfg.lmMask (p i) = cfg.lmMask i := fun i => by rcases hp with rfl | rfl |
        rfl <;> fin_cases i <;> rfl
      rcases hz with ⟨F, hFm, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hFm
        subst hFm
        rw [restDerivTarget_perm_V4_all 3 cfg p hp hlm_p z, hp3] at hFp
        exact Or.inl ⟨_, List.mem_singleton.mpr rfl, hFp⟩
      · simp only [List.mem_singleton] at hcg
        subst hcg
        exact Or.inr (Or.inl ⟨.rad2Gt2, List.mem_singleton.mpr rfl, by
          dsimp only [cornerGuardProp] at hcgp ⊢
          rwa [(v4_perm_invariants p hp z).2.1] at hcgp⟩)
      · cases ho
    exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr (Or.inr
      rfl))⟩
  have hupd : ∀ t, Function.update (vec6 y1 y2 y3 y4 y5 y6) 3 t = vec6 y1 y2 y3 t y5 y6 := fun t =>
    funext fun i => by fin_cases i <;> simp [vec6, Function.update]
  have hb : BoxOK Shards.nliRestGLFVCVK4.partE2_m1_d4_206_box := boxOK_of_check _ (by decide)
  simpa [vec6] using pin_axis_rad2 3 (vec6 y1 y2 y3 y4 y5 y6) 2 h4l h1h (by decide)
    (fun t htl hth => by
      simp only [vec6] at hth
      rw [hupd t]
      exact restCornerDom_m1 h1l h1h h2l h2h h3l h3h htl
        (by linarith [nb17_two_hminus_bounds.1]) h5l h5h h6l h6h)
    (fun t _ hth i hi => by
      simp only [vec6] at hth
      rw [hupd t]
      fin_cases i <;>
        first
        | exact absurd rfl hi
        | simp only [vec6]; linarith [nb17_two_hminus_bounds.1])
    (fun t htl hth => by
      simp only [vec6] at hth; rw [hupd t]
      exact deriv_rad2_of_box 3 .v4 _ _ Shards.nliRestGLFVCVK4.partE2_m1_d4_206_ok hb hsym _
        (tBox_mem_of_check (fun i => by fin_cases i <;> simp [vec6])
          (show checkSubBox Shards.nliRestGLFVCVK4.partE2_m1_d4_206_box (vec6 246350884418000923 2 2
            2 2 2) (vec6 100000000000000000 1 1 1 1 1)
            (vec6 63 15397 15397 103 15397 15397) (vec6 25 6250 6250 50 6250 6250) = true by decide)
          fun i => by
            rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6]
            · exact ⟨by push_cast; linarith [two_hminus_ge_t18], by push_cast; linarith
              [two_h0_rat]⟩
            · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
            · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
            · exact ⟨by norm_num; exact htl, by push_cast; linarith⟩
            · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
            · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩)
        (restCornerDom_m1 h1l h1h h2l h2h h3l h3h htl (by linarith [nb17_two_hminus_bounds.1]) h5l
          h5h h6l h6h))
    (by rw [hupd 2]; simpa [vec6] using hface)

private theorem partE2_m1_5D_pin_y2 (y1 lo2 y2 y3 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 *
  h0)
    (hlo2 : 2 ≤ lo2) (h2l : lo2 ≤ y2) (h2h : y2 ≤ 57 / 25) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) (hface : GoalE2 y1
      lo2 y3 2 y5 y6) :
    GoalE2 y1 y2 y3 2 y5 y6 := by
  have hupd : ∀ t, Function.update (vec6 y1 y2 y3 2 y5 y6) 1 t = vec6 y1 t y3 2 y5 y6 := fun t =>
    funext fun i => by fin_cases i <;> simp [vec6, Function.update]
  have hb : BoxOK Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_box := boxOK_of_check _ (by decide)
  simpa [vec6] using pin_axis_rad2 1 (vec6 y1 y2 y3 2 y5 y6) lo2 h2l h1h (by decide)
    (fun t htl hth => by
      simp only [vec6] at hth
      rw [hupd t]
      exact restCornerDom_m1 h1l h1h (by linarith) (by linarith [nb17_two_hminus_bounds.1])
        h3l h3h le_rfl two_le_two_hminus h5l h5h h6l h6h)
    (fun t _ hth i hi => by
      simp only [vec6] at hth
      rw [hupd t]
      fin_cases i <;>
        first
        | exact absurd rfl hi
        | simp only [vec6]; linarith [nb17_two_hminus_bounds.1])
    (fun t htl hth => by
      simp only [vec6] at hth; rw [hupd t]
      exact deriv_rad2_of_box 1 .id _ _ Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_ok hb trivial _
        (tBox_mem_of_check (fun i => by fin_cases i <;> simp [vec6])
          (show checkSubBox Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_box (vec6 246350884418000923 2 2
            2 2 2) (vec6 100000000000000000 1 1 1 1 1)
            (vec6 63 57 15397 2 15397 15397) (vec6 25 25 6250 1 6250 6250) = true by decide)
          fun i => by
            rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6]
            · exact ⟨by push_cast; linarith [two_hminus_ge_t18], by push_cast; linarith
              [two_h0_rat]⟩
            · exact ⟨by norm_num; linarith, by push_cast; linarith⟩
            · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
            · norm_num
            · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
            · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩)
        (restCornerDom_m1 h1l h1h (by linarith) (by linarith [nb17_two_hminus_bounds.1]) h3l h3h
          le_rfl two_le_two_hminus h5l h5h h6l h6h))
    (by rw [hupd lo2]; simpa [vec6] using hface)

private theorem partE2_m1_5D_pin_y3 (y1 y2 y3 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 57 / 25)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) (hface : GoalE2 y1
      y2 2 2 y5 y6) :
    GoalE2 y1 y2 y3 2 y5 y6 :=
  gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 2 y5 y6) (by
    simpa [permAct, cOxIdx1, vec6] using partE2_m1_5D_pin_y2 y1 2 y3 y2 y6 y5 h1l h1h le_rfl h3l h3h
      h2l h2h h6l h6h h5l h5h
      (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 2 y2 2 y6 y5) (by simpa [permAct, cOxIdx1,
        vec6] using hface)))

private theorem partE2_m1_5D_pin_y5 (y1 y2 y3 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 57 / 25) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) (hface : GoalE2 y1 y2
      y3 2 2 y6) :
    GoalE2 y1 y2 y3 2 y5 y6 :=
  gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 2 y5 y6) (by
    simpa [permAct, cOxIdx2, vec6] using partE2_m1_5D_pin_y2 y1 2 y5 y6 y2 y3 h1l h1h le_rfl h5l h5h
      h6l h6h h2l h2h h3l h3h
      (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 2 y6 2 y2 y3) (by simpa [permAct,
        cOxIdx2, vec6] using hface)))

private theorem partE2_m1_5D_pin_y6 (y1 y2 y3 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 57 / 25) (hface : GoalE2 y1 y2
      y3 2 y5 2) :
    GoalE2 y1 y2 y3 2 y5 y6 :=
  gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 2 y5 y6) (by
    simpa [permAct, cOxIdx3, vec6] using partE2_m1_5D_pin_y2 y1 2 y6 y5 y3 y2 h1l h1h le_rfl h6l h6h
      h5l h5h h3l h3h h2l h2h
      (gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 2 y5 2 y3 y2) (by simpa [permAct,
        cOxIdx3, vec6] using hface)))

private theorem partE2_m1_y4eq2_all_le_228 (y1 y2 y3 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤
  2 * h0)
    (h2l : 103 / 50 ≤ y2) (h2h : y2 ≤ 57 / 25) (h3l : 2 ≤ y3) (h3h : y3 ≤ 57 / 25)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 57 / 25) (h6l : 2 ≤ y6) (h6h : y6 ≤ 57 / 25) : GoalE2 y1 y2 y3 2 y5
      y6 := by
  have h228_hm : (57 / 25 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  refine partE2_m1_5D_pin_y6 y1 y2 y3 y5 y6 h1l h1h (by linarith) (by linarith) h3l (by linarith)
    h5l (by linarith) h6l h6h ?_
  refine partE2_m1_5D_pin_y5 y1 y2 y3 y5 2 h1l h1h (by linarith) (by linarith) h3l (by linarith) h5l
    h5h le_rfl two_le_two_hminus ?_
  refine partE2_m1_5D_pin_y3 y1 y2 y3 2 2 h1l h1h (by linarith) (by linarith) h3l h3h le_rfl
    two_le_two_hminus le_rfl two_le_two_hminus ?_
  refine partE2_m1_5D_pin_y2 y1 (103 / 50) y2 2 2 2 h1l h1h (by norm_num) h2l h2h le_rfl
    two_le_two_hminus le_rfl two_le_two_hminus le_rfl two_le_two_hminus ?_
  have hb1D : BoxOK Shards.nliRestGLFVCVK4.partE2_m1_1D_206_box := boxOK_of_check _ (by decide)
  left
  have h := restGamma4_tree_sound_analytic (cfgG true true true true true true) [] [] .id
    Shards.nliRestGLFVCVK4.partE2_m1_1D_206_box Shards.nliRestGLFVCVK4.partE2_m1_1D_206_tree
      Shards.nliRestGLFVCVK4.partE2_m1_1D_206_ok (fun hc => absurd rfl hc)
    (tBox_pos_of_ge2 hb1D.2.2.1) (tBox_del_of_wide8001 hb1D.1 hb1D.2.1 hb1D.2.2.1 hb1D.2.2.2)
    (boxLmOK_of_check (by decide))
    trivial (vec6 y1 (103 / 50) 2 2 2 2)
    (tBox_mem_of_check (fun i => by fin_cases i <;> simp [vec6])
      (show checkSubBox Shards.nliRestGLFVCVK4.partE2_m1_1D_206_box (vec6 246350884418000923 103 2 2
        2 2) (vec6 100000000000000000 50 1 1 1 1)
        (vec6 63 103 2 2 2 2) (vec6 25 50 1 1 1 1) = true by decide)
      fun i => by fin_cases i <;> simp only [vec6] <;> [exact ⟨by push_cast; linarith
        [two_hminus_ge_t18], by push_cast; linarith [two_h0_rat]⟩; norm_num; norm_num; norm_num;
        norm_num; norm_num])
    (fun hc => absurd rfl hc)
  rcases h with ⟨F, hFm, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hFm; subst hFm; rw [cfgG_eq] at hFp; simpa [vec6] using hFp
  · cases hc
  · cases ho

private noncomputable def e2ShardBox (s1 s2 s4 s5 : Bool) : CBox6 :=
  ⟨vec6 ⟨4927, 1999⟩ (if s1 then ⟨57, 24⟩ else ⟨2, 0⟩) (if s2 then ⟨57, 24⟩ else ⟨2, 0⟩) ⟨2, 0⟩
     (if s4 then ⟨57, 24⟩ else ⟨2, 0⟩) (if s5 then ⟨57, 24⟩ else ⟨2, 0⟩),
   vec6 ⟨63, 24⟩ (if s1 then ⟨15397, 6249⟩ else ⟨2, 0⟩) (if s2 then ⟨15397, 6249⟩ else ⟨2, 0⟩) ⟨2,
     0⟩
     (if s4 then ⟨15397, 6249⟩ else ⟨2, 0⟩) (if s5 then ⟨15397, 6249⟩ else ⟨2, 0⟩)⟩

private theorem eval_e2ShardBox (s1 s2 s4 s5 : Bool) (sym : SymGroupKind) (t : RestTree)
    (hok : checkRestTreeAnalytic56 [.gamma4 (cfgG true true true true true true)] [.rad2Gt2] [] sym
      (e2ShardBox s1 s2 s4 s5) t = true)
    {y1 a2 a3 a5 a6 : ℝ} (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (ha2 : if s1 then 57 / 25 ≤ a2 ∧ a2 ≤ 2 * hminus else a2 = 2) (ha3 : if s2 then 57 / 25 ≤ a3 ∧
      a3 ≤ 2 * hminus else a3 = 2)
    (ha5 : if s4 then 57 / 25 ≤ a5 ∧ a5 ≤ 2 * hminus else a5 = 2) (ha6 : if s5 then 57 / 25 ≤ a6 ∧
      a6 ≤ 2 * hminus else a6 = 2) :
    GoalE2 y1 a2 a3 2 a5 a6 := by
  have hokB : BoxOK (e2ShardBox s1 s2 s4 s5) := boxOK_of_check _
    ((by decide : ∀ a1 a2 a4 a5 : Bool, checkBoxOK (e2ShardBox a1 a2 a4 a5) = true) s1 s2 s4 s5)
  have hlmB : BoxLmOK (cfgG true true true true true true) (e2ShardBox s1 s2 s4 s5) :=
    boxLmOK_of_check
    ((by decide : ∀ a1 a2 a4 a5 : Bool, checkBoxLm (cfgG true true true true true true).lmMask
      (e2ShardBox a1 a2 a4 a5) = true) s1 s2 s4 s5)
  obtain ⟨hhml, _, hh0, _, h2, _, h228, hhmh⟩ := qr_m1_vals
  have hmem : (tBox (e2ShardBox s1 s2 s4 s5)).mem (vec6 y1 a2 a3 2 a5 a6) := fun i => by
    fin_cases i
    · simp only [tBox, e2ShardBox, vec6, hhml, hh0]; exact ⟨by linarith [two_hminus_lo_rat], by
      linarith [two_h0_rat]⟩
    · cases s1 <;> simp only [tBox, e2ShardBox, vec6, h2, h228, hhmh, Bool.false_eq_true,
      ↓reduceIte] at ha2 ⊢ <;> constructor <;> linarith [two_hminus_hi_rat]
    · cases s2 <;> simp only [tBox, e2ShardBox, vec6, h2, h228, hhmh, Bool.false_eq_true,
      ↓reduceIte] at ha3 ⊢ <;> constructor <;> linarith [two_hminus_hi_rat]
    · simp [tBox, e2ShardBox, vec6, h2]
    · cases s4 <;> simp only [tBox, e2ShardBox, vec6, h2, h228, hhmh, Bool.false_eq_true,
      ↓reduceIte] at ha5 ⊢ <;> constructor <;> linarith [two_hminus_hi_rat]
    · cases s5 <;> simp only [tBox, e2ShardBox, vec6, h2, h228, hhmh, Bool.false_eq_true,
      ↓reduceIte] at ha6 ⊢ <;> constructor <;> linarith [two_hminus_hi_rat]
  have hbnd : ∀ {s : Bool} {a : ℝ}, (if s then 57 / 25 ≤ a ∧ a ≤ 2 * hminus else a = 2) → 2 ≤ a ∧ a
    ≤ 2 * hminus := fun {s} {a} h => by
    cases s
    · change a = 2 at h
      subst a
      exact ⟨le_rfl, two_le_two_hminus⟩
    · change 57 / 25 ≤ a ∧ a ≤ 2 * hminus at h
      exact ⟨by linarith, h.2⟩
  have h := eval_gamma4_sym_rad2_analytic (cfgG true true true true true true) sym (e2ShardBox s1 s2
    s4 s5) t hok hokB hlmB
    (vec6 y1 a2 a3 2 a5 a6) hmem (restCornerDom_m1 h1l h1h (hbnd ha2).1 (hbnd ha2).2 (hbnd ha3).1
      (hbnd ha3).2 le_rfl two_le_two_hminus (hbnd ha5).1 (hbnd ha5).2 (hbnd ha6).1 (hbnd ha6).2)
  rw [cfgG_eq] at h; simpa [vec6] using h

private theorem partE2_m1_y4eq2_any_ge_228 (y1 y2 y3 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤
  2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hbig : 57 / 25 ≤ y2 ∨ 57 / 25 ≤ y3 ∨ 57 / 25 ≤ y5 ∨ 57 / 25 ≤ y6) : GoalE2 y1 y2 y3 2 y5 y6 :=
      by
  let okA (a : ℝ) := a = 2 ∨ (57 / 25 ≤ a ∧ a ≤ 2 * hminus)
  suffices hred : ∀ a2 a3 a5 a6 : ℝ, okA a2 → okA a3 → okA a5 → okA a6 →
      (57 / 25 ≤ a2 ∨ 57 / 25 ≤ a3 ∨ 57 / 25 ≤ a5 ∨ 57 / 25 ≤ a6) → GoalE2 y1 a2 a3 2 a5 a6 by
    have hbnd : ∀ {a : ℝ}, okA a → 2 ≤ a ∧ a ≤ 2 * hminus := fun {a} h => h.elim (fun e => by
      rw [e]
      exact ⟨le_rfl, two_le_two_hminus⟩) (fun h => ⟨by linarith, h.2⟩)
    have step6 : ∀ a2 a3 a5, okA a2 → okA a3 → okA a5 → (57 / 25 ≤ a2 ∨ 57 / 25 ≤ a3 ∨ 57 / 25 ≤ a5
      ∨ 57 / 25 ≤ y6) → GoalE2 y1 a2 a3 2 a5 y6 := fun a2 a3 a5 ha2 ha3 ha5 hb => by
      by_cases h6 : 57 / 25 ≤ y6; · exact hred a2 a3 a5 y6 ha2 ha3 ha5 (Or.inr ⟨h6, h6h⟩) hb
      · push Not at h6
        exact partE2_m1_5D_pin_y6 y1 a2 a3 a5 y6 h1l h1h (hbnd ha2).1 (hbnd ha2).2
          (hbnd ha3).1 (hbnd ha3).2 (hbnd ha5).1 (hbnd ha5).2 h6l (le_of_lt h6)
          (hred a2 a3 a5 2 ha2 ha3 ha5 (Or.inl rfl) (by
            rcases hb with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · linarith))
    have step5 : ∀ a2 a3, okA a2 → okA a3 → (57 / 25 ≤ a2 ∨ 57 / 25 ≤ a3 ∨ 57 / 25 ≤ y5 ∨ 57 / 25 ≤
      y6) → GoalE2 y1 a2 a3 2 y5 y6 := fun a2 a3 ha2 ha3 hb => by
      by_cases h5 : 57 / 25 ≤ y5; · exact step6 a2 a3 y5 ha2 ha3 (Or.inr ⟨h5, h5h⟩) hb
      · push Not at h5
        exact partE2_m1_5D_pin_y5 y1 a2 a3 y5 y6 h1l h1h (hbnd ha2).1 (hbnd ha2).2
          (hbnd ha3).1 (hbnd ha3).2 h5l (le_of_lt h5) h6l h6h
          (step6 a2 a3 2 ha2 ha3 (Or.inl rfl) (by
            rcases hb with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · linarith
            · exact Or.inr (Or.inr (Or.inr h))))
    have step3 : ∀ a2, okA a2 → (57 / 25 ≤ a2 ∨ 57 / 25 ≤ y3 ∨ 57 / 25 ≤ y5 ∨ 57 / 25 ≤ y6) → GoalE2
      y1 a2 y3 2 y5 y6 := fun a2 ha2 hb => by
      by_cases h3 : 57 / 25 ≤ y3; · exact step5 a2 y3 ha2 (Or.inr ⟨h3, h3h⟩) hb
      · push Not at h3
        exact partE2_m1_5D_pin_y3 y1 a2 y3 y5 y6 h1l h1h (hbnd ha2).1 (hbnd ha2).2
          h3l (le_of_lt h3) h5l h5h h6l h6h
          (step5 a2 2 ha2 (Or.inl rfl) (by
            rcases hb with h | h | h | h
            · exact Or.inl h
            · linarith
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))))
    by_cases h2 : 57 / 25 ≤ y2; · exact step3 y2 (Or.inr ⟨h2, h2h⟩) hbig
    · push Not at h2
      exact partE2_m1_5D_pin_y2 y1 2 y2 y3 y5 y6 h1l h1h le_rfl h2l (le_of_lt h2)
        h3l h3h h5l h5h h6l h6h
        (step3 2 (Or.inl rfl) (by
          rcases hbig with h | h | h | h
          · linarith
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))))
  let hf0001 a6 h6 := eval_e2ShardBox false false false true .id _
    Shards.nliRestGLFVCVK4.partE2_m1_5D_f0001_ok h1l h1h rfl rfl rfl h6 (a6 := a6)
  let hf0011 a5 a6 h5 h6 := eval_e2ShardBox false false true true .z2_12_45 _
    Shards.nliRestGLFVCVK4.partE2_m1_5D_f0011_ok h1l h1h rfl rfl h5 h6 (a5 := a5) (a6 := a6)
  let hf0101 a3 a6 h3 h6 := eval_e2ShardBox false true false true .z2_14_25 _
    Shards.nliRestGLFVCVK4.partE2_m1_5D_f0101_ok h1l h1h rfl h3 rfl h6 (a3 := a3) (a6 := a6)
  let hf0110 a3 a5 h3 h5 := eval_e2ShardBox false true true false .z2_15_24 _
    Shards.nliRestGLFVCVK4.partE2_m1_5D_f0110_ok h1l h1h rfl h3 h5 rfl (a3 := a3) (a5 := a5)
  let hf0111 a3 a5 a6 h3 h5 h6 := eval_e2ShardBox false true true true .id _
    Shards.nliRestGLFVCVK4.partE2_m1_5D_f0111_ok h1l h1h rfl h3 h5 h6 (a3 := a3) (a5 := a5) (a6 :=
    a6)
  intro a2 a3 a5 a6 ha2 ha3 ha5 ha6 hne
  rcases ha2 with rfl | h2 <;> rcases ha3 with rfl | h3 <;> rcases ha5 with rfl | h5 <;> rcases ha6
    with rfl | h6
  · rcases hne with h | h | h | h <;> linarith
  · exact hf0001 a6 h6
  · exact gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 2 2 2 a5 2) (by
      simpa [permAct, cOxIdx1, vec6] using hf0001 a5 h5)
  · exact hf0011 a5 a6 h5 h6
  · exact gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 2 a3 2 2 2) (by
      simpa [permAct, cOxIdx2, vec6] using hf0001 a3 h3)
  · exact hf0101 a3 a6 h3 h6
  · exact hf0110 a3 a5 h3 h5
  · exact hf0111 a3 a5 a6 h3 h5 h6
  · exact gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 a2 2 2 2 2) (by
      simpa [permAct, cOxIdx3, vec6] using hf0001 a2 h2)
  · exact gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 a2 2 2 2 a6) (by
      simpa [permAct, cOxIdx1, vec6] using hf0110 a2 a6 h2 h6)
  · exact gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 a2 2 2 a5 2) (by
      simpa [permAct, cOxIdx1, vec6] using hf0101 a2 a5 h2 h5)
  · exact gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 a2 2 2 a5 a6) (by
      simpa [permAct, cOxIdx1, vec6] using hf0111 a2 a6 a5 h2 h6 h5)
  · exact gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 a2 a3 2 2 2) (by
      simpa [permAct, cOxIdx2, vec6] using hf0011 a2 a3 h2 h3)
  · exact gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 a2 a3 2 2 a6) (by
      simpa [permAct, cOxIdx2, vec6] using hf0111 a6 a2 a3 h6 h2 h3)
  · exact gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 a2 a3 2 a5 2) (by
      simpa [permAct, cOxIdx3, vec6] using hf0111 a5 a3 a2 h5 h3 h2)
  · exact eval_e2ShardBox true true true true .v4 _ Shards.nliRestGLFVCVK4.partE2_m1_5D_f1111_ok h1l
      h1h h2 h3 h5 h6

private theorem partE2_outer_m1 (y1 y2 y3 y4 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6)
      (h6h : y6 ≤ 2 * hminus)
    (hout : 103 / 50 ≤ y2 ∨ 103 / 50 ≤ y3 ∨ 103 / 50 ≤ y4 ∨ 103 / 50 ≤ y5 ∨ 103 / 50 ≤ y6) : GoalE2
      y1 y2 y3 y4 y5 y6 := by
  by_cases h4ge : 103 / 50 ≤ y4
  · exact partE2_m1_y4ge206 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4ge h4h h5l h5h h6l h6h
  · push Not at h4ge
    refine partE2_m1_pin_y4_to_2 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (le_of_lt h4ge) h5l
      h5h h6l h6h ?_
    by_cases hbig : 57 / 25 ≤ y2 ∨ 57 / 25 ≤ y3 ∨ 57 / 25 ≤ y5 ∨ 57 / 25 ≤ y6
    · exact partE2_m1_y4eq2_any_ge_228 y1 y2 y3 y5 y6 h1l h1h h2l h2h h3l h3h h5l h5h h6l h6h hbig
    · push Not at hbig
      rcases hout with h2g | h3g | h4g | h5g | h6g
      · exact partE2_m1_y4eq2_all_le_228 y1 y2 y3 y5 y6 h1l h1h h2g (le_of_lt hbig.1) h3l (le_of_lt
        hbig.2.1) h5l (le_of_lt hbig.2.2.1) h6l (le_of_lt hbig.2.2.2)
      · exact gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 2 y5 y6) (by
          simpa [permAct, cOxIdx1, vec6] using
            partE2_m1_y4eq2_all_le_228 y1 y3 y2 y6 y5 h1l h1h h3g (le_of_lt hbig.2.1)
              h2l (le_of_lt hbig.1) h6l (le_of_lt hbig.2.2.2) h5l (le_of_lt hbig.2.2.1))
      · linarith
      · exact gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 2 y5 y6) (by
          simpa [permAct, cOxIdx2, vec6] using
            partE2_m1_y4eq2_all_le_228 y1 y5 y6 y2 y3 h1l h1h h5g
              (le_of_lt hbig.2.2.1) h6l (le_of_lt hbig.2.2.2) h2l (le_of_lt hbig.1) h3l (le_of_lt
              hbig.2.1))
      · exact gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 2 y5 y6) (by
          simpa [permAct, cOxIdx3, vec6] using
            partE2_m1_y4eq2_all_le_228 y1 y6 y5 y3 y2 h1l h1h h6g
              (le_of_lt hbig.2.2.2) h5l (le_of_lt hbig.2.2.1) h3l (le_of_lt hbig.2.1) h2l (le_of_lt
              hbig.1))

theorem partE2_outer (y1 y2 y3 y4 y5 y6 : ℝ) (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6)
      (h6h : y6 ≤ 2 * hminus)
    (hout : 103 / 50 ≤ y2 ∨ 103 / 50 ≤ y3 ∨ 103 / 50 ≤ y4 ∨ 103 / 50 ≤ y5 ∨ 103 / 50 ≤ y6) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  by_cases h1m : y1 ≤ 2 * h0
  · exact partE2_outer_m1 y1 y2 y3 y4 y5 y6 h1l h1m h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h hout
  · push Not at h1m
    rcases partE2_outer_m1 (2 * h0) y2 y3 y4 y5 y6 (le_of_lt two_hminus_lt_two_h0) le_rfl h2l h2h
      h3l h3h h4l h4h h5l h5h h6l h6h hout with hF | hR
    · exact Or.inl (lt_of_lt_of_le hF (SharedW0.sh_D1_M0_MSSSSS y1 y2 y3 y4 y5 y6 (le_of_lt h1m) h1h
      h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h))
    · right; exact rad2Gt2_downward (y := vec6 y1 y2 y3 y4 y5 y6) (z := vec6 (2 * h0) y2 y3 y4 y5
      y6)
        (restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by
          simp only [vec6]
          linarith [two_hplus_eq])
          (fun i => by fin_cases i <;> simp only [vec6] <;> constructor <;> linarith
            [two_le_two_hminus, two_hplus_le_sqrt8, two_hminus_le_sqrt8]))
        (restCornerDom_m1 (le_of_lt two_hminus_lt_two_h0) le_rfl h2l h2h h3l h3h h4l h4h h5l h5h h6l
          h6h)
        (fun i => by fin_cases i <;> simp only [vec6] <;> linarith) hR

end Kepler.Nli.RestCompact.CloseW1BPartE
