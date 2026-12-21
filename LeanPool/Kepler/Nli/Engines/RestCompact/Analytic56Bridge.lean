/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Sound
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreSound

/-!
# Analytic56Bridge

Kepler.Nli.Engines.RestCompact.Analytic56Bridge — Master `checkRestTreeAnalytic56` Soundness &
Wrappers.

Proves (True Standard Three, 0 `sorryAx`, 0 `native_decide`):
- `checkRestTreeAnalytic56_sound_goal_ex` (all 11 constructors, `V4`/`Z2`, corner/order guards,
`monoPin`/`concaveSplit`)
- `restGamma4_tree_sound_analytic`, `restDeriv_tree_sound_analytic`
- `restSpec_tree_sound_goal_analytic`, `restSpec_tree_sound_goal_noMC_analytic`
- `ballGamma4_tree_sound_analytic`, `ballDeriv_tree_sound_analytic`

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB boxSplitLeft boxSplitRight tBox qrToQ
  qrToQ_def deltaXY)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound
open Kepler.Nli.Engines.OxCompact (cOxIdx1 cOxIdx2 cOxIdx3)


/-! ## 4. Master Soundness of `checkRestTreeAnalytic56` & One-Call Consumer Wrappers -/

private theorem tBox_lo_eq (b : CBox6) (i : Fin 6) :
    (((tBox b).lo i).toQ : ℝ) = (OxCompact.qrToQ (b.lo i) : ℝ) := by
  simp [tBox, OxCompact.qrToQ_def]
private theorem tBox_hi_eq (b : CBox6) (i : Fin 6) :
    (((tBox b).hi i).toQ : ℝ) = (OxCompact.qrToQ (b.hi i) : ℝ) := by
  simp [tBox, OxCompact.qrToQ_def]

private theorem qrEqB_toR' {a b : OxI.QR} (h : qrEqB a b = true) :
    (OxCompact.qrToQ a : ℝ) = (OxCompact.qrToQ b : ℝ) := by
  unfold qrEqB at h; rw [Bool.and_eq_true] at h
  have h1 : (OxCompact.qrToQ a : ℝ) ≤ (OxCompact.qrToQ b : ℝ) := by
    exact_mod_cast (OxCompact.qrVal_le _ _).mp h.1
  have h2 : (OxCompact.qrToQ b : ℝ) ≤ (OxCompact.qrToQ a : ℝ) := by
    exact_mod_cast (OxCompact.qrVal_le _ _).mp h.2
  linarith

private theorem boxPermSymB_mem' {p : Fin 6 → Fin 6} {b : CBox6}
    (hsym : boxPermSymB p b = true) {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    (tBox b).mem (permAct p x) := by
  intro i
  have hi := List.all_eq_true.mp hsym i (List.mem_finRange i)
  rw [Bool.and_eq_true] at hi
  have hlo := qrEqB_toR' hi.1; have hhi := qrEqB_toR' hi.2
  exact ⟨by rw [tBox_lo_eq, ← hlo, ← tBox_lo_eq]; exact (hx (p i)).1,
         by rw [tBox_hi_eq, ← hhi, ← tBox_hi_eq]; exact (hx (p i)).2⟩

private theorem boxValidB_le' {b : CBox6} (hv : boxValidB b.lo b.hi = true) (i : Fin 6) :
    (OxCompact.qrToQ (b.lo i) : ℝ) ≤ (OxCompact.qrToQ (b.hi i) : ℝ) := by
  exact_mod_cast (OxCompact.qrVal_le _ _).mp (List.all_eq_true.mp hv i (List.mem_finRange i))

private theorem qrMidRed_toR' (a b : OxI.QR) :
    (OxCompact.qrToQ (qrMidRed a b) : ℝ) = ((OxCompact.qrToQ a : ℝ) + (OxCompact.qrToQ b : ℝ)) / 2
      := by
  unfold qrMidRed; dsimp only
  have hd : 0 < 2 * (a.d + 1) * (b.d + 1) := by positivity
  have hmk := QNorm.mkRed_toR (a.n * ((b.d + 1 : Nat) : Int) + b.n * ((a.d + 1 : Nat) : Int))
    (2 * (a.d + 1) * (b.d + 1)) hd
  unfold QNorm.toR at hmk
  have hlhs : (OxCompact.qrToQ ⟨(QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) *
    (b.d + 1))).n,
      (QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).d⟩ : ℝ) =
      (((QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).n : ℝ) /
       (((QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).d + 1 :
         Nat) : ℝ)) := by
    simp only [OxCompact.qrToQ_def]; push_cast; rfl
  rw [hlhs, hmk]; simp only [OxCompact.qrToQ_def]
  have ha : ((a.d + 1 : Nat) : ℝ) ≠ 0 := by positivity
  have hb : ((b.d + 1 : Nat) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [ha, hb]

private theorem qrMidRed_bounds' {a b : OxI.QR} (hle : (OxCompact.qrToQ a : ℝ) ≤ (OxCompact.qrToQ b
  : ℝ)) :
    (OxCompact.qrToQ a : ℝ) ≤ (OxCompact.qrToQ (qrMidRed a b) : ℝ) ∧ (OxCompact.qrToQ (qrMidRed a b)
      : ℝ) ≤ (OxCompact.qrToQ b : ℝ) := by
  rw [qrMidRed_toR']; exact ⟨by linarith, by linarith⟩

private theorem restBoxDom_mono' {b1 b2 : CBox6} (hdom : RestBoxDom b1)
    (hle : ∀ i : Fin 6, (OxCompact.qrToQ (b1.lo i) : ℝ) ≤ (OxCompact.qrToQ (b2.lo i) : ℝ)) :
    RestBoxDom b2 :=
  ⟨le_trans hdom.1 (hle 0), fun i => le_trans (hdom.2 i) (hle i)⟩

private theorem boxSplitV4_sub' {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    (hsym : boxV4SymB cur = true) (b1 b2 b4 b5 : Bool) :
    (∀ x, (tBox (boxSplitV4 cur b1 b2 b4 b5)).mem x → (tBox cur).mem x) ∧
    (∀ i, (OxCompact.qrToQ (cur.lo i) : ℝ) ≤ (OxCompact.qrToQ ((boxSplitV4 cur b1 b2 b4 b5).lo i) :
      ℝ)) := by
  simp only [boxV4SymB, Bool.and_eq_true] at hsym
  have eq_lo : ∀ j ∈ ([1, 2, 4, 5] : List (Fin 6)), (OxCompact.qrToQ (cur.lo j) : ℝ) =
    (OxCompact.qrToQ (cur.lo 1) : ℝ) := by
    intro j hj
    have h1 := qrEqB_toR' (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.1 1
      (List.mem_finRange 1))).1
    have h2 := qrEqB_toR' (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.2 1
      (List.mem_finRange 1))).1
    have h3 := qrEqB_toR' (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.2 1
      (List.mem_finRange 1))).1
    change (OxCompact.qrToQ (cur.lo 2) : ℝ) = _ at h1; change (OxCompact.qrToQ (cur.lo 4) : ℝ) = _
      at h2; change (OxCompact.qrToQ (cur.lo 5) : ℝ) = _ at h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> first | rfl | exact h1 | exact h2 | exact h3
  have eq_hi : ∀ j ∈ ([1, 2, 4, 5] : List (Fin 6)), (OxCompact.qrToQ (cur.hi j) : ℝ) =
    (OxCompact.qrToQ (cur.hi 1) : ℝ) := by
    intro j hj
    have h1 := qrEqB_toR' (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.1 1
      (List.mem_finRange 1))).2
    have h2 := qrEqB_toR' (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.2 1
      (List.mem_finRange 1))).2
    have h3 := qrEqB_toR' (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.2 1
      (List.mem_finRange 1))).2
    change (OxCompact.qrToQ (cur.hi 2) : ℝ) = _ at h1; change (OxCompact.qrToQ (cur.hi 4) : ℝ) = _
      at h2; change (OxCompact.qrToQ (cur.hi 5) : ℝ) = _ at h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> first | rfl | exact h1 | exact h2 | exact h3
  have hm := qrMidRed_bounds' (boxValidB_le' hv 1)
  have hlo : ∀ i, (OxCompact.qrToQ (cur.lo i) : ℝ) ≤ (OxCompact.qrToQ ((boxSplitV4 cur b1 b2 b4
    b5).lo i) : ℝ) := by
    intro i; fin_cases i
    · exact le_rfl
    · cases b1 <;> [exact le_rfl; exact hm.1]
    · cases b2
      · exact le_rfl
      · change (OxCompact.qrToQ (cur.lo 2) : ℝ) ≤ OxCompact.qrToQ (qrMidRed (cur.lo 1) (cur.hi 1))
        rw [eq_lo 2 (by simp)]
        exact hm.1
    · exact le_rfl
    · cases b4
      · exact le_rfl
      · change (OxCompact.qrToQ (cur.lo 4) : ℝ) ≤ OxCompact.qrToQ (qrMidRed (cur.lo 1) (cur.hi 1))
        rw [eq_lo 4 (by simp)]
        exact hm.1
    · cases b5
      · exact le_rfl
      · change (OxCompact.qrToQ (cur.lo 5) : ℝ) ≤ OxCompact.qrToQ (qrMidRed (cur.lo 1) (cur.hi 1))
        rw [eq_lo 5 (by simp)]
        exact hm.1
  have hhi : ∀ i, (OxCompact.qrToQ ((boxSplitV4 cur b1 b2 b4 b5).hi i) : ℝ) ≤ (OxCompact.qrToQ
    (cur.hi i) : ℝ) := by
    intro i; fin_cases i
    · exact le_rfl
    · cases b1 <;> [exact hm.2; exact le_rfl]
    · cases b2
      · change (OxCompact.qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ) ≤ OxCompact.qrToQ (cur.hi 2)
        rw [eq_hi 2 (by simp)]
        exact hm.2
      · exact le_rfl
    · exact le_rfl
    · cases b4
      · change (OxCompact.qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ) ≤ OxCompact.qrToQ (cur.hi 4)
        rw [eq_hi 4 (by simp)]
        exact hm.2
      · exact le_rfl
    · cases b5
      · change (OxCompact.qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ) ≤ OxCompact.qrToQ (cur.hi 5)
        rw [eq_hi 5 (by simp)]
        exact hm.2
      · exact le_rfl
  exact ⟨fun x hx i => ⟨le_trans (hlo i) (hx i).1, le_trans (hx i).2 (hhi i)⟩, hlo⟩

private theorem boxSplitPair_sub' {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    (mode : Z2SplitMode) (hsym : boxPermSymB mode.perm cur = true) (hiA hiB : Bool) :
    (∀ x, (tBox (boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB)).mem x → (tBox cur).mem x) ∧
    (∀ i, (OxCompact.qrToQ (cur.lo i) : ℝ) ≤ (OxCompact.qrToQ ((boxSplitPair cur mode.pair.1
      mode.pair.2 hiA hiB).lo i) : ℝ)) := by
  have hperm_pair : mode.perm mode.pair.1 = mode.pair.2 := by cases mode <;> rfl
  have hi_eq := List.all_eq_true.mp hsym mode.pair.1 (List.mem_finRange _)
  rw [Bool.and_eq_true, hperm_pair] at hi_eq
  have eq_lo := qrEqB_toR' hi_eq.1; have eq_hi := qrEqB_toR' hi_eq.2
  have hm := qrMidRed_bounds' (boxValidB_le' hv mode.pair.1)
  have hlo : ∀ i, (OxCompact.qrToQ (cur.lo i) : ℝ) ≤ (OxCompact.qrToQ ((boxSplitPair cur mode.pair.1
    mode.pair.2 hiA hiB).lo i) : ℝ) := by
    intro i; unfold boxSplitPair; dsimp only
    by_cases h1 : i = mode.pair.1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfLo]; cases hiA <;> [exact le_rfl; exact
      hm.1]
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : i = mode.pair.2
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfLo]
        cases hiB <;> simp only [↓reduceIte, Bool.false_eq_true] <;> [exact le_rfl; linarith [eq_lo,
          hm.1]]
      · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
  have hhi : ∀ i, (OxCompact.qrToQ ((boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB).hi i) : ℝ) ≤
    (OxCompact.qrToQ (cur.hi i) : ℝ) := by
    intro i; unfold boxSplitPair; dsimp only
    by_cases h1 : i = mode.pair.1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfHi]; cases hiA <;> [exact hm.2; exact
      le_rfl]
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : i = mode.pair.2
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfHi]
        cases hiB <;> simp only [↓reduceIte, Bool.false_eq_true] <;> [linarith [eq_hi, hm.2]; exact
          le_rfl]
      · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
  exact ⟨fun x hx i => ⟨le_trans (hlo i) (hx i).1, le_trans (hx i).2 (hhi i)⟩, hlo⟩

private theorem boxPinFace_mem_r' {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (d : Fin 6)
  (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem (Function.update x d (if toHi then (OxCompact.qrToQ (b.hi d) :
      ℝ) else (OxCompact.qrToQ (b.lo d) : ℝ))) := by
  intro i; unfold boxPinFace tBox
  by_cases h : i = d
  · subst h; cases toHi <;> (simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]; exact
    ⟨le_rfl, le_rfl⟩)
  · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hx i

private theorem boxPinFace_sub_r' {b : CBox6} (hv : boxValidB b.lo b.hi = true) (d : Fin 6) (toHi :
  Bool) :
    (∀ x, (tBox (boxPinFace b d toHi)).mem x → (tBox b).mem x) ∧
    (∀ i, (OxCompact.qrToQ (b.lo i) : ℝ) ≤ (OxCompact.qrToQ ((boxPinFace b d toHi).lo i) : ℝ)) := by
  have hle := boxValidB_le' hv d
  have hlo : ∀ i, (OxCompact.qrToQ (b.lo i) : ℝ) ≤ (OxCompact.qrToQ ((boxPinFace b d toHi).lo i) :
    ℝ) := by
    intro i; unfold boxPinFace; dsimp only
    by_cases h : i = d; · subst h; simp only [↓reduceIte]; cases toHi <;> [exact le_rfl; exact hle]
    · simp only [h, ↓reduceIte]; exact le_rfl
  refine ⟨fun x hx i => ?_, hlo⟩
  have hxi := hx i; dsimp only [boxPinFace, tBox] at hxi; dsimp only [tBox]
  by_cases h : i = d
  · subst h; cases toHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxi
    · exact ⟨hxi.1, le_trans hxi.2 hle⟩
    · exact ⟨le_trans hle hxi.1, hxi.2⟩
  · simp only [h, ↓reduceIte] at hxi; exact hxi

private theorem aEncl_subbox {root cur : CBox6} (_hv : boxValidB cur.lo cur.hi = true)
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x) :
    ((∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) → ∀ x, boxMemV2 cur x → ∀ i : Fin 6, 0 < x i) ∧
    ((∀ x, (tBox root).mem x → 0 < deltaXY x) → ∀ x, boxMemV2 cur x → 0 < deltaXY x) :=
  ⟨fun h x hx => h x (hsub x hx), fun h x hx => h x (hsub x hx)⟩

private theorem oxLit7S56_sound_a {box : SBox56} {b : CBox6}
    (nd : OxI.NNode 6) (R : SJet56) (fr : (Fin 6 → ℝ) → ℝ)
    (hR : oxLit7S56 nd = some R) (hF : oxEvalLit7V2 nd = some fr) :
    SActiveEncl box b fr R := by
  have fqi2si : ∀ {lo hi : Nat} {v : ℝ}, fqiMem ⟨lo, hi⟩ v → siMem (.pos lo hi) v := fun h => by
    unfold fqiMem at h; rw [show (pS56 : ℝ) = (pSNat56 : ℝ) by norm_num [pS56, pSNat56]] at h; simpa
      [siMem] using h
  rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
  unfold oxLit7S56 at hR; unfold oxEvalLit7V2 at hF; dsimp only at hR hF
  match a with
  | 0 =>
    injection hR with hR
    subst hR
    injection hF with hF
    subst hF
    exact sActiveEncl_const _ (fqi2si Flat56SoundAux.fPi2_mem)
  | 1 =>
    injection hR with hR
    subst hR
    injection hF with hF
    subst hF
    exact sActiveEncl_const _ (fqi2si Flat56SoundAux.fPi4_mem)
  | 2 =>
    injection hR with hR
    subst hR
    injection hF with hF
    subst hF
    exact sActiveEncl_const _ (fqi2si Flat56SoundAux.f8Mm1_mem)
  | 3 =>
    injection hR with hR
    subst hR
    injection hF with hF
    subst hF
    exact sActiveEncl_const _ (fqi2si Flat56SoundAux.f4Mm1Pi_mem)
  | 4 =>
    injection hR with hR
    subst hR
    injection hF with hF
    subst hF
    exact sActiveEncl_const _ (fqi2si Flat56SoundAux.fGchi0_mem)
  | 5 =>
    injection hR with hR
    subst hR
    injection hF with hF
    subst hF
    exact sActiveEncl_const _ (fqi2si Flat56SoundAux.fGchi1_mem)
  | _ + 6 => cases hR

private theorem foldI_eq_foldV2_a :
    ∀ (nodes : List (OxI.NNode 6)) (acc : List ((Fin 6 → ℝ) → ℝ)),
      OxCompact.FoldI OxCompact.evalOxFunI nodes acc = foldV2 oxEvalLit7V2 nodes acc
  | [], _ => rfl
  | nd :: rest, acc => by
      have hs : OxCompact.evalOxFunI acc nd = evalV2Fun oxEvalLit7V2 acc nd := by
        rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
        match op with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 11 | 8 | 9 | 10 | _ + 12 => rfl
      simp only [OxCompact.FoldI, foldV2, hs]
      cases evalV2Fun oxEvalLit7V2 acc nd with
      | none => rfl
      | some f => exact foldI_eq_foldV2_a rest (f :: acc)

private def RestAnalyticSpecOK (root : CBox6) (Active : (Fin 6 → ℝ) → Prop)
    (sp : RestAnalyticSpec) (F : (Fin 6 → ℝ) → ℝ) : Prop :=
  match sp with
  | .gamma4 cfg =>
      F = restGamma4F cfg ∧
      (∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) ∧
      (∀ x, (tBox root).mem x → 0 < deltaXY x) ∧
      (∀ x, (tBox root).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
  | .deriv axis cfg =>
      F = restDerivTarget axis cfg ∧
      (∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) ∧
      (∀ x, (tBox root).mem x → 0 < deltaXY x)
  | .gamma4Ball cfg cBall =>
      F = restGamma4BallTarget cfg (OxCompact.qrToQ cBall : ℝ) ∧
      (∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) ∧
      (∀ x, (tBox root).mem x → 0 < deltaXY x) ∧
      (∀ x, (tBox root).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
  | .derivBall axis cfg cBall =>
      F = restDerivBallTarget axis cfg (OxCompact.qrToQ cBall : ℝ) ∧
      (∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) ∧
      (∀ x, (tBox root).mem x → 0 < deltaXY x)
  | .dag mk =>
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, OxCompact.FoldI OxCompact.evalOxFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → Active x →
            InvPosCond (mk tags sqrts) (ff :: fs) x → ff x = F x))

private theorem restAnalyticSpec_eval_sound {root cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    {Active : (Fin 6 → ℝ) → Prop} {sp : RestAnalyticSpec} {F : (Fin 6 → ℝ) → ℝ}
    (hsp : RestAnalyticSpecOK root Active sp F)
    {tags : Nat} {sqrts : List QR} {r : SJet56}
    (heval : sp.eval tags sqrts (mkSBox56 cur) = some r) :
    ∃ G : (Fin 6 → ℝ) → ℝ, SActiveEncl (mkSBox56 cur) cur G r ∧
      (∀ x, (tBox cur).mem x → Active x → G x = F x) := by
  cases sp with
  | gamma4 cfg =>
    obtain ⟨rfl, hpos, hdel, hlm⟩ := hsp
    simp only [RestAnalyticSpec.eval, Option.map_eq_some_iff] at heval
    obtain ⟨A, hA, hr⟩ := heval; subst hr
    exact ⟨restGamma4Target cfg, (evalRestGamma4AJ_encl hv cfg tags sqrts (fun x hx => hpos x (hsub
      x hx)) (fun x hx => hdel x (hsub x hx)) hA).toSActiveEncl,
        fun x hx _ => (restGamma4F_eq_target cfg x (hlm x (hsub x hx))).symm⟩
  | deriv axis cfg =>
    obtain ⟨rfl, hpos, hdel⟩ := hsp
    simp only [RestAnalyticSpec.eval, Option.map_eq_some_iff] at heval
    obtain ⟨A, hA, hr⟩ := heval; subst hr
    exact ⟨restDerivTarget axis cfg, (evalRestDerivAJ_encl hv axis cfg tags sqrts (fun x hx => hpos
      x (hsub x hx)) (fun x hx => hdel x (hsub x hx)) hA).toSActiveEncl,
        fun _ _ _ => rfl⟩
  | gamma4Ball cfg cBall =>
    obtain ⟨rfl, hpos, hdel, hlm⟩ := hsp
    simp only [RestAnalyticSpec.eval, Option.map_eq_some_iff] at heval
    obtain ⟨A, hA, hr⟩ := heval; subst hr
    exact ⟨_, (evalRestGamma4BallAJ_encl hv cfg cBall tags sqrts (fun x hx => hpos x (hsub x hx))
      (fun x hx => hdel x (hsub x hx)) hA).toSActiveEncl,
        fun x hx _ => by unfold restGamma4BallTarget; rw [restGamma4F_eq_target cfg x (hlm x (hsub x
          hx))]⟩
  | derivBall axis cfg cBall =>
    obtain ⟨rfl, hpos, hdel⟩ := hsp
    simp only [RestAnalyticSpec.eval, Option.map_eq_some_iff] at heval
    obtain ⟨A, hA, hr⟩ := heval; subst hr
    exact ⟨restDerivBallTarget axis cfg (OxCompact.qrToQ cBall : ℝ),
        (evalRestDerivBallAJ_encl hv axis cfg cBall tags sqrts (fun x hx => hpos x (hsub x hx)) (fun
            x hx => hdel x (hsub x hx)) hA).toSActiveEncl,
        fun _ _ _ => rfl⟩
  | dag mk =>
    obtain ⟨_, hev⟩ := hsp
    unfold RestAnalyticSpec.eval at heval
    have hne : mk tags sqrts ≠ [] := sEvalRoot56_ne_nil heval
    obtain ⟨ff, fs, hfold, hff⟩ := hev tags sqrts hne
    rw [foldI_eq_foldV2_a] at hfold
    obtain ⟨hAE, hinv⟩ := sEvalRoot56_invPos_sound (mkSBox56_ok hv) oxLit7S56_sound_a hfold heval
    exact ⟨ff, hAE, fun x hx hact => hff x (hsub x hx) hact (fun m hm hop f hf => hinv m hm hop f hf
      x hx)⟩

private theorem checkRestLeafAnalytic56_sound
    {root cur : CBox6} {Active : (Fin 6 → ℝ) → Prop}
    {sp : RestAnalyticSpec} {F : (Fin 6 → ℝ) → ℝ} {leaf : RestTree}
    (hsp : RestAnalyticSpecOK root Active sp F)
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (hchk : checkRestLeafAnalytic56 sp cur leaf = true) :
    ∀ x, (tBox cur).mem x → Active x → 0 < F x := by
  intro x hx hact
  cases leaf with
  | k2t tags sqrts =>
    unfold checkRestLeafAnalytic56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sp.eval tags sqrts (mkSBox56 cur) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        obtain ⟨G, hAE, hGF⟩ := restAnalyticSpec_eval_sound hv hsub hsp hr
        rw [← hGF x hx hact]; exact sSlackOk56_pos (mkSBox56_ok hv) hAE hchk x hx
  | quad tags sqrts =>
    unfold checkRestLeafAnalytic56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sp.eval tags sqrts (mkSBox56 cur) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        obtain ⟨G, hAE, hGF⟩ := restAnalyticSpec_eval_sound hv hsub hsp hr
        rw [← hGF x hx hact]; exact sCheckQuadCert56_pos hv hAE hchk x hx
  | dualChol tags sqrts lam =>
    unfold checkRestLeafAnalytic56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sp.eval tags sqrts (mkSBox56 cur) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        obtain ⟨G, hAE, hGF⟩ := restAnalyticSpec_eval_sound hv hsub hsp hr
        rw [← hGF x hx hact]; exact sCheckDualChol56_pos hv hAE lam hchk x hx
  | _ => simp [checkRestLeafAnalytic56] at hchk

private abbrev RestTreeSoundOn
    (allowMC : Bool)
    (specs : List RestAnalyticSpec)
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (tree : RestTree) : Prop :=
    (allowMC = true ∨ restTreeNoMonoConcave tree = true) →
      ∀ (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      (cgs ≠ [] → RestBoxDom cur) →
      checkRestTreeAnalytic56 specs cgs ords symGrp cur tree = true →
      ∀ x, (tBox cur).mem x → (cgs ≠ [] → RestCornerDom x) →
        Goal x

private theorem rest_tree_sound_bisect
    (allowMC : Bool)
    (specs : List RestAnalyticSpec)
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (dim : Fin 6) (cut : QR) (l r : RestTree)
    (ihl : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal l)
    (ihr : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal r) :
    RestTreeSoundOn allowMC specs cgs ords symGrp root Goal (.bisect dim cut l r) := by
  intro hmc cur hsub hbdom hchk x hx hdom
  have hmcL : allowMC = true ∨ restTreeNoMonoConcave l = true := hmc.imp id (fun h => by
    simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h
    exact h.1)
  have hmcR : allowMC = true ∨ restTreeNoMonoConcave r = true := hmc.imp id (fun h => by
    simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h
    exact h.2)
  unfold checkRestTreeAnalytic56 at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hlo_c, hc_hi⟩, hchkL⟩, hchkR⟩ := hchk
  have hlo_cR : (OxCompact.qrToQ (cur.lo dim) : ℝ) ≤ (OxCompact.qrToQ cut : ℝ) := by
    exact_mod_cast (OxCompact.qrVal_le _ _).mp hlo_c
  have hc_hiR : (OxCompact.qrToQ cut : ℝ) ≤ (OxCompact.qrToQ (cur.hi dim) : ℝ) := by
    exact_mod_cast (OxCompact.qrVal_le _ _).mp hc_hi
  by_cases hle : x dim ≤ (OxCompact.qrToQ cut : ℝ)
  · have hsubL : ∀ y, (tBox (boxSplitLeft cur dim cut)).mem y → (tBox root).mem y := fun y hy =>
    hsub y fun i => by
      have hyi := hy i; dsimp only [boxSplitLeft, tBox] at hyi; dsimp only [tBox]
      by_cases h : i = dim; · subst h; simp only [↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2
        hc_hiR⟩
      · simp only [h, ↓reduceIte] at hyi; exact hyi
    have hxL : (tBox (boxSplitLeft cur dim cut)).mem x := fun i => by
      unfold boxSplitLeft tBox; by_cases h : i = dim; · subst h; simp only [↓reduceIte]; exact
        ⟨(hx i).1, hle⟩
      · simp only [h, ↓reduceIte]; exact hx i
    exact ihl hmcL _ hsubL (fun hne => restBoxDom_mono' (hbdom hne) (fun i => by simp
      [boxSplitLeft])) hchkL x hxL hdom
  · have hge : (OxCompact.qrToQ cut : ℝ) ≤ x dim := le_of_lt (lt_of_not_ge hle)
    have hsubR : ∀ y, (tBox (boxSplitRight cur dim cut)).mem y → (tBox root).mem y := fun y hy =>
      hsub y fun i => by
      have hyi := hy i; dsimp only [boxSplitRight, tBox] at hyi; dsimp only [tBox]
      by_cases h : i = dim; · subst h; simp only [↓reduceIte] at hyi; exact ⟨le_trans hlo_cR
        hyi.1, hyi.2⟩
      · simp only [h, ↓reduceIte] at hyi; exact hyi
    have hxR : (tBox (boxSplitRight cur dim cut)).mem x := fun i => by
      unfold boxSplitRight tBox; by_cases h : i = dim; · subst h; simp only [↓reduceIte]; exact
        ⟨hge, (hx i).2⟩
      · simp only [h, ↓reduceIte]; exact hx i
    exact ihr hmcR _ hsubR (fun hne => restBoxDom_mono' (hbdom hne) (fun i => by
      unfold boxSplitRight
      dsimp only
      by_cases h : i = dim
      · subst h
        simpa only [↓reduceIte] using hlo_cR
      · simp only [h, ↓reduceIte]
        exact le_rfl)) hchkR x hxR hdom

private theorem rest_tree_sound_v4_split
    (allowMC : Bool)
    (specs : List RestAnalyticSpec)
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (hsymInv : SymInvariantOn symGrp (tBox root).mem Goal)
    (hdomInv : SymInvariant symGrp RestCornerDom)
    (t0 t1 t2 t3 t4 t5 t6 : RestTree)
    (ih0 : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal t0)
    (ih1 : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal t1)
    (ih2 : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal t2)
    (ih3 : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal t3)
    (ih4 : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal t4)
    (ih5 : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal t5)
    (ih6 : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal t6) :
    RestTreeSoundOn allowMC specs cgs ords symGrp root Goal (.v4Split t0 t1 t2 t3 t4 t5 t6) := by
  intro hmc cur hsub hbdom hchk x hx hdom
  have hmc0 := hmc.imp id (fun h => by
    simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1)
  have hmc1 := hmc.imp id (fun h => by
    simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.2)
  have hmc2 := hmc.imp id (fun h => by
    simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h
    exact h.1.1.1.1.2)
  have hmc3 := hmc.imp id (fun h => by
    simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h
    exact h.1.1.1.2)
  have hmc4 := hmc.imp id (fun h => by
    simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h
    exact h.1.1.2)
  have hmc5 := hmc.imp id (fun h => by
    simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h
    exact h.1.2)
  have hmc6 := hmc.imp id (fun h => by
    simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h
    exact h.2)
  unfold checkRestTreeAnalytic56 at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsym_eq, hv⟩, hvsym⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩ := hchk
  have hsg : symGrp = .v4 := by simpa using hsym_eq
  subst hsg; rcases hsymInv with ⟨hp1, hp2, hp3⟩; rcases hdomInv with ⟨hd1, hd2, hd3⟩
  have hvsym' := hvsym; simp only [boxV4SymB, Bool.and_eq_true] at hvsym'
  set mR : ℝ := (OxCompact.qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ)
  have runSub : ∀ (b1 b2 b4 b5 : Bool) (t : RestTree)
      (ih : ∀ cur', (∀ z, (tBox cur').mem z → (tBox root).mem z) → (cgs ≠ [] → RestBoxDom cur') →
        checkRestTreeAnalytic56 specs cgs ords .v4 cur' t = true → ∀ z, (tBox cur').mem z → (cgs ≠
          [] → RestCornerDom z) → Goal z)
      (hc : checkRestTreeAnalytic56 specs cgs ords .v4 (boxSplitV4 cur b1 b2 b4 b5) t = true)
      (y : Fin 6 → ℝ), (tBox cur).mem y → (cgs ≠ [] → RestCornerDom y) →
      (if b1 then mR ≤ y 1 else y 1 ≤ mR) → (if b2 then mR ≤ y 2 else y 2 ≤ mR) →
      (if b4 then mR ≤ y 4 else y 4 ≤ mR) → (if b5 then mR ≤ y 5 else y 5 ≤ mR) → Goal y := by
    intro b1 b2 b4 b5 t ih hc y hy_cur hy_dom hy1 hy2 hy4 hy5
    obtain ⟨hsub', hlo'⟩ := boxSplitV4_sub' hv hvsym b1 b2 b4 b5
    have hy_sub : (tBox (boxSplitV4 cur b1 b2 b4 b5)).mem y := fun i => by
      fin_cases i
      · exact hy_cur 0
      · cases b1
        · refine ⟨(hy_cur 1).1, ?_⟩
          rw [tBox_hi_eq]
          simpa [boxSplitV4, halfLo, halfHi, mR] using hy1
        · refine ⟨?_, (hy_cur 1).2⟩
          rw [tBox_lo_eq]
          simpa [boxSplitV4, halfLo, halfHi, mR] using hy1
      · cases b2
        · refine ⟨(hy_cur 2).1, ?_⟩
          rw [tBox_hi_eq]
          simpa [boxSplitV4, halfLo, halfHi, mR] using hy2
        · refine ⟨?_, (hy_cur 2).2⟩
          rw [tBox_lo_eq]
          simpa [boxSplitV4, halfLo, halfHi, mR] using hy2
      · exact hy_cur 3
      · cases b4
        · refine ⟨(hy_cur 4).1, ?_⟩
          rw [tBox_hi_eq]
          simpa [boxSplitV4, halfLo, halfHi, mR] using hy4
        · refine ⟨?_, (hy_cur 4).2⟩
          rw [tBox_lo_eq]
          simpa [boxSplitV4, halfLo, halfHi, mR] using hy4
      · cases b5
        · refine ⟨(hy_cur 5).1, ?_⟩
          rw [tBox_hi_eq]
          simpa [boxSplitV4, halfLo, halfHi, mR] using hy5
        · refine ⟨?_, (hy_cur 5).2⟩
          rw [tBox_lo_eq]
          simpa [boxSplitV4, halfLo, halfHi, mR] using hy5
    exact ih _ (fun z hz => hsub z (hsub' z hz)) (fun hne => restBoxDom_mono' (hbdom hne) hlo') hc
      y hy_sub hy_dom
  have hcur1 := boxPermSymB_mem' hvsym'.1.1 hx
  have hcur2 := boxPermSymB_mem' hvsym'.1.2 hx
  have hcur3 := boxPermSymB_mem' hvsym'.2 hx
  have hdom1 : cgs ≠ [] → RestCornerDom (permAct cOxIdx1 x) := fun hne => hd1 _ (by
    rw [show permAct cOxIdx1 (permAct cOxIdx1 x) = x by funext i; fin_cases i <;> rfl]
    exact hdom hne)
  have hdom2 : cgs ≠ [] → RestCornerDom (permAct cOxIdx2 x) := fun hne => hd2 _ (by
    rw [show permAct cOxIdx2 (permAct cOxIdx2 x) = x by funext i; fin_cases i <;> rfl]
    exact hdom hne)
  have hdom3 : cgs ≠ [] → RestCornerDom (permAct cOxIdx3 x) := fun hne => hd3 _ (by
    rw [show permAct cOxIdx3 (permAct cOxIdx3 x) = x by funext i; fin_cases i <;> rfl]
    exact hdom hne)
  by_cases h1 : x 1 ≤ mR <;> by_cases h2 : x 2 ≤ mR <;> by_cases h4 : x 4 ≤ mR <;>
    by_cases h5 : x 5 ≤ mR
  · exact runSub false false false false t0 (ih0 hmc0) hc0 x hx hdom h1 h2 h4 h5
  · exact runSub false false false true t1 (ih1 hmc1) hc1 x hx hdom h1 h2 h4 (le_of_not_ge h5)
  · exact hp1 x (hsub x hx) (hsub _ hcur1) (runSub false false false true t1 (ih1 hmc1) hc1 _
    hcur1 hdom1 h2 h1 h5 (le_of_not_ge h4))
  · exact runSub false false true true t2 (ih2 hmc2) hc2 x hx hdom h1 h2 (le_of_not_ge h4)
      (le_of_not_ge h5)
  · exact hp2 x (hsub x hx) (hsub _ hcur2) (runSub false false false true t1 (ih1 hmc1) hc1 _
    hcur2 hdom2 h4 h5 h1 (le_of_not_ge h2))
  · exact runSub false true false true t3 (ih3 hmc3) hc3 x hx hdom h1 (le_of_not_ge h2) h4
      (le_of_not_ge h5)
  · exact runSub false true true false t4 (ih4 hmc4) hc4 x hx hdom h1 (le_of_not_ge h2)
      (le_of_not_ge h4) h5
  · exact runSub false true true true t5 (ih5 hmc5) hc5 x hx hdom h1 (le_of_not_ge h2)
      (le_of_not_ge h4) (le_of_not_ge h5)
  · exact hp3 x (hsub x hx) (hsub _ hcur3) (runSub false false false true t1 (ih1 hmc1) hc1 _
    hcur3 hdom3 h5 h4 h2 (le_of_not_ge h1))
  · exact hp1 x (hsub x hx) (hsub _ hcur1) (runSub false true true false t4 (ih4 hmc4) hc4 _ hcur1
    hdom1 h2 (le_of_not_ge h1) (le_of_not_ge h5) h4)
  · exact hp1 x (hsub x hx) (hsub _ hcur1) (runSub false true false true t3 (ih3 hmc3) hc3 _ hcur1
    hdom1 h2 (le_of_not_ge h1) h5 (le_of_not_ge h4))
  · exact hp1 x (hsub x hx) (hsub _ hcur1) (runSub false true true true t5 (ih5 hmc5) hc5 _ hcur1
    hdom1 h2 (le_of_not_ge h1) (le_of_not_ge h5) (le_of_not_ge h4))
  · exact hp2 x (hsub x hx) (hsub _ hcur2) (runSub false false true true t2 (ih2 hmc2) hc2 _ hcur2
    hdom2 h4 h5 (le_of_not_ge h1) (le_of_not_ge h2))
  · exact hp2 x (hsub x hx) (hsub _ hcur2) (runSub false true true true t5 (ih5 hmc5) hc5 _ hcur2
    hdom2 h4 (le_of_not_ge h5) (le_of_not_ge h1) (le_of_not_ge h2))
  · exact hp3 x (hsub x hx) (hsub _ hcur3) (runSub false true true true t5 (ih5 hmc5) hc5 _ hcur3
    hdom3 h5 (le_of_not_ge h4) (le_of_not_ge h2) (le_of_not_ge h1))
  · exact runSub true true true true t6 (ih6 hmc6) hc6 x hx hdom (le_of_not_ge h1) (le_of_not_ge
    h2) (le_of_not_ge h4) (le_of_not_ge h5)

private theorem rest_tree_sound_z2_split
    (allowMC : Bool)
    (specs : List RestAnalyticSpec)
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (hsymInv : SymInvariantOn symGrp (tBox root).mem Goal)
    (hdomInv : SymInvariant symGrp RestCornerDom)
    (mode : Z2SplitMode) (t00 t01 t11 : RestTree)
    (ih00 : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal t00)
    (ih01 : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal t01)
    (ih11 : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal t11) :
    RestTreeSoundOn allowMC specs cgs ords symGrp root Goal (.z2Split mode t00 t01 t11) := by
  intro hmc cur hsub hbdom hchk x hx hdom
  have hmc00 := hmc.imp id (fun h => by
    simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h
    exact h.1.1)
  have hmc01 := hmc.imp id (fun h => by
    simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h
    exact h.1.2)
  have hmc11 := hmc.imp id (fun h => by
    simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h
    exact h.2)
  unfold checkRestTreeAnalytic56 at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hallow, hv⟩, hpsym⟩, hc00⟩, hc01⟩, hc11⟩ := hchk
  have hp_goal : ∀ y, (tBox root).mem y → (tBox root).mem (permAct mode.perm y) → Goal (permAct
    mode.perm y) → Goal y := by
    cases symGrp <;> cases mode <;> simp [Z2SplitMode.allowedIn] at hallow <;>
      simp only [SymInvariantOn, Z2SplitMode.perm] at hsymInv ⊢ <;>
      first | exact hsymInv | exact hsymInv.1 | exact hsymInv.2.1 | exact hsymInv.2.2
  have hp_dom : ∀ y, RestCornerDom (permAct mode.perm y) → RestCornerDom y := by
    cases symGrp <;> cases mode <;> simp [Z2SplitMode.allowedIn] at hallow <;>
      simp only [SymInvariant, Z2SplitMode.perm] at hdomInv ⊢ <;>
      first | exact hdomInv | exact hdomInv.1 | exact hdomInv.2.1 | exact hdomInv.2.2
  have hperm_invol : ∀ y, permAct mode.perm (permAct mode.perm y) = y := fun y => by
    funext i
    cases mode <;> (fin_cases i <;> rfl)
  have hperm_a : mode.perm mode.pair.1 = mode.pair.2 := by cases mode <;> rfl
  have hperm_b : mode.perm mode.pair.2 = mode.pair.1 := by cases mode <;> rfl
  set ia := mode.pair.1; set ib := mode.pair.2
  set mR : ℝ := (OxCompact.qrToQ (qrMidRed (cur.lo ia) (cur.hi ia)) : ℝ)
  have runPair : ∀ (hiA hiB : Bool) (t : RestTree)
      (ih : ∀ cur', (∀ z, (tBox cur').mem z → (tBox root).mem z) → (cgs ≠ [] → RestBoxDom cur') →
        checkRestTreeAnalytic56 specs cgs ords symGrp cur' t = true → ∀ z, (tBox cur').mem z →
          (cgs ≠ [] → RestCornerDom z) → Goal z)
      (hc : checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitPair cur ia ib hiA hiB) t =
        true)
      (y : Fin 6 → ℝ), (tBox cur).mem y → (cgs ≠ [] → RestCornerDom y) →
      (if hiA then mR ≤ y ia else y ia ≤ mR) → (if hiB then mR ≤ y ib else y ib ≤ mR) → Goal y :=
        by
    intro hiA hiB t ih hc y hy_cur hy_dom hya hyb
    obtain ⟨hsub', hlo'⟩ := boxSplitPair_sub' hv mode hpsym hiA hiB
    have hy_sub : (tBox (boxSplitPair cur ia ib hiA hiB)).mem y := fun i => by
      unfold boxSplitPair tBox; dsimp only
      by_cases h1 : i = ia
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfLo, halfHi]; cases hiA <;> [exact
        ⟨(hy_cur ia).1, by simpa using hya⟩; exact ⟨by simpa using hya, (hy_cur ia).2⟩]
      · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : i = ib
        · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfLo, halfHi]; cases hiB <;> [exact
          ⟨(hy_cur ib).1, by simpa using hyb⟩; exact ⟨by simpa using hyb, (hy_cur ib).2⟩]
        · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact hy_cur i
    exact ih _ (fun z hz => hsub z (hsub' z hz)) (fun hne => restBoxDom_mono' (hbdom hne) hlo') hc
      y hy_sub hy_dom
  by_cases ha : x ia ≤ mR <;> by_cases hb : x ib ≤ mR
  · exact runPair false false t00 (ih00 hmc00) hc00 x hx hdom ha hb
  · exact runPair false true t01 (ih01 hmc01) hc01 x hx hdom ha (le_of_not_ge hb)
  · have hcur_p := boxPermSymB_mem' hpsym hx
    have hdom_p : cgs ≠ [] → RestCornerDom (permAct mode.perm x) := fun hne => hp_dom _ (by
      rw [hperm_invol]
      exact hdom hne)
    exact hp_goal x (hsub x hx) (hsub _ hcur_p)
      (runPair false true t01 (ih01 hmc01) hc01 _ hcur_p hdom_p
        (by unfold permAct; rw [hperm_a]; exact hb) (by
          unfold permAct
          rw [hperm_b]
          exact le_of_not_ge ha))
  · exact runPair true true t11 (ih11 hmc11) hc11 x hx hdom (le_of_not_ge ha) (le_of_not_ge hb)

private theorem rest_tree_sound_mono_pin
    (allowMC : Bool)
    (specs : List RestAnalyticSpec)
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (hlen : specs.length = Fs.length)
    (hmono : allowMC = true → ∀ F x y, Fs = [F] → cgs = [] → ords = [] →
      (tBox root).mem x → (tBox root).mem y → F y ≤ F x → Goal y → Goal x)
    (hspec : ∀ (idx : Nat) (sp : RestAnalyticSpec) (F : (Fin 6 → ℝ) → ℝ),
      specs[idx]? = some sp → Fs[idx]? = some F →
      RestAnalyticSpecOK root (RestTreeActive cgs ords) sp F)
    (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) (child : RestTree)
    (ih : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal child) :
    RestTreeSoundOn allowMC specs cgs ords symGrp root Goal
      (.monoPin dim toHi tags sqrts child) := by
  intro hmc cur hsub hbdom hchk x hx hdom
  have hall : allowMC = true := hmc.resolve_right (by simp [restTreeNoMonoConcave])
  unfold checkRestTreeAnalytic56 at hchk
  cases specs with
  | nil => cases hchk
  | cons sp rest => cases rest with
    | cons _ _ => cases hchk
    | nil => cases cgs with
      | cons _ _ => cases hchk
      | nil => cases ords with
        | cons _ _ => cases hchk
        | nil =>
          dsimp only at hchk; split at hchk
          · rename_i hmstep
            cases Fs with
            | nil => simp at hlen
            | cons F restF => cases restF with
              | cons _ _ => simp at hlen
              | nil =>
                unfold checkRestMonoStepAnalytic56 at hmstep
                cases hv : boxValidB cur.lo cur.hi with
                | false => rw [hv] at hmstep; cases hmstep
                | true =>
                  rw [hv] at hmstep; dsimp only at hmstep
                  cases hr : sp.eval tags sqrts (mkSBox56 cur) with
                  | none => rw [hr] at hmstep; cases hmstep
                  | some r =>
                    rw [hr] at hmstep
                    obtain ⟨G, hAE, hGF⟩ := restAnalyticSpec_eval_sound hv hsub (hspec 0 sp F rfl
                      rfl) hr
                    have hle := sCheckMonoDir56_sound hv hAE dim toHi hmstep x hx
                    set x' := Function.update x dim (if toHi then (OxCompact.qrToQ (cur.hi dim) :
                      ℝ) else (OxCompact.qrToQ (cur.lo dim) : ℝ))
                    have hx' := boxPinFace_mem_r' hx dim toHi
                    obtain ⟨hsubP, _⟩ := boxPinFace_sub_r' hv dim toHi
                    have hact0 : ∀ z, RestTreeActive [] [] z := fun _ => ⟨(fun _ h => nomatch h),
                      (fun _ h => nomatch h)⟩
                    rw [hGF x' (hsubP x' hx') (hact0 x'), hGF x hx (hact0 x)] at hle
                    exact hmono hall F x x' rfl rfl rfl (hsub x hx) (hsub x' (hsubP x' hx')) hle
                      (ih (Or.inl hall) _ (fun y hy => hsub y (hsubP y hy)) (fun hne => absurd rfl
                        hne) hchk x' hx' (fun hne => absurd rfl hne))
          · cases hchk

private theorem rest_tree_sound_concave_split
    (allowMC : Bool)
    (specs : List RestAnalyticSpec)
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (hlen : specs.length = Fs.length)
    (hmono : allowMC = true → ∀ F x y, Fs = [F] → cgs = [] → ords = [] →
      (tBox root).mem x → (tBox root).mem y → F y ≤ F x → Goal y → Goal x)
    (hspec : ∀ (idx : Nat) (sp : RestAnalyticSpec) (F : (Fin 6 → ℝ) → ℝ),
      specs[idx]? = some sp → Fs[idx]? = some F →
      RestAnalyticSpecOK root (RestTreeActive cgs ords) sp F)
    (dim : Fin 6) (tags : Nat) (sqrts : List QR) (loChild hiChild : RestTree)
    (ihLo : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal loChild)
    (ihHi : RestTreeSoundOn allowMC specs cgs ords symGrp root Goal hiChild) :
    RestTreeSoundOn allowMC specs cgs ords symGrp root Goal
      (.concaveSplit dim tags sqrts loChild hiChild) := by
  intro hmc cur hsub hbdom hchk x hx hdom
  have hall : allowMC = true := hmc.resolve_right (by simp [restTreeNoMonoConcave])
  unfold checkRestTreeAnalytic56 at hchk
  cases specs with
  | nil => cases hchk
  | cons sp rest => cases rest with
    | cons _ _ => cases hchk
    | nil => cases cgs with
      | cons _ _ => cases hchk
      | nil => cases ords with
        | cons _ _ => cases hchk
        | nil =>
          dsimp only at hchk; split at hchk
          · rename_i hcstep
            rw [Bool.and_eq_true] at hchk; obtain ⟨hchkLo, hchkHi⟩ := hchk
            cases Fs with
            | nil => simp at hlen
            | cons F restF => cases restF with
              | cons _ _ => simp at hlen
              | nil =>
                unfold checkRestConcaveStepAnalytic56 at hcstep
                cases hv : boxValidB cur.lo cur.hi with
                | false => rw [hv] at hcstep; cases hcstep
                | true =>
                  rw [hv] at hcstep; dsimp only at hcstep
                  cases hr : sp.eval tags sqrts (mkSBox56 cur) with
                  | none => rw [hr] at hcstep; cases hcstep
                  | some r =>
                    rw [hr] at hcstep
                    obtain ⟨G, hAE, hGF⟩ := restAnalyticSpec_eval_sound hv hsub (hspec 0 sp F rfl
                      rfl) hr
                    have hmin := sCheckConcave56_sound hAE dim hcstep x hx
                    set xLo := Function.update x dim (OxCompact.qrToQ (cur.lo dim) : ℝ)
                    set xHi := Function.update x dim (OxCompact.qrToQ (cur.hi dim) : ℝ)
                    have hxLo := boxPinFace_mem_r' hx dim false
                    have hxHi := boxPinFace_mem_r' hx dim true
                    obtain ⟨hsubLoP, _⟩ := boxPinFace_sub_r' hv dim false
                    obtain ⟨hsubHiP, _⟩ := boxPinFace_sub_r' hv dim true
                    have hact0 : ∀ z, RestTreeActive [] [] z := fun _ => ⟨(fun _ h => nomatch h),
                      (fun _ h => nomatch h)⟩
                    have hq : ∀ q : OxI.QR, (V2Sound.qrToQ q : ℝ) = (OxCompact.qrToQ q : ℝ) := fun
                      q => by simp [V2Sound.qrToQ, OxCompact.qrToQ_def]
                    simp only [hq] at hmin
                    rw [hGF xLo (hsubLoP xLo hxLo) (hact0 xLo), hGF xHi (hsubHiP xHi hxHi) (hact0
                      xHi), hGF x hx (hact0 x)] at hmin
                    rcases le_total (F xLo) (F xHi) with hle | hle
                    · rw [min_eq_left hle] at hmin
                      exact hmono hall F x xLo rfl rfl rfl (hsub x hx) (hsub xLo (hsubLoP xLo
                        hxLo)) hmin
                        (ihLo (Or.inl hall) _ (fun y hy => hsub y (hsubLoP y hy)) (fun hne =>
                          absurd rfl hne) hchkLo xLo hxLo (fun hne => absurd rfl hne))
                    · rw [min_eq_right hle] at hmin
                      exact hmono hall F x xHi rfl rfl rfl (hsub x hx) (hsub xHi (hsubHiP xHi
                        hxHi)) hmin
                        (ihHi (Or.inl hall) _ (fun y hy => hsub y (hsubHiP y hy)) (fun hne =>
                          absurd rfl hne) hchkHi xHi hxHi (fun hne => absurd rfl hne))
          · cases hchk

private theorem checkRestTreeAnalytic56_sound_goal_ex
    (allowMC : Bool)
    (specs : List RestAnalyticSpec)
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (hlen : specs.length = Fs.length)
    (hGoal : ∀ x, (tBox root).mem x → RestTreeGoal Fs cgs ords x → Goal x)
    (hsymInv : SymInvariantOn symGrp (tBox root).mem Goal)
    (hdomInv : SymInvariant symGrp RestCornerDom)
    (hmono : allowMC = true → ∀ F x y, Fs = [F] → cgs = [] → ords = [] →
      (tBox root).mem x → (tBox root).mem y → F y ≤ F x → Goal y → Goal x)
    (hspec : ∀ (idx : Nat) (sp : RestAnalyticSpec) (F : (Fin 6 → ℝ) → ℝ),
      specs[idx]? = some sp → Fs[idx]? = some F →
      RestAnalyticSpecOK root (RestTreeActive cgs ords) sp F) :
    ∀ tree, RestTreeSoundOn allowMC specs cgs ords symGrp root Goal tree := by
  have hlookup : ∀ (idx : Nat) (sp : RestAnalyticSpec),
      specs[idx]? = some sp → ∃ F, Fs[idx]? = some F ∧ F ∈ Fs := by
    intro idx sp hsp
    have hlt : idx < specs.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsp; cases hsp
    have hltF : idx < Fs.length := by omega
    exact ⟨Fs[idx], List.getElem?_eq_getElem hltF, List.getElem_mem hltF⟩
  have hact_or : ∀ x, RestTreeActive cgs ords x ∨ RestTreeGoal Fs cgs ords x := by
    intro x
    by_cases hcg : ∃ cg ∈ cgs, cornerGuardProp cg x
    · exact Or.inr (Or.inr (Or.inl hcg))
    · by_cases hord : ∃ p ∈ ords, x p.1 < x p.2
      · exact Or.inr (Or.inr (Or.inr hord))
      · left; exact ⟨fun cg hc h => hcg ⟨cg, hc, h⟩, fun p hp h => hord ⟨p, hp, h⟩⟩
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    rcases hact_or x with hact | hgoal
    · unfold checkRestTreeAnalytic56 at hchk
      cases hsp : specs[0]? with
      | none => rw [hsp] at hchk; cases hchk
      | some sp =>
        rw [hsp] at hchk; obtain ⟨F, hF, hFmem⟩ := hlookup 0 sp hsp
        exact Or.inl ⟨F, hFmem, checkRestLeafAnalytic56_sound (hspec 0 sp F hsp hF) hsub hchk x hx
          hact⟩
    · exact hgoal
  | quad tags sqrts =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    rcases hact_or x with hact | hgoal
    · unfold checkRestTreeAnalytic56 at hchk
      cases hsp : specs[0]? with
      | none => rw [hsp] at hchk; cases hchk
      | some sp =>
        rw [hsp] at hchk; obtain ⟨F, hF, hFmem⟩ := hlookup 0 sp hsp
        exact Or.inl ⟨F, hFmem, checkRestLeafAnalytic56_sound (hspec 0 sp F hsp hF) hsub hchk x hx
          hact⟩
    · exact hgoal
  | dualChol tags sqrts lam =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    rcases hact_or x with hact | hgoal
    · unfold checkRestTreeAnalytic56 at hchk
      cases hsp : specs[0]? with
      | none => rw [hsp] at hchk; cases hchk
      | some sp =>
        rw [hsp] at hchk; obtain ⟨F, hF, hFmem⟩ := hlookup 0 sp hsp
        exact Or.inl ⟨F, hFmem, checkRestLeafAnalytic56_sound (hspec 0 sp F hsp hF) hsub hchk x hx
          hact⟩
    · exact hgoal
  | disj dagIdx leaf _ =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    rcases hact_or x with hact | hgoal
    · unfold checkRestTreeAnalytic56 at hchk
      cases hsp : specs[dagIdx]? with
      | none => rw [hsp] at hchk; cases hchk
      | some sp =>
        rw [hsp] at hchk; obtain ⟨F, hF, hFmem⟩ := hlookup dagIdx sp hsp
        exact Or.inl ⟨F, hFmem, checkRestLeafAnalytic56_sound (hspec dagIdx sp F hsp hF) hsub hchk x
          hx hact⟩
    · exact hgoal
  | corner cg =>
    intro _ cur hsub hbdom hchk x hx hdom
    refine hGoal x (hsub x hx) ?_
    unfold checkRestTreeAnalytic56 at hchk; simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hmem, _⟩, hcg_ok⟩ := hchk
    obtain ⟨cg', hcg'_mem, hcg'_eq⟩ := List.any_eq_true.mp hmem
    have hcg_eq : cg' = cg := by simpa using hcg'_eq
    subst hcg_eq
    have hcgs_ne : cgs ≠ [] := by intro h; rw [h] at hcg'_mem; cases hcg'_mem
    exact Or.inr (Or.inl ⟨cg', hcg'_mem, checkCornerGuardB_sound cg' cur x (hdom hcgs_ne) (hbdom
      hcgs_ne) hx hcg_ok⟩)
  | ord a b =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    unfold checkRestTreeAnalytic56 at hchk; rw [Bool.and_eq_true] at hchk
    obtain ⟨hmem, hord_ok⟩ := hchk
    obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmem
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hlt := checkOrdGuardB_sound a b cur x hx hord_ok
    rw [← ha, ← hb] at hlt
    exact Or.inr (Or.inr ⟨p, hp_mem, hlt⟩)
  | bisect dim cut l r ihl ihr =>
    exact rest_tree_sound_bisect allowMC specs cgs ords symGrp root Goal
      dim cut l r ihl ihr
  | v4Split t0 t1 t2 t3 t4 t5 t6 ih0 ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact rest_tree_sound_v4_split allowMC specs cgs ords symGrp root Goal
      hsymInv hdomInv t0 t1 t2 t3 t4 t5 t6 ih0 ih1 ih2 ih3 ih4 ih5 ih6
  | z2Split mode t00 t01 t11 ih00 ih01 ih11 =>
    exact rest_tree_sound_z2_split allowMC specs cgs ords symGrp root Goal
      hsymInv hdomInv mode t00 t01 t11 ih00 ih01 ih11
  | monoPin dim toHi tags sqrts child ih =>
    exact rest_tree_sound_mono_pin allowMC specs Fs cgs ords symGrp root Goal
      hlen hmono hspec dim toHi tags sqrts child ih
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    exact rest_tree_sound_concave_split allowMC specs Fs cgs ords symGrp root Goal
      hlen hmono hspec dim tags sqrts loChild hiChild ihLo ihHi

/-- Convert a `RestDagSpec` to `RestAnalyticSpec` (analytic for `gamma4`/`deriv`, DAG fallback
otherwise). -/
def RestDagSpec.toAnalytic : RestDagSpec → RestAnalyticSpec
  | .gamma4 cfg => .gamma4 cfg
  | .deriv ax cfg => .deriv ax cfg
  | .cosDih thr isNeg => .dag (fun _ sqrts => mkCosDihCmpNodes thr isNeg sqrts)

private theorem restDagSpec_toAnalytic_ok {root : CBox6} {cgs : List CornerGuardKind} {ords : List
  (Fin 6 × Fin 6)}
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    {s : RestDagSpec}
    (hs : match s with
      | .gamma4 cfg => ∀ x, (tBox root).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else
        2 * h0 ≤ x i
      | _ => True) :
    RestAnalyticSpecOK root (RestTreeActive cgs ords) s.toAnalytic s.target := by
  cases s with
  | gamma4 cfg => exact ⟨rfl, hpos, hdel, hs⟩
  | deriv ax cfg => exact ⟨rfl, hpos, hdel⟩
  | cosDih thr isNeg =>
    refine ⟨fun _ sqrts => mkCosDihCmpNodes_vocab thr isNeg sqrts, fun _ sqrts _ => ?_⟩
    obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkCosDihCmpNodes thr isNeg sqrts
    exact ⟨ff, fs, hfold, fun x _ _ _ => hfeq x⟩

/-- One-call `Analytic56` consumer for `.gamma4 cfg`. -/
theorem restGamma4_tree_sound_analytic (cfg : RestFormulaCfg) (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAnalytic56 [.gamma4 cfg] cgs ords symGrp root tree = true)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlm : ∀ x, (tBox root).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x
      i)
    (hsymG : SymInvariant symGrp (RestTreeGoal [restGamma4F cfg] cgs ords)) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → RestTreeGoal [restGamma4F cfg] cgs ords
      x := by
  intro x hx hdom
  refine checkRestTreeAnalytic56_sound_goal_ex true [.gamma4 cfg] [restGamma4F cfg] cgs ords symGrp
    root
    (RestTreeGoal [restGamma4F cfg] cgs ords) rfl (fun _ _ h => h) hsymG.toOn
      (restCornerDom_symInv_all symGrp)
    (fun _ F x y hFs hcgs hords _ _ hle hy => by
      simp only [List.cons.injEq, and_true] at hFs; subst F; subst hcgs; subst hords
      rcases hy with ⟨F', hF', hp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF'; subst hF'; exact Or.inl ⟨_, List.mem_singleton.mpr
        rfl, lt_of_lt_of_le hp hle⟩
      · cases hc
      · cases ho)
    (fun idx sp F hsp hF => by
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp hF
        subst hsp
        subst hF
        exact ⟨rfl, hpos, hdel, hlm⟩
      | succ _ => simp at hsp)
    tree (Or.inl rfl) root (fun _ h => h) hbdom hchk x hx hdom

/-- One-call `Analytic56` consumer for `.deriv axis cfg`. -/
theorem restDeriv_tree_sound_analytic (axis : Fin 6) (cfg : RestFormulaCfg)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAnalytic56 [.deriv axis cfg] cgs ords symGrp root tree = true)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hsymG : SymInvariant symGrp (RestTreeGoal [restDerivTarget axis cfg] cgs ords)) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → RestTreeGoal [restDerivTarget axis cfg]
      cgs ords x := by
  intro x hx hdom
  refine checkRestTreeAnalytic56_sound_goal_ex true [.deriv axis cfg] [restDerivTarget axis cfg] cgs
    ords symGrp root
    (RestTreeGoal [restDerivTarget axis cfg] cgs ords) rfl (fun _ _ h => h) hsymG.toOn
      (restCornerDom_symInv_all symGrp)
    (fun _ F x y hFs hcgs hords _ _ hle hy => by
      simp only [List.cons.injEq, and_true] at hFs; subst F; subst hcgs; subst hords
      rcases hy with ⟨F', hF', hp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF'; subst hF'; exact Or.inl ⟨_, List.mem_singleton.mpr
        rfl, lt_of_lt_of_le hp hle⟩
      · cases hc
      · cases ho)
    (fun idx sp F hsp hF => by
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp hF
        subst hsp
        subst hF
        exact ⟨rfl, hpos, hdel⟩
      | succ _ => simp at hsp)
    tree (Or.inl rfl) root (fun _ h => h) hbdom hchk x hx hdom

/-- Universal multi-formula `Analytic56` consumer (with `monoPin`/`concaveSplit` enabled). -/
theorem restSpec_tree_sound_goal_analytic (specs : List RestDagSpec)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree) (Goal : (Fin 6 → ℝ) → Prop)
    (hchk : checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) cgs ords symGrp root tree =
      true)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hspecs : ∀ s ∈ specs, match s with
      | .gamma4 cfg => ∀ x, (tBox root).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else
        2 * h0 ≤ x i
      | _ => True)
    (hGoal : ∀ x, (tBox root).mem x → RestTreeGoal (specs.map RestDagSpec.target) cgs ords x → Goal
      x)
    (hsymG : SymInvariantOn symGrp (tBox root).mem Goal)
    (hmono : ∀ F x y, specs.map RestDagSpec.target = [F] → cgs = [] → ords = [] →
      (tBox root).mem x → (tBox root).mem y → F y ≤ F x → Goal y → Goal x) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → Goal x := by
  refine checkRestTreeAnalytic56_sound_goal_ex true (specs.map RestDagSpec.toAnalytic) (specs.map
    RestDagSpec.target)
    cgs ords symGrp root Goal (by simp) hGoal hsymG (restCornerDom_symInv_all symGrp) (fun _ =>
      hmono) ?_
    tree (Or.inl rfl) root (fun _ h => h) hbdom hchk
  intro idx sp F hsp hF
  have hlt : idx < specs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by simp; omega)] at hsp
    cases hsp
  rw [List.getElem?_eq_getElem (by simpa only [List.length_map] using hlt)] at hsp hF
  simp only [List.getElem_map, Option.some.injEq] at hsp hF; subst hsp; subst hF
  exact restDagSpec_toAnalytic_ok hpos hdel (hspecs specs[idx] (List.getElem_mem hlt))

/-- Universal multi-formula `Analytic56` consumer (`restTreeNoMonoConcave`, no `hmono` needed). -/
theorem restSpec_tree_sound_goal_noMC_analytic (specs : List RestDagSpec)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree) (Goal : (Fin 6 → ℝ) → Prop)
    (hchk : checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) cgs ords symGrp root tree =
      true)
    (hnoMC : restTreeNoMonoConcave tree = true)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hspecs : ∀ s ∈ specs, match s with
      | .gamma4 cfg => ∀ x, (tBox root).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else
        2 * h0 ≤ x i
      | _ => True)
    (hGoal : ∀ x, (tBox root).mem x → RestTreeGoal (specs.map RestDagSpec.target) cgs ords x → Goal
      x)
    (hsymG : SymInvariantOn symGrp (tBox root).mem Goal) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → Goal x := by
  refine checkRestTreeAnalytic56_sound_goal_ex false (specs.map RestDagSpec.toAnalytic) (specs.map
    RestDagSpec.target)
    cgs ords symGrp root Goal (by simp) hGoal hsymG (restCornerDom_symInv_all symGrp) (fun h => by
      cases h) ?_
    tree (Or.inr hnoMC) root (fun _ h => h) hbdom hchk
  intro idx sp F hsp hF
  have hlt : idx < specs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by simp; omega)] at hsp
    cases hsp
  rw [List.getElem?_eq_getElem (by simpa only [List.length_map] using hlt)] at hsp hF
  simp only [List.getElem_map, Option.some.injEq] at hsp hF; subst hsp; subst hF
  exact restDagSpec_toAnalytic_ok hpos hdel (hspecs specs[idx] (List.getElem_mem hlt))

/-- One-call `Analytic56` consumer for `.gamma4Ball cfg cBall` (`GLFVCVK4` Part E1 1D). -/
theorem ballGamma4_tree_sound_analytic (cfg : RestFormulaCfg) (cBall : OxI.QR)
    (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAnalytic56 [.gamma4Ball cfg cBall] [] [] .id root tree = true)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlm : ∀ x, (tBox root).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x
      i) :
    ∀ x, (tBox root).mem x → 0 < restGamma4BallTarget cfg (OxCompact.qrToQ cBall : ℝ) x := by
  intro x hx
  have hg : RestTreeGoal [restGamma4BallTarget cfg (OxCompact.qrToQ cBall : ℝ)] [] [] x :=
    checkRestTreeAnalytic56_sound_goal_ex true [.gamma4Ball cfg cBall] [restGamma4BallTarget cfg
      (OxCompact.qrToQ cBall : ℝ)]
      [] [] .id root (RestTreeGoal [restGamma4BallTarget cfg (OxCompact.qrToQ cBall : ℝ)] [] []) rfl
        (fun _ _ h => h)
      trivial (restCornerDom_symInv_all .id)
      (fun _ F x y hFs hcgs hords _ _ hle hy => by
        simp only [List.cons.injEq, and_true] at hFs; subst F
        rcases hy with ⟨F', hF', hp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
        · simp only [List.mem_singleton] at hF'; subst hF'; exact Or.inl ⟨_, List.mem_singleton.mpr
          rfl, lt_of_lt_of_le hp hle⟩
        · cases hc
        · cases ho)
      (fun idx sp F hsp hF => by
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp hF
          subst hsp
          subst hF
          exact ⟨rfl, hpos, hdel, hlm⟩
        | succ _ => simp at hsp)
      tree (Or.inl rfl) root (fun _ h => h) (fun h => absurd rfl h) hchk x hx (fun h => absurd rfl
        h)
  rcases hg with ⟨F, hF, hp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact hp
  · cases hc
  · cases ho

/-- One-call `Analytic56` consumer for `.derivBall axis cfg cBall` (`GLFVCVK4` Part E1 `dH2`/`dH4`).
-/
theorem ballDeriv_tree_sound_analytic (axis : Fin 6) (cfg : RestFormulaCfg) (cBall : OxI.QR)
    (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAnalytic56 [.derivBall axis cfg cBall] [] [] .id root tree = true)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x) :
    ∀ x, (tBox root).mem x → 0 < restDerivBallTarget axis cfg (OxCompact.qrToQ cBall : ℝ) x := by
  intro x hx
  have hg : RestTreeGoal [restDerivBallTarget axis cfg (OxCompact.qrToQ cBall : ℝ)] [] [] x :=
    checkRestTreeAnalytic56_sound_goal_ex true [.derivBall axis cfg cBall] [restDerivBallTarget axis
      cfg (OxCompact.qrToQ cBall : ℝ)]
      [] [] .id root (RestTreeGoal [restDerivBallTarget axis cfg (OxCompact.qrToQ cBall : ℝ)] [] [])
        rfl (fun _ _ h => h)
      trivial (restCornerDom_symInv_all .id)
      (fun _ F x y hFs hcgs hords _ _ hle hy => by
        simp only [List.cons.injEq, and_true] at hFs; subst F
        rcases hy with ⟨F', hF', hp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
        · simp only [List.mem_singleton] at hF'; subst hF'; exact Or.inl ⟨_, List.mem_singleton.mpr
          rfl, lt_of_lt_of_le hp hle⟩
        · cases hc
        · cases ho)
      (fun idx sp F hsp hF => by
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp hF
          subst hsp
          subst hF
          exact ⟨rfl, hpos, hdel⟩
        | succ _ => simp at hsp)
      tree (Or.inl rfl) root (fun _ h => h) (fun h => absurd rfl h) hchk x hx (fun h => absurd rfl
        h)
  rcases hg with ⟨F, hF, hp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact hp
  · cases hc
  · cases ho

end Kepler.Nli.Engines.RestCompact
