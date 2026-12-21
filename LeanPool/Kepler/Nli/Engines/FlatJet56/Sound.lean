/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.FlatJet56.Core
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreSound
public import LeanPool.Kepler.Nli.Engines.RestCompact.Flat56SoundBase
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingConcavSound
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.LpDisjExtSound
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtSound

/-!
# Sound

Kepler.Nli.Engines.FlatJet56.Sound — Unified Soundness Bridge for `FlatJet56.Core`.

Proves kernel-checked soundness (Standard Three only; ZERO `sorry`/`admit`/`axiom`/`native_decide`)
for all unified `2^56` flat fixed-point checkers in `Kepler.Nli.Engines.FlatJet56.Core`:
1. `oxD2Wing_pos_of_flat56` — `Ox4M` 6D wing concavity (`d2`) batch + plain-tree soundness.
2. `oxDeriv_pos_of_flat56` — `Ox4M` 6D derivative (`d4Full`/`d2`/`d1`/`d4Alg`) batch + plain-tree
soundness.
3. `checkLpTreeFlat56_single_sound_lax`, `checkLpTreeFlat56_disj2_sound_lax`,
   `cleanDeriv_pos_of_treeFlat56`, `eulerTaum_pos_of_treeFlat56`,
   `eulerTaum_pos_of_treeFlat56_lax`, `disjDeltaLt_eulerTaum_of_treeFlat56_lax`,
   `disjD234Lt_eulerTaum_of_treeFlat56_lax` — exact drop-in `Flat56` replacements for
   `Tier1Diet` (`D4`/`D3`) `L2+` theorems.
4. `pEvalRootFlat56_lpDelta_pos` & `checkSimTreeFlat56_sound` — exact drop-in `Flat56`
   replacements for `W5b` (`SimTreeL2Plus`) theorems.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Engines.FlatJet56

open OxI
open Kepler.Text
open Kepler.Assembly (delta234X)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrVal_le qrVal_lt FoldI fold_append boxValidB
  boxSubB boxSubB_mem
  boxSplitLeft boxSplitRight deltaXY OxDebtCfg OxDerivMode CompactLeaf mkOxDerivNodes
  oxDerivTarget checkPlainTree checkPlainTree_sound_gen DerivRootCond DerivD2Cond
  derivRootCond_of_checkDerivRootB mkOxDerivNodes_eval mks)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.RestCompact (oxEvalLit7V2)
open Kepler.Nli.OxCompact.Masters (LeafD2 mkOxD2WingNodes oxD2WingTarget mkOxD2WingNodes_eval
  checkDerivRootCoreB checkDerivRootCoreB_eq)
open Kepler.Nli.Tier1Diet.LpDisjExtCore
open Kepler.Nli.Tier1Diet.LpDisjExtSound
open Kepler.Nli.Tier1Diet.W64b5b (SimTreeL2Plus simTreeTagOk)


/-! ## 1. `Ox4M` Wing Concavity (`d2`) & Derivative (`d4Full`/`d2`) `Flat56` Soundness -/

private theorem evalOxFun6I_eq_evalOxFunI :
    OxCompact.evalOxFun6I = OxCompact.evalOxFunI :=
  OxCompact.evalOxFunI_eq_evalOxFun6I.symm

private theorem fj_foldI_evalOxFunI_eq_foldV2 :
    ∀ (nodes : List (NNode 6)) (acc : List ((Fin 6 → ℝ) → ℝ)),
      FoldI OxCompact.evalOxFunI nodes acc = V2Sound.foldV2 oxEvalLit7V2 nodes acc
  | [], _ => rfl
  | nd :: rest, acc => by
      have hstep : OxCompact.evalOxFunI acc nd = V2Sound.evalV2Fun oxEvalLit7V2 acc nd := by
        rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
        match op with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 11 | 8 | 9 | 10 | _ + 12 => rfl
      simp only [FoldI, V2Sound.foldV2, hstep]
      cases V2Sound.evalV2Fun oxEvalLit7V2 acc nd with
      | none => rfl
      | some f => exact fj_foldI_evalOxFunI_eq_foldV2 rest (f :: acc)

private theorem fj_siMem_pos_of_fqiMem {lo hi : Nat} {v : ℝ} (h : fqiMem ⟨lo, hi⟩ v) :
    V2Sound.siMem (.pos lo hi) v := by
  have hpS : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]
  unfold fqiMem at h; rw [hpS] at h; simpa [V2Sound.siMem] using h

private theorem fj_oxLit7S56_sound {box : SBox56} {b : CBox6}
    (nd : NNode 6) (R : SJet56) (fr : (Fin 6 → ℝ) → ℝ)
    (hR : oxLit7S56 nd = some R) (hF : oxEvalLit7V2 nd = some fr) :
    V2Sound.SActiveEncl box b fr R := by
  rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
  unfold oxLit7S56 at hR; unfold oxEvalLit7V2 at hF; dsimp only at hR hF
  match a with
  | 0 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (fj_siMem_pos_of_fqiMem
    Kepler.Nli.Engines.RestCompact.Flat56SoundAux.fPi2_mem)
  | 1 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (fj_siMem_pos_of_fqiMem
    Kepler.Nli.Engines.RestCompact.Flat56SoundAux.fPi4_mem)
  | 2 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (fj_siMem_pos_of_fqiMem
    Kepler.Nli.Engines.RestCompact.Flat56SoundAux.f8Mm1_mem)
  | 3 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (fj_siMem_pos_of_fqiMem
    Kepler.Nli.Engines.RestCompact.Flat56SoundAux.f4Mm1Pi_mem)
  | 4 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (fj_siMem_pos_of_fqiMem
    Kepler.Nli.Engines.RestCompact.Flat56SoundAux.fGchi0_mem)
  | 5 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (fj_siMem_pos_of_fqiMem
    Kepler.Nli.Engines.RestCompact.Flat56SoundAux.fGchi1_mem)
  | _ + 6 => cases hR

theorem checkD2WingLeafFlat56_sound {cfg : OxDebtCfg} {root : CBox6} {lf : LeafD2}
    (hchk : checkD2WingLeafFlat56 cfg root lf = true) :
    ∀ x, (tBox (CBox6.mk lf.lo lf.hi)).mem x → 0 < oxD2WingTarget cfg x := by
  unfold checkD2WingLeafFlat56 at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨_, hval⟩, hok⟩ := hchk
  cases hr : sEvalRoot56 true oxLit7S56 (mkSBox56 ⟨lf.lo, lf.hi⟩) (mkOxD2WingNodes cfg) with
  | none => simp [hr] at hok
  | some r =>
    simp only [hr] at hok
    obtain ⟨ff, fs, hfoldF, heqF⟩ := mkOxD2WingNodes_eval cfg
    rw [evalOxFun6I_eq_evalOxFunI, fj_foldI_evalOxFunI_eq_foldV2] at hfoldF
    have hAE := (V2Sound.sEvalRoot56_invPos_sound (V2Sound.mkSBox56_ok hval) fj_oxLit7S56_sound
      hfoldF hr).1
    intro x hx
    rw [← heqF x]
    exact V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok hval) hAE hok x hx

theorem oxD2Wing_pos_of_flat56 (cfg : OxDebtCfg) (root : CBox6)
    (batches : List (List LeafD2)) (tree : Kepler.Nli.Engines.OxCompact.CompactTree)
    (hbatches : ∀ b ∈ batches, checkD2WingBatchFlat56 cfg root b = true)
    (htree : checkPlainTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root tree
      = true) :
    ∀ x, (tBox root).mem x → 0 < oxD2WingTarget cfg x := by
  have hcert : ∀ idx (h : idx < ((batches.flatten.map fun lf => CBox6.mk lf.lo
    lf.hi).toArray).size),
      ∀ x, (tBox (((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx])).mem x →
        0 < oxD2WingTarget cfg x := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx] ∈
        batches.flatten.map (fun lf => CBox6.mk lf.lo lf.hi) := by simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    rw [← hbox_eq] at hx
    exact checkD2WingLeafFlat56_sound (List.all_eq_true.mp (hbatches b hb_mem) lf hlf_b) x hx
  exact checkPlainTree_sound_gen _ _ hcert tree root htree

theorem checkDerivLeafFlat56_sound {mode : OxDerivMode} {cfg : OxDebtCfg} {root : CBox6}
    (hroot : DerivRootCond cfg root) (hd2 : DerivD2Cond mode root)
    {lf : CompactLeaf} (hchk : checkDerivLeafFlat56 mode cfg root lf = true) :
    ∀ x, (tBox (CBox6.mk lf.lo lf.hi)).mem x → 0 < oxDerivTarget mode cfg x := by
  unfold checkDerivLeafFlat56 at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hsub, hval⟩, hok⟩ := hchk
  cases hr : sEvalRoot56 true oxLit7S56 (mkSBox56 ⟨lf.lo, lf.hi⟩) (mkOxDerivNodes mode cfg lf.s0
    lf.s1 lf.s2 lf.s3) with
  | none => simp [hr] at hok
  | some r =>
    simp only [hr] at hok
    obtain ⟨ff, fs, hfoldF, heqF⟩ := mkOxDerivNodes_eval hroot mode hd2 lf.s0 lf.s1 lf.s2 lf.s3
    rw [evalOxFun6I_eq_evalOxFunI, fj_foldI_evalOxFunI_eq_foldV2] at hfoldF
    have hAE := (V2Sound.sEvalRoot56_invPos_sound (V2Sound.mkSBox56_ok hval) fj_oxLit7S56_sound
      hfoldF hr).1
    intro x hx
    have hxr : (tBox root).mem x := boxSubB_mem hsub hx
    rw [← heqF x hxr]
    exact V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok hval) hAE hok x hx

theorem oxDeriv_pos_of_flat56 (mode : OxDerivMode) (cfg : OxDebtCfg) (root : CBox6)
    (hrootB : checkDerivRootCoreB cfg root = true)
    (hd2 : DerivD2Cond mode root)
    (batches : List (List CompactLeaf)) (tree : Kepler.Nli.Engines.OxCompact.CompactTree)
    (hbatches : ∀ b ∈ batches, checkDerivBatchFlat56 mode cfg root b = true)
    (htree : checkPlainTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root tree
      = true) :
    ∀ x, (tBox root).mem x → 0 < oxDerivTarget mode cfg x := by
  have hroot := derivRootCond_of_checkDerivRootB cfg root (by rwa [← checkDerivRootCoreB_eq])
  have hcert : ∀ idx (h : idx < ((batches.flatten.map fun lf => CBox6.mk lf.lo
    lf.hi).toArray).size),
      ∀ x, (tBox (((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx])).mem x →
        0 < oxDerivTarget mode cfg x := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx] ∈
        batches.flatten.map (fun lf => CBox6.mk lf.lo lf.hi) := by simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    rw [← hbox_eq] at hx
    exact checkDerivLeafFlat56_sound hroot hd2 (List.all_eq_true.mp (hbatches b hb_mem) lf hlf_b) x
      hx
  exact checkPlainTree_sound_gen _ _ hcert tree root htree

/-! ## 2. Shared Private Helpers for `Flat56` Cover Trees -/

private theorem qrToQ_v2Sound_eq : V2Sound.qrToQ = qrToQ :=
  funext fun q => (Kepler.Nli.Engines.OxCompact.qrToQ_def q).symm

private theorem fj56_qr_le_R {a b : OxI.QR} (h : a.le b = true) : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) :=
  by
  exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (h)

private theorem fj56_qr_lt_R {a b : OxI.QR} (h : a.lt b = true) : (qrToQ a : ℝ) < (qrToQ b : ℝ) :=
  by
  exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_lt _ _).mp (h)

private theorem fj56_boxPinFace_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i; unfold boxPinFace tBox; by_cases h : i = d
  · subst h; simp only [↓reduceIte, Function.update_self]; cases toHi <;> simp
  · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hx i

private theorem fj56_boxPinFace_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (d : Fin 6) (toHi : Bool) :
    ∀ y, (tBox (boxPinFace b d toHi)).mem y → (tBox b).mem y := by
  intro y hy i; have hyi := hy i; unfold boxPinFace tBox at hyi; unfold tBox
  by_cases h : i = d
  · subst h; simp only [↓reduceIte] at hyi
    have hle := fj56_qr_le_R ((List.all_eq_true.mp hv) i (List.mem_finRange i))
    cases toHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyi <;> constructor <;> linarith
  · simp only [h, ↓reduceIte] at hyi; exact hyi

private theorem fj56_symPairs_update_lo {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : v ≤ x d) :
    ∀ p ∈ symPairs.filter (fun p => p.2 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp; simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1; rw [Function.update_of_ne hp.2]
  by_cases h1 : p.1 = d
  · subst h1; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h1]; exact hbase

private theorem fj56_symPairs_update_hi {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : x d ≤ v) :
    ∀ p ∈ symPairs.filter (fun p => p.1 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp; simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1; rw [Function.update_of_ne hp.2]
  by_cases h2 : p.2 = d
  · subst h2; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h2]; exact hbase

private theorem fj56_leaf_sound_pred
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (sigOk : Nat → Bool) (root cur : CBox6) (leaf : LpTreeL2Plus)
    (P : (Fin 6 → ℝ) → Prop)
    (hsig : match leaf with | .k2t s _ | .quad s _ | .dualChol s _ _ => sigOk s = true | _ => False)
    (heval : ∀ sig sqrts, sigOk sig = true → mkNodes sig sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes sig sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → P x → ff x = F x))
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (hchk : checkLpLeafFlat56 mkNodes cur leaf = true) :
    ∀ x, (tBox cur).mem x → P x → 0 < F x := by
  intro x hx hP
  cases leaf with
  | k2t tags sqrts =>
    unfold checkLpLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hsig hne
        rw [foldI_evalLpFunI_eq_foldV2] at hfold
        have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
        rw [← hff x (hsub x hx) hP]; exact V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok hv) hAE hchk
          x hx
  | quad tags sqrts =>
    unfold checkLpLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hsig hne
        rw [foldI_evalLpFunI_eq_foldV2] at hfold
        have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
        rw [← hff x (hsub x hx) hP]; exact sCheckQuadCert56_pos hv hAE hchk x hx
  | dualChol tags sqrts lam =>
    unfold checkLpLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hsig hne
        rw [foldI_evalLpFunI_eq_foldV2] at hfold
        have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
        rw [← hff x (hsub x hx) hP]; exact sCheckDualChol56_pos hv hAE lam hchk x hx
  | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ |
    guardPrune =>
    simp [checkLpLeafFlat56] at hchk

/-! ## 3. `Tier1Diet` (`D4`/`D3`) `Flat56` Soundness (`LpTreeL2Plus`, strict & lax) -/

theorem checkLpTreeFlat56_single_sound_lax
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (guard : Option LpGuard) (root : CBox6) (sigOk : Nat → Bool)
    (heval : ∀ sig sqrts, sigOk sig = true → mkNodes sig sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes sig sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = F x)) :
    ∀ (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      treeSigsOk false sigOk tree = true →
      checkLpTreeFlat56 [mkNodes] guard symPairs cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x → 0 < F x := by
  have hev' : ∀ sig sqrts, sigOk sig = true → mkNodes sig sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes sig sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → True → ff x = F x) := fun s sq h1 h2 => by
    obtain ⟨ff, fs, hf, hff⟩ := heval s sq h1 h2
    exact ⟨ff, fs, hf, fun x hx _ => hff x hx⟩
  intro tree
  induction tree with
  | k2t sig sqrts =>
    intro symPairs cur hsub hok hchk x hx _ _
    exact fj56_leaf_sound_pred mkNodes F sigOk root cur (.k2t sig sqrts) (fun _ => True) hok hev'
      hsub hchk x hx trivial
  | quad sig sqrts =>
    intro symPairs cur hsub hok hchk x hx _ _
    exact fj56_leaf_sound_pred mkNodes F sigOk root cur (.quad sig sqrts) (fun _ => True) hok hev'
      hsub hchk x hx trivial
  | dualChol sig sqrts lam =>
    intro symPairs cur hsub hok hchk x hx _ _
    exact fj56_leaf_sound_pred mkNodes F sigOk root cur (.dualChol sig sqrts lam) (fun _ => True)
      hok hev' hsub hchk x hx trivial
  | disj dagIdx leaf _ =>
    intro symPairs cur hsub hok hchk x hx _ _
    cases dagIdx with
    | zero =>
      unfold checkLpTreeFlat56 at hchk; simp only [List.getElem?_cons_zero] at hchk
      cases leaf with
      | k2t s sq =>
        exact fj56_leaf_sound_pred mkNodes F sigOk root cur (.k2t s sq) (fun _ => True)
          hok hev' hsub hchk x hx trivial
      | quad s sq =>
        exact fj56_leaf_sound_pred mkNodes F sigOk root cur (.quad s sq) (fun _ => True)
          hok hev' hsub hchk x hx trivial
      | dualChol s sq lam =>
        exact fj56_leaf_sound_pred mkNodes F sigOk root cur (.dualChol s sq lam) (fun _ => True)
          hok hev' hsub hchk x hx trivial
      | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ |
        guardPrune =>
        simp [checkLpLeafFlat56] at hchk
    | succ k => simp [checkLpTreeFlat56] at hchk
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub hok hchk x hx hsym hact
    unfold treeSigsOk at hok; rw [Bool.and_eq_true] at hok
    unfold checkLpTreeFlat56 at hchk; simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo_c, hc_hi⟩, hchkL⟩, hchkR⟩ := hchk
    have hlo_cR := fj56_qr_le_R hlo_c; have hc_hiR := fj56_qr_le_R hc_hi
    by_cases hle : x dim ≤ (qrToQ cut : ℝ)
    · have hsubL : ∀ y, (tBox (boxSplitLeft cur dim cut)).mem y → (tBox root).mem y := fun y hy =>
      hsub y fun i => by
        have hyi := hy i; dsimp only [boxSplitLeft, tBox] at hyi ⊢
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2 hc_hiR⟩
        · simp only [h, ↓reduceIte] at hyi; exact hyi
      have hxL : (tBox (boxSplitLeft cur dim cut)).mem x := fun i => by
        unfold boxSplitLeft tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihl symPairs (boxSplitLeft cur dim cut) hsubL hok.1 hchkL x hxL hsym hact
    · have hge : (qrToQ cut : ℝ) ≤ x dim := le_of_lt (lt_of_not_ge hle)
      have hsubR : ∀ y, (tBox (boxSplitRight cur dim cut)).mem y → (tBox root).mem y := fun y hy =>
        hsub y fun i => by
        have hyi := hy i; dsimp only [boxSplitRight, tBox] at hyi ⊢
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨le_trans hlo_cR hyi.1, hyi.2⟩
        · simp only [h, ↓reduceIte] at hyi; exact hyi
      have hxR : (tBox (boxSplitRight cur dim cut)).mem x := fun i => by
        unfold boxSplitRight tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨hge, (hx i).2⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihr symPairs (boxSplitRight cur dim cut) hsubR hok.2 hchkR x hxR hsym hact
  | monoPin dim toHi sig sqrts child ih =>
    intro symPairs cur hsub hok hchk x hx hsym hact
    unfold treeSigsOk at hok; rw [Bool.and_eq_true] at hok
    unfold checkLpTreeFlat56 at hchk; dsimp only at hchk
    split at hchk
    · rename_i hstep; rw [Bool.and_eq_true] at hstep; obtain ⟨hgsafe, hmstep⟩ := hstep
      unfold checkMonoStepFlat56 at hmstep
      cases hv : boxValidB cur.lo cur.hi with
      | false => simp [hv] at hmstep
      | true =>
        simp only [hv, ↓reduceIte] at hmstep
        cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes sig sqrts) with
        | none => rw [hr] at hmstep; cases hmstep
        | some r =>
          rw [hr] at hmstep
          have hne : mkNodes sig sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
          obtain ⟨ff, fs, hfold, hff⟩ := heval sig sqrts hok.1 hne
          rw [foldI_evalLpFunI_eq_foldV2] at hfold
          have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
          have hle := sCheckMonoDir56_sound hv hAE dim toHi hmstep x hx
          set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo
            dim) : ℝ))
          have hx' := fj56_boxPinFace_mem hx dim toHi
          have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
            fun y hy => hsub y (fj56_boxPinFace_sub hv dim toHi y hy)
          set nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
          have hsym' : ∀ p ∈ nsp, x' p.1 ≤ x' p.2 := by
            cases toHi
            · simp only [nsp, Bool.false_eq_true, ↓reduceIte] at x' ⊢
              exact fj56_symPairs_update_lo hsym dim (hx dim).1
            · simp only [nsp, ↓reduceIte] at x' ⊢; exact fj56_symPairs_update_hi hsym dim (hx dim).2
          have hact' := guardMonoSafeB_sound guard cur dim toHi x hx hact hgsafe
          have hpos := ih nsp (boxPinFace cur dim toHi) hsub' hok.2 hchk x' hx' hsym' hact'
          have h1 := hff x' (hsub' x' hx'); have h2 := hff x (hsub x hx)
          linarith
    · cases hchk
  | concaveSplit dim sig sqrts loChild hiChild ihLo ihHi =>
    intro symPairs cur hsub hok hchk x hx hsym hact
    unfold treeSigsOk at hok; simp only [Bool.and_eq_true] at hok
    unfold checkLpTreeFlat56 at hchk; dsimp only at hchk
    split at hchk
    · rename_i hstep; rw [Bool.and_eq_true] at hstep hchk
      obtain ⟨hgsafe, hcstep⟩ := hstep; obtain ⟨hchkLo, hchkHi⟩ := hchk
      unfold checkConcaveStepFlat56 at hcstep
      cases hv : boxValidB cur.lo cur.hi with
      | false => simp [hv] at hcstep
      | true =>
        simp only [hv, ↓reduceIte] at hcstep
        cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes sig sqrts) with
        | none => rw [hr] at hcstep; cases hcstep
        | some r =>
          rw [hr] at hcstep
          have hne : mkNodes sig sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
          obtain ⟨ff, fs, hfold, hff⟩ := heval sig sqrts hok.1.1 hne
          rw [foldI_evalLpFunI_eq_foldV2] at hfold
          have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
          have hmin := V2Sound.sCheckConcave56_sound hAE dim hcstep x hx
          rw [qrToQ_v2Sound_eq] at hmin
          set xLo := Function.update x dim (qrToQ (cur.lo dim) : ℝ)
          set xHi := Function.update x dim (qrToQ (cur.hi dim) : ℝ)
          have hxLo := fj56_boxPinFace_mem hx dim false
          have hxHi := fj56_boxPinFace_mem hx dim true
          have hsubLo : ∀ y, (tBox (boxPinFace cur dim false)).mem y → (tBox root).mem y :=
            fun y hy => hsub y (fj56_boxPinFace_sub hv dim false y hy)
          have hsubHi : ∀ y, (tBox (boxPinFace cur dim true)).mem y → (tBox root).mem y :=
            fun y hy => hsub y (fj56_boxPinFace_sub hv dim true y hy)
          have hactLo := guardConcSafeB_sound guard cur dim false x hx hact hgsafe
          have hactHi := guardConcSafeB_sound guard cur dim true x hx hact hgsafe
          have hposLo := ihLo (symPairs.filter (fun p => p.2 != dim))
            (boxPinFace cur dim false) hsubLo hok.1.2 hchkLo xLo hxLo (fj56_symPairs_update_lo hsym
              dim (hx dim).1) hactLo
          have hposHi := ihHi (symPairs.filter (fun p => p.1 != dim))
            (boxPinFace cur dim true) hsubHi hok.2 hchkHi xHi hxHi (fj56_symPairs_update_hi hsym dim
              (hx dim).2) hactHi
          have h1 := hff xLo (hsubLo xLo hxLo); have h2 := hff xHi (hsubHi xHi hxHi); have h3 := hff
            x (hsub x hx)
          have hltmin : 0 < min (ff xLo) (ff xHi) := lt_min (by linarith) (by linarith)
          linarith
    · cases hchk
  | symPrune a b =>
    intro symPairs cur _ _ hchk x hx hsym _
    unfold checkLpTreeFlat56 at hchk; rw [Bool.and_eq_true] at hchk
    obtain ⟨hmem, hlt⟩ := hchk
    unfold memSymPair at hmem; obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmem
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hxy : x a ≤ x b := by rw [← ha, ← hb]; exact hsym p hp_mem
    have hltR := fj56_qr_lt_R hlt
    have hxa : (qrToQ (cur.lo a) : ℝ) ≤ x a := (hx a).1
    have hxb : x b ≤ (qrToQ (cur.hi b) : ℝ) := (hx b).2
    linarith
  | guardPrune =>
    intro symPairs cur _ _ hchk x hx _ hact
    unfold checkLpTreeFlat56 at hchk
    cases guard with
    | none => cases hchk
    | some g =>
      rw [Bool.and_eq_true] at hchk
      have hpos := guardPrunedB_sound g cur x hx hchk.2
      simp only [guardActive] at hact; linarith

theorem checkLpTreeFlat56_disj2_sound_lax
    (mk0 mk1 : Nat → List OxI.QR → List (OxI.NNode 6))
    (F0 F1 : (Fin 6 → ℝ) → ℝ)
    (guard : Option LpGuard) (root : CBox6) (P : (Fin 6 → ℝ) → Prop) (sigOk : Nat → Bool)
    (heval0 : ∀ sig sqrts, mk0 sig sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mk0 sig sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = F0 x))
    (heval1 : ∀ sig sqrts, sigOk sig = true → mk1 sig sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mk1 sig sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → P x → ff x = F1 x)) :
    ∀ (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      treeSigsOk true sigOk tree = true →
      checkLpTreeFlat56 [mk0, mk1] guard symPairs cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x → P x →
        0 < F0 x ∨ 0 < F1 x := by
  have hev0' : ∀ sig sqrts, true = true → mk0 sig sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mk0 sig sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → P x → ff x = F0 x) := fun s sq _ hne => by
    obtain ⟨ff, fs, hf, hff⟩ := heval0 s sq hne
    exact ⟨ff, fs, hf, fun x hx _ => hff x hx⟩
  intro tree
  induction tree with
  | k2t sig sqrts =>
    intro symPairs cur hsub _ hchk x hx _ _ hP
    exact Or.inl (fj56_leaf_sound_pred mk0 F0 (fun _ => true) root cur (.k2t sig sqrts) P rfl hev0'
      hsub hchk x hx hP)
  | quad sig sqrts =>
    intro symPairs cur hsub _ hchk x hx _ _ hP
    exact Or.inl (fj56_leaf_sound_pred mk0 F0 (fun _ => true) root cur (.quad sig sqrts) P rfl hev0'
      hsub hchk x hx hP)
  | dualChol sig sqrts lam =>
    intro symPairs cur hsub _ hchk x hx _ _ hP
    exact Or.inl (fj56_leaf_sound_pred mk0 F0 (fun _ => true) root cur (.dualChol sig sqrts lam) P
      rfl hev0' hsub hchk x hx hP)
  | disj dagIdx leaf _ =>
    intro symPairs cur hsub hok hchk x hx _ _ hP
    cases dagIdx with
    | zero =>
      unfold checkLpTreeFlat56 at hchk; simp only [List.getElem?_cons_zero] at hchk
      cases leaf with
      | k2t s sq => exact Or.inl (fj56_leaf_sound_pred mk0 F0 (fun _ => true) root cur (.k2t s sq) P
        rfl hev0' hsub hchk x hx hP)
      | quad s sq => exact Or.inl (fj56_leaf_sound_pred mk0 F0 (fun _ => true) root cur (.quad s sq)
        P rfl hev0' hsub hchk x hx hP)
      | dualChol s sq lam => exact Or.inl (fj56_leaf_sound_pred mk0 F0 (fun _ => true) root cur
        (.dualChol s sq lam) P rfl hev0' hsub hchk x hx hP)
      | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ |
        guardPrune =>
        simp [checkLpLeafFlat56] at hchk
    | succ k =>
      cases k with
      | zero =>
        unfold checkLpTreeFlat56 at hchk; simp only [List.getElem?_cons_succ,
          List.getElem?_cons_zero] at hchk
        cases leaf with
        | k2t s sq => exact Or.inr (fj56_leaf_sound_pred mk1 F1 sigOk root cur (.k2t s sq) P hok
          heval1 hsub hchk x hx hP)
        | quad s sq => exact Or.inr (fj56_leaf_sound_pred mk1 F1 sigOk root cur (.quad s sq) P hok
          heval1 hsub hchk x hx hP)
        | dualChol s sq lam => exact Or.inr (fj56_leaf_sound_pred mk1 F1 sigOk root cur (.dualChol s
          sq lam) P hok heval1 hsub hchk x hx hP)
        | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ |
          guardPrune =>
          simp [checkLpLeafFlat56] at hchk
      | succ _ => simp [checkLpTreeFlat56] at hchk
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub hok hchk x hx hsym hact hP
    unfold treeSigsOk at hok; rw [Bool.and_eq_true] at hok
    unfold checkLpTreeFlat56 at hchk; simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo_c, hc_hi⟩, hchkL⟩, hchkR⟩ := hchk
    have hlo_cR := fj56_qr_le_R hlo_c; have hc_hiR := fj56_qr_le_R hc_hi
    by_cases hle : x dim ≤ (qrToQ cut : ℝ)
    · have hsubL : ∀ y, (tBox (boxSplitLeft cur dim cut)).mem y → (tBox root).mem y := fun y hy =>
      hsub y fun i => by
        have hyi := hy i; dsimp only [boxSplitLeft, tBox] at hyi ⊢
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2 hc_hiR⟩
        · simp only [h, ↓reduceIte] at hyi; exact hyi
      have hxL : (tBox (boxSplitLeft cur dim cut)).mem x := fun i => by
        unfold boxSplitLeft tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihl symPairs (boxSplitLeft cur dim cut) hsubL hok.1 hchkL x hxL hsym hact hP
    · have hge : (qrToQ cut : ℝ) ≤ x dim := le_of_lt (lt_of_not_ge hle)
      have hsubR : ∀ y, (tBox (boxSplitRight cur dim cut)).mem y → (tBox root).mem y := fun y hy =>
        hsub y fun i => by
        have hyi := hy i; dsimp only [boxSplitRight, tBox] at hyi ⊢
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨le_trans hlo_cR hyi.1, hyi.2⟩
        · simp only [h, ↓reduceIte] at hyi; exact hyi
      have hxR : (tBox (boxSplitRight cur dim cut)).mem x := fun i => by
        unfold boxSplitRight tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨hge, (hx i).2⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihr symPairs (boxSplitRight cur dim cut) hsubR hok.2 hchkR x hxR hsym hact hP
  | monoPin _ _ _ _ _ _ => intro _ _ _ _ hchk; simp [checkLpTreeFlat56] at hchk
  | concaveSplit _ _ _ _ _ _ _ => intro _ _ _ _ hchk; simp [checkLpTreeFlat56] at hchk
  | symPrune a b =>
    intro symPairs cur _ _ hchk x hx hsym _ _
    unfold checkLpTreeFlat56 at hchk; rw [Bool.and_eq_true] at hchk
    obtain ⟨hmem, hlt⟩ := hchk
    unfold memSymPair at hmem; obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmem
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hxy : x a ≤ x b := by rw [← ha, ← hb]; exact hsym p hp_mem
    have hltR := fj56_qr_lt_R hlt
    have hxa : (qrToQ (cur.lo a) : ℝ) ≤ x a := (hx a).1
    have hxb : x b ≤ (qrToQ (cur.hi b) : ℝ) := (hx b).2
    linarith
  | guardPrune =>
    intro symPairs cur _ _ hchk x hx _ hact _
    unfold checkLpTreeFlat56 at hchk
    cases guard with
    | none => cases hchk
    | some g =>
      rw [Bool.and_eq_true] at hchk
      have hpos := guardPrunedB_sound g cur x hx hchk.2
      simp only [guardActive] at hact; linarith

theorem cleanDeriv_pos_of_treeFlat56 (slot : Fin 3) (negate : Bool) (aDih : OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hchk : checkLpTreeFlat56 [mkCleanDerivAdapter slot negate aDih] guard symPairs root tree =
      true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < cleanDerivTarget slot negate (qrToQ aDih : ℝ) x := by
  refine checkLpTreeFlat56_single_sound (mkCleanDerivAdapter slot negate aDih) _ guard root ?_ ?_
    symPairs tree hchk
  · intro _ _ nd h; unfold mkCleanDerivAdapter mkCleanDerivNodes at h
    repeat' (first | rcases List.mem_append.mp h with h | h)
    · exact vocab_lpPrelude nd h
    · exact vocab_xrr _ _ _ _ nd h
    · exact vocab_xrr _ _ _ _ nd h
    · exact vocab_xrr _ _ _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · simp only [Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk2,
        List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> simp
    · simp only [Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk2,
        List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · cases negate
      · simp at h
      · simp only [↓reduceIte, Kepler.Nli.Engines.OxCompact.mk2, List.mem_cons, List.not_mem_nil,
        or_false] at h
        subst h; simp
  · intro _ _ _
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkCleanDerivNodes slot negate aDih
    exact ⟨ff, fs, hf, fun x hx => hff x (hpos x hx)⟩

theorem eulerTaum_pos_of_treeFlat56 (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaCond root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkLpTreeFlat56 [mkEulerTaumAdapter aDih c0 cy] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  refine checkLpTreeFlat56_single_sound (mkEulerTaumAdapter aDih c0 cy) _ guard root ?_ ?_ symPairs
    tree hchk
  · intro sig sqrts nd h; unfold mkEulerTaumAdapter at h
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold mkEulerTaumNodes at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_lpDelta s0 s1 s2 s3 24 nd h
      · simp only [Kepler.Nli.Engines.OxCompact.mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        repeat' (rcases h with rfl | h; simp)
      · exact vocab_lpDih _ _ _ nd h
      · exact vocab_lpDih _ _ _ nd h
      · exact vocab_lpDih _ _ _ nd h
      · simp only [Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk2,
          List.mem_cons, List.not_mem_nil, or_false] at h
        repeat' (rcases h with rfl | h; simp)
      · exact vocab_appendAffine cy 6 0 _ _ rfl nd h
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro sig sqrts hne
    match sqrts with
    | [s0, s1, s2, s3] =>
      exact fold_mkEulerTaumNodes hcond hu1 hu2 hu3 hea aDih c0 cy sig s0 s1 s2 s3
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [mkEulerTaumAdapter] at hne

theorem eulerTaum_pos_of_treeFlat56_lax (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaCondLax root (fun _ => True))
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hsig : treeSigsOk false sigLaxOk tree = true)
    (hchk : checkLpTreeFlat56 [mkEulerTaumAdapter aDih c0 cy] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  refine checkLpTreeFlat56_single_sound_lax (mkEulerTaumAdapter aDih c0 cy) _ guard root sigLaxOk
    ?_ tree symPairs root (fun _ h => h) hsig hchk
  intro sig sqrts hok hne
  match sqrts with
  | [s0, s1, s2, s3] =>
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkEulerTaumNodes_lax hcond
      (fun x hx _ => hu1 x hx) (fun x hx _ => hu2 x hx) (fun x hx _ => hu3 x hx) (fun x hx _ => hea
        x hx)
      aDih c0 cy sig hok s0 s1 s2 s3
    exact ⟨ff, fs, hf, fun x hx => hff x hx trivial⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [mkEulerTaumAdapter] at hne

theorem disjDeltaLt_eulerTaum_of_treeFlat56_lax (thresh aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaCondLax root (fun x => (qrToQ thresh : ℝ) ≤ deltaXY x))
    (hu1 : ∀ x, (tBox root).mem x → (qrToQ thresh : ℝ) ≤ deltaXY x → 0 < upsX (x 0 * x 0) (x 1 * x
      1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → (qrToQ thresh : ℝ) ≤ deltaXY x → 0 < upsX (x 1 * x 1) (x 2 * x
      2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → (qrToQ thresh : ℝ) ≤ deltaXY x → 0 < upsX (x 0 * x 0) (x 2 * x
      2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → (qrToQ thresh : ℝ) ≤ deltaXY x → 0 < twoEulerAY (x 0) (x 1) (x
      2) (x 3) (x 4) (x 5))
    (hsig : treeSigsOk true sigLaxOk tree = true)
    (hchk : checkLpTreeFlat56 [mkDeltaLtAdapter thresh, mkEulerTaumAdapter aDih c0 cy] guard
      symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      deltaXY x < (qrToQ thresh : ℝ) ∨
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  intro x hx hsym hg
  by_cases hlt : deltaXY x < (qrToQ thresh : ℝ)
  · exact Or.inl hlt
  · have hP : (qrToQ thresh : ℝ) ≤ deltaXY x := not_lt.mp hlt
    have hres := checkLpTreeFlat56_disj2_sound_lax
      (mkDeltaLtAdapter thresh) (mkEulerTaumAdapter aDih c0 cy)
      (fun y => (qrToQ thresh : ℝ) - deltaXY y)
      (eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)))
      guard root (fun y => (qrToQ thresh : ℝ) ≤ deltaXY y) sigLaxOk
      (fun _ _ _ => by obtain ⟨f, fs, hf, heq⟩ := fold_mkDeltaLtNodes thresh; exact ⟨f, fs, hf, fun
        y _ => heq y⟩)
      (fun sig sqrts hok hne => by
        match sqrts with
        | [s0, s1, s2, s3] =>
          exact fold_mkEulerTaumNodes_lax hcond hu1 hu2 hu3 hea aDih c0 cy sig hok s0 s1 s2 s3
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
          simp [mkEulerTaumAdapter] at hne)
      tree symPairs root (fun _ h => h) hsig hchk x hx hsym hg hP
    rcases hres with h0 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr h1

theorem disjD234Lt_eulerTaum_of_treeFlat56_lax (thresh aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaCondLax root (fun x =>
      (qrToQ thresh : ℝ) ≤ yOfX (delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) (x 0) (x 1) (x 2) (x 3)
        (x 4) (x 5)))
    (hu1 : ∀ x, (tBox root).mem x →
      (qrToQ thresh : ℝ) ≤ yOfX (delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) (x 0) (x 1) (x 2) (x 3)
        (x 4) (x 5) →
      0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x →
      (qrToQ thresh : ℝ) ≤ yOfX (delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) (x 0) (x 1) (x 2) (x 3)
        (x 4) (x 5) →
      0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x →
      (qrToQ thresh : ℝ) ≤ yOfX (delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) (x 0) (x 1) (x 2) (x 3)
        (x 4) (x 5) →
      0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x →
      (qrToQ thresh : ℝ) ≤ yOfX (delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) (x 0) (x 1) (x 2) (x 3)
        (x 4) (x 5) →
      0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hsig : treeSigsOk true sigLaxOk tree = true)
    (hchk : checkLpTreeFlat56 [mkD234LtAdapter thresh, mkEulerTaumAdapter aDih c0 cy] guard symPairs
      root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      yOfX (delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < (qrToQ
        thresh : ℝ) ∨
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  intro x hx hsym hg
  set d234 : (Fin 6 → ℝ) → ℝ := fun y =>
    yOfX (delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
  by_cases hlt : d234 x < (qrToQ thresh : ℝ)
  · exact Or.inl hlt
  · have hP : (qrToQ thresh : ℝ) ≤ d234 x := not_lt.mp hlt
    have hres := checkLpTreeFlat56_disj2_sound_lax
      (mkD234LtAdapter thresh) (mkEulerTaumAdapter aDih c0 cy)
      (fun y => (qrToQ thresh : ℝ) - d234 y)
      (eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)))
      guard root (fun y => (qrToQ thresh : ℝ) ≤ d234 y) sigLaxOk
      (fun _ _ _ => by obtain ⟨f, fs, hf, heq⟩ := fold_mkD234LtNodes thresh; exact ⟨f, fs, hf, fun y
        _ => heq y⟩)
      (fun sig sqrts hok hne => by
        match sqrts with
        | [s0, s1, s2, s3] =>
          exact fold_mkEulerTaumNodes_lax hcond hu1 hu2 hu3 hea aDih c0 cy sig hok s0 s1 s2 s3
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
          simp [mkEulerTaumAdapter] at hne)
      tree symPairs root (fun _ h => h) hsig hchk x hx hsym hg hP
    rcases hres with h0 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr h1

/-! ## 4. `SimTreeL2Plus` (`W5b`) `Flat56` Soundness & `pEvalRootFlat56_lpDelta_pos` -/

/-- If `pEvalRootFlat56` succeeds on any DAG beginning with `lpPreludeNodes ++ lpDeltaBlock s0 s1 s2
s3 24`,
then `0 < deltaXY x` holds at EVERY point `x` of the leaf box `cur`! -/
theorem pEvalRootFlat56_lpDelta_pos {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    {s0 s1 s2 s3 : OxI.QR} {tail : List (OxI.NNode 6)} {root : FlatJet6}
    (heval : pEvalRootFlat56 (mkFlatBox56 cur) (lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 ++
      tail) = some root) :
    ∀ x, (tBox cur).mem x → 0 < deltaXY x := by
  set allNodes : List (OxI.NNode 6) := lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 ++ tail
  set pref45 : List (OxI.NNode 6) := lpPreludeNodes ++ (lpDeltaBlock s0 s1 s2 s3 24).take 21
  have hsplit : allNodes = pref45 ++ (mks 44 s0 s1 s2 s3 :: ((lpDeltaBlock s0 s1 s2 s3 24).drop 22
    ++ tail)) := by
    simp [allNodes, pref45, lpDeltaBlock, List.append_assoc]
  unfold pEvalRootFlat56 at heval
  cases hs : sEvalRoot56 false lpLit7S56 (flatBox56ToSBox (mkFlatBox56 cur)) allNodes with
  | none => rw [hs] at heval; cases heval
  | some sroot =>
    rw [hsplit] at hs
    have hfold45 : ∃ f44 fs45, FoldI evalLpFunI pref45 [] = some (f44 :: fs45) ∧
        OxI.idxGetG (f44 :: fs45) 44 = some f44 ∧
        (∀ x, Real.sqrt (f44 x) = Real.sqrt (deltaXY x)) := by
      obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
      have hsplit0 : lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 =
          pref45 ++ (mks 44 s0 s1 s2 s3 :: (lpDeltaBlock s0 s1 s2 s3 24).drop 22) := by
        simp [pref45, lpDeltaBlock, List.append_assoc]
      rw [hsplit0, fold_append] at hfold0
      cases hf45 : FoldI evalLpFunI pref45 [] with
      | none => rw [hf45] at hfold0; cases hfold0
      | some acc45 =>
        rw [hf45] at hfold0
        have hlen45 : acc45.length = 45 := by
          have hfl : ∀ (ns : List (OxI.NNode 6)) (p o : List ((Fin 6 → ℝ) → ℝ)),
              FoldI evalLpFunI ns p = some o → o.length = ns.length + p.length := by
            intro ns; induction ns with
            | nil => intro p o h; simp only [FoldI, Option.some.injEq] at h; subst h; simp
            | cons n r ih =>
              intro p o h; simp only [FoldI] at h
              cases hs' : evalLpFunI p n with
              | none => rw [hs'] at h; cases h
              | some v =>
                rw [hs'] at h
                have hlength := ih (v :: p) o h
                simp only [List.length_cons] at hlength ⊢
                omega
          simpa [pref45, lpPreludeNodes, lpDeltaBlock] using hfl pref45 [] acc45 hf45
        cases acc45 with
        | nil => simp at hlen45
        | cons f44 restF =>
          simp only [Option.bind_some, FoldI] at hfold0
          have htopF : OxI.idxGetG (f44 :: restF) 44 = some f44 := by
            rw [show (44 : Nat) = restF.length by simp at hlen45; omega]
            exact Kepler.Nli.Engines.OxCompact.idxGetG_cons_top f44 restF
          have hs45 : evalLpFunI (f44 :: restF) (mks 44 s0 s1 s2 s3) =
              some (fun x => Real.sqrt (f44 x)) := by
            simp only [evalLpFunI, evalLpFun, mks]; rw [htopF]
          rw [hs45] at hfold0
          have hrest : FoldI evalLpFunI ((lpDeltaBlock s0 s1 s2 s3 24).drop 22)
              ((fun x => Real.sqrt (f44 x)) :: f44 :: restF) = some acc0 := hfold0
          have hsuffix : ∀ (ns : List (OxI.NNode 6)) (p o : List ((Fin 6 → ℝ) → ℝ)),
              FoldI evalLpFunI ns p = some o → ∃ m, o = m ++ p := by
            intro ns; induction ns with
            | nil => intro p o h; simp only [FoldI, Option.some.injEq] at h; subst h; exact ⟨[],
              rfl⟩
            | cons n r ih =>
              intro p o h; simp only [FoldI] at h
              cases hs' : evalLpFunI p n with
              | none => rw [hs'] at h; cases h
              | some v =>
                rw [hs'] at h; obtain ⟨m, hm⟩ := ih (v :: p) o h
                exact ⟨m ++ [v], by simpa [List.append_assoc] using hm⟩
          obtain ⟨m, hm⟩ := hsuffix _ _ _ hrest
          have hget45 : OxI.idxGetG acc0 45 = some (fun x => Real.sqrt (f44 x)) := by
            rw [hm, Kepler.Nli.Engines.OxCompact.idxGetG_append m ((fun x => Real.sqrt (f44 x)) ::
              f44 :: restF) 45
              (by simp at hlen45 ⊢; omega)]
            rw [show (45 : Nat) = (f44 :: restF).length by exact hlen45.symm]
            exact Kepler.Nli.Engines.OxCompact.idxGetG_cons_top (fun x => Real.sqrt (f44 x)) (f44 ::
              restF)
          have heq45 := hget45.symm.trans hinv0.hsqrtD
          injection heq45 with hfn
          exact ⟨f44, restF, rfl, htopF, fun x => congrFun hfn x⟩
    obtain ⟨f44, fs45, hf45, htopF, hsqrt_eq⟩ := hfold45
    rw [foldI_evalLpFunI_eq_foldV2] at hf45
    have hpref_ne : pref45 ≠ [] := by simp [pref45, lpPreludeNodes]
    have hf44_all := V2Sound.sEvalRoot56_prefix_sqrt_pos (V2Sound.flatBox56ToSBox_ok hv)
      lpLit7S56_sound (nd := mks 44 s0 s1 s2 s3) rfl hpref_ne hf45 htopF hs
    intro x hx
    have hf44_pos : 0 < f44 x := hf44_all x hx
    by_contra hle
    push Not at hle
    have h0 : Real.sqrt (deltaXY x) = 0 := Real.sqrt_eq_zero_of_nonpos hle
    have h1 : 0 < Real.sqrt (f44 x) := Real.sqrt_pos.mpr hf44_pos
    linarith [hsqrt_eq x]

private theorem simTagGo56_get (tagOk : Nat → Nat → Bool) :
    ∀ (k : Nat) (ts : List Nat),
      (simTreeTagOk.go tagOk k ts = true) →
      ∀ (j : Nat) (t : Nat), ts[j]? = some t → tagOk (k + j) t = true
  | _, [], _, _, _, h => by simp at h
  | k, t0 :: rest, hok, 0, t, h => by
      simp only [simTreeTagOk.go, Bool.and_eq_true] at hok
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; simpa using hok.1
  | k, t0 :: rest, hok, j + 1, t, h => by
      simp only [simTreeTagOk.go, Bool.and_eq_true] at hok
      simp only [List.getElem?_cons_succ] at h
      have := simTagGo56_get tagOk (k + 1) rest hok.2 j t h
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

private theorem checkSimMonoAllFlat56_valid :
    ∀ {mks : List (Nat → List OxI.QR → List (OxI.NNode 6))}
      {ts : List Nat} {sqs : List (List OxI.QR)} {cur : CBox6} {dim : Fin 6} {toHi : Bool},
      mks ≠ [] → checkSimMonoAllFlat56 mks ts sqs cur dim toHi = true → boxValidB cur.lo cur.hi =
        true
  | [], _, _, _, _, _, hne, _ => absurd rfl hne
  | mk :: _, [], _, _, _, _, _, h => by simp [checkSimMonoAllFlat56] at h
  | mk :: _, _ :: _, [], _, _, _, _, h => by simp [checkSimMonoAllFlat56] at h
  | mk :: _, t :: _, sq :: _, cur, dim, toHi, _, h => by
      simp only [checkSimMonoAllFlat56, Bool.and_eq_true] at h
      have hm := h.1; unfold checkMonoStepFlat56 at hm
      cases hv : boxValidB cur.lo cur.hi with
      | false => simp [hv] at hm
      | true => rfl

private theorem checkSimMonoAllFlat56_get :
    ∀ {mks : List (Nat → List OxI.QR → List (OxI.NNode 6))}
      {ts : List Nat} {sqs : List (List OxI.QR)} {cur : CBox6} {dim : Fin 6} {toHi : Bool},
      checkSimMonoAllFlat56 mks ts sqs cur dim toHi = true →
      ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)),
        mks[idx]? = some mk →
        ∃ t sq, ts[idx]? = some t ∧ sqs[idx]? = some sq ∧ checkMonoStepFlat56 mk cur dim toHi t sq =
          true
  | [], [], [], _, _, _, _, _, _, h => by simp at h
  | [], _ :: _, _, _, _, _, h, _, _, _ => by simp [checkSimMonoAllFlat56] at h
  | [], [], _ :: _, _, _, _, h, _, _, _ => by simp [checkSimMonoAllFlat56] at h
  | _ :: _, [], _, _, _, _, h, _, _, _ => by simp [checkSimMonoAllFlat56] at h
  | _ :: _, _ :: _, [], _, _, _, h, _, _, _ => by simp [checkSimMonoAllFlat56] at h
  | mk0 :: mks, t0 :: ts, sq0 :: sqs, cur, dim, toHi, h, 0, mk, hget => by
      simp only [checkSimMonoAllFlat56, Bool.and_eq_true] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget; exact ⟨t0, sq0, rfl, rfl, h.1⟩
  | mk0 :: mks, t0 :: ts, sq0 :: sqs, cur, dim, toHi, h, idx + 1, mk, hget => by
      simp only [checkSimMonoAllFlat56, Bool.and_eq_true] at h
      simp only [List.getElem?_cons_succ] at hget
      exact checkSimMonoAllFlat56_get h.2 idx mk hget

private theorem simTagOk56_disj {tagOk : Nat → Nat → Bool} {d : Nat} (leaf : LpTreeL2Plus) :
    simTreeTagOk tagOk (.disj d leaf) = true →
    (match leaf with | .k2t t _ | .quad t _ | .dualChol t _ _ => tagOk d t = true | _ => False) :=
      by
  cases leaf <;> intro h <;> simp only [simTreeTagOk] at h ⊢ <;> first | exact h | cases h

private theorem sim_checkLpLeafFlat56_sound
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (tagOk : Nat → Bool) (root cur : CBox6) (leaf : LpTreeL2Plus)
    (htok : match leaf with
      | .k2t t _ | .quad t _ | .dualChol t _ _ => tagOk t = true
      | _ => False)
    (heval : ∀ (b : CBox6), boxValidB b.lo b.hi = true → ∀ (tags : Nat) (sqrts : List OxI.QR) (r :
        FlatJet6),
      (∀ x, (tBox b).mem x → (tBox root).mem x) →
      tagOk tags = true →
      pEvalRootFlat56 (mkFlatBox56 b) (mkNodes tags sqrts) = some r →
      mkNodes tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox b).mem x → ff x = F x))
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (hchk : checkLpLeafFlat56 mkNodes cur leaf = true) :
    ∀ x, (tBox cur).mem x → 0 < F x := by
  intro x hx
  cases leaf with
  | k2t tags sqrts =>
    unfold checkLpLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        have hr' : pEvalRootFlat56 (mkFlatBox56 cur) (mkNodes tags sqrts) = some (sJetToFlatJet6 r)
          := by
          unfold pEvalRootFlat56; rw [flatBox56ToSBox_mkFlatBox56 hv, hr]
        obtain ⟨ff, fs, hfold, hff⟩ := heval cur hv tags sqrts (sJetToFlatJet6 r) hsub htok hr' hne
        rw [foldI_evalLpFunI_eq_foldV2] at hfold
        have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
        rw [← hff x hx]; exact V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok hv) hAE hchk x hx
  | quad tags sqrts =>
    unfold checkLpLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        have hr' : pEvalRootFlat56 (mkFlatBox56 cur) (mkNodes tags sqrts) = some (sJetToFlatJet6 r)
          := by
          unfold pEvalRootFlat56; rw [flatBox56ToSBox_mkFlatBox56 hv, hr]
        obtain ⟨ff, fs, hfold, hff⟩ := heval cur hv tags sqrts (sJetToFlatJet6 r) hsub htok hr' hne
        rw [foldI_evalLpFunI_eq_foldV2] at hfold
        have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
        rw [← hff x hx]; exact sCheckQuadCert56_pos hv hAE hchk x hx
  | dualChol tags sqrts lam =>
    unfold checkLpLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        have hr' : pEvalRootFlat56 (mkFlatBox56 cur) (mkNodes tags sqrts) = some (sJetToFlatJet6 r)
          := by
          unfold pEvalRootFlat56; rw [flatBox56ToSBox_mkFlatBox56 hv, hr]
        obtain ⟨ff, fs, hfold, hff⟩ := heval cur hv tags sqrts (sJetToFlatJet6 r) hsub htok hr' hne
        rw [foldI_evalLpFunI_eq_foldV2] at hfold
        have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
        rw [← hff x hx]; exact sCheckDualChol56_pos hv hAE lam hchk x hx
  | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ |
    guardPrune =>
    simp [checkLpLeafFlat56] at hchk

private abbrev FlatSimDags :=
  List (Nat → List OxI.QR → List (OxI.NNode 6))

private abbrev FlatSimFunctions :=
  List ((Fin 6 → ℝ) → ℝ)

private abbrev FlatSimSpec (mkDags : FlatSimDags) (Fs : FlatSimFunctions)
    (tagOk : Nat → Nat → Bool) (root : CBox6) : Prop :=
  ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      ∀ (b : CBox6), boxValidB b.lo b.hi = true → ∀ (tags : Nat) (sqrts : List OxI.QR) (r :
        FlatJet6),
        (∀ x, (tBox b).mem x → (tBox root).mem x) →
        tagOk idx tags = true →
        pEvalRootFlat56 (mkFlatBox56 b) (mk tags sqrts) = some r →
        mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox b).mem x → ff x = F x)

private abbrev FlatSimSoundOn (mkDags : FlatSimDags) (Fs : FlatSimFunctions)
    (tagOk : Nat → Nat → Bool) (guard : Option LpGuard) (root : CBox6)
    (tree : SimTreeL2Plus) : Prop :=
  ∀ (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
    (∀ x, (tBox cur).mem x → (tBox root).mem x) →
    simTreeTagOk tagOk tree = true →
    checkSimTreeFlat56 mkDags guard symPairs cur tree = true →
    ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      ∃ F ∈ Fs, 0 < F x

private theorem simFlat_monoPin_sound
    (mkDags : FlatSimDags) (Fs : FlatSimFunctions) (tagOk : Nat → Nat → Bool)
    (guard : Option LpGuard) (root : CBox6) (hlen : mkDags.length = Fs.length)
    (hspec : FlatSimSpec mkDags Fs tagOk root)
    (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List OxI.QR) (child : SimTreeL2Plus)
    (ih : FlatSimSoundOn mkDags Fs tagOk guard root child)
    : FlatSimSoundOn mkDags Fs tagOk guard root (.monoPin dim toHi tags sqrts child) := by
  intro symPairs cur hsub htok hchk x hx hsym hact
  simp only [simTreeTagOk, Bool.and_eq_true] at htok
  unfold checkSimTreeFlat56 at hchk
  cases mkDags with
  | nil => cases hchk
  | cons mk rest =>
    cases rest with
    | cons _ _ => cases hchk
    | nil =>
      dsimp only at hchk; split at hchk
      · rename_i hstep; rw [Bool.and_eq_true] at hstep; obtain ⟨hgsafe, hmstep⟩ := hstep
        cases Fs with
        | nil => simp at hlen
        | cons F restF =>
          cases restF with
          | cons _ _ => simp at hlen
          | nil =>
            have hev := hspec 0 mk F rfl rfl
            unfold checkMonoStepFlat56 at hmstep
            cases hv : boxValidB cur.lo cur.hi with
            | false => simp [hv] at hmstep
            | true =>
              simp only [hv, ↓reduceIte] at hmstep
              cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mk tags sqrts) with
              | none => rw [hr] at hmstep; cases hmstep
              | some r =>
                rw [hr] at hmstep
                have hne : mk tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
                have hr' : pEvalRootFlat56 (mkFlatBox56 cur) (mk tags sqrts) = some
                  (sJetToFlatJet6 r) := by
                  unfold pEvalRootFlat56; rw [flatBox56ToSBox_mkFlatBox56 hv, hr]
                obtain ⟨ff, fs, hfold, hff⟩ := hev cur hv tags sqrts (sJetToFlatJet6 r) hsub
                  htok.1 hr' hne
                rw [foldI_evalLpFunI_eq_foldV2] at hfold
                have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound
                  hfold hr
                have hle := sCheckMonoDir56_sound hv hAE dim toHi hmstep x hx
                set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ
                  (cur.lo dim) : ℝ))
                have hx' := fj56_boxPinFace_mem hx dim toHi
                have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
                  fun y hy => hsub y (fj56_boxPinFace_sub hv dim toHi y hy)
                set nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
                have hsym' : ∀ p ∈ nsp, x' p.1 ≤ x' p.2 := by
                  cases toHi
                  · simp only [nsp, Bool.false_eq_true, ↓reduceIte] at x' ⊢; exact
                    fj56_symPairs_update_lo hsym dim (hx dim).1
                  · simp only [nsp, ↓reduceIte] at x' ⊢
                    exact fj56_symPairs_update_hi hsym dim (hx dim).2
                have hact' := guardMonoSafeB_sound guard cur dim toHi x hx hact hgsafe
                obtain ⟨F', hF'mem, hF'pos⟩ := ih nsp (boxPinFace cur dim toHi) hsub' htok.2 hchk
                  x' hx' hsym' hact'
                simp only [List.mem_singleton] at hF'mem; subst hF'mem
                have h1 := hff x' (fj56_boxPinFace_sub hv dim toHi x' hx'); have h2 := hff x hx
                exact ⟨F', List.mem_singleton.mpr rfl, by linarith⟩
      · cases hchk

private theorem simFlat_concaveSplit_sound
    (mkDags : FlatSimDags) (Fs : FlatSimFunctions) (tagOk : Nat → Nat → Bool)
    (guard : Option LpGuard) (root : CBox6) (hlen : mkDags.length = Fs.length)
    (hspec : FlatSimSpec mkDags Fs tagOk root)
    (dim : Fin 6) (tags : Nat) (sqrts : List OxI.QR) (loChild hiChild : SimTreeL2Plus)
    (ihLo : FlatSimSoundOn mkDags Fs tagOk guard root loChild)
    (ihHi : FlatSimSoundOn mkDags Fs tagOk guard root hiChild)
    : FlatSimSoundOn mkDags Fs tagOk guard root (.concaveSplit dim tags sqrts loChild hiChild) := by
  intro symPairs cur hsub htok hchk x hx hsym hact
  simp only [simTreeTagOk, Bool.and_eq_true] at htok
  unfold checkSimTreeFlat56 at hchk
  cases mkDags with
  | nil => cases hchk
  | cons mk rest =>
    cases rest with
    | cons _ _ => cases hchk
    | nil =>
      dsimp only at hchk; split at hchk
      · rename_i hstep; rw [Bool.and_eq_true] at hstep hchk
        obtain ⟨hgsafe, hcstep⟩ := hstep; obtain ⟨hchkLo, hchkHi⟩ := hchk
        cases Fs with
        | nil => simp at hlen
        | cons F restF =>
          cases restF with
          | cons _ _ => simp at hlen
          | nil =>
            have hev := hspec 0 mk F rfl rfl
            unfold checkConcaveStepFlat56 at hcstep
            cases hv : boxValidB cur.lo cur.hi with
            | false => simp [hv] at hcstep
            | true =>
              simp only [hv, ↓reduceIte] at hcstep
              cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mk tags sqrts) with
              | none => rw [hr] at hcstep; cases hcstep
              | some r =>
                rw [hr] at hcstep
                have hne : mk tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
                have hr' : pEvalRootFlat56 (mkFlatBox56 cur) (mk tags sqrts) = some
                  (sJetToFlatJet6 r) := by
                  unfold pEvalRootFlat56; rw [flatBox56ToSBox_mkFlatBox56 hv, hr]
                obtain ⟨ff, fs, hfold, hff⟩ := hev cur hv tags sqrts (sJetToFlatJet6 r) hsub
                  htok.1.1 hr' hne
                rw [foldI_evalLpFunI_eq_foldV2] at hfold
                have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound
                  hfold hr
                have hmin := V2Sound.sCheckConcave56_sound hAE dim hcstep x hx
                rw [qrToQ_v2Sound_eq] at hmin
                set xLo := Function.update x dim (qrToQ (cur.lo dim) : ℝ)
                set xHi := Function.update x dim (qrToQ (cur.hi dim) : ℝ)
                have hxLo := fj56_boxPinFace_mem hx dim false
                have hxHi := fj56_boxPinFace_mem hx dim true
                have hsubLo : ∀ y, (tBox (boxPinFace cur dim false)).mem y → (tBox root).mem y :=
                  fun y hy => hsub y (fj56_boxPinFace_sub hv dim false y hy)
                have hsubHi : ∀ y, (tBox (boxPinFace cur dim true)).mem y → (tBox root).mem y :=
                  fun y hy => hsub y (fj56_boxPinFace_sub hv dim true y hy)
                have hactLo := guardConcSafeB_sound guard cur dim false x hx hact hgsafe
                have hactHi := guardConcSafeB_sound guard cur dim true x hx hact hgsafe
                obtain ⟨FLo, hFLoMem, hFLoPos⟩ := ihLo (symPairs.filter (fun p => p.2 != dim))
                  (boxPinFace cur dim false) hsubLo htok.1.2 hchkLo xLo hxLo
                    (fj56_symPairs_update_lo hsym dim (hx dim).1) hactLo
                obtain ⟨FHi, hFHiMem, hFHiPos⟩ := ihHi (symPairs.filter (fun p => p.1 != dim))
                  (boxPinFace cur dim true) hsubHi htok.2 hchkHi xHi hxHi (fj56_symPairs_update_hi
                    hsym dim (hx dim).2) hactHi
                simp only [List.mem_singleton] at hFLoMem hFHiMem; subst hFLoMem; subst hFHiMem
                have h1 := hff xLo (fj56_boxPinFace_sub hv dim false xLo hxLo)
                have h2 := hff xHi (fj56_boxPinFace_sub hv dim true xHi hxHi)
                have h3 := hff x hx
                have hltmin : 0 < min (ff xLo) (ff xHi) := lt_min (by linarith) (by linarith)
                exact ⟨FHi, List.mem_singleton.mpr rfl, by linarith⟩
      · cases hchk

/-- **Master `SimTreeL2Plus` `Flat56` Soundness** (exact drop-in replacement for
`checkSimTreeL2Plus_sound`, using `2^56` flat fixed-point jets!). -/
theorem checkSimTreeFlat56_sound
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (tagOk : Nat → Nat → Bool)
    (guard : Option LpGuard)
    (root : CBox6)
    (hlen : mkDags.length = Fs.length)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      ∀ (b : CBox6), boxValidB b.lo b.hi = true → ∀ (tags : Nat) (sqrts : List OxI.QR) (r :
        FlatJet6),
        (∀ x, (tBox b).mem x → (tBox root).mem x) →
        tagOk idx tags = true →
        pEvalRootFlat56 (mkFlatBox56 b) (mk tags sqrts) = some r →
        mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox b).mem x → ff x = F x)) :
    ∀ (tree : SimTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      simTreeTagOk tagOk tree = true →
      checkSimTreeFlat56 mkDags guard symPairs cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x := by
  have hlookup : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)),
      mkDags[idx]? = some mk → ∃ F, Fs[idx]? = some F ∧ F ∈ Fs := by
    intro idx mk hmk
    have hlt : idx < mkDags.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmk; cases hmk
    have hltF : idx < Fs.length := by omega
    exact ⟨Fs[idx], List.getElem?_eq_getElem hltF, List.getElem_mem hltF⟩
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro symPairs cur hsub htok hchk x hx _ _
    unfold checkSimTreeFlat56 at hchk; simp only [simTreeTagOk] at htok
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      have hev := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, sim_checkLpLeafFlat56_sound mk F (tagOk 0) root cur _ htok hev hsub hchk x
        hx⟩
  | quad tags sqrts =>
    intro symPairs cur hsub htok hchk x hx _ _
    unfold checkSimTreeFlat56 at hchk; simp only [simTreeTagOk] at htok
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      have hev := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, sim_checkLpLeafFlat56_sound mk F (tagOk 0) root cur _ htok hev hsub hchk x
        hx⟩
  | dualChol tags sqrts lam =>
    intro symPairs cur hsub htok hchk x hx _ _
    unfold checkSimTreeFlat56 at hchk; simp only [simTreeTagOk] at htok
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      have hev := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, sim_checkLpLeafFlat56_sound mk F (tagOk 0) root cur _ htok hev hsub hchk x
        hx⟩
  | disj dagIdx leaf =>
    intro symPairs cur hsub htok hchk x hx _ _
    unfold checkSimTreeFlat56 at hchk
    cases hmk : mkDags[dagIdx]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup dagIdx mk hmk
      have hev := hspec dagIdx mk F hmk hF
      exact ⟨F, hFmem, sim_checkLpLeafFlat56_sound mk F (tagOk dagIdx) root cur leaf
        (simTagOk56_disj leaf htok) hev hsub hchk x hx⟩
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub htok hchk x hx hsym hact
    simp only [simTreeTagOk, Bool.and_eq_true] at htok
    unfold checkSimTreeFlat56 at hchk; simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo_c, hc_hi⟩, hchkL⟩, hchkR⟩ := hchk
    have hlo_cR := fj56_qr_le_R hlo_c; have hc_hiR := fj56_qr_le_R hc_hi
    by_cases hle : x dim ≤ (qrToQ cut : ℝ)
    · have hsubL : ∀ y, (tBox (boxSplitLeft cur dim cut)).mem y → (tBox root).mem y := fun y hy =>
      hsub y fun i => by
        have hyi := hy i; dsimp only [boxSplitLeft, tBox] at hyi ⊢
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2 hc_hiR⟩
        · simp only [h, ↓reduceIte] at hyi; exact hyi
      have hxL : (tBox (boxSplitLeft cur dim cut)).mem x := fun i => by
        unfold boxSplitLeft tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihl symPairs (boxSplitLeft cur dim cut) hsubL htok.1 hchkL x hxL hsym hact
    · have hge : (qrToQ cut : ℝ) ≤ x dim := le_of_lt (lt_of_not_ge hle)
      have hsubR : ∀ y, (tBox (boxSplitRight cur dim cut)).mem y → (tBox root).mem y := fun y hy =>
        hsub y fun i => by
        have hyi := hy i; dsimp only [boxSplitRight, tBox] at hyi ⊢
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨le_trans hlo_cR hyi.1, hyi.2⟩
        · simp only [h, ↓reduceIte] at hyi; exact hyi
      have hxR : (tBox (boxSplitRight cur dim cut)).mem x := fun i => by
        unfold boxSplitRight tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨hge, (hx i).2⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihr symPairs (boxSplitRight cur dim cut) hsubR htok.2 hchkR x hxR hsym hact
  | monoPin dim toHi tags sqrts child ih =>
    exact simFlat_monoPin_sound mkDags Fs tagOk guard root hlen hspec dim toHi tags sqrts child
      ih
  | simMonoPin dim toHi tags sqrts child ih =>
    intro symPairs cur hsub htok hchk x hx hsym hact
    simp only [simTreeTagOk, Bool.and_eq_true] at htok
    unfold checkSimTreeFlat56 at hchk; dsimp only at hchk
    split at hchk
    · rename_i hstep; rw [Bool.and_eq_true] at hstep; obtain ⟨hgsafe, hall⟩ := hstep
      cases mkDags with
      | nil =>
        have hFnil : Fs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
        subst hFnil
        have hv : boxValidB cur.lo cur.hi = true := List.all_eq_true.mpr fun i _ => by
          rw [Kepler.Nli.Engines.OxCompact.qrVal_le]; exact_mod_cast le_trans (hx i).1 (hx i).2
        set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo
          dim) : ℝ))
        have hx' := fj56_boxPinFace_mem hx dim toHi
        have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
          fun y hy => hsub y (fj56_boxPinFace_sub hv dim toHi y hy)
        set nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
        have hsym' : ∀ p ∈ nsp, x' p.1 ≤ x' p.2 := by
          cases toHi
          · simp only [nsp, Bool.false_eq_true, ↓reduceIte] at x' ⊢
            exact fj56_symPairs_update_lo hsym dim (hx dim).1
          · simp only [nsp, ↓reduceIte] at x' ⊢; exact fj56_symPairs_update_hi hsym dim (hx dim).2
        have hact' := guardMonoSafeB_sound guard cur dim toHi x hx hact hgsafe
        obtain ⟨_, hm, _⟩ := ih nsp (boxPinFace cur dim toHi) hsub' htok.2 hchk x' hx' hsym' hact'
        cases hm
      | cons mk0 mkr =>
        have hv : boxValidB cur.lo cur.hi = true := checkSimMonoAllFlat56_valid (List.cons_ne_nil _
          _) hall
        set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo
          dim) : ℝ))
        have hx' := fj56_boxPinFace_mem hx dim toHi
        have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
          fun y hy => hsub y (fj56_boxPinFace_sub hv dim toHi y hy)
        set nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
        have hsym' : ∀ p ∈ nsp, x' p.1 ≤ x' p.2 := by
          cases toHi
          · simp only [nsp, Bool.false_eq_true, ↓reduceIte] at x' ⊢
            exact fj56_symPairs_update_lo hsym dim (hx dim).1
          · simp only [nsp, ↓reduceIte] at x' ⊢; exact fj56_symPairs_update_hi hsym dim (hx dim).2
        have hact' := guardMonoSafeB_sound guard cur dim toHi x hx hact hgsafe
        obtain ⟨F', hF'mem, hF'pos⟩ := ih nsp (boxPinFace cur dim toHi) hsub' htok.2 hchk x' hx'
          hsym' hact'
        obtain ⟨idx, hidx_lt, hF'eq⟩ := List.getElem_of_mem hF'mem
        have hidx_mk : idx < (mk0 :: mkr).length := by omega
        set mk := (mk0 :: mkr)[idx]
        have hmk_get : (mk0 :: mkr)[idx]? = some mk := List.getElem?_eq_getElem hidx_mk
        have hF_get : Fs[idx]? = some F' := by rw [List.getElem?_eq_getElem hidx_lt, hF'eq]
        obtain ⟨t, sq, ht_get, _, hmstep⟩ := checkSimMonoAllFlat56_get hall idx mk hmk_get
        have htok_i : tagOk idx t = true := by
          have := simTagGo56_get tagOk 0 tags htok.1 idx t ht_get; simpa using this
        have hev := hspec idx mk F' hmk_get hF_get
        unfold checkMonoStepFlat56 at hmstep; simp only [hv, ↓reduceIte] at hmstep
        cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mk t sq) with
        | none => rw [hr] at hmstep; cases hmstep
        | some r =>
          rw [hr] at hmstep
          have hne : mk t sq ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
          have hr' : pEvalRootFlat56 (mkFlatBox56 cur) (mk t sq) = some (sJetToFlatJet6 r) := by
            unfold pEvalRootFlat56; rw [flatBox56ToSBox_mkFlatBox56 hv, hr]
          obtain ⟨ff, fs, hfold, hff⟩ := hev cur hv t sq (sJetToFlatJet6 r) hsub htok_i hr' hne
          rw [foldI_evalLpFunI_eq_foldV2] at hfold
          have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
          have hle := sCheckMonoDir56_sound hv hAE dim toHi hmstep x hx
          have h1 := hff x' (fj56_boxPinFace_sub hv dim toHi x' hx'); have h2 := hff x hx
          exact ⟨F', hF'mem, by linarith⟩
    · cases hchk
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    exact simFlat_concaveSplit_sound mkDags Fs tagOk guard root hlen hspec dim tags sqrts
      loChild hiChild ihLo ihHi
  | symPrune a b =>
    intro symPairs cur _ _ hchk x hx hsym _
    unfold checkSimTreeFlat56 at hchk; rw [Bool.and_eq_true] at hchk
    obtain ⟨hmem, hlt⟩ := hchk
    unfold memSymPair at hmem; obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmem
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hxy : x a ≤ x b := by rw [← ha, ← hb]; exact hsym p hp_mem
    have hltR := fj56_qr_lt_R hlt
    have hxa : (qrToQ (cur.lo a) : ℝ) ≤ x a := (hx a).1
    have hxb : x b ≤ (qrToQ (cur.hi b) : ℝ) := (hx b).2
    linarith
  | guardPrune =>
    intro symPairs cur _ _ hchk x hx _ hact
    unfold checkSimTreeFlat56 at hchk
    cases guard with
    | none => cases hchk
    | some g =>
      rw [Bool.and_eq_true] at hchk
      have hpos := guardPrunedB_sound g cur x hx hchk.2
      simp only [guardActive] at hact; linarith

end Kepler.Nli.Engines.FlatJet56
