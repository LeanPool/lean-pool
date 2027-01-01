/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.FlatJet56.Core — Unified Zero-Mathlib `2^56` Fixed-Point Jet Checker Core.

STRICT ZERO-MATHLIB MODULE (imports ONLY zero-Mathlib `Init` cores; 0 `Mathlib`, 0 `Kepler.Text.*`).
Unifies the `2^56` flat fixed-point jet evaluators across all NLI families:
1. `Ox4M` 6D Wing Concavity (`checkD2WingLeafFlat56`, `checkD2WingBatchFlat56`, `checkD2WingBatchFlat56_append`).
2. `Ox4M` 6D Derivative / `y4`-pin / `d1` (`checkDerivLeafFlat56`, `checkDerivBatchFlat56`, `checkDerivBatchFlat56_append`).
3. `SimTreeL2Plus` (`W5b` simultaneous disjunctive monotonicity trees):
   `checkSimMonoAllFlat56`, `checkSimTreeFlat56`, and micro-batching lemmas
   `checkSimTreeFlat56_{bisect,monoPin,simMonoPin,concaveSplit}_eq`.
4. Re-exports `checkLpTreeFlat56` and its micro-batching lemmas from `LpCompact.FlatCore`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCore
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingConcavCore
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtCore

@[expose] public section

namespace Kepler.Nli.Engines.FlatJet56

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSubB boxSplitLeft boxSplitRight
  OxDebtCfg OxDerivMode CompactLeaf mkOxDerivNodes)
open Kepler.Nli.Engines.LpCompact (LpGuard LpTreeL2Plus
  mkSBox56 oxLit7S56 sEvalRoot56 sSlackOk56 checkLpLeafFlat56 checkMonoStepFlat56 checkConcaveStepFlat56
  checkLpTreeFlat56 checkLpTreeFlat56_bisect_eq checkLpTreeFlat56_monoPin_eq
  checkLpTreeFlat56_concaveSplit_eq
  guardMonoSafeB guardConcSafeB guardPrunedB boxPinFace memSymPair cbox_ext)
open Kepler.Nli.OxCompact.Masters (LeafD2 mkOxD2WingNodes)
open Kepler.Nli.Tier1Diet.W64b5b (SimTreeL2Plus)


/-! ## 1. `Ox4M` Wing Concavity (`d2`) `Flat56` Batch Checker -/

/-- Check one wing second-derivative bound with the flat fixed-point evaluator. -/
def checkD2WingLeafFlat56 (cfg : OxDebtCfg) (root : CBox6) (lf : LeafD2) : Bool :=
  let b : CBox6 := ⟨lf.lo, lf.hi⟩
  boxSubB b root &&
  boxValidB lf.lo lf.hi &&
  let sb := mkSBox56 b
  match sEvalRoot56 true oxLit7S56 sb (mkOxD2WingNodes cfg) with
  | some r => sSlackOk56 sb r
  | none => false

/-- Check the wing second-derivative bounds for every box in the batch. -/
def checkD2WingBatchFlat56 (cfg : OxDebtCfg) (root : CBox6) (leaves : List LeafD2) : Bool :=
  leaves.all (checkD2WingLeafFlat56 cfg root)

theorem checkD2WingBatchFlat56_append {cfg : OxDebtCfg} {root : CBox6} {l1 l2 : List LeafD2}
    (h1 : checkD2WingBatchFlat56 cfg root l1 = true)
    (h2 : checkD2WingBatchFlat56 cfg root l2 = true) :
    checkD2WingBatchFlat56 cfg root (l1 ++ l2) = true := by
  unfold checkD2WingBatchFlat56 at *; rw [List.all_append, h1, h2]; rfl

/-! ## 2. `Ox4M` Derivative (`d4Alg`, `d4Full`, `d1`, `d2`) `Flat56` Batch Checker -/

/-- Check the requested first-derivative bound on a terminal box. -/
def checkDerivLeafFlat56 (mode : OxDerivMode) (cfg : OxDebtCfg) (root : CBox6)
    (lf : CompactLeaf) : Bool :=
  let b : CBox6 := ⟨lf.lo, lf.hi⟩
  boxSubB b root &&
  boxValidB lf.lo lf.hi &&
  let sb := mkSBox56 b
  match sEvalRoot56 true oxLit7S56 sb (mkOxDerivNodes mode cfg lf.s0 lf.s1 lf.s2 lf.s3) with
  | some r => sSlackOk56 sb r
  | none => false

/-- Check the requested first-derivative bounds for the supplied batch of boxes. -/
def checkDerivBatchFlat56 (mode : OxDerivMode) (cfg : OxDebtCfg) (root : CBox6)
    (leaves : List CompactLeaf) : Bool :=
  leaves.all (checkDerivLeafFlat56 mode cfg root)

theorem checkDerivBatchFlat56_append {mode : OxDerivMode} {cfg : OxDebtCfg} {root : CBox6}
    {l1 l2 : List CompactLeaf}
    (h1 : checkDerivBatchFlat56 mode cfg root l1 = true)
    (h2 : checkDerivBatchFlat56 mode cfg root l2 = true) :
    checkDerivBatchFlat56 mode cfg root (l1 ++ l2) = true := by
  unfold checkDerivBatchFlat56 at *; rw [List.all_append, h1, h2]; rfl

/-! ## 3. `SimTreeL2Plus` (`W5b`) `Flat56` Checker & Micro-Batching Lemmas -/

/-- Check a common derivative sign for the compiled formulas on the current box. -/
def checkSimMonoAllFlat56 :
    List (Nat → List QR → List (NNode 6)) → List Nat → List (List QR) →
    CBox6 → Fin 6 → Bool → Bool
  | [], [], [], _, _, _ => true
  | mk :: mks, t :: ts, sq :: sqs, cur, dim, toHi =>
      checkMonoStepFlat56 mk cur dim toHi t sq &&
      checkSimMonoAllFlat56 mks ts sqs cur dim toHi
  | _, _, _, _, _, _ => false

/-- Verify the simultaneous interval certificate with the flat fixed-point evaluator. -/
def checkSimTreeFlat56
    (mkDags : List (Nat → List QR → List (NNode 6)))
    (guard : Option LpGuard)
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → SimTreeL2Plus → Bool
  | cur, .k2t tags sqrts =>
      match mkDags[0]? with
      | some mk => checkLpLeafFlat56 mk cur (.k2t tags sqrts)
      | none => false
  | cur, .quad tags sqrts =>
      match mkDags[0]? with
      | some mk => checkLpLeafFlat56 mk cur (.quad tags sqrts)
      | none => false
  | cur, .dualChol tags sqrts lam =>
      match mkDags[0]? with
      | some mk => checkLpLeafFlat56 mk cur (.dualChol tags sqrts lam)
      | none => false
  | cur, .disj dagIdx leaf =>
      match mkDags[dagIdx]? with
      | some mk => checkLpLeafFlat56 mk cur leaf
      | none => false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkSimTreeFlat56 mkDags guard symPairs (boxSplitLeft cur dim cut) l &&
      checkSimTreeFlat56 mkDags guard symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match mkDags with
      | [mk] =>
          if guardMonoSafeB guard cur dim toHi && checkMonoStepFlat56 mk cur dim toHi tags sqrts then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkSimTreeFlat56 [mk] guard nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .simMonoPin dim toHi tags sqrts child =>
      if guardMonoSafeB guard cur dim toHi && checkSimMonoAllFlat56 mkDags tags sqrts cur dim toHi then
        let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
        checkSimTreeFlat56 mkDags guard nsp (boxPinFace cur dim toHi) child
      else false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match mkDags with
      | [mk] =>
          if guardConcSafeB guard cur dim && checkConcaveStepFlat56 mk cur dim tags sqrts then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkSimTreeFlat56 [mk] guard nspLo (boxPinFace cur dim false) loChild &&
            checkSimTreeFlat56 [mk] guard nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b =>
      memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | cur, .guardPrune =>
      match guard with
      | some g => boxValidB cur.lo cur.hi && guardPrunedB g cur
      | none => false

theorem checkSimTreeFlat56_bisect_eq
    {mkDags : List (Nat → List QR → List (NNode 6))}
    {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : SimTreeL2Plus}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkSimTreeFlat56 mkDags guard symPairs bL l = true)
    (hr : checkSimTreeFlat56 mkDags guard symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkSimTreeFlat56 mkDags guard symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkSimTreeFlat56, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkSimTreeFlat56_monoPin_eq
    {mk : Nat → List QR → List (NNode 6)}
    {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool}
    {tags : Nat} {sqrts : List QR} {child : SimTreeL2Plus}
    (bC : CBox6)
    (hstep : (guardMonoSafeB guard cur dim toHi && checkMonoStepFlat56 mk cur dim toHi tags sqrts) = true)
    (hch : checkSimTreeFlat56 [mk] guard
      (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkSimTreeFlat56 [mk] guard symPairs cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC
  unfold checkSimTreeFlat56; dsimp only; rw [ite_eq_left hstep]; exact hch

theorem checkSimTreeFlat56_simMonoPin_eq
    {mkDags : List (Nat → List QR → List (NNode 6))}
    {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool}
    {tags : List Nat} {sqrts : List (List QR)} {child : SimTreeL2Plus}
    (bC : CBox6)
    (hstep : (guardMonoSafeB guard cur dim toHi && checkSimMonoAllFlat56 mkDags tags sqrts cur dim toHi) = true)
    (hch : checkSimTreeFlat56 mkDags guard
      (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkSimTreeFlat56 mkDags guard symPairs cur (.simMonoPin dim toHi tags sqrts child) = true := by
  subst hbC
  unfold checkSimTreeFlat56; dsimp only; rw [ite_eq_left hstep]; exact hch

theorem checkSimTreeFlat56_concaveSplit_eq
    {mk : Nat → List QR → List (NNode 6)}
    {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6}
    {tags : Nat} {sqrts : List QR} {loChild hiChild : SimTreeL2Plus}
    (bLo bHi : CBox6)
    (hstep : (guardConcSafeB guard cur dim && checkConcaveStepFlat56 mk cur dim tags sqrts) = true)
    (hlo : checkSimTreeFlat56 [mk] guard (symPairs.filter (fun p => p.2 != dim)) bLo loChild = true)
    (hhi : checkSimTreeFlat56 [mk] guard (symPairs.filter (fun p => p.1 != dim)) bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkSimTreeFlat56 [mk] guard symPairs cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi
  unfold checkSimTreeFlat56; dsimp only; rw [ite_eq_left hstep]
  simp only [Bool.and_eq_true]; exact ⟨hlo, hhi⟩

theorem fj56ForallMem_nil {α : Type} {P : α → Prop} : ∀ b ∈ ([] : List α), P b :=
  fun _ h => nomatch h

theorem fj56ForallMem_cons {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ b ∈ l, P b) : ∀ b ∈ a :: l, P b :=
  fun _ h => by cases h with | head => exact ha | tail _ h' => exact hl _ h'

end Kepler.Nli.Engines.FlatJet56
