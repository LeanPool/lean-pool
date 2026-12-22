/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Tier1Diet.W64b5b.W5bAnalyticCore — Zero-Mathlib `AnalyticBase56` Evaluators
for the 5 `LP829` W5b siblings (`8293089898`, `2513405547`, `6404645741`, `1968758929`, `6723997360`).

Reuses `AnalyticExtCore` (`ExtAnalyticSpec`, `SimTreeL2Plus`, `evalCleanDerivAJ`, `evalEulerTaumAJ`,
`aMulExt`, `mkCoordAJ`, `mkSqCoordAJ`, `mkRhoAJ`, `sSlackOk56`, `sCheckQuadCert56`, `sCheckDualChol56`,
`sCheckMonoDir56`, `sCheckConcave56`) directly — ZERO `FlatJet56` dependency!

Trust: zero Mathlib imports; no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Certs.Tier1Diet.AnalyticExtCore

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b.W5bAnalytic

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Tier1Diet.AnalyticExt
open Kepler.Nli.Tier1Diet.W64b5b (SimTreeL2Plus)


/-! ## 1. `x4StarGt`, `x4StarLt`, and `scoutTaum` `AJ` Evaluators -/

/-- Analytic `x4StarGtVal inv1pCtan lbSq` (3 `sqrt`, 0 `atan`; reuses the exact 12-QR seed hints). -/
noncomputable def evalX4StarGtAJ (inv1pCtan lbSq : QR) (sq : List QR) (box : SBox56) : Option AJ :=
  match sq with
  | [u0, u1, u2, u3, v0, v1, v2, v3, c0, c1, c2, c3] =>
    let m := aMulExt box
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
    let y4 := box.c.c4; let y5 := box.c.c5
    let x1 := mkSqCoordAJ 0 y0 (siMul56K y0 y0)
    let x2 := mkSqCoordAJ 1 y1 (siMul56K y1 y1)
    let x3 := mkSqCoordAJ 2 y2 (siMul56K y2 y2)
    let x5 := mkSqCoordAJ 4 y4 (siMul56K y4 y4)
    let x6 := mkSqCoordAJ 5 y5 (siMul56K y5 y5)
    let p135 := aSubL (aAddL x1 x3) x5
    let p126 := aSubL (aAddL x1 x2) x6
    let u126 := aSubL (aMulKL (m x1 x2) eFour) (m p126 p126)
    let u135 := aSubL (aMulKL (m x1 x3) eFour) (m p135 p135)
    Option.casesOn (aSqrtL box u0 u1 u2 u3 u126) none fun s126 =>
    Option.casesOn (aSqrtL box v0 v1 v2 v3 u135) none fun s135 =>
    Option.casesOn (aSqrtL box c0 c1 c2 c3 (aConst (siPackQR56K inv1pCtan))) none fun sC =>
    let d4s := m (m s126 s135) sC
    let rhs := aSubL (m (aDblL x1) (aAddConst (aAddL x2 x3) (siNegK (siPackQR56K lbSq)))) (m p126 p135)
    some (aSubL rhs d4s)
  | _ => none

/-- Analytic `-x4StarGtVal inv1pCtan ubSq`. -/
noncomputable def evalX4StarLtAJ (inv1pCtan ubSq : QR) (sq : List QR) (box : SBox56) : Option AJ :=
  Option.map aNegL (evalX4StarGtAJ inv1pCtan ubSq sq box)

/-- Analytic `scoutTaumVal cTan cTau` (4 `sqrt`, 2 Möbius `atan` + constant `atan(sc)`;
reuses the exact 16-QR seed hints). -/
noncomputable def evalScoutTaumAJ (cTan cTau : QR) (sig : Nat) (sq : List QR) (box : SBox56) : Option AJ :=
  match sq with
  | [u0, u1, u2, u3, v0, v1, v2, v3, p0, p1, p2, p3, q0, q1, q2, q3] =>
    let m := aMulExt box
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
    let y4 := box.c.c4; let y5 := box.c.c5
    let y1A := mkCoordAJ 0 y0
    let y2A := mkCoordAJ 1 y1
    let y3A := mkCoordAJ 2 y2
    let x1 := mkSqCoordAJ 0 y0 (siMul56K y0 y0)
    let x2 := mkSqCoordAJ 1 y1 (siMul56K y1 y1)
    let x3 := mkSqCoordAJ 2 y2 (siMul56K y2 y2)
    let x5 := mkSqCoordAJ 4 y4 (siMul56K y4 y4)
    let x6 := mkSqCoordAJ 5 y5 (siMul56K y5 y5)
    let p135 := aSubL (aAddL x1 x3) x5
    let p126 := aSubL (aAddL x1 x2) x6
    let u126 := aSubL (aMulKL (m x1 x2) eFour) (m p126 p126)
    let u135 := aSubL (aMulKL (m x1 x3) eFour) (m p135 p135)
    Option.casesOn (aSqrtL box u0 u1 u2 u3 u126) none fun s126 =>
    Option.casesOn (aSqrtL box v0 v1 v2 v3 u135) none fun s135 =>
    let cTanP1 : QR := cTan.add ⟨1, 0⟩
    Option.casesOn (aSqrtL box p0 p1 p2 p3 (aConst (siPackQR56K cTanP1))) none fun scp1 =>
    Option.casesOn (aSqrtL box q0 q1 q2 q3 (aConst (siPackQR56K cTan))) none fun sc =>
    let twoSc := aDblL sc
    let q2 := m scp1 (m p135 s126)
    let q3 := m scp1 (m p126 s135)
    let num2 := aSubL q2 (m p126 s135)
    let den2 := m (m twoSc (m y1A y2A)) s135
    let num3 := aSubL q3 (m p135 s126)
    let den3 := m (m twoSc (m y1A y3A)) s126
    let dih1 := aAtanL box sc
    Option.casesOn (Kepler.Nli.Engines.AnalyticBase56.evalDihMobiusFromDen box den2 num2 (sig % 4)) none fun dih2 =>
    Option.casesOn (Kepler.Nli.Engines.AnalyticBase56.evalDihMobiusFromDen box den3 num3 ((sig / 4) % 4)) none fun dih3 =>
    let r1 := mkRhoAJ 0 y0 .zero
    let r2 := mkRhoAJ 1 y1 .zero
    let r3 := mkRhoAJ 2 y2 .zero
    let s := aAddL (aAddL (m r1 dih1) (m r2 dih2)) (m r3 dih3)
    let cSub := siAddK (siAddK (siDblK lPi2) lSol0) (siPackQR56K cTau)
    some (aAddConst s (siNegK cSub))
  | _ => none

/-! ## 2. `W5bSpec` & Drop-In `checkSimTreeW5b` -/

/-- Select a formula for the W5b interval checker and supply its coefficients. -/
inductive W5bSpec where
  | ext (sp : ExtAnalyticSpec)
  | x4StarGt (inv1pCtan lbSq : QR)
  | x4StarLt (inv1pCtan ubSq : QR)
  | scoutTaum (cTan cTau : QR)

/-- Evaluate the selected W5b formula as an interval jet using its certificate witnesses. -/
noncomputable def W5bSpec.eval (sp : W5bSpec) (tags : Nat) (sqrts : List QR) (box : SBox56) : Option SJet56 :=
  match sp with
  | .ext e => e.eval tags sqrts box
  | .x4StarGt c lb => Option.map (ajToSJet box) (evalX4StarGtAJ c lb sqrts box)
  | .x4StarLt c ub => Option.map (ajToSJet box) (evalX4StarLtAJ c ub sqrts box)
  | .scoutTaum ct cu => Option.map (ajToSJet box) (evalScoutTaumAJ ct cu tags sqrts box)

/-- Validate the terminal W5b interval certificate against the selected analytic target. -/
noncomputable def checkLeafW5b (sp : W5bSpec) (cur : CBox6) : LpTreeL2Plus → Bool
  | .k2t tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval tags sqrts box with
         | some root => sSlackOk56 box root
         | none => false)
  | .quad tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval tags sqrts box with
         | some root => sCheckQuadCert56 box root
         | none => false)
  | .dualChol tags sqrts lam =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval tags sqrts box with
         | some root => sCheckDualChol56 box root lam
         | none => false)
  | _ => false

/-- Verify the derivative direction for a W5b pinning step. -/
noncomputable def checkMonoStepW5b (sp : W5bSpec)
    (cur : CBox6) (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur
     match sp.eval tags sqrts box with
     | some root => sCheckMonoDir56 box root dim toHi
     | none => false)

/-- Verify a W5b concavity reduction in the specified coordinate. -/
noncomputable def checkConcaveStepW5b (sp : W5bSpec)
    (cur : CBox6) (dim : Fin 6) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur
     match sp.eval tags sqrts box with
     | some root => sCheckConcave56 box root dim
     | none => false)

/-- Check a common monotonicity direction for all W5b targets with their individual witnesses. -/
noncomputable def checkSimMonoAllW5b :
    List W5bSpec → List Nat → List (List QR) → CBox6 → Fin 6 → Bool → Bool
  | [], [], [], _, _, _ => true
  | sp :: sps, t :: ts, sq :: sqs, cur, dim, toHi =>
      checkMonoStepW5b sp cur dim toHi t sq && checkSimMonoAllW5b sps ts sqs cur dim toHi
  | _, _, _, _, _, _ => false

/-- Verify the W5b subdivision, guards and terminal inequalities for the list of targets. -/
noncomputable def checkSimTreeW5b
    (specs : List W5bSpec) (guard : Option LpGuard)
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → SimTreeL2Plus → Bool
  | cur, .k2t tags sqrts =>
      match specs[0]? with | some sp => checkLeafW5b sp cur (.k2t tags sqrts) | none => false
  | cur, .quad tags sqrts =>
      match specs[0]? with | some sp => checkLeafW5b sp cur (.quad tags sqrts) | none => false
  | cur, .dualChol tags sqrts lam =>
      match specs[0]? with | some sp => checkLeafW5b sp cur (.dualChol tags sqrts lam) | none => false
  | cur, .disj dagIdx leaf =>
      match specs[dagIdx]? with | some sp => checkLeafW5b sp cur leaf | none => false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkSimTreeW5b specs guard symPairs (boxSplitLeft cur dim cut) l &&
      checkSimTreeW5b specs guard symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match specs with
      | [sp] =>
          if guardMonoSafeB guard cur dim toHi && checkMonoStepW5b sp cur dim toHi tags sqrts then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkSimTreeW5b [sp] guard nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .simMonoPin dim toHi tags sqrts child =>
      if guardMonoSafeB guard cur dim toHi && checkSimMonoAllW5b specs tags sqrts cur dim toHi then
        let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
        checkSimTreeW5b specs guard nsp (boxPinFace cur dim toHi) child
      else false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match specs with
      | [sp] =>
          if guardConcSafeB guard cur dim && checkConcaveStepW5b sp cur dim tags sqrts then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkSimTreeW5b [sp] guard nspLo (boxPinFace cur dim false) loChild &&
            checkSimTreeW5b [sp] guard nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b => memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | cur, .guardPrune =>
      match guard with
      | some g => boxValidB cur.lo cur.hi && guardPrunedB g cur
      | none => false

theorem checkSimTreeW5b_bisect_eq
    {specs : List W5bSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : SimTreeL2Plus}
    (bL bR : CBox6) (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkSimTreeW5b specs guard symPairs bL l = true)
    (hr : checkSimTreeW5b specs guard symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkSimTreeW5b specs guard symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR; simp only [checkSimTreeW5b, Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc, hl⟩, hr⟩

theorem checkSimTreeW5b_monoPin_eq
    {sp : W5bSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool} {tags : Nat} {sqrts : List QR} {child : SimTreeL2Plus}
    (bC : CBox6)
    (hstep : (guardMonoSafeB guard cur dim toHi && checkMonoStepW5b sp cur dim toHi tags sqrts) = true)
    (hch : checkSimTreeW5b [sp] guard (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkSimTreeW5b [sp] guard symPairs cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC; unfold checkSimTreeW5b; dsimp only; rw [ite_eq_left hstep]; exact hch

theorem checkSimTreeW5b_simMonoPin_eq
    {specs : List W5bSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool} {tags : List Nat} {sqrts : List (List QR)} {child : SimTreeL2Plus}
    (bC : CBox6)
    (hstep : (guardMonoSafeB guard cur dim toHi && checkSimMonoAllW5b specs tags sqrts cur dim toHi) = true)
    (hch : checkSimTreeW5b specs guard (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkSimTreeW5b specs guard symPairs cur (.simMonoPin dim toHi tags sqrts child) = true := by
  subst hbC; unfold checkSimTreeW5b; dsimp only; rw [ite_eq_left hstep]; exact hch

theorem checkSimTreeW5b_concaveSplit_eq
    {sp : W5bSpec} {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {tags : Nat} {sqrts : List QR} {loChild hiChild : SimTreeL2Plus}
    (bLo bHi : CBox6)
    (hstep : (guardConcSafeB guard cur dim && checkConcaveStepW5b sp cur dim tags sqrts) = true)
    (hlo : checkSimTreeW5b [sp] guard (symPairs.filter (fun p => p.2 != dim)) bLo loChild = true)
    (hhi : checkSimTreeW5b [sp] guard (symPairs.filter (fun p => p.1 != dim)) bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkSimTreeW5b [sp] guard symPairs cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi; unfold checkSimTreeW5b; dsimp only; rw [ite_eq_left hstep]
  simp only [Bool.and_eq_true]; exact ⟨hlo, hhi⟩

end Kepler.Nli.Tier1Diet.W64b5b.W5bAnalytic
