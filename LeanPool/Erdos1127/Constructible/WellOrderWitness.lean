/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Constructible.Witness

import Mathlib.Tactic.FinCases

/-!
# Δ₀ Witness Formulas and `InL`-Closure for `stageWOSeqM` and `extendWOM`

We construct purely `Δ₀` witness formulas certifying `stageWOSeqM X R` and `extendWOM X R`
directly (without materializing intermediate product relations), deduce `InL`-closure of
`stageWOSeqM` and `extendWOM`, and prove `DefFn2 M extendWOM` for transfinite recursion of
the canonical constructible well-order `<_L`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Constructible

open ZFCLanguage Model

/-! ### 1. Δ₀ Comparison and Induction Formulas for `stageWOSeqM` -/

/-- `atomCodeLtArgsD`: vars `0=X, 1=R, 2=t1, 3=n1, 4=i1, 5=j1, 6=a1, 7=t2, 8=n2, 9=i2, 10=j2,
  11=a2`:
exact Δ₀ encoding of `opairM (t1,(n1,(i1,(j1,a1)))) (t2,(n2,(i2,(j2,a2)))) ∈ₘ atomCodeWOM X R`
for tuples in `3 ×ₘ ω ×ₘ ω ×ₘ ω ×ₘ insertM ∅ₘ X`. -/
def atomCodeLtArgsD : ZFCLanguage.BoundedFormula Empty 12 :=
  let aLt : ZFCLanguage.BoundedFormula Empty 12 :=
    (memF 6 0 ⊓ memF 11 0 ⊓ relabelVars ![1, 6, 11] memOpairD) ⊔
    (relabelVars ![6] emptyD ⊓ (∼ (memF 6 0)) ⊓ memF 11 0)
  memF 2 7 ⊔
  (eqF 2 7 ⊓ (memF 3 8 ⊔
    (eqF 3 8 ⊓ (memF 4 9 ⊔
      (eqF 4 9 ⊓ (memF 5 10 ⊔ (eqF 5 10 ⊓ aLt)))))))

lemma isDelta0_atomCodeLtArgsD : IsDelta0 atomCodeLtArgsD := by
  unfold atomCodeLtArgsD
  refine IsDelta0.or (IsDelta0.memF 2 7)
    (IsDelta0.and (IsDelta0.eqF 2 7) (IsDelta0.or (IsDelta0.memF 3 8)
      (IsDelta0.and (IsDelta0.eqF 3 8) (IsDelta0.or (IsDelta0.memF 4 9)
        (IsDelta0.and (IsDelta0.eqF 4 9) (IsDelta0.or (IsDelta0.memF 5 10)
          (IsDelta0.and (IsDelta0.eqF 5 10)
            (IsDelta0.or
              (IsDelta0.and (IsDelta0.and (IsDelta0.memF 6 0) (IsDelta0.memF 11 0))
                (IsDelta0.relabel _ isDelta0_memOpairD))
              (IsDelta0.and (IsDelta0.and (IsDelta0.relabel _ isDelta0_emptyD)
                (IsDelta0.not (IsDelta0.memF 6 0))) (IsDelta0.memF 11 0))))))))))

/-- `atomCodeEqArgsD`: vars `0=t1, 1=n1, 2=i1, 3=j1, 4=a1, 5=t2, 6=n2, 7=i2, 8=j2, 9=a2`. -/
def atomCodeEqArgsD : ZFCLanguage.BoundedFormula Empty 10 :=
  eqF 0 5 ⊓ eqF 1 6 ⊓ eqF 2 7 ⊓ eqF 3 8 ⊓ eqF 4 9

lemma isDelta0_atomCodeEqArgsD : IsDelta0 atomCodeEqArgsD :=
  IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.eqF 0 5) (IsDelta0.eqF 1 6))
    (IsDelta0.eqF 2 7)) (IsDelta0.eqF 3 8)) (IsDelta0.eqF 4 9)

/-- `stepCodeLtArgsD`: vars `0=RS, 1=t1, 2=p1, 3=q1, 4=t2, 5=p2, 6=q2`:
exact Δ₀ encoding of `((t1,(p1,q1)), (t2,(p2,q2))) ∈ lex(4, <, lex(S, RS, S, RS))`. -/
def stepCodeLtArgsD : ZFCLanguage.BoundedFormula Empty 7 :=
  memF 1 4 ⊔
  (eqF 1 4 ⊓ (relabelVars ![0, 2, 5] memOpairD ⊔ (eqF 2 5 ⊓ relabelVars ![0, 3, 6] memOpairD)))

lemma isDelta0_stepCodeLtArgsD : IsDelta0 stepCodeLtArgsD :=
  IsDelta0.or (IsDelta0.memF 1 4)
    (IsDelta0.and (IsDelta0.eqF 1 4)
      (IsDelta0.or (IsDelta0.relabel _ isDelta0_memOpairD)
        (IsDelta0.and (IsDelta0.eqF 2 5) (IsDelta0.relabel _ isDelta0_memOpairD))))

/-- `stageWO0PairD`: vars `0=ω, 1=X, 2=X0, 3=fs, 4=Rfs, 5=R, 6=three, 7=a, 8=b`:
exact Δ₀ encoding of `opairM a b ∈ₘ sndM (stageWOSeqM X R ⬝ₘ ∅ₘ)` for `a, b ∈ₘ stage0M X`
(given `three = natToM M 3`). -/
def stageWO0PairD : ZFCLanguage.BoundedFormula Empty 9 :=
  -- `∃ t1∈three, n1∈ω, i1∈ω, j1∈ω, a1∈X0` (`9=t1, 10=n1, 11=i1, 12=j1, 13=a1`):
  bexF 6 (bexF 0 (bexF 0 (bexF 0 (bexF 2
    (relabelVars ![1, 2, 3, 4, 9, 10, 11, 12, 13, 7] evalAtomArgsD ⊓
     -- Minimality of `(t1,n1,i1,j1,a1)` for `a`:
     ballF 6 (ballF 0 (ballF 0 (ballF 0 (ballF 2
       (relabelVars ![1, 2, 3, 4, 14, 15, 16, 17, 18, 7] evalAtomArgsD ⟹
         (relabelVars ![14, 15, 16, 17, 18, 9, 10, 11, 12, 13] atomCodeEqArgsD ⊔
          relabelVars ![1, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] atomCodeLtArgsD)))))) ⊓
     -- Strictly less than every code of `b`:
     ballF 6 (ballF 0 (ballF 0 (ballF 0 (ballF 2
       (relabelVars ![1, 2, 3, 4, 14, 15, 16, 17, 18, 8] evalAtomArgsD ⟹
         relabelVars ![1, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] atomCodeLtArgsD))))))))))

lemma isDelta0_stageWO0PairD : IsDelta0 stageWO0PairD :=
  IsDelta0.bex 6 (IsDelta0.bex 0 (IsDelta0.bex 0 (IsDelta0.bex 0 (IsDelta0.bex 2
    (IsDelta0.and (IsDelta0.and
      (IsDelta0.relabel _ isDelta0_evalAtomArgsD)
      (IsDelta0.ball 6 (IsDelta0.ball 0 (IsDelta0.ball 0 (IsDelta0.ball 0 (IsDelta0.ball 2
        (IsDelta0.imp (IsDelta0.relabel _ isDelta0_evalAtomArgsD)
          (IsDelta0.or (IsDelta0.relabel _ isDelta0_atomCodeEqArgsD)
            (IsDelta0.relabel _ isDelta0_atomCodeLtArgsD)))))))))
      (IsDelta0.ball 6 (IsDelta0.ball 0 (IsDelta0.ball 0 (IsDelta0.ball 0 (IsDelta0.ball 2
        (IsDelta0.imp (IsDelta0.relabel _ isDelta0_evalAtomArgsD)
          (IsDelta0.relabel _ isDelta0_atomCodeLtArgsD))))))))))))

/-- `stageWO0D`: vars `0=ω, 1=X, 2=X0, 3=fs, 4=Rfs, 5=R, 6=P0`:
`P0 = stageWOSeqM X R ⬝ₘ ∅ₘ`. -/
def stageWO0D : ZFCLanguage.BoundedFormula Empty 7 :=
  -- Unpack `P0 = (S0, W0)` (`7=S0, 8=W0`), bind `three ∈ ω` (`9=three`):
  bexPairF 6 (bexF 0 (relabelVars ![9] isThreeD ⊓
    relabelVars ![0, 1, 2, 3, 4, 7] stage0D ⊓
    ballF 8 (bexPairF 10 (memF 11 7 ⊓ memF 12 7)) ⊓
    ballF 7 (ballF 7 (relabelVars ![8, 10, 11] memOpairD ⇔
      relabelVars ![0, 1, 2, 3, 4, 5, 9, 10, 11] stageWO0PairD))))

lemma isDelta0_stageWO0D : IsDelta0 stageWO0D :=
  isDelta0_bexPairF 6 (IsDelta0.bex 0
    (IsDelta0.and (IsDelta0.and (IsDelta0.and
      (IsDelta0.relabel _ isDelta0_isThreeD)
      (IsDelta0.relabel _ isDelta0_stage0D))
      (IsDelta0.ball 8 (isDelta0_bexPairF 10 (IsDelta0.and (IsDelta0.memF 11 7) (IsDelta0.memF 12
        7)))))
      (IsDelta0.ball 7 (IsDelta0.ball 7 (IsDelta0.iff (IsDelta0.relabel _ isDelta0_memOpairD)
        (IsDelta0.relabel _ isDelta0_stageWO0PairD))))))

/-- `stageWOStepPairD`: vars `0=ω, 1=X, 2=fs, 3=Rfs, 4=S, 5=RS, 6=four, 7=a, 8=b`:
exact Δ₀ encoding of `opairM a b ∈ₘ sndM (stageWOStepM X (opairM S RS))` for `a, b ∈ₘ stageStepM X
  S`. -/
def stageWOStepPairD : ZFCLanguage.BoundedFormula Empty 9 :=
  -- `∃ t1∈four, p1∈S, q1∈S` (`9=t1, 10=p1, 11=q1`):
  bexF 6 (bexF 4 (bexF 4
    (relabelVars ![0, 1, 2, 3, 9, 10, 11, 7] evalStepArgsD ⊓
     ballF 6 (ballF 4 (ballF 4
       (relabelVars ![0, 1, 2, 3, 12, 13, 14, 7] evalStepArgsD ⟹
         ((eqF 12 9 ⊓ eqF 13 10 ⊓ eqF 14 11) ⊔
          relabelVars ![5, 9, 10, 11, 12, 13, 14] stepCodeLtArgsD)))) ⊓
     ballF 6 (ballF 4 (ballF 4
       (relabelVars ![0, 1, 2, 3, 12, 13, 14, 8] evalStepArgsD ⟹
         relabelVars ![5, 9, 10, 11, 12, 13, 14] stepCodeLtArgsD))))))

lemma isDelta0_stageWOStepPairD : IsDelta0 stageWOStepPairD :=
  IsDelta0.bex 6 (IsDelta0.bex 4 (IsDelta0.bex 4
    (IsDelta0.and (IsDelta0.and
      (IsDelta0.relabel _ isDelta0_evalStepArgsD)
      (IsDelta0.ball 6 (IsDelta0.ball 4 (IsDelta0.ball 4
        (IsDelta0.imp (IsDelta0.relabel _ isDelta0_evalStepArgsD)
          (IsDelta0.or (IsDelta0.and (IsDelta0.and (IsDelta0.eqF 12 9) (IsDelta0.eqF 13 10))
            (IsDelta0.eqF 14 11))
            (IsDelta0.relabel _ isDelta0_stepCodeLtArgsD)))))))
      (IsDelta0.ball 6 (IsDelta0.ball 4 (IsDelta0.ball 4
        (IsDelta0.imp (IsDelta0.relabel _ isDelta0_evalStepArgsD)
          (IsDelta0.relabel _ isDelta0_stepCodeLtArgsD))))))))

/-- `stageWOStepD`: vars `0=ω, 1=X, 2=fs, 3=Rfs, 4=P_old, 5=P_new`:
`P_new = stageWOStepM X P_old`. -/
def stageWOStepD : ZFCLanguage.BoundedFormula Empty 6 :=
  -- Unpack `P_old = (S, RS)` (`6=S, 7=RS`), `P_new = (S', W')` (`8=S', 9=W'`), bind `four ∈ ω`
  -- (`10=four`):
  bexPairF 4 (bexPairF 5 (bexF 0 (relabelVars ![10] isFourD ⊓
    relabelVars ![0, 1, 2, 3, 6, 8] stageStepD ⊓
    ballF 9 (bexPairF 11 (memF 12 8 ⊓ memF 13 8)) ⊓
    ballF 8 (ballF 8 (relabelVars ![9, 11, 12] memOpairD ⇔
      relabelVars ![0, 1, 2, 3, 6, 7, 10, 11, 12] stageWOStepPairD)))))

lemma isDelta0_stageWOStepD : IsDelta0 stageWOStepD :=
  isDelta0_bexPairF 4 (isDelta0_bexPairF 5 (IsDelta0.bex 0
    (IsDelta0.and (IsDelta0.and (IsDelta0.and
      (IsDelta0.relabel _ isDelta0_isFourD)
      (IsDelta0.relabel _ isDelta0_stageStepD))
      (IsDelta0.ball 9 (isDelta0_bexPairF 11 (IsDelta0.and (IsDelta0.memF 12 8) (IsDelta0.memF 13
        8)))))
      (IsDelta0.ball 8 (IsDelta0.ball 8 (IsDelta0.iff (IsDelta0.relabel _ isDelta0_memOpairD)
        (IsDelta0.relabel _ isDelta0_stageWOStepPairD)))))))

/-- `stageWOSeqD`: vars `0=ω, 1=X, 2=X0, 3=fs, 4=Rfs, 5=R, 6=sw, 7=Rsw`:
`sw = stageWOSeqM X R ∧ Rsw = ranM sw`. -/
def stageWOSeqD : ZFCLanguage.BoundedFormula Empty 8 :=
  relabelVars ![6, 0, 7] isFuncD ⊓
  ballF 7 (bexF 0 (relabelVars ![6, 9, 8] memOpairD)) ⊓
  bexF 0 (relabelVars ![8] emptyD ⊓ bexF 7 (relabelVars ![6, 8, 9] memOpairD ⊓
    relabelVars ![0, 1, 2, 3, 4, 5, 9] stageWO0D)) ⊓
  ballF 0 (bexF 0 (relabelVars ![9, 8] succOrdD ⊓
    bexF 7 (bexF 7 (relabelVars ![6, 8, 10] memOpairD ⊓ relabelVars ![6, 9, 11] memOpairD ⊓
      relabelVars ![0, 1, 3, 4, 10, 11] stageWOStepD))))

lemma isDelta0_stageWOSeqD : IsDelta0 stageWOSeqD :=
  IsDelta0.and (IsDelta0.and (IsDelta0.and
    (IsDelta0.relabel _ isDelta0_isFuncD)
    (IsDelta0.ball 7 (IsDelta0.bex 0 (IsDelta0.relabel _ isDelta0_memOpairD))))
    (IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_emptyD)
      (IsDelta0.bex 7 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD)
        (IsDelta0.relabel _ isDelta0_stageWO0D))))))
    (IsDelta0.ball 0 (IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_succOrdD)
      (IsDelta0.bex 7 (IsDelta0.bex 7 (IsDelta0.and (IsDelta0.and (IsDelta0.relabel _
        isDelta0_memOpairD)
        (IsDelta0.relabel _ isDelta0_memOpairD)) (IsDelta0.relabel _ isDelta0_stageWOStepD)))))))

/-- `extendWOPairD`: vars `0=ω, 1=z(∅ₘ), 2=one(1), 3=X, 4=R, 5=sw, 6=Rsw, 7=a, 8=b`:
exact Δ₀ encoding of `opairM a b ∈ₘ extendWOM X R` for `a, b ∈ₘ defPowM X`. -/
def extendWOPairD : ZFCLanguage.BoundedFormula Empty 9 :=
  (memF 7 3 ⊓ memF 8 3 ⊓ relabelVars ![4, 7, 8] memOpairD) ⊔
  (memF 7 3 ⊓ (∼ (memF 8 3))) ⊔
  ((∼ (memF 7 3)) ⊓ (∼ (memF 8 3)) ⊓
    -- `∃ k∈ω, P∈Rsw, (k,P)∈sw, P=(Sk,Wk), u∈Sk, u=(n,r), n=one, sliceRelD(z,X,r,a)`
    -- vars: 9=k, 10=P, 11=Sk, 12=Wk, 13=u, 14=n, 15=r
    bexF 0 (bexF 6 (relabelVars ![5, 9, 10] memOpairD ⊓ bexPairF 10 (bexF 11 (bexPairF 13
      (eqF 14 2 ⊓ relabelVars ![1, 3, 15, 7] sliceRelD ⊓
       -- Minimality of `(k, u)` among all `(k', u')` slicing to `a`:
       -- 16=k', 17=P', 18=Sk', 19=Wk', 20=u', 21=n', 22=r'
       ballF 0 (ballF 6 (relabelVars ![5, 16, 17] memOpairD ⟹ bexPairF 17 (ballF 18 (bexPairF 20
         ((eqF 21 2 ⊓ relabelVars ![1, 3, 22, 7] sliceRelD) ⟹
           ((eqF 16 9 ⊓ eqF 22 15) ⊔ memF 9 16 ⊔ (eqF 9 16 ⊓ relabelVars ![12, 13,
             20] memOpairD))))))) ⊓
       -- Strictly less than every `(k', u')` slicing to `b`:
       ballF 0 (ballF 6 (relabelVars ![5, 16, 17] memOpairD ⟹ bexPairF 17 (ballF 18 (bexPairF 20
         ((eqF 21 2 ⊓ relabelVars ![1, 3, 22, 8] sliceRelD) ⟹
           (memF 9 16 ⊔ (eqF 9 16 ⊓ relabelVars ![12, 13, 20] memOpairD)))))))))))))

lemma isDelta0_extendWOPairD : IsDelta0 extendWOPairD :=
  IsDelta0.or (IsDelta0.or
    (IsDelta0.and (IsDelta0.and (IsDelta0.memF 7 3) (IsDelta0.memF 8 3)) (IsDelta0.relabel _
      isDelta0_memOpairD))
    (IsDelta0.and (IsDelta0.memF 7 3) (IsDelta0.not (IsDelta0.memF 8 3))))
    (IsDelta0.and (IsDelta0.and (IsDelta0.not (IsDelta0.memF 7 3)) (IsDelta0.not (IsDelta0.memF 8
      3)))
      (IsDelta0.bex 0 (IsDelta0.bex 6 (IsDelta0.and (IsDelta0.relabel _ isDelta0_memOpairD)
        (isDelta0_bexPairF 10 (IsDelta0.bex 11 (isDelta0_bexPairF 13
          (IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.eqF 14 2) (IsDelta0.relabel _
            isDelta0_sliceRelD))
            (IsDelta0.ball 0 (IsDelta0.ball 6 (IsDelta0.imp (IsDelta0.relabel _ isDelta0_memOpairD)
              (isDelta0_bexPairF 17 (IsDelta0.ball 18 (isDelta0_bexPairF 20
                (IsDelta0.imp (IsDelta0.and (IsDelta0.eqF 21 2) (IsDelta0.relabel _
                  isDelta0_sliceRelD))
                  (IsDelta0.or (IsDelta0.or (IsDelta0.and (IsDelta0.eqF 16 9) (IsDelta0.eqF 22 15))
                    (IsDelta0.memF 9 16))
                    (IsDelta0.and (IsDelta0.eqF 9 16) (IsDelta0.relabel _
                      isDelta0_memOpairD)))))))))))
            (IsDelta0.ball 0 (IsDelta0.ball 6 (IsDelta0.imp (IsDelta0.relabel _ isDelta0_memOpairD)
              (isDelta0_bexPairF 17 (IsDelta0.ball 18 (isDelta0_bexPairF 20
                (IsDelta0.imp (IsDelta0.and (IsDelta0.eqF 21 2) (IsDelta0.relabel _
                  isDelta0_sliceRelD))
                  (IsDelta0.or (IsDelta0.memF 9 16)
                    (IsDelta0.and (IsDelta0.eqF 9 16) (IsDelta0.relabel _
                      isDelta0_memOpairD))))))))))))))))))

/-- `extendWOD`: vars `0=ω, 1=X, 2=R, 3=D, 4=sw, 5=Rsw, 6=W`:
`W = extendWOM X R` (given `D = defPowM X`, `sw = stageWOSeqM X R`, `Rsw = ranM sw`). -/
def extendWOD : ZFCLanguage.BoundedFormula Empty 7 :=
  -- Bind `z ∈ ω` (`7=z`) and `one ∈ ω` (`8=one`):
  bexF 0 (relabelVars ![7] emptyD ⊓ bexF 0 (relabelVars ![8] isOneD ⊓
    (ballF 6 (bexPairF 9 (memF 10 3 ⊓ memF 11 3)) ⊓
     ballF 3 (ballF 3 (relabelVars ![6, 9, 10] memOpairD ⇔
       relabelVars ![0, 7, 8, 1, 2, 4, 5, 9, 10] extendWOPairD)))))

lemma isDelta0_extendWOD : IsDelta0 extendWOD :=
  IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_emptyD)
    (IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_isOneD)
      (IsDelta0.and
        (IsDelta0.ball 6 (isDelta0_bexPairF 9 (IsDelta0.and (IsDelta0.memF 10 3) (IsDelta0.memF 11
          3))))
        (IsDelta0.ball 3 (IsDelta0.ball 3 (IsDelta0.iff (IsDelta0.relabel _ isDelta0_memOpairD)
          (IsDelta0.relabel _ isDelta0_extendWOPairD))))))))

/-- Bundled Δ₀ step-witness formula `stepWitD`:
vars `0=ω, 1=X, 2=R, 3=D, 4=W, 5=Aux`, where `Aux = (X0, (fs, (Rfs, (st, (Rst, (sw, Rsw))))))`!
Uniquely certifies `ω = ωₘ ∧ D = defPowM X ∧ W = extendWOM X R`! -/
def stepWitD : ZFCLanguage.BoundedFormula Empty 6 :=
  -- Unpack `Aux`:
  -- 6=X0, 7=a1, 8=fs, 9=a2, 10=Rfs, 11=a3, 12=st, 13=a4, 14=Rst, 15=a5, 16=sw, 17=Rsw
  bexPairF 5 (bexPairF 7 (bexPairF 9 (bexPairF 11 (bexPairF 13 (bexPairF 15
    (bexF 0 (relabelVars ![18] emptyD ⊓ relabelVars ![6, 18, 1] insertD) ⊓
     relabelVars ![0, 1, 8, 10] funsOmegaD ⊓
     ballF 10 (bexF 0 (relabelVars ![8, 19, 18] memOpairD)) ⊓
     relabelVars ![0, 1, 6, 8, 10, 12, 14] stageSeqD ⊓
     relabelVars ![0, 1, 14, 3] defPowD ⊓
     relabelVars ![0, 1, 6, 8, 10, 2, 16, 17] stageWOSeqD ⊓
     relabelVars ![0, 1, 2, 3, 16, 17, 4] extendWOD))))))

lemma isDelta0_stepWitD : IsDelta0 stepWitD :=
  isDelta0_bexPairF 5 (isDelta0_bexPairF 7 (isDelta0_bexPairF 9 (isDelta0_bexPairF 11
    (isDelta0_bexPairF 13 (isDelta0_bexPairF 15
      (IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.and (IsDelta0.and
        (IsDelta0.bex 0 (IsDelta0.and (IsDelta0.relabel _ isDelta0_emptyD) (IsDelta0.relabel _
          isDelta0_insertD)))
        (IsDelta0.relabel _ isDelta0_funsOmegaD))
        (IsDelta0.ball 10 (IsDelta0.bex 0 (IsDelta0.relabel _ isDelta0_memOpairD))))
        (IsDelta0.relabel _ isDelta0_stageSeqD))
        (IsDelta0.relabel _ isDelta0_defPowD))
        (IsDelta0.relabel _ isDelta0_stageWOSeqD))
        (IsDelta0.relabel _ isDelta0_extendWOD)))))))

/-! ### 2. Realization Proofs and `InL`-Closure -/

section WellOrderWitnessProps

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

lemma realize_atomCodeLtArgsD {X R t1 n1 i1 j1 a1 t2 n2 i2 j2 a2 : M}
    (ht1 : t1 ∈ₘ natToM M 3) (hn1 : n1 ∈ₘ omegaM M) (hi1 : i1 ∈ₘ omegaM M) (hj1 : j1 ∈ₘ omegaM M)
    (ha1 : a1 ∈ₘ insertM (emptyM M) X)
    (ht2 : t2 ∈ₘ natToM M 3) (hn2 : n2 ∈ₘ omegaM M) (hi2 : i2 ∈ₘ omegaM M) (hj2 : j2 ∈ₘ omegaM M)
    (ha2 : a2 ∈ₘ insertM (emptyM M) X) :
    atomCodeLtArgsD.Realize Empty.elim ![X, R, t1, n1, i1, j1, a1, t2, n2, i2, j2, a2] ↔
      opairM (opairM t1 (opairM n1 (opairM i1 (opairM j1 a1))))
        (opairM t2 (opairM n2 (opairM i2 (opairM j2 a2)))) ∈ₘ atomCodeWOM X R := by
  have h1 : opairM i1 (opairM j1 a1) ∈ₘ (omegaM M ×ₘ (omegaM M ×ₘ insertM (emptyM M) X)) :=
    opairM_mem_prodM.mpr ⟨hi1, opairM_mem_prodM.mpr ⟨hj1, ha1⟩⟩
  have h2 : opairM i2 (opairM j2 a2) ∈ₘ (omegaM M ×ₘ (omegaM M ×ₘ insertM (emptyM M) X)) :=
    opairM_mem_prodM.mpr ⟨hi2, opairM_mem_prodM.mpr ⟨hj2, ha2⟩⟩
  have h1' : opairM n1 (opairM i1 (opairM j1 a1)) ∈ₘ (omegaM M ×ₘ (omegaM M ×ₘ (omegaM M ×ₘ
    insertM (emptyM M) X))) :=
    opairM_mem_prodM.mpr ⟨hn1, h1⟩
  have h2' : opairM n2 (opairM i2 (opairM j2 a2)) ∈ₘ (omegaM M ×ₘ (omegaM M ×ₘ (omegaM M ×ₘ
    insertM (emptyM M) X))) :=
    opairM_mem_prodM.mpr ⟨hn2, h2⟩
  rw [atomCodeWOM, opairM_mem_lexWOM, opairM_mem_ordWOM, opairM_mem_lexWOM, opairM_mem_ordWOM,
      opairM_mem_lexWOM, opairM_mem_ordWOM, opairM_mem_lexWOM, opairM_mem_ordWOM]
  simp only [ht1, ht2, hn1, hn2, hi1, hi2, hj1, hj2, ha1, ha2, h1, h2, h1', h2',
    opairM_mem_prodM, true_and, mem_sepM, fstM_opairM, sndM_opairM]
  simp only [atomCodeLtArgsD, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_memF, realize_eqF, realize_relabelVars]
  have h1m : memOpairD.Realize Empty.elim (![X, R, t1, n1, i1, j1, a1, t2, n2, i2, j2, a2] ∘ ![1,
    6, 11]) ↔
      opairM a1 a2 ∈ₘ R := by
    have hv : (![X, R, t1, n1, i1, j1, a1, t2, n2, i2, j2, a2] ∘ ![1, 6, 11]) = ![R, a1, a2] := by
      funext k; fin_cases k <;> rfl
    rw [hv]; exact realize_memOpairD R a1 a2
  have h0e : emptyD.Realize Empty.elim (![X, R, t1, n1, i1, j1, a1, t2, n2, i2, j2, a2] ∘ ![6]) ↔
      a1 = emptyM M := by
    have hv : (![X, R, t1, n1, i1, j1, a1, t2, n2, i2, j2, a2] ∘ ![6]) = ![a1] := by
      funext k; fin_cases k; rfl
    rw [hv]; exact realize_emptyD a1
  rw [h1m, h0e]; tauto

lemma realize_stageWO0PairD {X R a b : M} (ha : a ∈ₘ stage0M X) (hb : b ∈ₘ stage0M X) :
    stageWO0PairD.Realize Empty.elim
      ![omegaM M, X, insertM (emptyM M) X, funsOmegaM X, ranM (funsOmegaM X), R, natToM M 3, a, b] ↔
      opairM a b ∈ₘ induceWOM (atomCodeSpace X) (atomCodeWOM X R) (DefFn2.fix_left
        defFn2_evalAtomCode X) := by
  rw [opairM_mem_induceWOM, and_iff_right (show a ∈ₘ imageM (atomCodeSpace X) _ from ha),
      and_iff_right (show b ∈ₘ imageM (atomCodeSpace X) _ from hb)]
  simp only [stageWO0PairD, realize_bexF, realize_ballF, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, realize_relabelVars]
  have hcode_mem : ∀ t n i j x : M, t ∈ₘ natToM M 3 → n ∈ₘ omegaM M → i ∈ₘ omegaM M →
    j ∈ₘ omegaM M →
      x ∈ₘ insertM (emptyM M) X →
      opairM t (opairM n (opairM i (opairM j x))) ∈ₘ atomCodeSpace X :=
    fun t n i j x ht hn hi hj hx =>
      opairM_mem_prodM.mpr ⟨ht, opairM_mem_prodM.mpr ⟨hn, opairM_mem_prodM.mpr ⟨hi,
        opairM_mem_prodM.mpr ⟨hj, hx⟩⟩⟩⟩
  have hcode_eq : ∀ t1 n1 i1 j1 a1 t2 n2 i2 j2 a2 : M,
      atomCodeEqArgsD.Realize Empty.elim ![t2, n2, i2, j2, a2, t1, n1, i1, j1, a1] ↔
      opairM t2 (opairM n2 (opairM i2 (opairM j2 a2))) = opairM t1 (opairM n1 (opairM i1
        (opairM j1 a1))) := by
    intro t1 n1 i1 j1 a1 t2 n2 i2 j2 a2
    simp only [atomCodeEqArgsD, BoundedFormula.realize_inf, realize_eqF]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      have h1' : t2 = t1 := h1; have h2' : n2 = n1 := h2; have h3' : i2 = i1 := h3
      have h4' : j2 = j1 := h4; have h5' : a2 = a1 := h5
      rw [h1', h2', h3', h4', h5']
    · intro h
      rcases opairM_inj h with ⟨rfl, h1⟩; rcases opairM_inj h1 with ⟨rfl, h2⟩
      rcases opairM_inj h2 with ⟨rfl, h3⟩; rcases opairM_inj h3 with ⟨rfl, rfl⟩
      exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  constructor
  · rintro ⟨t1, ht1, n1, hn1, i1, hi1, j1, hj1, a1, ha1, ⟨hev1, hmin⟩, hlt⟩
    refine ⟨opairM t1 (opairM n1 (opairM i1 (opairM j1 a1))),
      ⟨hcode_mem t1 n1 i1 j1 a1 ht1 hn1 hi1 hj1 ha1, ?_, ?_⟩, ?_⟩
    · exact ((realize_evalAtomArgsD hn1).mp (by
        convert hev1 using 1; funext k; fin_cases k <;> rfl)).symm
    · intro c' hc' hev'
      rcases mem_prodM.mp hc' with ⟨t2, ht2, c1, hc1, rfl⟩
      rcases mem_prodM.mp hc1 with ⟨n2, hn2, c2, hc2, rfl⟩
      rcases mem_prodM.mp hc2 with ⟨i2, hi2, c3, hc3, rfl⟩
      rcases mem_prodM.mp hc3 with ⟨j2, hj2, a2, ha2, rfl⟩
      have hres := hmin t2 ht2 n2 hn2 i2 hi2 j2 hj2 a2 ha2 (by
        convert (realize_evalAtomArgsD hn2).mpr hev'.symm using 1; funext k; fin_cases k <;> rfl)
      rcases hres with heq | hlt'
      · left; exact (hcode_eq t1 n1 i1 j1 a1 t2 n2 i2 j2 a2).mp (by
          convert heq using 1; funext k; fin_cases k <;> rfl)
      · right; exact (realize_atomCodeLtArgsD ht1 hn1 hi1 hj1 ha1 ht2 hn2 hi2 hj2 ha2).mp (by
          convert hlt' using 1; funext k; fin_cases k <;> rfl)
    · intro c2 hc2 hev2
      rcases mem_prodM.mp hc2 with ⟨t2, ht2, c1, hc1, rfl⟩
      rcases mem_prodM.mp hc1 with ⟨n2, hn2, c2', hc2', rfl⟩
      rcases mem_prodM.mp hc2' with ⟨i2, hi2, c3, hc3, rfl⟩
      rcases mem_prodM.mp hc3 with ⟨j2, hj2, a2, ha2, rfl⟩
      have hres := hlt t2 ht2 n2 hn2 i2 hi2 j2 hj2 a2 ha2 (by
        convert (realize_evalAtomArgsD hn2).mpr hev2.symm using 1; funext k; fin_cases k <;> rfl)
      exact (realize_atomCodeLtArgsD ht1 hn1 hi1 hj1 ha1 ht2 hn2 hi2 hj2 ha2).mp (by
        convert hres using 1; funext k; fin_cases k <;> rfl)
  · rintro ⟨c1, ⟨hc1, hev1, hmin⟩, hlt⟩
    rcases mem_prodM.mp hc1 with ⟨t1, ht1, c1', hc1', rfl⟩
    rcases mem_prodM.mp hc1' with ⟨n1, hn1, c2', hc2', rfl⟩
    rcases mem_prodM.mp hc2' with ⟨i1, hi1, c3', hc3', rfl⟩
    rcases mem_prodM.mp hc3' with ⟨j1, hj1, a1, ha1, rfl⟩
    refine ⟨t1, ht1, n1, hn1, i1, hi1, j1, hj1, a1, ha1, ⟨?_, ?_⟩, ?_⟩
    · convert (realize_evalAtomArgsD hn1).mpr hev1.symm using 1; funext k; fin_cases k <;> rfl
    · intro t2 ht2 n2 hn2 i2 hi2 j2 hj2 a2 ha2 hev2
      have hev2' : evalAtomCode X (opairM t2 (opairM n2 (opairM i2 (opairM j2 a2)))) = a :=
        ((realize_evalAtomArgsD hn2).mp (by
          convert hev2 using 1; funext k; fin_cases k <;> rfl)).symm
      rcases hmin _ (hcode_mem t2 n2 i2 j2 a2 ht2 hn2 hi2 hj2 ha2) hev2' with heq | hlt'
      · left; convert (hcode_eq t1 n1 i1 j1 a1 t2 n2 i2 j2 a2).mpr heq using 1
        funext k; fin_cases k <;> rfl
      · right; convert (realize_atomCodeLtArgsD ht1 hn1 hi1 hj1 ha1 ht2 hn2 hi2 hj2 ha2).mpr hlt'
        using 1
        funext k; fin_cases k <;> rfl
    · intro t2 ht2 n2 hn2 i2 hi2 j2 hj2 a2 ha2 hev2
      have hev2' : evalAtomCode X (opairM t2 (opairM n2 (opairM i2 (opairM j2 a2)))) = b :=
        ((realize_evalAtomArgsD hn2).mp (by
          convert hev2 using 1; funext k; fin_cases k <;> rfl)).symm
      have hlt' := hlt _ (hcode_mem t2 n2 i2 j2 a2 ht2 hn2 hi2 hj2 ha2) hev2'
      convert (realize_atomCodeLtArgsD ht1 hn1 hi1 hj1 ha1 ht2 hn2 hi2 hj2 ha2).mpr hlt' using 1
      funext k; fin_cases k <;> rfl

lemma realize_stageWO0D {X R P0 : M} :
    stageWO0D.Realize Empty.elim ![omegaM M, X, insertM (emptyM M) X, funsOmegaM X, ranM
      (funsOmegaM X), R, P0] ↔
      P0 = (stageWOSeqM X R ⬝ₘ emptyM M) := by
  have h0eq : (stageWOSeqM X R ⬝ₘ emptyM M) =
      opairM (stage0M X) (induceWOM (atomCodeSpace X) (atomCodeWOM X R) (DefFn2.fix_left
        defFn2_evalAtomCode X)) :=
    (Classical.choose_spec (stageWOSeqM_exists X R)).2.1
  rw [h0eq]
  simp only [stageWO0D, realize_bexPairF, realize_bexF, BoundedFormula.realize_inf, realize_ballF,
    BoundedFormula.realize_iff, realize_memF, realize_relabelVars]
  constructor
  · rintro ⟨S0, W0, rfl, three, _, ⟨⟨⟨h3, hS0d⟩, hWsub⟩, hWiff⟩⟩
    have h3eq : three = natToM M 3 := (realize_isThreeD three).mp (by
      convert h3 using 1
      funext k; fin_cases k; rfl)
    subst h3eq
    have hS0 : S0 = stage0M X := realize_stage0D.mp (by
      convert hS0d using 1; funext k; fin_cases k <;> rfl)
    subst hS0
    congr 1
    refine extM fun pr => ?_
    constructor
    · intro hpr
      rcases hWsub pr hpr with ⟨a, b, rfl, ha, hb⟩
      have hm : memOpairD.Realize Empty.elim ![W0, a, b] := (realize_memOpairD W0 a b).mpr hpr
      have hp := (hWiff a ha b hb).mp (by convert hm using 1; funext k; fin_cases k <;> rfl)
      exact (realize_stageWO0PairD ha hb).mp (by
        convert hp using 1; funext k; fin_cases k <;> rfl)
    · intro hpr
      rcases mem_prodM.mp (induceWOM_sub _ pr hpr) with ⟨a, ha, b, hb, rfl⟩
      have hp := (realize_stageWO0PairD ha hb).mpr hpr
      have hm := (hWiff a ha b hb).mpr (by
        convert hp using 1; funext k; fin_cases k <;> rfl)
      exact (realize_memOpairD W0 a b).mp (by convert hm using 1; funext k; fin_cases k <;> rfl)
  · rintro rfl
    refine ⟨stage0M X, induceWOM (atomCodeSpace X) (atomCodeWOM X R) (DefFn2.fix_left
      defFn2_evalAtomCode X), rfl,
      natToM M 3, natToM_mem_omegaM 3, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · convert (realize_isThreeD (natToM M 3)).mpr rfl using 1; funext k; fin_cases k; rfl
    · convert (realize_stage0D (X := X) (S0 := stage0M X)).mpr rfl using 1
      funext k; fin_cases k <;> rfl
    · intro pr hpr
      rcases mem_prodM.mp (induceWOM_sub _ pr hpr) with ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, b, rfl, ha, hb⟩
    · intro a ha b hb
      have h1 : memOpairD.Realize Empty.elim ![induceWOM (atomCodeSpace X) (atomCodeWOM X R)
        (DefFn2.fix_left defFn2_evalAtomCode X), a, b] ↔
          opairM a b ∈ₘ induceWOM (atomCodeSpace X) (atomCodeWOM X R) (DefFn2.fix_left
            defFn2_evalAtomCode X) :=
        realize_memOpairD _ a b
      have h2 := realize_stageWO0PairD (R := R) ha hb
      constructor <;> intro h
      · have h' := h2.mpr (h1.mp (by convert h using 1; funext k; fin_cases k <;> rfl))
        convert h' using 1; funext k; fin_cases k <;> rfl
      · have h' := h1.mpr (h2.mp (by
          convert h using 1; funext k; fin_cases k <;> rfl))
        convert h' using 1; funext k; fin_cases k <;> rfl

lemma realize_stageWOStepPairD {X S RS a b : M}
    (hS : ∀ p : M, p ∈ₘ S → ∃ n R : M, n ∈ₘ omegaM M ∧ p = opairM n R)
    (ha : a ∈ₘ stageStepM X S) (hb : b ∈ₘ stageStepM X S) :
    stageWOStepPairD.Realize Empty.elim
      ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X), S, RS, natToM M 4, a, b] ↔
      opairM a b ∈ₘ induceWOM (natToM M 4 ×ₘ (S ×ₘ S))
        (lexWOM (natToM M 4) (ordWOM (natToM M 4)) (S ×ₘ S) (lexWOM S RS S RS))
        (DefFn2.fix_left defFn2_evalStepCode X) := by
  rw [opairM_mem_induceWOM, and_iff_right (show a ∈ₘ imageM (natToM M 4 ×ₘ (S ×ₘ S)) _ from ha),
      and_iff_right (show b ∈ₘ imageM (natToM M 4 ×ₘ (S ×ₘ S)) _ from hb)]
  simp only [stageWOStepPairD, realize_bexF, realize_ballF, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, realize_eqF, realize_relabelVars]
  have hlt_iff : ∀ t1 p1 q1 t2 p2 q2 : M, t1 ∈ₘ natToM M 4 → p1 ∈ₘ S → q1 ∈ₘ S →
      t2 ∈ₘ natToM M 4 → p2 ∈ₘ S → q2 ∈ₘ S →
      (stepCodeLtArgsD.Realize Empty.elim ![RS, t1, p1, q1, t2, p2, q2] ↔
        opairM (opairM t1 (opairM p1 q1)) (opairM t2 (opairM p2 q2)) ∈ₘ
          lexWOM (natToM M 4) (ordWOM (natToM M 4)) (S ×ₘ S) (lexWOM S RS S RS)) := by
    intro t1 p1 q1 t2 p2 q2 ht1 hp1 hq1 ht2 hp2 hq2
    rw [opairM_mem_lexWOM, opairM_mem_ordWOM, opairM_mem_lexWOM]
    simp only [ht1, ht2, hp1, hq1, hp2, hq2, opairM_mem_prodM, true_and,
      stepCodeLtArgsD, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
      realize_memF, realize_eqF, realize_relabelVars]
    have hm1 : memOpairD.Realize Empty.elim (![RS, t1, p1, q1, t2, p2, q2] ∘ ![0, 2, 5]) ↔ opairM
      p1 p2 ∈ₘ RS := by
      have hv : (![RS, t1, p1, q1, t2, p2, q2] ∘ ![0, 2, 5]) = ![RS, p1, p2] := by
        funext k; fin_cases k <;> rfl
      rw [hv]; exact realize_memOpairD RS p1 p2
    have hm2 : memOpairD.Realize Empty.elim (![RS, t1, p1, q1, t2, p2, q2] ∘ ![0, 3, 6]) ↔ opairM
      q1 q2 ∈ₘ RS := by
      have hv : (![RS, t1, p1, q1, t2, p2, q2] ∘ ![0, 3, 6]) = ![RS, q1, q2] := by
        funext k; fin_cases k <;> rfl
      rw [hv]; exact realize_memOpairD RS q1 q2
    rw [hm1, hm2]; rfl
  have hS2 : ∀ q : M, q ∈ₘ S → ∃ m R2 : M, q = opairM m R2 := fun q hq => by
    rcases hS q hq with ⟨m, R2, _, rfl⟩; exact ⟨m, R2, rfl⟩
  constructor
  · rintro ⟨t1, ht1, p1, hp1, q1, hq1, ⟨hev1, hmin⟩, hlt⟩
    refine ⟨opairM t1 (opairM p1 q1),
      ⟨opairM_mem_prodM.mpr ⟨ht1, opairM_mem_prodM.mpr ⟨hp1, hq1⟩⟩, ?_, ?_⟩, ?_⟩
    · exact ((realize_evalStepArgsD (hS p1 hp1) (hS2 q1 hq1)).mp (by
        convert hev1 using 1; funext k; fin_cases k <;> rfl)).symm
    · intro c' hc' hev'
      rcases mem_prodM.mp hc' with ⟨t2, ht2, pq2, hpq2, rfl⟩
      rcases mem_prodM.mp hpq2 with ⟨p2, hp2, q2, hq2, rfl⟩
      have hres := hmin t2 ht2 p2 hp2 q2 hq2 (by
        convert (realize_evalStepArgsD (hS p2 hp2) (hS2 q2 hq2)).mpr hev'.symm using 1
        funext k; fin_cases k <;> rfl)
      rcases hres with ⟨⟨hteq, hpeq⟩, hqeq⟩ | hlt'
      · left
        have ht' : t2 = t1 := hteq; have hp' : p2 = p1 := hpeq; have hq' : q2 = q1 := hqeq
        rw [ht', hp', hq']
      · right; exact (hlt_iff t1 p1 q1 t2 p2 q2 ht1 hp1 hq1 ht2 hp2 hq2).mp (by
          convert hlt' using 1; funext k; fin_cases k <;> rfl)
    · intro c2 hc2 hev2
      rcases mem_prodM.mp hc2 with ⟨t2, ht2, pq2, hpq2, rfl⟩
      rcases mem_prodM.mp hpq2 with ⟨p2, hp2, q2, hq2, rfl⟩
      have hres := hlt t2 ht2 p2 hp2 q2 hq2 (by
        convert (realize_evalStepArgsD (hS p2 hp2) (hS2 q2 hq2)).mpr hev2.symm using 1
        funext k; fin_cases k <;> rfl)
      exact (hlt_iff t1 p1 q1 t2 p2 q2 ht1 hp1 hq1 ht2 hp2 hq2).mp (by
        convert hres using 1; funext k; fin_cases k <;> rfl)
  · rintro ⟨c1, ⟨hc1, hev1, hmin⟩, hlt⟩
    rcases mem_prodM.mp hc1 with ⟨t1, ht1, pq1, hpq1, rfl⟩
    rcases mem_prodM.mp hpq1 with ⟨p1, hp1, q1, hq1, rfl⟩
    refine ⟨t1, ht1, p1, hp1, q1, hq1, ⟨?_, ?_⟩, ?_⟩
    · convert (realize_evalStepArgsD (hS p1 hp1) (hS2 q1 hq1)).mpr hev1.symm using 1
      funext k; fin_cases k <;> rfl
    · intro t2 ht2 p2 hp2 q2 hq2 hev2
      have hev2' : evalStepCode X (opairM t2 (opairM p2 q2)) = a :=
        ((realize_evalStepArgsD (hS p2 hp2) (hS2 q2 hq2)).mp (by
          convert hev2 using 1; funext k; fin_cases k <;> rfl)).symm
      rcases hmin _ (opairM_mem_prodM.mpr ⟨ht2, opairM_mem_prodM.mpr ⟨hp2, hq2⟩⟩) hev2' with heq
        | hlt'
      · left
        rcases opairM_inj heq with ⟨ht', hpq'⟩
        rcases opairM_inj hpq' with ⟨hp', hq'⟩
        exact ⟨⟨ht', hp'⟩, hq'⟩
      · right; convert (hlt_iff t1 p1 q1 t2 p2 q2 ht1 hp1 hq1 ht2 hp2 hq2).mpr hlt' using 1
        funext k; fin_cases k <;> rfl
    · intro t2 ht2 p2 hp2 q2 hq2 hev2
      have hev2' : evalStepCode X (opairM t2 (opairM p2 q2)) = b :=
        ((realize_evalStepArgsD (hS p2 hp2) (hS2 q2 hq2)).mp (by
          convert hev2 using 1; funext k; fin_cases k <;> rfl)).symm
      have hlt' := hlt _ (opairM_mem_prodM.mpr ⟨ht2, opairM_mem_prodM.mpr ⟨hp2, hq2⟩⟩) hev2'
      convert (hlt_iff t1 p1 q1 t2 p2 q2 ht1 hp1 hq1 ht2 hp2 hq2).mpr hlt' using 1
      funext k; fin_cases k <;> rfl

lemma realize_stageWOStepD {X S RS P_new : M}
    (hS : ∀ p : M, p ∈ₘ S → ∃ n R : M, n ∈ₘ omegaM M ∧ p = opairM n R) :
    stageWOStepD.Realize Empty.elim ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X), opairM S RS,
      P_new] ↔
      P_new = stageWOStepM X (opairM S RS) := by
  simp only [stageWOStepD, realize_bexPairF, realize_bexF, BoundedFormula.realize_inf,
    realize_ballF, BoundedFormula.realize_iff, realize_memF, realize_relabelVars]
  have hst_eq : stageWOStepM X (opairM S RS) =
      opairM (stageStepM X S) (induceWOM (natToM M 4 ×ₘ (S ×ₘ S))
        (lexWOM (natToM M 4) (ordWOM (natToM M 4)) (S ×ₘ S) (lexWOM S RS S RS))
        (DefFn2.fix_left defFn2_evalStepCode X)) := by
    simp [stageWOStepM]
  rw [hst_eq]
  constructor
  · rintro ⟨S1, RS1, hop1, S', W', rfl, four, _, ⟨⟨⟨h4, hS'd⟩, hWsub⟩, hWiff⟩⟩
    rcases opairM_inj hop1 with ⟨rfl, rfl⟩
    have h4eq : four = natToM M 4 := (realize_isFourD four).mp (by
      convert h4 using 1
      funext k; fin_cases k; rfl)
    subst h4eq
    have hS' : S' = stageStepM X S := (realize_stageStepD hS).mp (by
      convert hS'd using 1; funext k; fin_cases k <;> rfl)
    subst hS'
    congr 1
    refine extM fun pr => ?_
    constructor
    · intro hpr
      rcases hWsub pr hpr with ⟨a, b, rfl, ha, hb⟩
      have hm : memOpairD.Realize Empty.elim ![W', a, b] := (realize_memOpairD W' a b).mpr hpr
      have hp := (hWiff a ha b hb).mp (by convert hm using 1; funext k; fin_cases k <;> rfl)
      exact (realize_stageWOStepPairD hS ha hb).mp (by
        convert hp using 1; funext k; fin_cases k <;> rfl)
    · intro hpr
      rcases mem_prodM.mp (induceWOM_sub _ pr hpr) with ⟨a, ha, b, hb, rfl⟩
      have hp := (realize_stageWOStepPairD hS ha hb).mpr hpr
      have hm := (hWiff a ha b hb).mpr (by
        convert hp using 1; funext k; fin_cases k <;> rfl)
      exact (realize_memOpairD W' a b).mp (by convert hm using 1; funext k; fin_cases k <;> rfl)
  · rintro rfl
    refine ⟨S, RS, rfl, stageStepM X S,
      induceWOM (natToM M 4 ×ₘ (S ×ₘ S))
        (lexWOM (natToM M 4) (ordWOM (natToM M 4)) (S ×ₘ S) (lexWOM S RS S RS))
        (DefFn2.fix_left defFn2_evalStepCode X), rfl,
      natToM M 4, natToM_mem_omegaM 4, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · convert (realize_isFourD (natToM M 4)).mpr rfl using 1; funext k; fin_cases k; rfl
    · convert (realize_stageStepD (X := X) (S' := stageStepM X S) hS).mpr rfl using 1
      funext k; fin_cases k <;> rfl
    · intro pr hpr
      rcases mem_prodM.mp (induceWOM_sub _ pr hpr) with ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, b, rfl, ha, hb⟩
    · intro a ha b hb
      have h1 : memOpairD.Realize Empty.elim ![induceWOM (natToM M 4 ×ₘ (S ×ₘ S))
          (lexWOM (natToM M 4) (ordWOM (natToM M 4)) (S ×ₘ S) (lexWOM S RS S RS))
          (DefFn2.fix_left defFn2_evalStepCode X), a, b] ↔
          opairM a b ∈ₘ induceWOM (natToM M 4 ×ₘ (S ×ₘ S))
            (lexWOM (natToM M 4) (ordWOM (natToM M 4)) (S ×ₘ S) (lexWOM S RS S RS))
            (DefFn2.fix_left defFn2_evalStepCode X) :=
        realize_memOpairD _ a b
      have h2 := realize_stageWOStepPairD (RS := RS) hS ha hb
      constructor <;> intro h
      · have h' := h2.mpr (h1.mp (by convert h using 1; funext k; fin_cases k <;> rfl))
        convert h' using 1; funext k; fin_cases k <;> rfl
      · have h' := h1.mpr (h2.mp (by
          convert h using 1; funext k; fin_cases k <;> rfl))
        convert h' using 1; funext k; fin_cases k <;> rfl

/-- Every `stageWOSeqM X R ⬝ₘ k` (`k ∈ ωₘ`) is an ordered pair `(stageSeqM X ⬝ₘ k, W_k)`. -/
lemma stageWOSeqM_eq_opair (X R : M) {k : M} (hk : k ∈ₘ omegaM M) :
    (stageWOSeqM X R ⬝ₘ k) = opairM (stageSeqM X ⬝ₘ k) (sndM (stageWOSeqM X R ⬝ₘ k)) := by
  have hspec := Classical.choose_spec (stageWOSeqM_exists X R)
  have hP : Def1 M (fun n => (stageWOSeqM X R ⬝ₘ n) = opairM (stageSeqM X ⬝ₘ n) (sndM (stageWOSeqM
    X R ⬝ₘ n))) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_appM (stageWOSeqM X R))
      (DefFn1.comp2 (DefFn2.fix_left defFn2_appM (stageSeqM X))
        (DefFn1.comp (DefFn2.fix_left defFn2_appM (stageWOSeqM X R)) defFn1_sndM) defFn2_opairM)
  refine omegaM_ind hP ?_ (fun n hn _ => ?_) k hk
  · rw [stageWOSeqM, hspec.2.1, stageSeqM_zero, sndM_opairM]
  · rw [stageWOSeqM, hspec.2.2 n hn, ← stageWOSeqM, stageWOStepM, sndM_opairM, stageWOSeqM_fst X R
    hn, stageSeqM_succ X hn]

lemma realize_stageWOSeqD {X R sw Rsw : M} :
    stageWOSeqD.Realize Empty.elim ![omegaM M, X, insertM (emptyM M) X, funsOmegaM X, ranM
      (funsOmegaM X), R, sw, Rsw] ↔
      sw = stageWOSeqM X R ∧ Rsw = ranM (stageWOSeqM X R) := by
  have hspec := Classical.choose_spec (stageWOSeqM_exists X R)
  have hsw_fn : IsFuncM (stageWOSeqM X R) (omegaM M) (ranM (stageWOSeqM X R)) := hspec.1
  simp only [stageWOSeqD, BoundedFormula.realize_inf, realize_relabelVars, realize_ballF,
    realize_bexF]
  constructor
  · rintro ⟨⟨⟨hfn, hran⟩, ⟨z, _, hz0, P0, _, hP0m, hP0d⟩⟩, hstep⟩
    have hswfn : IsFuncM sw (omegaM M) Rsw := (realize_isFuncD sw (omegaM M) Rsw).mp (by
      convert hfn using 1; funext i; fin_cases i <;> rfl)
    have hzeq : z = emptyM M := (realize_emptyD z).mp (by
      convert hz0 using 1
      funext i; fin_cases i; rfl)
    subst hzeq
    have hP0app : (sw ⬝ₘ emptyM M) = P0 := appM_eq_of_mem hswfn ((realize_memOpairD _ _ _).mp (by
      convert hP0m using 1; funext i; fin_cases i <;> rfl))
    have hP0eq : P0 = (stageWOSeqM X R ⬝ₘ emptyM M) := realize_stageWO0D.mp (by
      convert hP0d using 1; funext i; fin_cases i <;> rfl)
    have hag : ∀ k : M, k ∈ₘ omegaM M → (sw ⬝ₘ k) = (stageWOSeqM X R ⬝ₘ k) := by
      have hP : Def1 M (fun k => (sw ⬝ₘ k) = (stageWOSeqM X R ⬝ₘ k)) :=
        DefFn1.eq_fn (DefFn2.fix_left defFn2_appM sw) (DefFn2.fix_left defFn2_appM (stageWOSeqM X
          R))
      refine fun k hk => omegaM_ind hP ?_ (fun n hn ih => ?_) k hk
      · rw [hP0app, hP0eq]
      · rcases hstep n hn with ⟨sn, _, hsn, Pn, _, Psn, _, ⟨hPnm, hPsnm⟩, hssd⟩
        have hsneq : sn = succOrdM n := (realize_succOrdD sn n).mp (by
          convert hsn using 1; funext i; fin_cases i <;> rfl)
        subst hsneq
        have hPn : (sw ⬝ₘ n) = Pn := appM_eq_of_mem hswfn ((realize_memOpairD _ _ _).mp (by
          convert hPnm using 1; funext i; fin_cases i <;> rfl))
        have hPsn : (sw ⬝ₘ succOrdM n) = Psn := appM_eq_of_mem hswfn ((realize_memOpairD _ _ _).mp
          (by
          convert hPsnm using 1; funext i; fin_cases i <;> rfl))
        have hPn_eq : Pn = opairM (stageSeqM X ⬝ₘ n) (sndM (stageWOSeqM X R ⬝ₘ n)) :=
          (hPn.symm.trans ih).trans (stageWOSeqM_eq_opair X R hn)
        have hPsn_eq : Psn = stageWOStepM X (opairM (stageSeqM X ⬝ₘ n) (sndM (stageWOSeqM X R ⬝ₘ
          n))) :=
          (realize_stageWOStepD fun p hp => by
            rcases stageSeqM_elems X n hn p hp with ⟨m, Rm, hm, _, rfl⟩; exact ⟨m, Rm, hm,
              rfl⟩).mp (by
              rw [← hPn_eq]
              convert hssd using 1; funext i; fin_cases i <;> rfl)
        rw [hPsn, hPsn_eq, ← stageWOSeqM_eq_opair X R hn]
        exact (hspec.2.2 n hn).symm
    have hsweq : sw = stageWOSeqM X R := by
      refine extM fun p => ⟨fun hp => ?_, fun hp => ?_⟩
      · rcases mem_prodM.mp (hswfn.1 p hp) with ⟨k, hk, v, _, rfl⟩
        have hv : v = (stageWOSeqM X R ⬝ₘ k) := (appM_eq_of_mem hswfn hp).symm.trans (hag k hk)
        rw [hv]; exact opairM_appM_mem hsw_fn hk
      · rcases mem_prodM.mp (hsw_fn.1 p hp) with ⟨k, hk, v, _, rfl⟩
        have hv : v = (sw ⬝ₘ k) := (appM_eq_of_mem hsw_fn hp).symm.trans (hag k hk).symm
        rw [hv]; exact opairM_appM_mem hswfn hk
    subst hsweq
    refine ⟨rfl, extM fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · rcases hran y hy with ⟨k, _, hkm⟩
      exact mem_ranM.mpr ⟨k, (realize_memOpairD _ _ _).mp (by
        convert hkm using 1; funext i; fin_cases i <;> rfl)⟩
    · rcases mem_ranM.mp hy with ⟨k, hk⟩
      exact (opairM_mem_prodM.mp (hswfn.1 _ hk)).2
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · convert (realize_isFuncD _ _ _).mpr hsw_fn using 1; funext i; fin_cases i <;> rfl
    · intro y hy
      rcases mem_ranM.mp hy with ⟨k, hk⟩
      refine ⟨k, (opairM_mem_prodM.mp (hsw_fn.1 _ hk)).1, ?_⟩
      convert (realize_memOpairD _ _ _).mpr hk using 1; funext i; fin_cases i <;> rfl
    · have h0 := mem_omegaM_zero (M := M)
      refine ⟨emptyM M, h0, by
        convert (realize_emptyD (emptyM M)).mpr rfl using 1
        funext i; fin_cases i; rfl,
        stageWOSeqM X R ⬝ₘ emptyM M, appM_mem hsw_fn h0, ?_, ?_⟩
      · convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hsw_fn h0) using 1
        funext i; fin_cases i <;> rfl
      · convert (realize_stageWO0D (X := X) (R := R) (P0 := stageWOSeqM X R ⬝ₘ emptyM M)).mpr
          rfl using 1
        funext i; fin_cases i <;> rfl
    · intro k hk
      have hsk := mem_omegaM_succ hk
      refine ⟨succOrdM k, hsk, by
        convert (realize_succOrdD (succOrdM k) k).mpr rfl using 1
        funext i; fin_cases i <;> rfl,
        stageWOSeqM X R ⬝ₘ k, appM_mem hsw_fn hk, stageWOSeqM X R ⬝ₘ succOrdM k, appM_mem hsw_fn
          hsk,
        ⟨?_, ?_⟩, ?_⟩
      · convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hsw_fn hk) using 1
        funext i; fin_cases i <;> rfl
      · convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hsw_fn hsk) using 1
        funext i; fin_cases i <;> rfl
      · have heq := stageWOSeqM_eq_opair X R hk
        have hstep_eq : (stageWOSeqM X R ⬝ₘ succOrdM k) = stageWOStepM X (opairM (stageSeqM X ⬝ₘ
          k) (sndM (stageWOSeqM X R ⬝ₘ k))) := by
          rw [← heq]; exact hspec.2.2 k hk
        have hreal := (realize_stageWOStepD fun p hp => by
          rcases stageSeqM_elems X k hk p hp with ⟨m, Rm, hm, _, rfl⟩; exact ⟨m, Rm, hm,
            rfl⟩).mpr hstep_eq
        rw [← heq] at hreal
        convert hreal using 1; funext i; fin_cases i <;> rfl

lemma realize_extendWOPairD {X R a b : M} (ha : a ∈ₘ defPowM X) (hb : b ∈ₘ defPowM X) :
    extendWOPairD.Realize Empty.elim
      ![omegaM M, emptyM M, natToM M 1, X, R, stageWOSeqM X R, ranM (stageWOSeqM X R), a, b] ↔
      opairM a b ∈ₘ extendWOM X R := by
  have hsw_fn : IsFuncM (stageWOSeqM X R) (omegaM M) (ranM (stageWOSeqM X R)) :=
    (Classical.choose_spec (stageWOSeqM_exists X R)).1
  rw [extendWOM, mem_sepM, opairM_mem_prodM, fstM_opairM, sndM_opairM, and_iff_right ⟨ha, hb⟩]
  simp only [extendWOPairD, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_memF, realize_bexF, realize_bexPairF, realize_ballF,
    BoundedFormula.realize_imp, realize_eqF, realize_relabelVars]
  have hRmem : memOpairD.Realize Empty.elim
      (![omegaM M, emptyM M, natToM M 1, X, R, stageWOSeqM X R, ranM (stageWOSeqM X R), a,
        b] ∘ ![4, 7, 8]) ↔
      opairM a b ∈ₘ R := by
    have hv : (![omegaM M, emptyM M, natToM M 1, X, R, stageWOSeqM X R, ranM (stageWOSeqM X R), a,
      b] ∘ ![4, 7, 8]) = ![R, a, b] := by
      funext k; fin_cases k <;> rfl
    rw [hv]; exact realize_memOpairD R a b
  rw [hRmem, or_assoc]
  refine or_congr (by simp only [and_assoc]; rfl) (or_congr Iff.rfl ?_)
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  -- Equivalence of the third clause (`∃ k r` with `opairM (natToM M 1) r ∈ₘ stageSeqM X ⬝ₘ k` and
  -- `sliceRelM X r = a`):
  have hcode_iff : ∀ k P Sk Wk : M, k ∈ₘ omegaM M →
      ((P ∈ₘ ranM (stageWOSeqM X R) ∧ opairM k P ∈ₘ stageWOSeqM X R ∧ P = opairM Sk Wk) ↔
       (P = (stageWOSeqM X R ⬝ₘ k) ∧ Sk = (stageSeqM X ⬝ₘ k) ∧ Wk = sndM (stageWOSeqM X R ⬝ₘ k)))
         := by
    intro k P Sk Wk hk; constructor
    · rintro ⟨_, hkp, hPeq⟩
      have hP : P = (stageWOSeqM X R ⬝ₘ k) := (appM_eq_of_mem hsw_fn hkp).symm
      have heq := (hP.symm.trans hPeq).symm.trans (stageWOSeqM_eq_opair X R hk)
      rcases opairM_inj heq with ⟨rfl, rfl⟩
      exact ⟨hP, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨appM_mem hsw_fn hk, opairM_appM_mem hsw_fn hk, stageWOSeqM_eq_opair X R hk⟩
  constructor
  · rintro ⟨k, hk, P, hPR, hkp, Sk, Wk, hPeq, u, huSk, n, r, rfl, ⟨⟨hn1, hsl⟩, hmin⟩, hlt⟩
    have hn1' : n = natToM M 1 := hn1
    subst hn1'
    have hkp' : opairM k P ∈ₘ stageWOSeqM X R := (realize_memOpairD _ _ _).mp (by
      convert hkp using 1; funext i; fin_cases i <;> rfl)
    rcases (hcode_iff k P Sk Wk hk).mp ⟨hPR, hkp', hPeq⟩ with ⟨rfl, rfl, rfl⟩
    have hsla : a = sliceRelM X r := realize_sliceRelD.mp (by
      convert hsl using 1; funext i; fin_cases i <;> rfl)
    refine ⟨opairM k r, ⟨⟨by simp, by simpa using hk, by simpa using huSk, by simpa
      using hsla.symm⟩, ?_⟩, ?_⟩
    · intro c' ⟨hc'eq, hk', hu', hsl'⟩
      have hk'_om : fstM c' ∈ₘ omegaM M := hk'
      have hmin1 := hmin (fstM c') hk'_om (stageWOSeqM X R ⬝ₘ fstM c') (appM_mem hsw_fn hk'_om) (by
        convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hsw_fn hk'_om) using 1
        funext i; fin_cases i <;> rfl)
      rcases hmin1 with ⟨Sk', Wk', hP'eq, hball⟩
      rcases opairM_inj ((stageWOSeqM_eq_opair X R hk'_om).symm.trans hP'eq) with ⟨rfl, rfl⟩
      rcases hball (opairM (natToM M 1) (sndM c')) hu' with ⟨n', r', hu'eq, himp⟩
      rcases opairM_inj hu'eq with ⟨rfl, rfl⟩
      have hres := himp ⟨rfl, by
        convert realize_sliceRelD.mpr hsl'.symm using 1
        funext i; fin_cases i <;> rfl⟩
      rcases hres with (⟨hk1, hr1⟩ | hklt) | ⟨hkeq, hwo⟩
      · left
        have hk1' : fstM c' = k := hk1; have hr1' : sndM c' = r := hr1
        rw [hc'eq, hk1', hr1']
      · right; left
        have hklt' : k ∈ₘ fstM c' := hklt
        simpa only [fstM_opairM] using hklt'
      · right; right
        have hkeq' : k = fstM c' := hkeq
        refine ⟨by simpa only [fstM_opairM] using hkeq', ?_⟩
        have hwo' : opairM (opairM (natToM M 1) r) (opairM (natToM M 1) (sndM c')) ∈ₘ sndM
          (stageWOSeqM X R ⬝ₘ k) :=
          (realize_memOpairD _ _ _).mp (by convert hwo using 1; funext i; fin_cases i <;> rfl)
        simpa only [fstM_opairM, sndM_opairM] using hwo'
    · intro d ⟨hdeq, hkd, hud, hsld⟩
      have hkd_om : fstM d ∈ₘ omegaM M := hkd
      have hlt1 := hlt (fstM d) hkd_om (stageWOSeqM X R ⬝ₘ fstM d) (appM_mem hsw_fn hkd_om) (by
        convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hsw_fn hkd_om) using 1
        funext i; fin_cases i <;> rfl)
      rcases hlt1 with ⟨Sk', Wk', hP'eq, hball⟩
      rcases opairM_inj ((stageWOSeqM_eq_opair X R hkd_om).symm.trans hP'eq) with ⟨rfl, rfl⟩
      rcases hball (opairM (natToM M 1) (sndM d)) hud with ⟨n', r', hu'eq, himp⟩
      rcases opairM_inj hu'eq with ⟨rfl, rfl⟩
      have hres := himp ⟨rfl, by
        convert realize_sliceRelD.mpr hsld.symm using 1
        funext i; fin_cases i <;> rfl⟩
      rcases hres with hklt | ⟨hkeq, hwo⟩
      · left
        have hklt' : k ∈ₘ fstM d := hklt
        simpa only [fstM_opairM] using hklt'
      · right
        have hkeq' : k = fstM d := hkeq
        refine ⟨by simpa only [fstM_opairM] using hkeq', ?_⟩
        have hwo' : opairM (opairM (natToM M 1) r) (opairM (natToM M 1) (sndM d)) ∈ₘ sndM
          (stageWOSeqM X R ⬝ₘ k) :=
          (realize_memOpairD _ _ _).mp (by convert hwo using 1; funext i; fin_cases i <;> rfl)
        simpa only [fstM_opairM, sndM_opairM] using hwo'
  · rintro ⟨c, ⟨⟨hceq, hk, hu, hsla⟩, hmin⟩, hlt⟩
    set k := fstM c; set r := sndM c
    refine ⟨k, hk, stageWOSeqM X R ⬝ₘ k, appM_mem hsw_fn hk,
      by
        convert (realize_memOpairD _ _ _).mpr (opairM_appM_mem hsw_fn hk) using 1
        funext i; fin_cases i <;> rfl,
      stageSeqM X ⬝ₘ k, sndM (stageWOSeqM X R ⬝ₘ k), stageWOSeqM_eq_opair X R hk,
      opairM (natToM M 1) r, hu, natToM M 1, r, rfl,
      ⟨⟨rfl, by
        convert realize_sliceRelD.mpr hsla.symm using 1
        funext i; fin_cases i <;> rfl⟩, ?_⟩, ?_⟩
    · intro k' hk' P' hP'R hkp'
      have hkp'' : opairM k' P' ∈ₘ stageWOSeqM X R := (realize_memOpairD _ _ _).mp (by
        convert hkp' using 1; funext i; fin_cases i <;> rfl)
      have hP'eq : P' = (stageWOSeqM X R ⬝ₘ k') := (appM_eq_of_mem hsw_fn hkp'').symm
      refine ⟨stageSeqM X ⬝ₘ k', sndM (stageWOSeqM X R ⬝ₘ k'), hP'eq.trans (stageWOSeqM_eq_opair X
        R hk'), fun u' hu' => ?_⟩
      rcases stageSeqM_elems X k' hk' u' hu' with ⟨n', r', _, _, rfl⟩
      refine ⟨n', r', rfl, fun ⟨hn'1, hsl'⟩ => ?_⟩
      have hn'1' : n' = natToM M 1 := hn'1
      subst hn'1'
      have hsl'a : a = sliceRelM X r' := realize_sliceRelD.mp (by
        convert hsl' using 1; funext i; fin_cases i <;> rfl)
      rcases hmin (opairM k' r') ⟨by simp, by simpa using hk', by simpa using hu', by simpa
        using hsl'a.symm⟩ with heq | hlt'
      · left; left
        have heq' : opairM k' r' = opairM k r := heq.trans hceq
        rcases opairM_inj heq' with ⟨hk1, hr1⟩
        exact ⟨hk1, hr1⟩
      · rcases hlt' with hklt | ⟨hkeq, hwo⟩
        · left; right; exact by change k ∈ₘ k'; simpa only [fstM_opairM] using hklt
        · right
          refine ⟨by change k = k'; simpa only [fstM_opairM] using hkeq, ?_⟩
          have hwo' : opairM (opairM (natToM M 1) r) (opairM (natToM M 1) r') ∈ₘ sndM (stageWOSeqM
            X R ⬝ₘ k) := by
            simpa only [fstM_opairM, sndM_opairM] using hwo
          convert (realize_memOpairD _ _ _).mpr hwo' using 1; funext i; fin_cases i <;> rfl
    · intro k' hk' P' hP'R hkp'
      have hkp'' : opairM k' P' ∈ₘ stageWOSeqM X R := (realize_memOpairD _ _ _).mp (by
        convert hkp' using 1; funext i; fin_cases i <;> rfl)
      have hP'eq : P' = (stageWOSeqM X R ⬝ₘ k') := (appM_eq_of_mem hsw_fn hkp'').symm
      refine ⟨stageSeqM X ⬝ₘ k', sndM (stageWOSeqM X R ⬝ₘ k'), hP'eq.trans (stageWOSeqM_eq_opair X
        R hk'), fun u' hu' => ?_⟩
      rcases stageSeqM_elems X k' hk' u' hu' with ⟨n', r', _, _, rfl⟩
      refine ⟨n', r', rfl, fun ⟨hn'1, hsl'⟩ => ?_⟩
      have hn'1' : n' = natToM M 1 := hn'1
      subst hn'1'
      have hsl'b : b = sliceRelM X r' := realize_sliceRelD.mp (by
        convert hsl' using 1; funext i; fin_cases i <;> rfl)
      rcases hlt (opairM k' r') ⟨by simp, by simpa using hk', by simpa using hu', by simpa
        using hsl'b.symm⟩ with hklt | ⟨hkeq, hwo⟩
      · left; exact by change k ∈ₘ k'; simpa only [fstM_opairM] using hklt
      · right
        refine ⟨by change k = k'; simpa only [fstM_opairM] using hkeq, ?_⟩
        have hwo' : opairM (opairM (natToM M 1) r) (opairM (natToM M 1) r') ∈ₘ sndM (stageWOSeqM X
          R ⬝ₘ k) := by
          simpa only [fstM_opairM, sndM_opairM] using hwo
        convert (realize_memOpairD _ _ _).mpr hwo' using 1; funext i; fin_cases i <;> rfl

lemma realize_extendWOD {X R W : M} :
    extendWOD.Realize Empty.elim ![omegaM M, X, R, defPowM X, stageWOSeqM X R, ranM (stageWOSeqM X
      R), W] ↔
      W = extendWOM X R := by
  simp only [extendWOD, realize_bexF, BoundedFormula.realize_inf, realize_ballF, realize_bexPairF,
    BoundedFormula.realize_iff, realize_memF, realize_relabelVars]
  constructor
  · rintro ⟨z, _, hz0, one, _, h1, hsub, hiff⟩
    have hzeq : z = emptyM M := (realize_emptyD z).mp (by
      convert hz0 using 1
      funext k; fin_cases k; rfl)
    have h1eq : one = natToM M 1 := (realize_isOneD one).mp (by
      convert h1 using 1
      funext k; fin_cases k; rfl)
    subst hzeq; subst h1eq
    refine extM fun pr => ?_
    constructor
    · intro hpr
      rcases hsub pr hpr with ⟨a, b, rfl, ha, hb⟩
      have hm := (realize_memOpairD W a b).mpr hpr
      have hp := (hiff a ha b hb).mp (by convert hm using 1; funext k; fin_cases k <;> rfl)
      exact (realize_extendWOPairD ha hb).mp (by
        convert hp using 1; funext k; fin_cases k <;> rfl)
    · intro hpr
      have hpr_prod : pr ∈ₘ (defPowM X ×ₘ defPowM X) := by
        rw [extendWOM, mem_sepM] at hpr; exact hpr.1
      rcases mem_prodM.mp hpr_prod with ⟨a, ha, b, hb, rfl⟩
      have hp := (realize_extendWOPairD ha hb).mpr hpr
      have hm := (hiff a ha b hb).mpr (by
        convert hp using 1; funext k; fin_cases k <;> rfl)
      exact (realize_memOpairD W a b).mp (by convert hm using 1; funext k; fin_cases k <;> rfl)
  · rintro rfl
    refine ⟨emptyM M, mem_omegaM_zero, ?_, natToM M 1, natToM_mem_omegaM 1, ?_, ?_, ?_⟩
    · convert (realize_emptyD (emptyM M)).mpr rfl using 1; funext k; fin_cases k; rfl
    · convert (realize_isOneD (natToM M 1)).mpr rfl using 1; funext k; fin_cases k; rfl
    · intro pr hpr
      have hpr1 : pr ∈ₘ (defPowM X ×ₘ defPowM X) := by
        change pr ∈ₘ extendWOM X R at hpr
        rw [extendWOM, mem_sepM] at hpr; exact hpr.1
      rcases mem_prodM.mp hpr1 with ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, b, rfl, ha, hb⟩
    · intro a ha b hb
      have h1 := realize_memOpairD (extendWOM X R) a b
      have h2 := realize_extendWOPairD (R := R) ha hb
      constructor <;> intro h
      · have h' := h2.mpr (h1.mp (by convert h using 1; funext k; fin_cases k <;> rfl))
        convert h' using 1; funext k; fin_cases k <;> rfl
      · have h' := h1.mpr (h2.mp (by
          convert h using 1; funext k; fin_cases k <;> rfl))
        convert h' using 1; funext k; fin_cases k <;> rfl

/-- Canonical step-witness bundle `stepAuxM X R` for `(defPowM X, extendWOM X R)`. -/
noncomputable def stepAuxM (X R : M) : M :=
  opairM (insertM (emptyM M) X)
    (opairM (funsOmegaM X) (opairM (ranM (funsOmegaM X))
      (opairM (stageSeqM X) (opairM (ranM (stageSeqM X))
        (opairM (stageWOSeqM X R) (ranM (stageWOSeqM X R)))))))

/-- `stepWitD` uniquely certifies `ω = omegaM M ∧ D = defPowM X ∧ W = extendWOM X R`! -/
lemma stepWitD_unique {ω X R D W Aux : M}
    (h : stepWitD.Realize Empty.elim ![ω, X, R, D, W, Aux]) :
    ω = omegaM M ∧ D = defPowM X ∧ W = extendWOM X R := by
  simp only [stepWitD, realize_bexPairF, realize_bexF, realize_ballF, BoundedFormula.realize_inf,
    realize_relabelVars] at h
  rcases h with ⟨X0, a1, _, fs, a2, _, Rfs, a3, _, st, a4, _, Rst, a5, _, sw, Rsw, _,
    ⟨⟨⟨⟨⟨⟨⟨z, _, hz0, hX0ins⟩, hfs⟩, hRfs⟩, hst⟩, hdp⟩, hsw⟩, hex⟩⟩
  obtain ⟨hω, hfsfn, hfsapp⟩ := funsOmegaD_unique (by
    convert hfs using 1; funext k; fin_cases k <;> rfl)
  subst hω
  have hzeq : z = emptyM M := (realize_emptyD z).mp (by
    convert hz0 using 1
    funext k; fin_cases k; rfl)
  subst hzeq
  have hX0eq : X0 = insertM (emptyM M) X := (realize_insertD X0 (emptyM M) X).mp (by
    convert hX0ins using 1; funext k; fin_cases k <;> rfl)
  subst hX0eq
  have hfseq : fs = funsOmegaM X := by
    have hfn2 := funsOmegaM_isFunc X
    refine extM fun pr => ⟨fun hpr => ?_, fun hpr => ?_⟩
    · rcases mem_prodM.mp (hfsfn.1 pr hpr) with ⟨n, hn, v, _, rfl⟩
      have hv : v = (funsOmegaM X ⬝ₘ n) := ((appM_eq_of_mem hfsfn hpr).symm.trans
        (hfsapp n hn)).trans (funsOmegaM_app X hn).symm
      rw [hv]; exact opairM_appM_mem hfn2 hn
    · rcases mem_prodM.mp (hfn2.1 pr hpr) with ⟨n, hn, v, _, rfl⟩
      have hv : v = (fs ⬝ₘ n) := ((appM_eq_of_mem hfn2 hpr).symm.trans (funsOmegaM_app X
        hn)).trans (hfsapp n hn).symm
      rw [hv]; exact opairM_appM_mem hfsfn hn
  subst hfseq
  have hRfseq : Rfs = ranM (funsOmegaM X) := extM fun y => ⟨fun hy => by
    rcases hRfs y hy with ⟨k, _, hkm⟩
    exact mem_ranM.mpr ⟨k, (realize_memOpairD _ _ _).mp (by
      convert hkm using 1; funext i; fin_cases i <;> rfl)⟩,
    fun hy => by rcases mem_ranM.mp hy with ⟨k, hk⟩; exact (opairM_mem_prodM.mp (hfsfn.1 _ hk)).2⟩
  subst hRfseq
  obtain ⟨hsteq, hRsteq⟩ := (realize_stageSeqD (X := X) (st := st) (Rst := Rst)).mp (by
    convert hst using 1; funext i; fin_cases i <;> rfl)
  subst hsteq; subst hRsteq
  have hDeq : D = defPowM X := realize_defPowD.mp (by
    convert hdp using 1; funext i; fin_cases i <;> rfl)
  subst hDeq
  obtain ⟨hsweq, hRsweq⟩ := (realize_stageWOSeqD (X := X) (R := R) (sw := sw) (Rsw := Rsw)).mp (by
    convert hsw using 1; funext i; fin_cases i <;> rfl)
  subst hsweq; subst hRsweq
  have hWeq : W = extendWOM X R := realize_extendWOD.mp (by
    convert hex using 1; funext i; fin_cases i <;> rfl)
  exact ⟨rfl, rfl, hWeq⟩

lemma stepWitD_realize (X R : M) :
    stepWitD.Realize Empty.elim ![omegaM M, X, R, defPowM X, extendWOM X R, stepAuxM X R] := by
  simp only [stepWitD, stepAuxM, realize_bexPairF, realize_bexF, realize_ballF,
    BoundedFormula.realize_inf, realize_relabelVars]
  refine ⟨insertM (emptyM M) X, _, rfl, funsOmegaM X, _, rfl, ranM (funsOmegaM X), _, rfl,
    stageSeqM X, _, rfl, ranM (stageSeqM X), _, rfl, stageWOSeqM X R, ranM (stageWOSeqM X R), rfl,
    ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · refine ⟨emptyM M, mem_omegaM_zero,
      by convert (realize_emptyD (emptyM M)).mpr rfl using 1; funext i; fin_cases i; rfl,
      by
        convert (realize_insertD (insertM (emptyM M) X) (emptyM M) X).mpr rfl using 1
        funext i; fin_cases i <;> rfl⟩
  · convert funsOmegaM_realize X using 1; funext i; fin_cases i <;> rfl
  · intro y hy
    rcases mem_ranM.mp hy with ⟨k, hk⟩
    refine ⟨k, (opairM_mem_prodM.mp ((funsOmegaM_isFunc X).1 _ hk)).1, ?_⟩
    convert (realize_memOpairD _ _ _).mpr hk using 1; funext i; fin_cases i <;> rfl
  · convert (realize_stageSeqD (X := X) (st := stageSeqM X) (Rst := ranM (stageSeqM X))).mpr
      ⟨rfl, rfl⟩ using 1
    funext i; fin_cases i <;> rfl
  · convert (realize_defPowD (X := X) (D := defPowM X)).mpr rfl using 1
    funext i; fin_cases i <;> rfl
  · convert (realize_stageWOSeqD (X := X) (R := R) (sw := stageWOSeqM X R)
      (Rsw := ranM (stageWOSeqM X R))).mpr ⟨rfl, rfl⟩ using 1
    funext i; fin_cases i <;> rfl
  · convert (realize_extendWOD (X := X) (R := R) (W := extendWOM X R)).mpr rfl using 1
    funext i; fin_cases i <;> rfl

/-- `InL` is closed under `stageWOSeqM` and `ranM (stageWOSeqM X R)`! -/
lemma InL_stageWOSeqM {X R : M} (hX : InL X) (hR : InL R) :
    InL (stageWOSeqM X R) ∧ InL (ranM (stageWOSeqM X R)) := by
  have hω : InL (omegaM M) := InL_of_ord omegaM_isOrdinal
  have hX0 : InL (insertM (emptyM M) X) := InL_insert InL_empty hX
  rcases InL_funsOmegaM hX with ⟨hfsL, hRfsL⟩
  rcases InL_stageSeqM hX with ⟨hstL, hRstL⟩
  have hspec := Classical.choose_spec (stageWOSeqM_exists X R)
  have hst_val_InL : ∀ k : M, k ∈ₘ omegaM M → InL (stageSeqM X ⬝ₘ k) := fun k hk =>
    InL_trans hRstL (appM_mem (stageSeqM_isFunc X) hk)
  -- Base `P0 = stageWOSeqM X R ⬝ₘ ∅ₘ ∈ InL`:
  have hP0_L : InL (stageWOSeqM X R ⬝ₘ emptyM M) := by
    have hS0L : InL (stage0M X) := by rw [← stageSeqM_zero X]; exact hst_val_InL _ mem_omegaM_zero
    have h3L : InL (natToM M 3) := InL_of_ord (isOrdinalM_mem omegaM_isOrdinal (natToM_mem_omegaM
      3))
    let φ : ZFCLanguage.BoundedFormula Empty 8 :=
      bexPairF 7 (relabelVars ![0, 1, 2, 3, 4, 5, 6, 8, 9] stageWO0PairD)
    have hφ : IsDelta0 φ := isDelta0_bexPairF 7 (IsDelta0.relabel _ isDelta0_stageWO0PairD)
    rcases InL_sep_delta0 (n := 7) hφ (InL_prod hS0L hS0L)
      ![omegaM M, X, insertM (emptyM M) X, funsOmegaM X, ranM (funsOmegaM X), R, natToM M 3]
      (fun i => by match i with
        | ⟨0, _⟩ => exact hω | ⟨1, _⟩ => exact hX | ⟨2, _⟩ => exact hX0
        | ⟨3, _⟩ => exact hfsL | ⟨4, _⟩ => exact hRfsL | ⟨5, _⟩ => exact hR | ⟨6, _⟩ => exact h3L)
      with ⟨W0, hW0L, hW0spec⟩
    have hW0eq : W0 = induceWOM (atomCodeSpace X) (atomCodeWOM X R) (DefFn2.fix_left
      defFn2_evalAtomCode X) :=
      extM fun pr => by
        rw [hW0spec]
        constructor
        · rintro ⟨hprod, hreal⟩
          rcases mem_prodM.mp hprod with ⟨a, ha, b, hb, rfl⟩
          simp only [φ, realize_bexPairF, realize_relabelVars] at hreal
          rcases hreal with ⟨a', b', hop, hp⟩
          rcases opairM_inj hop with ⟨rfl, rfl⟩
          exact (realize_stageWO0PairD ha hb).mp (by
            convert hp using 1; funext i; fin_cases i <;> rfl)
        · intro hpr
          have hprod := induceWOM_sub _ pr hpr
          rcases mem_prodM.mp hprod with ⟨a, ha, b, hb, rfl⟩
          refine ⟨hprod, ?_⟩
          simp only [φ, realize_bexPairF, realize_relabelVars]
          refine ⟨a, b, rfl, ?_⟩
          convert (realize_stageWO0PairD ha hb).mpr hpr using 1; funext i; fin_cases i <;> rfl
    rw [stageWOSeqM, hspec.2.1]; exact InL_opair hS0L (hW0eq ▸ hW0L)
  -- Prove `∀ k ∈ ωₘ, InL (stageWOSeqM X R ⬝ₘ k)` by `omegaM_ind`:
  have hval_InL : ∀ k : M, k ∈ₘ omegaM M → InL (stageWOSeqM X R ⬝ₘ k) := by
    have hP : Def1 M (fun k => InL (stageWOSeqM X R ⬝ₘ k)) :=
      Def1.comp_fn (DefFn2.fix_left defFn2_appM (stageWOSeqM X R)) def1_InL
    refine fun k hk => omegaM_ind hP hP0_L (fun n hn ih => ?_) k hk
    set Sn := stageSeqM X ⬝ₘ n
    set Wn := sndM (stageWOSeqM X R ⬝ₘ n)
    have hSnL : InL Sn := hst_val_InL n hn
    have hPnEq : (stageWOSeqM X R ⬝ₘ n) = opairM Sn Wn := stageWOSeqM_eq_opair X R hn
    have hWnL : InL Wn := InL_trans (InL_trans (hPnEq ▸ ih) (mem_pairM.mpr (Or.inr rfl)))
      (mem_pairM.mpr (Or.inr rfl))
    have hS'L : InL (stageStepM X Sn) := by
      rw [← stageSeqM_succ X hn]
      exact hst_val_InL _ (mem_omegaM_succ hn)
    have h4L : InL (natToM M 4) := InL_of_ord (isOrdinalM_mem omegaM_isOrdinal (natToM_mem_omegaM
      4))
    let φ : ZFCLanguage.BoundedFormula Empty 8 :=
      bexPairF 7 (relabelVars ![0, 1, 2, 3, 4, 5, 6, 8, 9] stageWOStepPairD)
    have hφ : IsDelta0 φ := isDelta0_bexPairF 7 (IsDelta0.relabel _ isDelta0_stageWOStepPairD)
    rcases InL_sep_delta0 (n := 7) hφ (InL_prod hS'L hS'L)
      ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X), Sn, Wn, natToM M 4]
      (fun i => by match i with
        | ⟨0, _⟩ => exact hω | ⟨1, _⟩ => exact hX | ⟨2, _⟩ => exact hfsL
        | ⟨3, _⟩ => exact hRfsL | ⟨4, _⟩ => exact hSnL | ⟨5, _⟩ => exact hWnL | ⟨6, _⟩ => exact h4L)
      with ⟨W', hW'L, hW'spec⟩
    have hSn_elems : ∀ p : M, p ∈ₘ Sn → ∃ m Rm : M, m ∈ₘ omegaM M ∧ p = opairM m Rm :=
      fun p hp => by
      rcases stageSeqM_elems X n hn p hp with ⟨m, Rm, hm, _, rfl⟩; exact ⟨m, Rm, hm, rfl⟩
    have hW'eq : W' = induceWOM (natToM M 4 ×ₘ (Sn ×ₘ Sn))
        (lexWOM (natToM M 4) (ordWOM (natToM M 4)) (Sn ×ₘ Sn) (lexWOM Sn Wn Sn Wn))
        (DefFn2.fix_left defFn2_evalStepCode X) :=
      extM fun pr => by
        rw [hW'spec]
        constructor
        · rintro ⟨hprod, hreal⟩
          rcases mem_prodM.mp hprod with ⟨a, ha, b, hb, rfl⟩
          simp only [φ, realize_bexPairF, realize_relabelVars] at hreal
          rcases hreal with ⟨a', b', hop, hp⟩
          rcases opairM_inj hop with ⟨rfl, rfl⟩
          exact (realize_stageWOStepPairD hSn_elems ha hb).mp (by
            convert hp using 1; funext i; fin_cases i <;> rfl)
        · intro hpr
          have hprod := induceWOM_sub _ pr hpr
          rcases mem_prodM.mp hprod with ⟨a, ha, b, hb, rfl⟩
          refine ⟨hprod, ?_⟩
          simp only [φ, realize_bexPairF, realize_relabelVars]
          refine ⟨a, b, rfl, ?_⟩
          convert (realize_stageWOStepPairD hSn_elems ha hb).mpr hpr using 1
          funext i; fin_cases i <;> rfl
    have hstep_eq : (stageWOSeqM X R ⬝ₘ succOrdM n) = opairM (stageStepM X Sn) W' := by
      rw [stageWOSeqM, hspec.2.2 n hn, ← stageWOSeqM, hPnEq, stageWOStepM, fstM_opairM,
        sndM_opairM, hW'eq]
    rw [hstep_eq]; exact InL_opair hS'L hW'L
  exact InL_omegaRec_delta0 (p := 4) isDelta0_stageWOStepD
    (ps := ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X)])
    (fun i => by
      match i with
      | ⟨0, _⟩ => exact hω
      | ⟨1, _⟩ => exact hX
      | ⟨2, _⟩ => exact hfsL
      | ⟨3, _⟩ => exact hRfsL)
    hP0_L hspec.1 rfl
    (fun k y hk => by
      have hv : Fin.snoc (Fin.snoc ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X)] (stageWOSeqM
        X R ⬝ₘ k)) y =
          ![omegaM M, X, funsOmegaM X, ranM (funsOmegaM X), stageWOSeqM X R ⬝ₘ k, y] := by
        funext i; fin_cases i <;> rfl
      rw [hv]
      have hreal := realize_stageWOStepD (X := X) (S := stageSeqM X ⬝ₘ k) (RS := sndM (stageWOSeqM
        X R ⬝ₘ k)) (P_new := y)
        fun p hp => by rcases stageSeqM_elems X k hk p hp with ⟨m, Rm, hm, _, rfl⟩; exact ⟨m, Rm,
          hm, rfl⟩
      rw [← stageWOSeqM_eq_opair X R hk] at hreal
      have hstep := hspec.2.2 k hk
      change (stageWOSeqM X R ⬝ₘ succOrdM k) = stageWOStepM X (stageWOSeqM X R ⬝ₘ k) at hstep
      rw [hreal, hstep])
    hval_InL

/-- `InL` is closed under `extendWOM`! -/
lemma InL_extendWOM {X R : M} (hX : InL X) (hR : InL R) : InL (extendWOM X R) := by
  have hω : InL (omegaM M) := InL_of_ord omegaM_isOrdinal
  have h1L : InL (natToM M 1) := InL_of_ord (isOrdinalM_mem omegaM_isOrdinal (natToM_mem_omegaM 1))
  have hDL : InL (defPowM X) := InL_defPowM hX
  rcases InL_stageWOSeqM hX hR with ⟨hswL, hRswL⟩
  let φ : ZFCLanguage.BoundedFormula Empty 8 :=
    bexPairF 7 (relabelVars ![0, 1, 2, 3, 4, 5, 6, 8, 9] extendWOPairD)
  have hφ : IsDelta0 φ := isDelta0_bexPairF 7 (IsDelta0.relabel _ isDelta0_extendWOPairD)
  rcases InL_sep_delta0 (n := 7) hφ (InL_prod hDL hDL)
    ![omegaM M, emptyM M, natToM M 1, X, R, stageWOSeqM X R, ranM (stageWOSeqM X R)]
    (fun i => by match i with
      | ⟨0, _⟩ => exact hω | ⟨1, _⟩ => exact InL_empty | ⟨2, _⟩ => exact h1L
      | ⟨3, _⟩ => exact hX | ⟨4, _⟩ => exact hR | ⟨5, _⟩ => exact hswL | ⟨6, _⟩ => exact hRswL)
    with ⟨W, hWL, hWspec⟩
  have hWeq : W = extendWOM X R := extM fun pr => by
    rw [hWspec]
    constructor
    · rintro ⟨hprod, hreal⟩
      rcases mem_prodM.mp hprod with ⟨a, ha, b, hb, rfl⟩
      simp only [φ, realize_bexPairF, realize_relabelVars] at hreal
      rcases hreal with ⟨a', b', hop, hp⟩
      rcases opairM_inj hop with ⟨rfl, rfl⟩
      exact (realize_extendWOPairD ha hb).mp (by
        convert hp using 1; funext i; fin_cases i <;> rfl)
    · intro hpr
      have hprod : pr ∈ₘ (defPowM X ×ₘ defPowM X) := by rw [extendWOM, mem_sepM] at hpr; exact hpr.1
      rcases mem_prodM.mp hprod with ⟨a, ha, b, hb, rfl⟩
      refine ⟨hprod, ?_⟩
      simp only [φ, realize_bexPairF, realize_relabelVars]
      refine ⟨a, b, rfl, ?_⟩
      convert (realize_extendWOPairD ha hb).mpr hpr using 1; funext i; fin_cases i <;> rfl
  exact hWeq ▸ hWL

/-- `InL` is closed under `stepAuxM`! -/
lemma InL_stepAuxM {X R : M} (hX : InL X) (hR : InL R) : InL (stepAuxM X R) := by
  rcases InL_funsOmegaM hX with ⟨hfsL, hRfsL⟩
  rcases InL_stageSeqM hX with ⟨hstL, hRstL⟩
  rcases InL_stageWOSeqM hX hR with ⟨hswL, hRswL⟩
  exact InL_opair (InL_insert InL_empty hX)
    (InL_opair hfsL (InL_opair hRfsL (InL_opair hstL (InL_opair hRstL (InL_opair hswL hRswL)))))

/-- `extendWOM` is a 2-ary definable function in `M` (from `stepWitD`)! -/
lemma defFn2_extendWOM : DefFn2 M (extendWOM (M := M)) := by
  let ψ : ZFCLanguage.BoundedFormula Empty 3 :=
    ∃' (∃' (∃' (relabelVars ![3, 0, 1, 4, 2, 5] stepWitD)))
  refine (Definable.of_boundedFormula (M := M) ψ).iff_of_equiv fun xs => ?_
  simp only [ψ, BoundedFormula.realize_ex, realize_relabelVars]
  have hvec : ∀ ω D Aux : M,
      (Fin.snoc (Fin.snoc (Fin.snoc xs ω) D) Aux ∘ ![3, 0, 1, 4, 2, 5]) = ![ω, xs 0, xs 1, D,
        xs 2, Aux] := by
    intro ω D Aux; funext i; fin_cases i <;> rfl
  constructor
  · rintro ⟨ω, D, Aux, h⟩
    rw [hvec] at h
    exact (stepWitD_unique h).2.2.symm
  · intro heq
    have heq' : extendWOM (xs 0) (xs 1) = xs 2 := heq
    refine ⟨omegaM M, defPowM (xs 0), stepAuxM (xs 0) (xs 1), ?_⟩
    rw [hvec, ← heq']; exact stepWitD_realize (xs 0) (xs 1)

end WellOrderWitnessProps

end Constructible
end Erdos1127
