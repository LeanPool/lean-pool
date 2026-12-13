/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.KernelEval

/-!
# `YuHalf.Cert.Check0Eval`: Check 0 Pure-Core Verifier (Kernel Concavity & Monotonicity)

Pure Lean 4 core (`YuHalf.Cert.KernelEval` only — zero Mathlib imports, zero external data).
`check0All` follows `run_check0()` (lines 561–654) in
`yu_gm_090_1_bundle/cert_yu_gm_arb.py` from the
[released high-correlation bundle](https://github.com/google-research/symmetric-q-stability-lean/releases/download/v1.0.0/yu_gm_090_1_bundle.tar.zst).

* **0a (`checkBands`)**: Contiguous rational band partition of `(0, 1/20]` across all 19 bands,
  with `1/2 < α < 1` and `0 < μ < Λ`.
* **0b (`checkConcavity`)**:
  - `w₀(t) > 0` and `1 - t² w₀(t) > 0` across 16 uniform subintervals of `[0, 1/4]`
    (certifying `-G''(p) > 0` on `(0, 1/16]` and `[15/16, 1)`).
  - `-G''(p) > 0` across `[1/16, 15/16]` via bounded-depth dyadic bisection (`B.midPt`).
* **0c (`checkGtildeDeriv`)**: `gtilde'(t) < 0` on `[0, 1/8]` (8 subintervals) and `gtilde(1/8) > 0`.
* **0d (`checkKOdeMono`)**: `f(t) > 0`, `f'(t) < 0`, and `d/dt [K_ode(t²)] > 0` on `[0, 1/4]`
  (16 subintervals), certifying strict monotonicity of `K_ode(d)` and `d / s(d)²` on `[0, 1/16]`.
* **0e (`checkCornerBounds`)**: Corner-constant sign conditions for Check 2 (`c_d0`, `c_t0_small`).
-/

@[expose] public section

namespace YuHalf.Cert.Check0Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval

/-! ## 0a. Exact Rational Band Partition Check -/

/-- Check that one correlation band has valid parameters and endpoints. -/
def checkBandWellFormed (b : BandSpec) : Bool :=
  band (Nat.blt 0 b.dLo.den)
    (band (Nat.blt 0 b.dHi.den)
      (band (Nat.blt 0 b.al.den)
        (band (Nat.blt 0 b.mu.den)
          (band (Nat.blt 0 b.lam.den)
            (band (decide (0 ≤ b.dLo.num))
              (band (decide (0 < b.mu.num))
                (band (decide (b.dLo.num * Int.ofNat b.dHi.den < b.dHi.num * Int.ofNat b.dLo.den))
                  (band (decide (Int.ofNat b.al.den < b.al.num * 2))
                    (band (decide (b.al.num < Int.ofNat b.al.den))
                      (decide (b.mu.num * Int.ofNat b.lam.den < b.lam.num * Int.ofNat b.mu.den)))))))))))

/-- Check that successive correlation bands meet at their endpoints. -/
def checkBandChain : List BandSpec → Bool
  | [] => false
  | [b] =>
    band (checkBandWellFormed b)
      (decide (b.dHi.num * 20 = Int.ofNat b.dHi.den))
  | b1 :: b2 :: rest =>
    band (checkBandWellFormed b1)
      (band (decide (b1.dHi.num * Int.ofNat b2.dLo.den = b2.dLo.num * Int.ofNat b1.dHi.den))
        (checkBandChain (b2 :: rest)))

/-- Verify the correlation-band data used by the analytic checks. -/
def checkBands : Bool :=
  match allBands with
  | [] => false
  | b0 :: _ =>
    band (decide (b0.dLo.num = 0)) (checkBandChain allBands)

/-! ## 0b. Global Strict Concavity `G''(p) < 0` on `(0, 1)` -/

/-- Check positivity of the lower interval bound for `w0` on the prescribed partition. -/
def checkW0Loop : Nat → Bool
  | 0 => true
  | k + 1 =>
    let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
    let (pj0, pj1, pj2) := psiJet tk
    let w0 := B.div
      (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five tk) pj1))
        (B.mul (B.sq tk) pj2))
      B.four
    let rem := B.sub B.one (B.mul (B.sq tk) w0)
    band (band (B.pos w0) (B.pos rem)) (checkW0Loop k)

/-- Recursively certify a negative second derivative on a dyadic interval. -/
def checkNegGppRec : Nat → B → B → Bool
  | 0, pa, pb => B.pos (B.neg (GJet (B.hull pa pb)).2.2)
  | fuel + 1, pa, pb =>
    let negGpp := B.neg (GJet (B.hull pa pb)).2.2
    bsel (B.pos negGpp) true
      (let pm := B.midPt pa pb
       band (checkNegGppRec fuel pa pm) (checkNegGppRec fuel pm pb))

/-- Check second-derivative negativity on the interior partition intervals. -/
def checkNegGppInteriorLoop : Nat → Bool
  | 0 => true
  | k + 1 =>
    let pa := B.ofRat (Int.ofNat (Nat.add 4 k)) 64
    let pb := B.ofRat (Int.ofNat (Nat.add 5 k)) 64
    band (checkNegGppRec 6 pa pb) (checkNegGppInteriorLoop k)

/-- Check the interior and endpoint bounds used to prove kernel concavity. -/
def checkConcavity : Bool :=
  band (checkW0Loop 16) (checkNegGppInteriorLoop 56)

/-! ## 0c. Strict Monotonicity `gtilde'(t) < 0` on `[0, 1/8]` and `gtilde(1/8) > 0` -/

/-- Certify the sign of the derivative of the normalized kernel on the partition. -/
def checkGtildeDerivLoop : Nat → Bool
  | 0 => true
  | k + 1 =>
    let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
    let (pj0, pj1, _) := psiJet tk
    let sq := B.sqrt (B.sub B.one (B.sq tk))
    let gtp := B.add
      (B.sub (B.neg fourL) (B.div B.four (B.mul sq (B.add B.one sq))))
      (B.add (B.mul (B.mul B.two tk) pj0) (B.mul (B.sq tk) pj1))
    band (B.negPred gtp) (checkGtildeDerivLoop k)

/-- Check the normalized kernel inequalities used in Check 0. -/
def checkGtilde : Bool :=
  band (checkGtildeDerivLoop 8) (B.pos (gtildeVal (B.ofRat 1 8)))

/-! ## 0d. Strict Monotonicity of `K_ode(t²)` and `d / s(d)²` on `t ∈ [0, 1/4]` -/

/-- First-order interval jet for the square root. -/
def j1Sqrt (a : B × B) : B × B :=
  let s := B.sqrt a.1
  (s, B.div a.2 (B.mul B.two s))

/-- First-order interval jet for a product, using the product rule. -/
def j1Mul (a b : B × B) : B × B :=
  (B.mul a.1 b.1, B.add (B.mul a.2 b.1) (B.mul a.1 b.2))

/-- First-order interval jet for a quotient, using the quotient rule. -/
def j1Div (a b : B × B) : B × B :=
  (B.div a.1 b.1, B.div (B.sub (B.mul a.2 b.1) (B.mul a.1 b.2)) (B.sq b.1))

/-- Check monotonicity bounds for the ODE coefficient on the noise partition. -/
def checkKOdeLoop : Nat → Bool
  | 0 => true
  | k + 1 =>
    let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
    let om : B × B := (B.sub B.one (B.sq tk), B.neg (B.mul B.two tk))
    let sq := j1Sqrt om
    let den1 : B × B := (B.add B.one sq.1, sq.2)
    let frac := j1Div (tk, B.one) den1
    let f : B × B := (B.sub B.one frac.1, B.neg frac.2)
    let kodeJ := j1Div om (j1Mul f f)
    band (band (B.pos f.1) (band (B.negPred f.2) (B.pos kodeJ.2))) (checkKOdeLoop k)

/-! ## 0e. Corner-Constant Sign Conditions -/

/-- Check the finite collection of corner bounds used by the kernel inequalities. -/
def checkCornerBounds : Bool :=
  let cD0 := precomputeCornerConsts (B.ofRat 1 16) 8
  let cT0Small := precomputeCornerConsts (B.ofRat 1 64) 4
  band (B.pos cD0.w0Lo)
    (band (B.nonneg cD0.psiHi)
      (band (B.pos cD0.phi1Hi)
        (band (B.lt (B.mul B.two (B.mul cD0.cgHi (B.ofRat 1 16))) B.one)
          (B.pos (B.sub B.one (B.div cT0Small.cgHi (B.ofInt 64)))))))

/-- Master Check 0 certificate predicate. -/
def check0All : Bool :=
  band checkBands
    (band checkConcavity
      (band checkGtilde
        (band (checkKOdeLoop 16) checkCornerBounds)))

theorem check0All_true : check0All = true := by decide +kernel

end YuHalf.Cert.Check0Eval
