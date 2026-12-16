/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.KernelEval
public import LeanPool.YuHalfStability.YuHalf.Cert.ProfileEval

/-!
# `YuHalf.Cert.Check1Eval`: Check 1 Pure-Core Verifier (`S_iso`, Curvature, Small-`x` & Half-Collar)

Pure Lean 4 core (`YuHalf.Cert.KernelEval` and `YuHalf.Cert.ProfileEval` only — zero Mathlib imports,
zero external data). `check1All` follows `run_check1()` (lines 660–760) in
`yu_gm_090_1_bundle/cert_yu_gm_arb.py` from the
[released high-correlation bundle](https://github.com/google-research/symmetric-q-stability-lean/releases/download/v1.0.0/yu_gm_090_1_bundle.tar.zst).

* **1a (`checkProfileProps`)**: `ρ_iso > 1`, `κ₀ > 0`, `0.002 · κ₀ < 2`, and `S_iso(a₁) < Y(a₁)`.
* **1b (`checkCurvatureBounds`)**: `K_sup = ub(π · ρ_iso / 4) < 79186 / 100000`,
  `s_ratio_lo = 1 - κ₀ / 1000 > 0`, and `K_eff = K_sup / s_ratio_lo ≤ 79715422 / 100000000`.
* **1c (`checkSmallXAllBands`)**: Across all 19 bands, certifies `2α - 1 > 0`, `δ_m < 1/2`,
  `c1_m > 0`, `c2_m_0 > 0`, `kap_hi ≥ 0`, `u_choice_max ≤ 1/200`, and `μ / (1 + kap_hi) - K_eff > 0`.
-/

@[expose] public section

namespace YuHalf.Cert.Check1Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval

/-- Largest displacement from the center allowed by the small-section estimate. -/
def uMax : B := B.ofRat 1 200

/-- Lower bound for the corresponding circular coordinate. -/
def tMin : B := B.sqrt (B.sub B.one (B.sq uMax))

/-- Upper curvature coefficient obtained from the isoperimetric profile. -/
def kSup : B := (B.div (B.mul B.pi rhoIso) B.four).upperBall

/-- Lower bound on the profile ratio used to rescale the curvature estimate. -/
def sRatioLo : B := B.sub B.one (B.div kap0Iso (B.ofInt 1000))

/-- Effective curvature bound after division by the profile-ratio lower bound. -/
def kEff : B := B.div kSup sRatioLo

/-- Check the profile constants used in the small-section estimate. -/
def checkProfileProps : Bool :=
  band (B.lt B.one rhoIso)
    (band (B.pos kap0Iso)
      (band (B.lt (B.mul xSmallRatio kap0Iso) B.two)
        (B.lt (SValPt cA1) cY1)))

/-- Verify that the computed curvature bounds fit below the prescribed threshold. -/
def checkCurvatureBounds : Bool :=
  band (B.lt kSup (B.ofRat 79186 100000))
    (band (B.pos sRatioLo)
      (B.le kEff (B.ofRat 79715422 100000000)))

/-- Check the small-section inequality uniformly over one correlation band. -/
def checkSmallXBand (b : BandSpec) : Bool :=
  let dHi := b.dHi.toB
  let al := b.al.toB
  let mu := b.mu.toB
  let lam := b.lam.toB
  let twoAlM1 := B.sub (B.mul B.two al) B.one
  let sHi := sArb dHi
  let rml := B.sqrt (B.div mu lam)
  let c0m := B.mul rml uMax
  let deltaM := B.div (B.sub B.one tMin) (B.mul B.two lam)
  let sh4 := B.div sHi fourL
  let c1m := B.sub (B.sub B.half (B.mul al deltaM)) (B.mul sh4 c0m)
  let c2m0 := B.sub B.half (B.mul (B.sub B.one al) deltaM)
  let c2mHi := B.add c2m0 (B.mul sh4 c0m)
  let dMin := B.add B.one (B.mul B.two (B.sqrt (B.mul c1m c2mHi)))
  let s2L := B.div sHi twoL
  let lam1t := B.mul lam (B.add B.one tMin)
  let term1 := B.div B.one lam1t
  let term2 := B.mul (B.div mu lam) (B.sq s2L)
  let term3 := B.mul (B.div twoAlM1 lam1t) (B.mul s2L c0m)
  let bracket := B.add term1 (B.add term2 term3)
  let kapHi := (B.sub (B.mul (B.div (B.mul B.four lam) dMin) bracket) B.one).upperBall
  let onePlusKap := B.add B.one kapHi
  let uChoiceMax := B.div (B.mul (B.mul B.two (B.sqrt (B.mul lam mu))) xSmallRatio) onePlusKap
  let margin := B.sub (B.div mu onePlusKap) kEff
  band (B.pos twoAlM1)
    (band (B.lt deltaM B.half)
      (band (B.pos c1m)
        (band (B.pos c2m0)
          (band (B.nonneg kapHi)
            (band (B.le uChoiceMax uMax)
              (B.pos margin))))))

/-- Check the small-section inequality over each correlation band in a list. -/
def checkSmallXList : List BandSpec → Bool
  | [] => true
  | b :: bs => band (checkSmallXBand b) (checkSmallXList bs)

/-- Master Check 1 certificate predicate. -/
def check1All : Bool :=
  band checkProfileProps
    (band checkCurvatureBounds
      (checkSmallXList allBands))

theorem check1All_true : check1All = true := by decide +kernel

end YuHalf.Cert.Check1Eval
