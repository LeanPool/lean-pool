/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Ball96
public import LeanPool.YuHalfStability.YuHalf.Cert.Jet

/-!
# Kernel and band evaluators for high correlations

Pure Lean 4 core (`YuHalf.Cert.Ball96` and `YuHalf.Cert.Jet` only — zero Mathlib imports).
Implements the exact rational parameters (`L`, `U`, `V`, `BandSpec`, `allBands`) and certified
interval/jet evaluators (`eta0Arb`, `sArb`, `KOdeArb`, `dOverS2Arb`, `bArb`, `GArb`, `GTaylor4`,
`GJet`, `psiJet`, `psiVal`, `gtildeVal`, `KdRArb`, `KdAbArb`, `GDerivPt`, `GDerivSafe`,
`GValEncl`, `shEnclNonneg`, `quadMinInterval`, `CornerConsts`, `precomputeCornerConsts`).
The reference implementation is `yu_gm_090_1_bundle/cert_yu_gm_arb.py` (lines 66–425)
from the [released high-correlation bundle](https://github.com/google-research/symmetric-q-stability-lean/releases/download/v1.0.0/yu_gm_090_1_bundle.tar.zst).
-/

@[expose] public section

namespace YuHalf.Cert.KernelEval

/-- Rational pair `(num, den)` with integer numerator and natural denominator. -/
structure RatPair where
  /-- Signed numerator of the exact rational parameter. -/
  num : Int
  /-- Natural denominator of the exact rational parameter. -/
  den : Nat
  deriving Repr, DecidableEq

/-- Embed the rational pair in an outward-rounded dyadic ball. -/
def RatPair.toB (p : RatPair) : B :=
  B.ofRat p.num p.den

/-- Specification of one `d`-band `[d_lo, d_hi] ⊆ [0, 0.05]` with exact rational `(α, μ, Λ)`. -/
structure BandSpec where
  /-- Identifier of the correlation band in the certificate data. -/
  name : String
  /-- Lower endpoint of the band in noise coordinates. -/
  dLo  : RatPair
  /-- Upper endpoint of the band in noise coordinates. -/
  dHi  : RatPair
  /-- Profile interpolation coefficient for the band. -/
  al   : RatPair
  /-- Certified lower-bound coefficient for the band. -/
  mu   : RatPair
  /-- Coefficient of the additional nonnegative term in the pair estimate. -/
  lam  : RatPair
  deriving Repr, DecidableEq

/-! ## Exact Kernel Parameters and 19-Band Partition -/

/-- `L = 672 / 1000`. -/
def cL : B := B.ofRat 672 1000

/-- `U = -174 / 1000`. -/
def cU : B := B.ofRat (-174) 1000

/-- `V = 197 / 1000`. -/
def cV : B := B.ofRat 197 1000

/-- `4 L`. -/
def fourL : B := B.mul B.four cL

/-- `2 L`. -/
def twoL : B := B.mul B.two cL

/-- Exact kernel parameters for correlation band B0a. -/
def bandB0a : BandSpec :=
  ⟨"B0a", ⟨0, 1⟩, ⟨1, 100000⟩, ⟨808, 1000⟩, ⟨8061, 10000⟩, ⟨815, 1000⟩⟩

/-- Exact kernel parameters for correlation band B0b. -/
def bandB0b : BandSpec :=
  ⟨"B0b", ⟨1, 100000⟩, ⟨5, 100000⟩, ⟨808, 1000⟩, ⟨8086, 10000⟩, ⟨820, 1000⟩⟩

/-- Exact kernel parameters for correlation band B0c. -/
def bandB0c : BandSpec :=
  ⟨"B0c", ⟨5, 100000⟩, ⟨15, 100000⟩, ⟨808, 1000⟩, ⟨8118, 10000⟩, ⟨825, 1000⟩⟩

/-- Exact kernel parameters for correlation band B0d. -/
def bandB0d : BandSpec :=
  ⟨"B0d", ⟨15, 100000⟩, ⟨3, 10000⟩, ⟨808, 1000⟩, ⟨8159, 10000⟩, ⟨830, 1000⟩⟩

/-- Exact kernel parameters for correlation band B1a. -/
def bandB1a : BandSpec :=
  ⟨"B1a", ⟨3, 10000⟩, ⟨6, 10000⟩, ⟨808, 1000⟩, ⟨8199, 10000⟩, ⟨835, 1000⟩⟩

/-- Exact kernel parameters for correlation band B1b. -/
def bandB1b : BandSpec :=
  ⟨"B1b", ⟨6, 10000⟩, ⟨12, 10000⟩, ⟨808, 1000⟩, ⟨8255, 10000⟩, ⟨845, 1000⟩⟩

/-- Exact kernel parameters for correlation band B2a. -/
def bandB2a : BandSpec :=
  ⟨"B2a", ⟨12, 10000⟩, ⟨22, 10000⟩, ⟨808, 1000⟩, ⟨8334, 10000⟩, ⟨860, 1000⟩⟩

/-- Exact kernel parameters for correlation band B2b. -/
def bandB2b : BandSpec :=
  ⟨"B2b", ⟨22, 10000⟩, ⟨35, 10000⟩, ⟨808, 1000⟩, ⟨8427, 10000⟩, ⟨875, 1000⟩⟩

/-- Exact kernel parameters for correlation band B3. -/
def bandB3 : BandSpec :=
  ⟨"B3", ⟨35, 10000⟩, ⟨50, 10000⟩, ⟨808, 1000⟩, ⟨8518, 10000⟩, ⟨890, 1000⟩⟩

/-- Exact kernel parameters for correlation band B4. -/
def bandB4 : BandSpec :=
  ⟨"B4", ⟨50, 10000⟩, ⟨90, 10000⟩, ⟨74, 100⟩, ⟨8624, 10000⟩, ⟨960, 1000⟩⟩

/-- Exact kernel parameters for correlation band B5. -/
def bandB5 : BandSpec :=
  ⟨"B5", ⟨90, 10000⟩, ⟨140, 10000⟩, ⟨72, 100⟩, ⟨8810, 10000⟩, ⟨970, 1000⟩⟩

/-- Exact kernel parameters for correlation band B6. -/
def bandB6 : BandSpec :=
  ⟨"B6", ⟨140, 10000⟩, ⟨200, 10000⟩, ⟨70, 100⟩, ⟨8988, 10000⟩, ⟨1000, 1000⟩⟩

/-- Exact kernel parameters for correlation band B7. -/
def bandB7 : BandSpec :=
  ⟨"B7", ⟨200, 10000⟩, ⟨260, 10000⟩, ⟨70, 100⟩, ⟨9160, 10000⟩, ⟨970, 1000⟩⟩

/-- Exact kernel parameters for correlation band B8. -/
def bandB8 : BandSpec :=
  ⟨"B8", ⟨260, 10000⟩, ⟨320, 10000⟩, ⟨68, 100⟩, ⟨9305, 10000⟩, ⟨1000, 1000⟩⟩

/-- Exact kernel parameters for correlation band B9. -/
def bandB9 : BandSpec :=
  ⟨"B9", ⟨320, 10000⟩, ⟨370, 10000⟩, ⟨68, 100⟩, ⟨9432, 10000⟩, ⟨990, 1000⟩⟩

/-- Exact kernel parameters for correlation band B10. -/
def bandB10 : BandSpec :=
  ⟨"B10", ⟨370, 10000⟩, ⟨420, 10000⟩, ⟨68, 100⟩, ⟨9528, 10000⟩, ⟨975, 1000⟩⟩

/-- Exact kernel parameters for correlation band B11. -/
def bandB11 : BandSpec :=
  ⟨"B11", ⟨420, 10000⟩, ⟨460, 10000⟩, ⟨68, 100⟩, ⟨9616, 10000⟩, ⟨980, 1000⟩⟩

/-- Exact kernel parameters for correlation band B12. -/
def bandB12 : BandSpec :=
  ⟨"B12", ⟨460, 10000⟩, ⟨485, 10000⟩, ⟨68, 100⟩, ⟨9682, 10000⟩, ⟨985, 1000⟩⟩

/-- Exact kernel parameters for correlation band B13. -/
def bandB13 : BandSpec :=
  ⟨"B13", ⟨485, 10000⟩, ⟨500, 10000⟩, ⟨68, 100⟩, ⟨9722, 10000⟩, ⟨985, 1000⟩⟩

/-- Exact 19-band partition covering `d ∈ (0, 0.05]` (`ρ ∈ [0.90, 1)`). -/
def allBands : List BandSpec := [bandB0a, bandB0b, bandB0c, bandB0d,
   bandB1a, bandB1b, bandB2a, bandB2b,
   bandB3, bandB4, bandB5, bandB6,
   bandB7, bandB8, bandB9, bandB10,
   bandB11, bandB12, bandB13]

/-! ## Cancellation-Free Kernel & Auxiliary Functions -/

/-- `η₀(d) = √d - d / (1 + √(1 - d)) = √d + √(1 - d) - 1` on `d ∈ [0, 1]`. -/
def eta0Arb (d : B) : B :=
  if B.exactEq d B.zero then B.zero
  else B.sub (B.sqrtNonneg d) (B.div d (B.add B.one (B.sqrtNonneg (B.sub B.one d))))

/-- `s(d) = 2 η₀(d) = b(d)` on `d ∈ [0, 1]`. -/
def sArb (d : B) : B :=
  B.mul B.two (eta0Arb d)

/-- `K_ode(d) = 4 d (1 - d) / s(d)² = (1 - d) / (1 - √d / (1 + √(1 - d)))²` (with limit `1` at `d = 0`). -/
def KOdeArb (d : B) : B :=
  if B.exactEq d B.zero then B.one
  else
    let den := B.sub B.one (B.div (B.sqrtNonneg d) (B.add B.one (B.sqrtNonneg (B.sub B.one d))))
    B.div (B.sub B.one d) (B.sq den)

/-- `d / s(d)² = 1 / (4 (1 - √d / (1 + √(1 - d)))²)` (with limit `1/4` at `d = 0`). -/
def dOverS2Arb (d : B) : B :=
  if B.exactEq d B.zero then B.ofRat 1 4
  else
    let den := B.sub B.one (B.div (B.sqrtNonneg d) (B.add B.one (B.sqrtNonneg (B.sub B.one d))))
    B.div B.one (B.mul B.four (B.sq den))

/-- `b(p) = 2 (√p + √(1 - p) - 1)` on `p ∈ [0, 1]`. -/
def bArb (p : B) : B :=
  B.mul B.two (B.sub (B.add (B.sqrtNonneg p) (B.sqrtNonneg (B.sub B.one p))) B.one)

/-- Asymmetric test kernel `G(p) = b(p) · (1 + (2p - 1) / (1 + b(p) · (L + U b(p) + V b(p)²)))`. -/
def GArb (p : B) : B :=
  let h := bArb p
  let poly := B.add cL (B.add (B.mul cU h) (B.mul cV (B.sq h)))
  let den := B.add B.one (B.mul h poly)
  let num := B.sub (B.mul B.two p) B.one
  B.mul h (B.add B.one (B.div num den))

/-- Order-4 normalized Taylor jet `[G, G', G''/2!, G'''/3!, G''''/4!]` on `p ∈ (0, 1)`. -/
def GTaylor4 (p : B) : Jet4 :=
  let pj : Jet4 := Jet4.var p
  let om : Jet4 := ⟨B.sub B.one p, B.neg B.one, B.zero, B.zero, B.zero⟩
  let sp := Jet4.sqrt pj
  let som := Jet4.sqrt om
  let h := Jet4.scale B.two (Jet4.addConst (B.neg B.one) (Jet4.add sp som))
  let h2 := Jet4.mul h h
  let lam := Jet4.addConst cL (Jet4.add (Jet4.scale cU h) (Jet4.scale cV h2))
  let hlam := Jet4.mul h lam
  let den := Jet4.addConst B.one hlam
  let num : Jet4 := ⟨B.sub (B.mul B.two p) B.one, B.two, B.zero, B.zero, B.zero⟩
  let frac := Jet4.div num den
  let fac := Jet4.addConst B.one frac
  Jet4.mul h fac

/-- Order-2 normalized Taylor jet `[G, G', G''/2!]` on `p ∈ (0, 1)`. -/
def GTaylor2 (p : B) : Jet2 :=
  let pj : Jet2 := Jet2.var p
  let om : Jet2 := ⟨B.sub B.one p, B.neg B.one, B.zero⟩
  let sp := Jet2.sqrt pj
  let som := Jet2.sqrt om
  let h := Jet2.scale B.two (Jet2.addConst (B.neg B.one) (Jet2.add sp som))
  let h2 := Jet2.mul h h
  let lam := Jet2.addConst cL (Jet2.add (Jet2.scale cU h) (Jet2.scale cV h2))
  let hlam := Jet2.mul h lam
  let den := Jet2.addConst B.one hlam
  let num : Jet2 := ⟨B.sub (B.mul B.two p) B.one, B.two, B.zero⟩
  let frac := Jet2.div num den
  let fac := Jet2.addConst B.one frac
  Jet2.mul h fac

/-- `(G(p), G'(p), G''(p))` on `p` strictly inside `(0, 1)`. -/
def GJet (p : B) : B × B × B :=
  let j := GTaylor2 p
  (j.c0, j.c1, B.mul B.two j.c2)

/-- Exact `(ψ(t), ψ'(t), ψ''(t))` for `ψ(t) = (4 L t² - G(t²)) / t³` on `t ∈ [0, 3/4]`. -/
def psiJet (t : B) : B × B × B :=
  let tj : Jet2 := Jet2.var t
  let om : Jet2 := ⟨B.sub B.one (B.sq t), B.neg (B.mul B.two t), B.neg B.one⟩
  let sq := Jet2.sqrt om
  let den1 := Jet2.addConst B.one sq
  let frac1 := Jet2.div ⟨B.mul B.two t, B.two, B.zero⟩ den1
  let beta := Jet2.addConst B.two (Jet2.neg frac1)
  let h := Jet2.mul tj beta
  let h2 := Jet2.mul h h
  let lam := Jet2.addConst cL (Jet2.add (Jet2.scale cU h) (Jet2.scale cV h2))
  let t1 := Jet2.div (Jet2.scale twoL (Jet2.addConst B.two beta)) den1
  let b2 := Jet2.mul beta beta
  let b3 := Jet2.mul b2 beta
  let t2 := Jet2.mul b3 (Jet2.addConst cU (Jet2.scale cV h))
  let t3 := Jet2.mul (Jet2.scale B.two beta) (Jet2.addConst (B.neg B.one) (Jet2.scale twoL lam))
  let num := Jet2.add (Jet2.sub t1 t2) t3
  let hl := Jet2.mul h lam
  let res := Jet2.div num (Jet2.addConst B.one hl)
  (res.c0, res.c1, B.mul B.two res.c2)

/-- Cancellation-free `ψ(t) = (4 L t² - G(t²)) / t³` on `t ∈ [0, 3/4]`. -/
def psiVal (t : B) : B :=
  let sq := B.sqrt (B.sub B.one (B.sq t))
  let den1 := B.add B.one sq
  let beta := B.sub B.two (B.div (B.mul B.two t) den1)
  let h := B.mul t beta
  let lam := B.add cL (B.mul h (B.add cU (B.mul cV h)))
  let t1 := B.div (B.mul twoL (B.add B.two beta)) den1
  let b3 := B.mul beta (B.sq beta)
  let t2 := B.mul b3 (B.add cU (B.mul cV h))
  let t3 := B.mul (B.mul B.two beta) (B.sub (B.mul twoL lam) B.one)
  B.div (B.add (B.sub t1 t2) t3) (B.add B.one (B.mul h lam))

/-- Cancellation-free `gtilde(t) = G(1 - t²) / t = 4 - 4 t (L + 1/(1 + √(1 - t²)) - t ψ(t)/4)`. -/
def gtildeVal (t : B) : B :=
  let sq := B.sqrt (B.sub B.one (B.sq t))
  let inner := B.sub (B.add cL (B.div B.one (B.add B.one sq))) (B.div (B.mul t (psiVal t)) B.four)
  B.sub B.four (B.mul (B.mul B.four t) inner)

/-- `K_d(r², 1, d)` for `r ≥ 0` without square-rooting zero-containing balls when `d ∈ (0, 1/2], r < 1`. -/
def KdRArb (r d : B) : B :=
  let r2 := B.sq r
  let m := B.add r2 (B.mul (B.mul d (B.sub B.one d)) (B.sq (B.sub B.one r2)))
  let sm := B.sqrt m
  let d1 := B.add sm r
  let d2 := B.add (B.add (B.sqrt (B.add (B.add r2 B.one) (B.mul B.two sm))) r) B.one
  B.div B.one (B.mul d1 d2)

/-- `K_d(a, b, d)` for `0 ≤ a ≤ b ≤ 1` with `b > 0`, safe at `a = 0` for `d ∈ (0, 1/2]`. -/
def KdAbArb (a b d : B) : B :=
  let ab := B.mul a b
  let m := B.add ab (B.mul (B.mul d (B.sub B.one d)) (B.sq (B.sub b a)))
  let sm := B.sqrtNonneg m
  let sa := B.sqrtNonneg a
  let sb := B.sqrtNonneg b
  let d1 := B.add sm (B.mul sa sb)
  let d2 := B.add (B.add (B.sqrtNonneg (B.add (B.add a b) (B.mul B.two sm))) sa) sb
  B.div B.one (B.mul d1 d2)

/-- `G'(p)` at a point `p ∈ [0, 1)` (uses nonsingular `ψ`-expansion on `[0, 1/16]`). -/
def GDerivPt (p : B) : B :=
  if B.exactEq p B.zero then fourL
  else if B.le p (B.ofRat 1 16) then
    let t := B.sqrtNonneg p
    let (psi0, psi1, _) := psiJet t
    B.sub fourL (B.div (B.mul t (B.add (B.mul B.three psi0) (B.mul t psi1))) B.two)
  else
    (GJet p).2.1

/-- Certified enclosure of strictly decreasing `G'(p)` on `[p_lo, p_hi] ⊆ [0, 1)`. -/
def GDerivSafe (pLo pHi : B) : B :=
  B.hull (GDerivPt pHi) (GDerivPt pLo)

/-- Certified enclosure of concave `G(p)` on `[p_lo, p_hi] ⊆ [0, 1]`. -/
def GValEncl (pLo pHi : B) : B :=
  if band (B.exactEq pLo B.one) (B.exactEq pHi B.one) then B.zero
  else if B.lt pLo B.one then
    let ga := GArb pLo
    let gb := GArb pHi
    let glo := B.min ga gb
    let gpLo := GDerivPt pLo
    let ghi :=
      if B.nonpos gpLo then ga
      else if B.lt pHi B.one then
        let gpHi := GDerivPt pHi
        if B.nonneg gpHi then gb
        else if band (B.pos gpLo) (B.negPred gpHi) then
          let num := B.add (B.sub (B.mul gpLo gb) (B.mul gpHi ga))
                        (B.mul (B.mul gpLo (B.neg gpHi)) (B.sub pHi pLo))
          B.div num (B.sub gpLo gpHi)
        else
          B.add ga (B.mul (B.max B.zero gpLo) (B.sub pHi pLo))
      else
        B.add ga (B.mul (B.max B.zero gpLo) (B.sub pHi pLo))
    B.interOpt (B.hull glo ghi) (GArb (B.hull pLo pHi))
  else
    ⟨0, 0, false⟩

/-- `f_sh(p) = p - G(p) / (4 L)` (strictly increasing on `[0, 1]`). -/
def fSh (p : B) : B :=
  B.sub p (B.div (GArb p) fourL)

/-- Certified enclosure of `(p₁ - G(p₁)/(4L)) - (p₀ - G(p₀)/(4L))` on `[p0Lo, p0Hi] × [p1Lo, p1Hi]`. -/
def shEnclNonneg (p0Lo p0Hi p1Lo p1Hi : B) : B :=
  B.hull (B.sub (fSh p1Lo) (fSh p0Hi)) (B.sub (fSh p1Hi) (fSh p0Lo))

/-- Certified lower-bound ball for quadratic `q₀ + q₁ x + q₂ x²` over `x ∈ [xLo, xHi]`. -/
def quadMinInterval (q0 q1 q2 xLo xHi : B) : B :=
  let vLo := B.add q0 (B.mul xLo (B.add q1 (B.mul q2 xLo)))
  let vHi := B.add q0 (B.mul xHi (B.add q1 (B.mul q2 xHi)))
  let best := B.min vLo vHi
  if B.pos q2 then
    let xv := B.div (B.neg q1) (B.mul B.two q2)
    if bor (B.lt xv xLo) (B.lt xHi xv) then best
    else B.min best (B.sub q0 (B.div (B.sq q1) (B.mul B.four q2)))
  else if B.nonpos q2 then
    best
  else
    let xIv := B.hull xLo xHi
    let vIv := B.add q0 (B.mul xIv (B.add q1 (B.mul q2 xIv)))
    B.min best vIv

/-- Precomputed corner-constant enclosures on `t ∈ [0, T_max]`. -/
structure CornerConsts where
  /-- Lower enclosure endpoint for the corner value of `w0`. -/
  w0Lo   : B
  /-- Upper enclosure endpoint for the corner value of `w0`. -/
  w0Hi   : B
  /-- Upper bound on the normalized first profile difference at the corner. -/
  phi1Hi : B
  /-- Upper bound on the corner remainder term. -/
  psiHi  : B
  /-- Upper enclosure for the first correction coefficient. -/
  cgHi   : B
  /-- Lower enclosure for the quadratic correction coefficient. -/
  cqLo   : B
  deriving Repr, DecidableEq

/-- Loop helper for `precomputeCornerConsts` across `k = 0 .. nSub - 1`. -/
def precomputeCornerLoop (tMax : B) (nSub : Nat) : Nat → CornerConsts → CornerConsts
  | 0, acc => acc
  | k + 1, acc =>
    let bN := B.ofInt (Int.ofNat nSub)
    let tk := B.hull
      (B.div (B.mul tMax (B.ofInt (Int.ofNat k))) bN)
      (B.div (B.mul tMax (B.ofInt (Int.ofNat (k + 1)))) bN)
    let (pj0, pj1, pj2) := psiJet tk
    let w0 := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five tk) pj1))
                      (B.mul (B.sq tk) pj2)) B.four
    let phi1 := B.div (B.add (B.mul B.three pj0) (B.mul tk pj1)) B.two
    let sq := B.sqrt (B.sub B.one (B.sq tk))
    let cg := B.sub (B.add cL (B.div B.one (B.add B.one sq))) (B.div (B.mul tk pj0) B.four)
    let cq := B.sub (B.div B.one sq) (B.div (B.mul tk phi1) B.two)
    precomputeCornerLoop tMax nSub k
      { w0Lo := B.min acc.w0Lo w0
        w0Hi := B.max acc.w0Hi w0
        phi1Hi := B.max acc.phi1Hi phi1
        psiHi := B.max acc.psiHi pj0
        cgHi := B.max acc.cgHi cg
        cqLo := B.min acc.cqLo cq }

/-- Certified bounds on `t ∈ [0, tMax]` partitioned into `nSub` uniform subintervals. -/
def precomputeCornerConsts (tMax : B) (nSub : Nat := 8) : CornerConsts :=
  precomputeCornerLoop tMax nSub nSub
    { w0Lo := B.ofInt 100
      w0Hi := B.ofInt (-100)
      phi1Hi := B.zero
      psiHi := B.ofInt (-100)
      cgHi := B.zero
      cqLo := B.ofInt 100 }

end YuHalf.Cert.KernelEval
