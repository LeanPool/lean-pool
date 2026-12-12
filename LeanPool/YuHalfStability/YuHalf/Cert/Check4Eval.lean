/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.KernelEval
public import LeanPool.YuHalfStability.YuHalf.Cert.ProfileEval
public import LeanPool.YuHalfStability.YuHalf.Cert.YTable

/-!
# `YuHalf.Cert.Check4Eval`: Check 4 Pure-Core Verifier (2D Cauchy–Schwarz Duality)

Pure Lean 4 core (`YuHalf.Cert.KernelEval`, `YuHalf.Cert.ProfileEval`, and `YuHalf.Cert.YTable` only — zero Mathlib imports).
Implements `csCoeffs`, `quadMinSym`, `evalHLinePairPos`, binary algebraic witness tree `C4Tree` +
compositional cover predicate `C4Cover` + `C4BandHolds`, matching
`refs/adel_090_1_gm/cert_yu_gm_arb.py` (lines 1617–1868) with zero coordinate drift (`B.midPt`
bisection on exact dyadic `(c, θ)` coordinates).
-/

@[expose] public section

namespace YuHalf.Cert.Check4Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.YTable

/-- Construct exact radius-0 ball `uN / 2^32`. -/
def uOfNat32 (uN : Nat) : B :=
  ⟨Nat.add B.cO (Nat.shiftLeft uN 64), 0, true⟩

/-- Certified `(A_lo, B_lo, A_hi, B_hi, C_0)` for `(u1, u2) ∈ (0, 1)²` and `s ∈ [sLo, sHi]`. -/
def csCoeffs (u1 u2 sLo sHi al mu lam : B) : Option (B × B × B × B × B) :=
  let okU := band (band (B.pos u1) (B.lt u1 B.one)) (band (B.pos u2) (B.lt u2 B.one))
  bsel okU
    (let t1 := B.sqrt (B.sub B.one (B.sq u1))
     let t2 := B.sqrt (B.sub B.one (B.sq u2))
     let rml := B.sqrt (B.div mu lam)
     let c01 := B.mul rml u1
     let c02 := B.mul rml u2
     let shLo := B.div sLo fourL
     let shHi := B.div sHi fourL
     let twoLam := B.mul B.two lam
     let omAl := B.sub B.one al
     let d1 := B.div (B.sub B.one t1) twoLam
     let d2 := B.div (B.sub B.one t2) twoLam
     let c1Hi1 := B.sub (B.sub B.half (B.mul al d1)) (B.mul shHi c01)
     let c1Hi2 := B.sub (B.sub B.half (B.mul al d2)) (B.mul shHi c02)
     let c2Lo1 := B.add (B.sub B.half (B.mul omAl d1)) (B.mul shLo c01)
     let c2Lo2 := B.add (B.sub B.half (B.mul omAl d2)) (B.mul shLo c02)
     let okPos := band (band (B.pos c1Hi1) (B.pos c1Hi2)) (band (B.pos c2Lo1) (B.pos c2Lo2))
     bsel okPos
       (let c1Lo1 := B.sub (B.sub B.half (B.mul al d1)) (B.mul shLo c01)
        let c1Lo2 := B.sub (B.sub B.half (B.mul al d2)) (B.mul shLo c02)
        let c2Hi1 := B.add (B.sub B.half (B.mul omAl d1)) (B.mul shHi c01)
        let c2Hi2 := B.add (B.sub B.half (B.mul omAl d2)) (B.mul shHi c02)
        let aLo := B.sqrt (B.mul c1Lo1 c2Lo2)
        let bLo := B.sqrt (B.mul c2Lo1 c1Lo2)
        let aHi := B.sqrt (B.mul c1Hi1 c2Hi2)
        let bHi := B.sqrt (B.mul c2Hi1 c1Hi2)
        let c0 := B.sqrt (B.mul c01 c02)
        some (aLo, bLo, aHi, bHi, c0))
       none)
    none

/-- Certified lower bound on `h0 + h1 · t + (1/2) l2 · t²` for `t ∈ [-h, +h]`. -/
def quadMinSym (h0 h1 l2 h : B) : B :=
  let q2 := B.div l2 B.two
  let q2h2 := B.mul q2 (B.sq h)
  let vL := B.add (B.sub h0 (B.mul h1 h)) q2h2
  let vR := B.add (B.add h0 (B.mul h1 h)) q2h2
  let best := B.min vL vR
  bsel (B.pos q2)
    (let tv := B.div (B.neg h1) l2
     bsel (bor (B.lt tv (B.neg h)) (B.lt h tv)) best
       (B.min best (B.sub h0 (B.div (B.sq h1) (B.mul B.two l2)))))
    (bsel (B.nonpos q2) best
      (let tIv := B.hull (B.neg h) h
       B.min best (B.add h0 (B.mul tIv (B.add h1 (B.mul q2 tIv))))))

/-- Certify strict positivity `H(c) > 0` across `c ∈ [cA, cB]` along `x(c) = alphaX · c + betaX`
simultaneously for both `s`-endpoints `(aLo, bLo)` and `(aHi, bHi)`, sharing all profile evaluations! -/
def evalHLinePairPos (cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 : B) : Bool :=
  let xM := B.add (B.mul alphaX cM) betaX
  let halfXM := B.div xM B.two
  let supPair := SValDerivPtTab (B.add cM halfXM)
  let sumPair := SValDerivPtTab (B.sub cM halfXM)
  let supM := supPair.1
  let sdupM := supPair.2
  let sumM := sumPair.1
  let sdumM := sumPair.2
  let c0xM := B.mul c0 xM
  let hMLo := B.sub (B.add (B.add (B.mul aLo supM) (B.mul bLo sumM)) c0xM) scM
  let hMHi := B.sub (B.add (B.add (B.mul aHi supM) (B.mul bHi sumM)) c0xM) scM
  band (band (B.pos hMLo) (B.pos hMHi))
    (let xCA := B.div (B.add (B.mul alphaX cA) betaX) B.two
     let xCB := B.div (B.add (B.mul alphaX cB) betaX) B.two
     let umLo := B.sub cA xCA
     let umHi := B.sub cB xCB
     let sp := B.add B.one (B.div alphaX B.two)
     let sm := B.sub B.one (B.div alphaX B.two)
     let spSdup := B.mul sp sdupM
     let smSdum := B.mul sm sdumM
     let c0Al := B.mul c0 alphaX
     let hpMLo := B.sub (B.add (B.add (B.mul aLo spSdup) (B.mul bLo smSdum)) c0Al) sdcM
     let hpMHi := B.sub (B.add (B.add (B.mul aHi spSdup) (B.mul bHi smSdum)) c0Al) sdcM
     let d2P := SD2EnclTab (B.add cA xCA) (B.add cB xCB)
     let d2M := SD2EnclTab (B.min umLo umHi) (B.max umLo umHi)
     let sp2D2P := B.mul (B.sq sp) d2P
     let sm2D2M := B.mul (B.sq sm) d2M
     let l2Lo := (B.sub (B.add (B.mul aLo sp2D2P) (B.mul bLo sm2D2M)) d2C).lowerBall
     let l2Hi := (B.sub (B.add (B.mul aHi sp2D2P) (B.mul bHi sm2D2M)) d2C).lowerBall
     band (B.pos (quadMinSym hMLo hpMLo l2Lo hC))
          (B.pos (quadMinSym hMHi hpMHi l2Hi hC)))

/-- Check a single `(c, θ)` leaf box at both `θ`-endpoints `thA, thB` and both `s`-endpoints `sLo, sHi`
(100% `Option`-free and `match`-free so `m_whnf_cache` shares all subexpressions across leaves). -/
def checkC4Leaf (sLo sHi al mu lam atSlope btInt xBot cA cB thA thB : B) (u1N u2N : Nat) : Bool :=
  let u1 := uOfNat32 u1N
  let u2 := uOfNat32 u2N
  let okU := band (band (B.pos u1) (B.lt u1 B.one)) (band (B.pos u2) (B.lt u2 B.one))
  band okU
    (let t1 := B.sqrt (B.sub B.one (B.sq u1))
     let t2 := B.sqrt (B.sub B.one (B.sq u2))
     let rml := B.sqrt (B.div mu lam)
     let c01 := B.mul rml u1
     let c02 := B.mul rml u2
     let shLo := B.div sLo fourL
     let shHi := B.div sHi fourL
     let twoLam := B.mul B.two lam
     let omAl := B.sub B.one al
     let d1 := B.div (B.sub B.one t1) twoLam
     let d2 := B.div (B.sub B.one t2) twoLam
     let c1Hi1 := B.sub (B.sub B.half (B.mul al d1)) (B.mul shHi c01)
     let c1Hi2 := B.sub (B.sub B.half (B.mul al d2)) (B.mul shHi c02)
     let c2Lo1 := B.add (B.sub B.half (B.mul omAl d1)) (B.mul shLo c01)
     let c2Lo2 := B.add (B.sub B.half (B.mul omAl d2)) (B.mul shLo c02)
     let okPos := band (band (B.pos c1Hi1) (B.pos c1Hi2)) (band (B.pos c2Lo1) (B.pos c2Lo2))
     band okPos
       (let c1Lo1 := B.sub (B.sub B.half (B.mul al d1)) (B.mul shLo c01)
        let c1Lo2 := B.sub (B.sub B.half (B.mul al d2)) (B.mul shLo c02)
        let c2Hi1 := B.add (B.sub B.half (B.mul omAl d1)) (B.mul shHi c01)
        let c2Hi2 := B.add (B.sub B.half (B.mul omAl d2)) (B.mul shHi c02)
        let aLo := B.sqrt (B.mul c1Lo1 c2Lo2)
        let bLo := B.sqrt (B.mul c2Lo1 c1Lo2)
        let aHi := B.sqrt (B.mul c1Hi1 c2Hi2)
        let bHi := B.sqrt (B.mul c2Hi1 c1Hi2)
        let c0 := B.sqrt (B.mul c01 c02)
        let cM := B.midPt cA cB
        let hC := B.max (B.sub cB cM) (B.sub cM cA)
        let scPair := SValDerivPtTab cM
        let scM := scPair.1
        let sdcM := scPair.2
        let d2C := SD2EnclTab cA cB
        let alA := B.mul thA atSlope
        let beA := B.add (B.mul xBot (B.sub B.one thA)) (B.mul thA btInt)
        band (evalHLinePairPos cA cB cM hC scM sdcM d2C alA beA aLo bLo aHi bHi c0)
          (let alB := B.mul thB atSlope
           let beB := B.add (B.mul xBot (B.sub B.one thB)) (B.mul thB btInt)
           evalHLinePairPos cA cB cM hC scM sdcM d2C alB beB aLo bLo aHi bHi c0)))

/-- Algebraic binary witness tree for 2D box `[cA, cB] × [thA, thB]`:
* `lf u1N u2N`: verify leaf `(cA, cB, thA, thB)` with 32-bit witnesses `(u1N, u2N)`
* `spC l r`: bisect `c` at `B.midPt cA cB`
* `spT l r`: bisect `θ` at `B.midPt thA thB`. -/
inductive C4Tree where
  | lf  : Nat → Nat → C4Tree
  | spC : C4Tree → C4Tree → C4Tree
  | spT : C4Tree → C4Tree → C4Tree
  deriving Repr, DecidableEq

/-- Replay a `C4Tree` over `[cA, cB] × [thA, thB]` with lambda-free `band` short-circuiting. -/
def evalC4Tree (leafFn : B → B → B → B → Nat → Nat → Bool)
    (cA cB thA thB : B) : C4Tree → Bool
  | .lf u1N u2N => leafFn cA cB thA thB u1N u2N
  | .spC l r =>
    let cM := B.midPt cA cB
    band (evalC4Tree leafFn cA cM thA thB l) (evalC4Tree leafFn cM cB thA thB r)
  | .spT l r =>
    let thM := B.midPt thA thB
    band (evalC4Tree leafFn cA cB thA thM l) (evalC4Tree leafFn cA cB thM thB r)

/-- Compositional `Prop` certificate that `[cA, cB] × [thA, thB]` is covered by `leafFn`-verified leaves. -/
inductive C4Cover (leafFn : B → B → B → B → Nat → Nat → Bool) :
    B → B → B → B → Prop where
  | tree {cA cB thA thB : B} (t : C4Tree)
      (h : evalC4Tree leafFn cA cB thA thB t = true) :
      C4Cover leafFn cA cB thA thB
  | spC {cA cB thA thB : B}
      (hL : C4Cover leafFn cA (B.midPt cA cB) thA thB)
      (hR : C4Cover leafFn (B.midPt cA cB) cB thA thB) :
      C4Cover leafFn cA cB thA thB
  | spT {cA cB thA thB : B}
      (hL : C4Cover leafFn cA cB thA (B.midPt thA thB))
      (hR : C4Cover leafFn cA cB (B.midPt thA thB) thB) :
      C4Cover leafFn cA cB thA thB

/-- Exact segment specifications `(atSlope, btInt, stripPairs)` for `segIdx = 0, 1, 2`. -/
def segSpec (segIdx : Nat) : B × B × List (B × B) :=
  match segIdx with
  | 0 =>
    (B.two, B.zero, [
      (B.ofRat 1 512, B.ofRat 1 256),
      (B.ofRat 1 256, B.ofRat 1 128),
      (B.ofRat 1 128, B.ofRat 1 64),
      (B.ofRat 1 64,  B.ofRat 1 32),
      (B.ofRat 1 32,  B.ofRat 1 16)
    ])
  | 1 =>
    (B.one, B.ofRat 1 16, [
      (B.ofRat 1 16, B.ofRat 1 8),
      (B.ofRat 1 8,  B.ofRat 3 16),
      (B.ofRat 3 16, B.ofRat 1 4),
      (B.ofRat 1 4,  B.ofRat 5 16)
    ])
  | _ =>
    (B.zero, B.ofRat 3 8, [
      (B.ofRat 5 16, B.ofRat 3 8),
      (B.ofRat 3 8,  B.ofRat 1 2)
    ])

/-- Certified Check 4 strip `[cLo, cHi] × [0, 1]` on band `(sLo, sHi, al, mu, lam)` and segment `(atSlope, btInt)`. -/
def C4StripHolds (sLo sHi al mu lam atSlope btInt cLo cHi : B) : Prop :=
  let xBot := (B.mul (SValPt cLo).lowerBall xSmallRatio).lowerBall
  band (B.pos xBot) (B.lt xBot (B.add (B.mul atSlope cLo) btInt)) = true ∧
  C4Cover (checkC4Leaf sLo sHi al mu lam atSlope btInt xBot) cLo cHi B.zero B.one

/-- Certified Check 4 strip list for one `b₄`-segment. -/
def C4StripListHolds (sLo sHi al mu lam atSlope btInt : B) : List (B × B) → Prop
  | [] => True
  | (cLo, cHi) :: sRest =>
    C4StripHolds sLo sHi al mu lam atSlope btInt cLo cHi ∧
    C4StripListHolds sLo sHi al mu lam atSlope btInt sRest

/-- Certified Check 4 segment `segIdx ∈ {0, 1, 2}` for band `b`. -/
def C4BandSegHolds (b : BandSpec) (segIdx : Nat) : Prop :=
  let (atSlope, btInt, strips) := segSpec segIdx
  C4StripListHolds (sArb b.dLo.toB) (sArb b.dHi.toB) b.al.toB b.mu.toB b.lam.toB atSlope btInt strips

/-- Complete compositional Check 4 certificate across all three `b₄`-segments for band `b`. -/
structure C4BandHolds (b : BandSpec) : Prop where
  seg0 : C4BandSegHolds b 0
  seg1 : C4BandSegHolds b 1
  seg2 : C4BandSegHolds b 2

end YuHalf.Cert.Check4Eval
