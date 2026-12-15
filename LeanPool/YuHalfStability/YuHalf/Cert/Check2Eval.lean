/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.KernelEval

/-!
# `YuHalf.Cert.Check2Eval`: Pure verifier for Check 2 (Theorem 4.20)

Pure Lean 4 core (`YuHalf.Cert.KernelEval` only — zero Mathlib imports).
Implements the exact region-by-region domain partition and positivity evaluators for Check 2
across all 19 bands. The reference implementation is
`yu_gm_090_1_bundle/cert_yu_gm_arb.py` (lines 766–1469) from the
[released high-correlation bundle](https://github.com/google-research/symmetric-q-stability-lean/releases/download/v1.0.0/yu_gm_090_1_bundle.tar.zst).

* **Region 1 (`checkReg1`)**: Corner `0 ≤ p₀ ≤ p₁ ≤ 1/256`.
* **Region 2 (`checkReg2Leaf`)**: Polar quadrant `63/64 ≤ p₀ ≤ p₁ ≤ 1` (`r ∈ [0, 1]`, `t₀ ∈ [0, 1/8]`).
* **Region 3a/3b (`checkReg3aSmoothLeaf`, `checkReg3aQuadLeaf`, `checkReg3bQuadLeaf`)**:
  Top-left strip `p₀ ∈ [0, 1/2]`, `p₁ ∈ [255/256, 1]`.
* **Region 3c (`checkReg3cLeaf`)**: Top-right strip `p₀ ∈ [1/2, 63/64]`, `p₁ ∈ [255/256, 1]`.
* **Region 4a (`checkReg4aLeaf`)**: `(m, z)` zero-division-by-`z` diagonal strip (5 root boxes).
* **Region 4b (`checkReg4bLeaf`)**: Strictly off-diagonal compact body (3 root boxes).
-/

@[expose] public section

namespace YuHalf.Cert.Check2Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval

/-- Algebraic binary witness tree for 3D box `[a0, b0] × [a1, b1] × [a2, b2]`:
* `lf tag`: verify leaf box with method tag `0..3`
* `spX l r`: bisect coordinate 0 at `B.midPt a0 b0`
* `spY l r`: bisect coordinate 1 at `B.midPt a1 b1`
* `spZ l r`: bisect coordinate 2 at `B.midPt a2 b2`. -/
inductive C2Tree where
  | lf  : Nat → C2Tree
  | spX : C2Tree → C2Tree → C2Tree
  | spY : C2Tree → C2Tree → C2Tree
  | spZ : C2Tree → C2Tree → C2Tree
  deriving Repr, DecidableEq

/-- Replay a `C2Tree` over `[a0, b0] × [a1, b1] × [a2, b2]` with lambda-free `band` short-circuiting. -/
def evalC2Tree (leafFn : B → B → B → B → B → B → Nat → Bool)
    (a0 b0 a1 b1 a2 b2 : B) : C2Tree → Bool
  | .lf tag => leafFn a0 b0 a1 b1 a2 b2 tag
  | .spX l r =>
    let m0 := B.midPt a0 b0
    band (evalC2Tree leafFn a0 m0 a1 b1 a2 b2 l) (evalC2Tree leafFn m0 b0 a1 b1 a2 b2 r)
  | .spY l r =>
    let m1 := B.midPt a1 b1
    band (evalC2Tree leafFn a0 b0 a1 m1 a2 b2 l) (evalC2Tree leafFn a0 b0 m1 b1 a2 b2 r)
  | .spZ l r =>
    let m2 := B.midPt a2 b2
    band (evalC2Tree leafFn a0 b0 a1 b1 a2 m2 l) (evalC2Tree leafFn a0 b0 a1 b1 m2 b2 r)

/-- Compositional `Prop` certificate that `[a0, b0] × [a1, b1] × [a2, b2]` is covered by `leafFn`-verified leaves.
Allows large trees to be split into small (`≤ 128`-leaf) `decide +kernel` subtree lemmas with zero `.olean` data bloat! -/
inductive C2Cover (leafFn : B → B → B → B → B → B → Nat → Bool) :
    B → B → B → B → B → B → Prop where
  | tree {a0 b0 a1 b1 a2 b2 : B} (t : C2Tree)
      (h : evalC2Tree leafFn a0 b0 a1 b1 a2 b2 t = true) :
      C2Cover leafFn a0 b0 a1 b1 a2 b2
  | spX {a0 b0 a1 b1 a2 b2 : B}
      (hL : C2Cover leafFn a0 (B.midPt a0 b0) a1 b1 a2 b2)
      (hR : C2Cover leafFn (B.midPt a0 b0) b0 a1 b1 a2 b2) :
      C2Cover leafFn a0 b0 a1 b1 a2 b2
  | spY {a0 b0 a1 b1 a2 b2 : B}
      (hL : C2Cover leafFn a0 b0 a1 (B.midPt a1 b1) a2 b2)
      (hR : C2Cover leafFn a0 b0 (B.midPt a1 b1) b1 a2 b2) :
      C2Cover leafFn a0 b0 a1 b1 a2 b2
  | spZ {a0 b0 a1 b1 a2 b2 : B}
      (hL : C2Cover leafFn a0 b0 a1 b1 a2 (B.midPt a2 b2))
      (hR : C2Cover leafFn a0 b0 a1 b1 (B.midPt a2 b2) b2) :
      C2Cover leafFn a0 b0 a1 b1 a2 b2

/-! ## Global Check 2 Domain Constants & Precomputed Corner Enclosures -/

/-- Subdivision threshold for the first corner region. -/
def delta0 : B := B.ofRat 1 256
/-- Upper limit on the second transformed coordinate of the corner region. -/
def t1Corner : B := B.ofRat 1 16
/-- Subdivision threshold used at the opposite boundary. -/
def delta1 : B := B.ofRat 1 256
/-- Profile cutoff for switching to the quadratic bound. -/
def pQuad : B := B.ofRat 63 64
/-- Transformed-coordinate cutoff for the quadratic bound. -/
def tQuad : B := B.ofRat 1 8
/-- Central value of the profile coordinate. -/
def pMid : B := B.half

/-- Corner evaluation constants for the low-noise formula. -/
def cD0 : CornerConsts := precomputeCornerConsts t1Corner 8
/-- Corner evaluation constants for the small-coordinate formula. -/
def cT0Small : CornerConsts := precomputeCornerConsts (B.ofRat 1 64) 4
/-- Corner evaluation constants at the center of the profile. -/
def cHalf : CornerConsts :=
  precomputeCornerConsts (B.add (B.div B.one (B.sqrt B.two)) (B.ofRat 1 1000)).upperBall 16

/-- Pre-evaluated `CornerConsts` literals (verified equal to `cD0`, `cT0Small`, `cHalf` by `decide +kernel`),
preventing Lean's kernel WHNF from re-running 4–16 Taylor jet loops at every leaf! -/
def fastCD0 : CornerConsts :=
  { w0Lo := ⟨6277101735386680763835789423340518148329505747590628870104, 8047090806471791980454942486, true⟩
    w0Hi := ⟨6277101735386680763835789423419519805267240171711761990994, 7997364242541342444269814885, true⟩
    phi1Hi := ⟨6277101735386680763835789423638884367336078646346606571090, 7960991468612570037706097499, true⟩
    psiHi := ⟨6277101735386680763835789423496411446332406975166102449538, 3982905399907132432498857120, true⟩
    cgHi := ⟨6277101735386680763835789423300240147241167840978619198840, 290058921371855868885876931, true⟩
    cqLo := ⟨6277101735386680763835789423276960069186240575374705020182, 898904287716508090025823773, true⟩ }

/-- Dyadic enclosures of the precomputed small-coordinate corner constants. -/
def fastCT0Small : CornerConsts :=
  { w0Lo := ⟨6277101735386680763835789423401807012171354781239633422562, 3974823983966269031075859601, true⟩
    w0Hi := ⟨6277101735386680763835789423423254754843880516353631442945, 3964068516587640796346638969, true⟩
    phi1Hi := ⟨6277101735386680763835789423642662832585969433660253153665, 3977402193099124179780095808, true⟩
    psiHi := ⟨6277101735386680763835789423498304282546114305501969583997, 1996777943308950555319713980, true⟩
    cgHi := ⟨6277101735386680763835789423300379985106788948656545545889, 143938557624946442636561086, true⟩
    cqLo := ⟨6277101735386680763835789423284075493594191669641694783435, 431895202340009284074680980, true⟩ }

/-- Dyadic enclosures of the precomputed central corner constants. -/
def fastCHalf : CornerConsts :=
  { w0Lo := ⟨6277101735386680763835789423262979866857185312606805617654, 48744271970248565561123068280, true⟩
    w0Hi := ⟨6277101735386680763835789423396154284609413838975873096924, 56090995757680452136471735832, true⟩
    phi1Hi := ⟨6277101735386680763835789423606824295499155430053347671556, 45586836747568473318659599109, true⟩
    psiHi := ⟨6277101735386680763835789423480269511740360279186710739205, 22092851013437888622253876069, true⟩
    cgHi := ⟨6277101735386680763835789423299023467573870453388238511646, 1762210601860887063514894398, true⟩
    cqLo := ⟨6277101735386680763835789423253226358489085161559326984922, 15585319917564671725334272517, true⟩ }

theorem fastCD0_eq : fastCD0 = cD0 := by decide +kernel
theorem fastCT0Small_eq : fastCT0Small = cT0Small := by decide +kernel
theorem fastCHalf_eq : fastCHalf = cHalf := by decide +kernel

/-! ## Region 1: Corner `0 ≤ p₀ ≤ p₁ ≤ 1/256` -/

/-- Verify the two-point inequality in the corner region of Check 2. -/
def checkReg1 (al mu : B) : Bool :=
  let num := B.mul (B.mul (B.mul B.two fastCD0.w0Lo) (B.mul al (B.sq cL)))
               (B.sub fourL (B.mul t1Corner fastCD0.psiHi))
  let lb00 := B.div (B.div num (B.sq fastCD0.phi1Hi)) t1Corner
  B.lt mu lb00

/-! ## Region 2: Polar Quadrant `63/64 ≤ p₀ ≤ p₁ ≤ 1` (`r ∈ [0, 1]`, `t₀ ∈ [0, 1/8]`) -/

/-- Verify a pair-inequality box in region 2 using its certificate tag. -/
def checkReg2Leaf (al mu lam c11Amgm r0 r1 t0a t0b dlS dhS : B) (tag : Nat) : Bool :=
  let kloS := KOdeArb dlS
  if tag == 0 || tag == 1 then
    if B.le t0b (B.ofRat 1 64) then
      let r := B.hull r0 r1
      let t0 := B.hull t0a t0b
      let kd := KdRArb r dhS
      let onePlusR := B.add B.one r
      let oneMinusR := B.sub B.one r
      let oneMinusR2 := B.sub B.one (B.sq r)
      let lamBRaw :=
        if B.exactEq dlS B.zero then B.zero
        else
          B.sub
            (B.mul (B.mul (B.mul lam dlS) (B.sub B.one dlS))
              (B.mul (B.sq oneMinusR2) kd))
            (B.div
              (B.mul (B.mul (B.mul lam fastCT0Small.w0Hi) (B.mul dhS (B.sq t0)))
                (B.mul onePlusR (B.sq oneMinusR)))
              B.four)
      let lamB := if B.nonneg lamBRaw then lamBRaw else B.zero
      let shFac := B.sub B.one (B.mul (B.mul (B.div fastCT0Small.cqLo B.two) t0) onePlusR)
      let dFac1 := B.sub (B.mul (B.mul B.four (B.sq onePlusR)) kd)
        (B.div (B.mul (B.mul fastCT0Small.w0Hi (B.sq t0)) onePlusR) (B.sub B.one dhS))
      let alLin := B.add (B.mul al r) (B.sub B.one al)
      let cgFac := B.sub B.one (B.mul fastCT0Small.cgHi t0)
      if tag == 0 then
        let sFac1 := B.add (B.mul alLin cgFac) lamB
        let lb := B.div (B.mul (B.mul kloS (B.sq cL)) (B.mul dFac1 sFac1)) (B.sq shFac)
        band (B.pos shFac) (band (B.nonneg dFac1) (B.lt mu lb))
      else
        if B.pos r0 then
          let qHi := B.div (B.mul (B.mul dhS (B.sub B.one dhS))
            (B.sq (B.sub B.one (B.sq r0)))) (B.sq r0)
          let sq1q := B.sqrt (B.add B.one qHi)
          let f1 := B.div (B.add B.one sq1q) B.two
          let f2 := B.div (B.add B.one (B.sqrt (B.add B.one (B.div (B.sub sq1q B.one) B.two)))) B.two
          let prodLo := B.div B.one (B.mul f1 f2)
          let remD := B.div (B.mul (B.mul (B.mul fastCT0Small.w0Hi (B.sq t0)) onePlusR) alLin)
            (B.sub B.one dhS)
          let num2 := B.add (B.sub (B.mul (B.mul prodLo c11Amgm) cgFac) remD) (B.mul dFac1 lamB)
          let lb2 := B.div (B.mul (B.mul kloS (B.sq cL)) num2) (B.sq shFac)
          band (B.pos shFac) (band (B.nonneg dFac1) (B.lt mu lb2))
        else
          false
    else
      false
  else if tag == 2 then
    if band (B.pos t0a) (B.le t0b tQuad) then
      let r := B.hull r0 r1
      let kd := KdRArb r dhS
      let p0Iv := B.hull (B.sub B.one (B.sq t0b)) (B.sub B.one (B.sq t0a))
      let p1Iv := B.hull (B.sub B.one (B.sq (B.mul r1 t0b))) (B.sub B.one (B.sq (B.mul r0 t0a)))
      let kdPq := KdAbArb p0Iv p1Iv dhS
      let twIv := B.hull (B.mul r0 t0a) t0b
      let (pj0, pj1, pj2) := psiJet twIv
      let w0w := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twIv) pj1))
        (B.mul (B.sq twIv) pj2)) B.four
      let w0wHi := w0w.upperBall
      let rem1 := (B.div (B.mul w0wHi (B.sq t0b))
        (B.mul (B.sub B.one dhS) (B.add B.one r0))).upperBall
      let remUse :=
        if B.pos r0 then
          B.min rem1 (B.div (B.mul (B.mul t0b (B.sq t0b)) w0wHi)
            (B.mul B.two (B.mul r0 t0a))).upperBall
        else
          rem1
      let t0a3 := B.mul t0a (B.sq t0a)
      let dPol := B.sub (B.add (B.mul B.four kd.lowerBall) (B.mul (B.mul B.four t0a3) kdPq.lowerBall)) remUse
      if B.pos dPol then
        let gRtLo := (gtildeVal (B.mul r1 t0b)).lowerBall
        let gTLo := (gtildeVal t0b).lowerBall
        let sPol := B.add (B.mul (B.mul al r0) gRtLo) (B.mul (B.sub B.one al) gTLo)
        let lamPol :=
          if B.exactEq dlS B.zero then B.zero
          else
            B.mul (B.mul (B.mul lam dlS) (B.sub B.one dlS))
              (B.mul (B.sq (B.sub B.one (B.sq r1))) dPol)
        let denSqrt := B.add (B.sqrt (B.sub B.one (B.sq t0a)))
          (B.sqrt (B.sub B.one (B.sq (B.mul r0 t0a))))
        let shPolHi := B.add
          (B.sub (B.div B.one (B.mul cL (B.add B.one r0))) (B.div t0a (B.mul cL denSqrt)))
          (B.mul t0b (B.sub B.one (B.div (GDerivPt (B.sq t0b)).lowerBall fourL)))
        let lbB := B.div (B.mul (B.mul (B.div kloS B.four) dPol) (B.add sPol lamPol)) (B.sq shPolHi)
        band (B.pos shPolHi) (B.lt mu lbB)
      else
        false
    else
      false
  else
    false

/-! ## Region 3a Smooth (`d_lo ≥ 0.005`): Centered Form on `(s₀, s_v, d)` -/

/-- Verify a region 3a box using the smooth bound for the pair inequality. -/
def checkReg3aSmoothLeaf (al mu lam s0a s0b sva svb da db : B) (_tag : Nat) : Bool :=
  let s0Lo := s0a.lowerBall
  let s0Hi := s0b.upperBall
  let svLo := sva.lowerBall
  let svHi := svb.upperBall
  let daLo := da.lowerBall
  let dbHi := db.upperBall
  let s0m := B.midPt s0Lo s0Hi
  let svm := B.midPt svLo svHi
  let dm := B.midPt daLo dbHi
  let hs0 := B.max (B.sub s0Hi s0m).upperBall (B.sub s0m s0Lo).upperBall
  let hsv := B.max (B.sub svHi svm).upperBall (B.sub svm svLo).upperBall
  let hd := B.max (B.sub dbHi dm).upperBall (B.sub dm daLo).upperBall
  let p0m := B.sq s0m
  let p1m := B.sub B.one (B.sq svm)
  let zm := B.sub p1m p0m
  let g0m := GArb p0m
  let g1m := GArb p1m
  let dmVal := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dm zm)))
    (GArb (B.sub p1m (B.mul dm zm)))) g0m) g1m) B.two
  let spm := B.add (B.mul al g1m) (B.mul (B.sub B.one al) g0m)
  let shm := B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))
  let sm := sArb dm
  let pmVal := B.sub (B.mul dmVal (B.add spm (B.mul lam dmVal)))
    (B.mul mu (B.mul (B.sq sm) (B.sq shm)))
  let p0a := (B.sq s0Lo).lowerBall
  let p0b := (B.sq s0Hi).upperBall
  let va := (B.sq svLo).lowerBall
  let vb := (B.sq svHi).upperBall
  let p1a := (B.sub B.one vb).lowerBall
  let p1b := (B.sub B.one va).upperBall
  let zLoPt := B.sub p1a p0b
  let zHiPt := B.sub p1b p0a
  let dLoVal := (B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul daLo zLoPt)))
    (GArb (B.sub p1a (B.mul daLo zLoPt)))) (GArb p0b)) (GArb p1a)) B.two).lowerBall
  let dHiVal := (B.div (B.sub (B.sub (B.add (GArb (B.add p0a (B.mul dbHi zHiPt)))
    (GArb (B.sub p1b (B.mul dbHi zHiPt)))) (GArb p0a)) (GArb p1b)) B.two).upperBall
  if band (B.pos pmVal) (band (B.pos dLoVal) (B.lt p0b p1a)) then
    let s0Iv := B.hull s0Lo s0Hi
    let svIv := B.hull svLo svHi
    let dIv := B.hull daLo dbHi
    let dBigIv := B.hull dLoVal dHiVal
    let pdLo := (B.add (B.mul (B.sub B.one daLo) p0a) (B.mul daLo p1a)).lowerBall
    let pdHi := (B.add (B.mul (B.sub B.one dbHi) p0b) (B.mul dbHi p1b)).upperBall
    let p1dLo := (B.add (B.mul dbHi p0a) (B.mul (B.sub B.one dbHi) p1a)).lowerBall
    let p1dHi := (B.add (B.mul daLo p0b) (B.mul (B.sub B.one daLo) p1b)).upperBall
    if band (B.pos pdLo) (B.lt p1dHi B.one) then
      let gpPd := GDerivSafe pdLo pdHi
      let gpP1d := GDerivSafe p1dLo p1dHi
      let gp0 := GDerivSafe p0a p0b
      let gpv := GDerivSafe va vb
      let dg0Ds0 := B.mul (B.mul B.two s0Iv) gp0
      let dg1Dsv := B.sub (B.mul B.four (B.sub B.one (B.div svIv (B.sqrt (B.sub B.one (B.sq svIv))))))
        (B.mul (B.mul B.two svIv) gpv)
      let dDDs0 := B.mul s0Iv (B.sub (B.add (B.mul (B.sub B.one dIv) gpPd) (B.mul dIv gpP1d)) gp0)
      let dDDsv := B.sub (B.mul (B.neg svIv) (B.add (B.mul dIv gpPd) (B.mul (B.sub B.one dIv) gpP1d)))
        (B.div dg1Dsv B.two)
      let zIv := B.hull zLoPt zHiPt
      let dDDd := B.div (B.mul zIv (B.sub gpPd gpP1d)) B.two
      let dSpDs0 := B.mul (B.sub B.one al) dg0Ds0
      let dSpDsv := B.mul al dg1Dsv
      let dshDs0 := B.mul (B.mul (B.neg B.two) s0Iv) (B.sub B.one (B.div gp0 fourL))
      let dshDsv := B.sub (B.mul (B.neg B.two) svIv) (B.div dg1Dsv fourL)
      let g0Iv := GValEncl p0a p0b
      let g1Iv := GValEncl p1a p1b
      let spIv := B.add (B.mul al g1Iv) (B.mul (B.sub B.one al) g0Iv)
      let shIv := shEnclNonneg p0a p0b p1a p1b
      let sIv := B.hull (sArb daLo).lowerBall (sArb dbHi).upperBall
      let sPrimeIv := B.sub (B.div B.one (B.sqrt dIv)) (B.div B.one (B.sqrt (B.sub B.one dIv)))
      let dtFac := B.add spIv (B.mul (B.mul B.two lam) dBigIv)
      let twoMuS2Sh := B.mul (B.mul B.two mu) (B.mul (B.sq sIv) shIv)
      let dPDs0 := B.sub (B.add (B.mul dtFac dDDs0) (B.mul dBigIv dSpDs0)) (B.mul twoMuS2Sh dshDs0)
      let dPDsv := B.sub (B.add (B.mul dtFac dDDsv) (B.mul dBigIv dSpDsv)) (B.mul twoMuS2Sh dshDsv)
      let dPDd := B.sub (B.mul dtFac dDDd)
        (B.mul (B.mul B.two mu) (B.mul (B.mul sIv sPrimeIv) (B.sq shIv)))
      let rad := B.add (B.mul dPDs0.absMax hs0) (B.add (B.mul dPDsv.absMax hsv) (B.mul dPDd.absMax hd))
      let pLo := B.sub pmVal.lowerBall rad
      B.pos pLo
    else
      false
  else
    false

/-! ## Region 3a/3b Quad (`d_lo < 0.005`): Quadratic Enclosures in `√d` and `√(1 - p₁)` -/

/-- Verify a region 3a box using the quadratic bound for the pair inequality. -/
def checkReg3aQuadLeaf (al mu lam p0a p0b ta tb dlS dhS : B) (tag : Nat) : Bool :=
  if tag == 0 then
    B.lt delta1 (B.mul ta dlS)
  else if tag == 1 then
    let dhEff := if B.pos ta then (B.min dhS (B.div delta1 ta).upperBall).upperBall else dhS
    if B.lt dhEff dlS then
      true
    else
      let vLo := B.mul ta dlS
      let vHiRaw := B.mul tb dhEff
      let vHi := if B.lt delta1 vHiRaw then delta1 else vHiRaw
      if B.lt delta1 vLo then
        true
      else
        let p1Lo := B.sub B.one vHi
        let p1Hi := B.sub B.one vLo
        let zLo := B.sub p1Lo p0b
        let zHi := B.sub p1Hi p0a
        let sdLo := B.sqrtNonneg dlS
        let sdHi := B.sqrtNonneg dhEff
        let z0Lo := B.sub B.one p0b
        let aD := B.div (B.mul B.two z0Lo) (B.add (B.sqrt (B.add tb z0Lo)) (B.sqrtNonneg tb))
        let gpLo := (GDerivPt (B.add p0b (B.mul dhEff zHi))).lowerBall
        let cSqrtHi := (B.div B.four (B.add (B.sqrt p1Lo)
          (B.sqrt (B.sub p1Lo (B.mul dhEff zHi))))).upperBall
        let bD := B.add (B.mul (B.div zHi B.two) (B.sub (B.add fourL cSqrtHi) gpLo))
          (B.div (B.mul tb sdHi) (B.sqrt (B.add ta zLo)))
        let g0Lo := (GValEncl p0a p0b).lowerBall
        let g0OverSd := if band (B.pos g0Lo) (B.pos sdHi) then B.div g0Lo sdHi else B.zero
        let aS := B.add (B.mul (B.mul B.four al) (B.sqrtNonneg ta)) (B.mul (B.sub B.one al) g0OverSd)
        let bS := B.mul (B.mul B.four al) (B.mul fastCD0.cgHi ta)
        let aSh := B.sub B.one (B.sub p0a (B.div (GArb p0a) fourL))
        let bShRaw := B.mul (B.div (B.sqrtNonneg ta) cL)
          (B.sub B.one (B.mul fastCD0.cgHi (B.sqrtNonneg vHi)))
        let bSh := if B.nonneg bShRaw then bShRaw else B.zero
        let ds2Lo := dOverS2Arb dlS
        let okPos :=
          band (B.nonneg bD)
            (band (B.pos (B.sub aD (B.mul bD sdHi)))
              (band (B.nonneg (B.sub aS (B.mul bS sdHi)))
                (B.pos (B.sub aSh (B.mul bSh sdHi)))))
        let aT := B.add aS (B.mul lam aD)
        let bT := B.add bS (B.mul lam bD)
        let q0 := B.sub (B.mul ds2Lo (B.mul aD aT)) (B.mul mu (B.sq aSh))
        let q1 := B.add (B.neg (B.mul ds2Lo (B.add (B.mul aD bT) (B.mul bD aT))))
          (B.mul (B.mul B.two mu) (B.mul aSh bSh))
        let q2 := B.sub (B.mul ds2Lo (B.mul bD bT)) (B.mul mu (B.sq bSh))
        let pMin := quadMinInterval q0 q1 q2 sdLo sdHi
        band okPos (B.pos pMin)
  else
    false

/-- Verify a region 3b box using its certified noise and ratio bounds. -/
def checkReg3bQuadLeaf (al mu p0a p0b va vb dLo dHi : B) (tag : Nat) : Bool :=
  if tag == 0 then
    B.lt vb (B.mul (B.ofInt 1024) dLo)
  else if tag == 1 then
    let sratHi := B.ofRat 1 1024
    let ds2Lo := dOverS2Arb dLo
    let p1Lo := B.sub B.one vb
    let p1Hi := B.sub B.one va
    let zHi := B.sub p1Hi p0a
    let svLo := B.sqrtNonneg va
    let svHi := B.sqrtNonneg vb
    let z0Lo := B.sub B.one p0b
    let aD := B.div (B.mul B.two z0Lo)
      (B.add (B.sqrt (B.add B.one (B.mul sratHi z0Lo))) B.one)
    let gpLo := (GDerivPt (B.add p0b (B.mul dHi zHi))).lowerBall
    let cSqrtHi := (B.div B.four (B.add (B.sqrt p1Lo)
      (B.sqrt (B.sub p1Lo (B.mul dHi zHi))))).upperBall
    let bD := B.add (B.mul (B.div zHi B.two) (B.sub (B.add fourL cSqrtHi) gpLo)) svHi
    let g0Lo := (GValEncl p0a p0b).lowerBall
    let g0OverSv := if band (B.pos g0Lo) (B.pos svHi) then B.div g0Lo svHi else B.zero
    let aS := B.add (B.mul B.four al) (B.mul (B.sub B.one al) g0OverSv)
    let bS := B.mul (B.mul B.four al) fastCD0.cgHi
    let aSh := B.sub B.one (B.sub p0a (B.div (GArb p0a) fourL))
    let bShRaw := B.mul (B.div B.one cL) (B.sub B.one (B.mul fastCD0.cgHi svHi))
    let bSh := if B.nonneg bShRaw then bShRaw else B.zero
    let okPos :=
      band (B.nonneg bD)
        (band (B.pos (B.sub aD (B.mul bD svHi)))
          (band (B.nonneg (B.sub aS (B.mul bS svHi)))
            (B.pos (B.sub aSh (B.mul bSh svHi)))))
    let q0 := B.sub (B.mul ds2Lo (B.mul aD aS)) (B.mul mu (B.sq aSh))
    let q1 := B.add (B.neg (B.mul ds2Lo (B.add (B.mul aD bS) (B.mul bD aS))))
      (B.mul (B.mul B.two mu) (B.mul aSh bSh))
    let q2 := B.sub (B.mul ds2Lo (B.mul bD bS)) (B.mul mu (B.sq bSh))
    let pMin := quadMinInterval q0 q1 q2 svLo svHi
    band okPos (B.pos pMin)
  else
    false

/-! ## Region 3c: Top-Right Strip `p₀ ∈ [1/2, 63/64]`, `p₁ ∈ [255/256, 1]` -/

/-- Verify a pair-inequality box in region 3c. -/
def checkReg3cLeaf (al mu lam p0a p0b p1a p1b dlB dhB : B) (tag : Nat) : Bool :=
  if tag == 0 then
    if band (B.pos dlB) (B.lt p0b p1a) then
      let zPt := B.sub p1a p0b
      let dHiPt := B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul dhB zPt)))
        (GArb (B.sub p1a (B.mul dhB zPt)))) (GArb p0b)) (GArb p1a)) B.two
      let dOverD := B.div dHiPt.lowerBall dhB
      let g0Lo := (GValEncl p0a p0b).lowerBall
      let g1Lo := (GValEncl p1a p1b).lowerBall
      let spLo := B.add (B.mul al g1Lo) (B.mul (B.sub B.one al) g0Lo)
      let dLoC := B.mul dlB dOverD
      let shHi := (shEnclNonneg p0a p0b p1a p1b).upperBall
      let lbDir := B.div (B.mul (B.mul (dOverS2Arb dlB) dOverD)
        (B.add spLo (B.mul lam dLoC))) (B.sq shHi)
      band (B.pos dOverD) (band (B.pos shHi) (B.lt mu lbDir))
    else
      false
  else if tag == 1 then
    if B.lt p0b p1a then
      let uLo := B.sub B.one p0b
      let uHi := B.sub B.one p0a
      let vLo := B.sub B.one p1b
      let vHi := B.sub B.one p1a
      let kdUv := KdAbArb (B.hull vLo vHi) (B.hull uLo uHi) dhB
      let kdPq := KdAbArb (B.hull p0a p0b) (B.hull p1a p1b) dhB
      let dOverDz2 := B.sub (B.add (B.mul B.four kdUv.lowerBall) (B.mul B.four kdPq.lowerBall))
        (B.div fastCHalf.w0Hi (B.mul (B.sub B.one dhB) (B.add (B.sqrtNonneg uLo) (B.sqrtNonneg vLo))))
      let g0Lo := (GValEncl p0a p0b).lowerBall
      let g1Lo := (GValEncl p1a p1b).lowerBall
      let spLo := B.add (B.mul al g1Lo) (B.mul (B.sub B.one al) g0Lo)
      let dLoC :=
        if B.exactEq dlB B.zero then B.zero
        else B.mul (B.mul dlB (B.sub B.one dlB)) (B.mul (B.sq (B.sub p1a p0b)) dOverDz2)
      let shZ1 := (B.div (shEnclNonneg p0a p0b p1a p1b).upperBall (B.sub p1a p0b)).upperBall
      let shZ2 := (B.add
        (B.sub (B.div B.one (B.mul cL (B.add (B.sqrtNonneg uLo) (B.sqrtNonneg vLo))))
               (B.div B.one (B.mul cL (B.add (B.sqrtNonneg p0b) (B.sqrtNonneg p1b)))))
        (B.sub B.one (B.div (GDerivPt uHi).lowerBall fourL))).upperBall
      let shZ := B.min shZ1 shZ2
      let lbK := B.div (B.mul (B.mul (B.div (KOdeArb dlB) B.four) dOverDz2)
        (B.add spLo (B.mul lam dLoC))) (B.sq shZ)
      band (B.pos dOverDz2) (band (B.pos shZ) (B.lt mu lbK))
    else
      false
  else
    false

/-! ## Region 4a: `(m, z)` Diagonal Strip -/

/-- Profile enclosures that depend only on the two spatial intervals of a region 4a leaf. -/
structure Reg4aProfile where
  /-- The profile value at the midpoint of the lower probability coordinate. -/
  g0m : B
  /-- The profile value at the midpoint of the upper probability coordinate. -/
  g1m : B
  /-- The enclosure of the second Taylor coefficient on the combined probability interval. -/
  c2 : B
  /-- The enclosure of the third Taylor coefficient on the combined probability interval. -/
  c3 : B
  /-- The enclosure of the fourth Taylor coefficient on the combined probability interval. -/
  c4 : B
  /-- The profile derivative enclosure on the combined probability interval. -/
  gpW : B
  /-- The profile value enclosure on the upper probability interval. -/
  g1 : B
  /-- The profile value enclosure on the lower probability interval. -/
  g0 : B
  /-- The profile derivative enclosure on the lower probability interval. -/
  gp0 : B
  /-- The profile derivative enclosure on the upper probability interval. -/
  gp1 : B
  deriving Repr, DecidableEq

/-- Evaluate the noise-independent profile enclosures used by the derivative bound. -/
def reg4aProfile (ma mb za zb : B) : Reg4aProfile :=
  let mm := B.midPt ma mb
  let zm := B.midPt za zb
  let p0m := B.sub mm (B.div zm B.two)
  let p1m := B.add mm (B.div zm B.two)
  let p0Lo := B.sub ma (B.div zb B.two)
  let p0Hi := B.sub mb (B.div za B.two)
  let p1Lo := B.add ma (B.div za B.two)
  let p1Hi := B.add mb (B.div zb B.two)
  let tw := GTaylor4 (B.hull p0Lo p1Hi)
  ⟨GArb p0m, GArb p1m, tw.c2, tw.c3, tw.c4, GDerivSafe p0Lo p1Hi,
    GValEncl p1Lo p1Hi, GValEncl p0Lo p0Hi, GDerivSafe p0Lo p0Hi, GDerivSafe p1Lo p1Hi⟩

/-- Verify the centered bound for a region 4a leaf using its spatial profile. -/
def checkReg4aCentered (bounds : Reg4aProfile) (al mu ma mb za zb dlB dhB : B) : Bool :=
  let mm := B.midPt ma mb
  let zm := B.midPt za zb
  let hm := B.max (B.sub mb mm) (B.sub mm ma)
  let hz := B.max (B.sub zb zm) (B.sub zm za)
  let p0m := B.sub mm (B.div zm B.two)
  let p1m := B.add mm (B.div zm B.two)
  let g0m := bounds.g0m
  let g1m := bounds.g1m
  let fzm := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dhB zm)))
    (GArb (B.sub p1m (B.mul dhB zm)))) g0m) g1m) (B.mul (B.mul B.two dhB) (B.sq zm))
  let spm := B.add (B.mul al g1m) (B.mul (B.sub B.one al) g0m)
  let shzm := B.div (B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))) zm
  let ds2LoB := dOverS2Arb dlB
  let qm := B.sub (B.mul ds2LoB (B.mul fzm spm)) (B.mul mu (B.sq shzm))
  if B.pos qm then
    let gppIv := B.mul B.two bounds.c2
    let g3Iv := B.mul B.six bounds.c3
    let g4Abs := (B.mul (B.ofInt 24) bounds.c4).absMax
    let g3Abs := g3Iv.absMax
    let negGppHalf := B.div (B.neg gppIv) B.two
    let fzIv := B.hull (B.mul (B.sub B.one dhB) negGppHalf) negGppHalf
    let gpW := bounds.gpW
    let shzIv := B.sub B.one (B.div gpW fourL)
    let spIv := B.add (B.mul al bounds.g1) (B.mul (B.sub B.one al) bounds.g0)
    let negG3Half := B.div (B.neg g3Iv) B.two
    let dFzDm := B.hull (B.mul (B.sub B.one dhB) negG3Half) negG3Half
    let dFzDzRad := B.mul (B.div zb (B.ofInt 24)) g4Abs
    let dFzDz := B.hull (B.neg dFzDzRad) dFzDzRad
    let dShzDm := B.div (B.neg gppIv) fourL
    let dShzDzRad := B.mul (B.div zb (B.mul (B.ofInt 48) cL)) g3Abs
    let dShzDz := B.hull (B.neg dShzDzRad) dShzDzRad
    let gp0 := bounds.gp0
    let gp1 := bounds.gp1
    let dSpDm := B.add (B.mul al gp1) (B.mul (B.sub B.one al) gp0)
    let dSpDz := B.div (B.sub (B.mul al gp1) (B.mul (B.sub B.one al) gp0)) B.two
    let dQDm := B.sub (B.mul ds2LoB (B.add (B.mul dFzDm spIv) (B.mul fzIv dSpDm)))
      (B.mul (B.mul B.two mu) (B.mul shzIv dShzDm))
    let dQDz := B.sub (B.mul ds2LoB (B.add (B.mul dFzDz spIv) (B.mul fzIv dSpDz)))
      (B.mul (B.mul B.two mu) (B.mul shzIv dShzDz))
    let rad := B.add (B.mul dQDm.absMax hm) (B.mul dQDz.absMax hz)
    B.pos (B.sub qm.lowerBall rad)
  else
    false

/-- Replay a region 4a leaf with the supplied noise-independent profile evaluator. -/
def checkReg4aLeafWith (profile : B → B → B → B → Reg4aProfile)
    (al mu ma mb za zb dlB dhB : B) (tag : Nat) : Bool :=
  let zm := B.midPt za zb
  let p0Lo := B.sub ma (B.div zb B.two)
  let p1Hi := B.add mb (B.div zb B.two)
  let wIv := B.hull p0Lo p1Hi
  if band (B.pos p0Lo) (band (B.lt p1Hi B.one) (band (B.pos zm) (B.pos dhB))) then
    if tag == 0 then
      checkReg4aCentered (profile ma mb za zb) al mu ma mb za zb dlB dhB
    else if tag == 1 then
      let m20 :=
        if B.le p1Hi (B.ofRat 1 16) then
          let twS := B.hull (B.sqrt p0Lo) (B.sqrt p1Hi)
          let (pj0, pj1, pj2) := psiJet twS
          let w0d := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twS) pj1))
            (B.mul (B.sq twS) pj2)) B.four
          B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))
        else
          B.div (B.neg (GJet wIv).2.2).lowerBall B.two
      let sh0 := B.sub B.one (B.div (GDerivPt p1Hi).lowerBall fourL)
      let gWLo := (GValEncl p0Lo p1Hi).lowerBall
      let lb0 := B.div (B.mul (B.div (KOdeArb dlB) B.four) (B.mul m20 gWLo)) (B.sq sh0)
      band (B.pos m20) (band (B.pos sh0) (band (B.pos gWLo) (B.lt mu lb0)))
    else
      false
  else
    false

/-- Verify a near-diagonal pair-inequality box in region 4a. -/
def checkReg4aLeaf (al mu ma mb za zb dlB dhB : B) (tag : Nat) : Bool :=
  checkReg4aLeafWith reg4aProfile al mu ma mb za zb dlB dhB tag

/-! ## Region 4b: Strictly Off-Diagonal Compact Body -/

/-- Replay a region 4b box through the supplied interval value and derivative enclosures. -/
def checkReg4bLeafWith
    (values derivatives : B → B → B)
    (al mu lam p0a p0b p1a p1b dlB dhB : B) (tag : Nat) : Bool :=
  if tag == 0 then
    B.le p1b p0a
  else if tag == 1 then
    let zMaxBox := B.sub p1b p0a
    let mMinBox := B.div (B.add p0a p1a) B.two
    let mMaxBox := B.div (B.add p0b p1b) B.two
    let inMid := band (B.le (B.ofRat 1 8) mMinBox)
      (band (B.le mMaxBox (B.ofRat 7 8)) (B.le zMaxBox (B.ofRat 1 16)))
    let inHi := band (B.le (B.ofRat 1 32) mMinBox)
      (band (B.le mMaxBox (B.ofRat 31 32)) (B.le zMaxBox (B.ofRat 1 128)))
    let inSm := band (B.le (B.ofRat 3 1024) mMinBox)
      (band (B.le mMaxBox (B.ofRat 1009 1024)) (B.le zMaxBox (B.ofRat 1 512)))
    bor inMid (bor inHi inSm)
  else if tag == 2 then
    if band (B.lt p0b p1a) (band (B.nonneg p0a) (band (B.le p1b B.one) (B.pos dhB))) then
      let zPt := B.sub p1a p0b
      let dHiPt := B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul dhB zPt)))
        (GArb (B.sub p1a (B.mul dhB zPt)))) (GArb p0b)) (GArb p1a)) B.two
      let dOverD := B.div dHiPt.lowerBall dhB
      let g0Lo := (values p0a p0b).lowerBall
      let g1Lo := (values p1a p1b).lowerBall
      let spLo := B.add (B.mul al g1Lo) (B.mul (B.sub B.one al) g0Lo)
      let dLoVal := bsel (B.exactEq dlB B.zero) B.zero (B.mul dlB dOverD)
      let shHi := (shEnclNonneg p0a p0b p1a p1b).upperBall
      let lbOff := B.div (B.mul (B.mul (dOverS2Arb dlB) dOverD)
        (B.add spLo (B.mul lam dLoVal))) (B.sq shHi)
      band (B.pos dOverD) (band (B.pos shHi) (B.lt mu lbOff))
    else
      false
  else if tag == 3 then
    if band (B.lt p0b p1a) (band (B.pos p0a) (band (B.lt p1b B.one) (B.pos dhB))) then
      let p0m := B.midPt p0a p0b
      let p1m := B.midPt p1a p1b
      let h0 := B.max (B.sub p0b p0m) (B.sub p0m p0a)
      let h1 := B.max (B.sub p1b p1m) (B.sub p1m p1a)
      let zm := B.sub p1m p0m
      let g0m := GArb p0m
      let g1m := GArb p1m
      let fm := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dhB zm)))
        (GArb (B.sub p1m (B.mul dhB zm)))) g0m) g1m) (B.mul B.two dhB)
      let cLam := bsel (B.exactEq dlB B.zero) B.zero (B.mul lam dlB)
      let spm := B.add (B.mul al g1m) (B.mul (B.sub B.one al) g0m)
      let tm := B.add spm (B.mul cLam fm)
      let shm := B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))
      let ds2LoB := dOverS2Arb dlB
      let pm := B.sub (B.mul ds2LoB (B.mul fm tm)) (B.mul mu (B.sq shm))
      if B.pos pm then
        let zPt := B.sub p1a p0b
        let dHiPt := B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul dhB zPt)))
          (GArb (B.sub p1a (B.mul dhB zPt)))) (GArb p0b)) (GArb p1a)) B.two
        let dOverD := B.div dHiPt.lowerBall dhB
        let zHiB := B.sub p1b p0a
        let zIv := B.hull zPt zHiB
        let fHi := B.div (B.sub (B.sub (B.add (GArb (B.add p0a (B.mul dhB zHiB)))
          (GArb (B.sub p1b (B.mul dhB zHiB)))) (GArb p0a)) (GArb p1b)) (B.mul B.two dhB)
        let fIv := B.hull dOverD fHi.upperBall
        let g0Iv := values p0a p0b
        let g1Iv := values p1a p1b
        let spIv := B.add (B.mul al g1Iv) (B.mul (B.sub B.one al) g0Iv)
        let shIv := shEnclNonneg p0a p0b p1a p1b
        let pdLo := (B.add (B.mul (B.sub B.one dhB) p0a) (B.mul dhB p1a)).lowerBall
        let pdHi := (B.add (B.mul (B.sub B.one dhB) p0b) (B.mul dhB p1b)).upperBall
        let p1dLo := (B.add (B.mul dhB p0a) (B.mul (B.sub B.one dhB) p1a)).lowerBall
        let p1dHi := (B.add (B.mul dhB p0b) (B.mul (B.sub B.one dhB) p1b)).upperBall
        let gpPd := GDerivSafe pdLo pdHi
        let gpP1d := GDerivSafe p1dLo p1dHi
        let gp0 := derivatives p0a p0b
        let gp1 := derivatives p1a p1b
        let dF0Direct := B.div (B.sub (B.add (B.mul (B.sub B.one dhB) gpPd) (B.mul dhB gpP1d)) gp0)
          (B.mul B.two dhB)
        let dF1Direct := B.div (B.sub (B.add (B.mul dhB gpPd) (B.mul (B.sub B.one dhB) gpP1d)) gp1)
          (B.mul B.two dhB)
        let gpp0 := (GJet (B.hull p0a pdHi)).2.2
        let gpp1 := (GJet (B.hull p1dLo p1b)).2.2
        let dF0Mvt := B.div (B.sub (B.add (B.mul zIv gpp0) gpP1d) gpPd) B.two
        let dF1Mvt := B.div (B.sub (B.add (B.mul (B.neg zIv) gpp1) gpPd) gpP1d) B.two
        let dF0 := bsel (band dF0Mvt.ok (B.lt dF0Mvt.absMax dF0Direct.absMax)) dF0Mvt dF0Direct
        let dF1 := bsel (band dF1Mvt.ok (B.lt dF1Mvt.absMax dF1Direct.absMax)) dF1Mvt dF1Direct
        let ftFac := B.add spIv (B.mul (B.mul B.two cLam) fIv)
        let dP0 := B.add (B.mul ds2LoB (B.add (B.mul dF0 ftFac) (B.mul fIv (B.mul (B.sub B.one al) gp0))))
          (B.mul (B.mul B.two mu) (B.mul shIv (B.sub B.one (B.div gp0 fourL))))
        let dP1 := B.sub (B.mul ds2LoB (B.add (B.mul dF1 ftFac) (B.mul fIv (B.mul al gp1))))
          (B.mul (B.mul B.two mu) (B.mul shIv (B.sub B.one (B.div gp1 fourL))))
        let rad := B.add (B.mul dP0.absMax h0) (B.mul dP1.absMax h1)
        band (B.pos dOverD) (B.pos (B.sub pm.lowerBall rad))
      else
        false
    else
      false
  else
    false
/-- Verify the pair-inequality box checked by the remaining region 4b formulas. -/
def checkReg4bLeaf (al mu lam p0a p0b p1a p1b dlB dhB : B) (tag : Nat) : Bool :=
  checkReg4bLeafWith GValEncl GDerivSafe al mu lam p0a p0b p1a p1b dlB dhB tag

/-! ## Master Band Witness Proposition (`C2BandHolds`) -/

/-- Complete compositional Check 2 certificate (`Prop`) across ALL `(p₀, p₁) ∈ [0, 1]²` (`p₀ < p₁`)
and `d ∈ [d_lo, d_hi]` for band `b`. -/
structure C2BandHolds (b : BandSpec) : Prop where
  ok1    : checkReg1 b.al.toB b.mu.toB = true
  reg2   : C2Cover
    (checkReg2Leaf b.al.toB b.mu.toB b.lam.toB
      (B.add B.one (B.mul B.two (B.sqrt (B.mul b.al.toB (B.sub B.one b.al.toB))))))
    B.zero B.one B.zero tQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg3ab :
    if decide (b.dLo.num * 1000 ≥ 5 * Int.ofNat b.dLo.den) then
      C2Cover (checkReg3aSmoothLeaf b.al.toB b.mu.toB b.lam.toB)
        B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall b.dHi.toB.upperBall
    else
      C2Cover (checkReg3aQuadLeaf b.al.toB b.mu.toB b.lam.toB)
        B.zero pMid B.zero (B.ofInt 1024) b.dLo.toB.lowerBall b.dHi.toB.upperBall ∧
      C2Cover (fun p0a p0b va vb _ _ tag =>
          checkReg3bQuadLeaf b.al.toB b.mu.toB p0a p0b va vb b.dLo.toB.lowerBall b.dHi.toB.upperBall tag)
        B.zero pMid B.zero delta1 b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg3c  : C2Cover (checkReg3cLeaf b.al.toB b.mu.toB b.lam.toB)
    pMid pQuad (B.sub B.one delta1) B.one b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a0 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 3 1024) (B.ofRat 1 32) B.zero (B.ofRat 1 512) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a1 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 1 32) (B.ofRat 1 8) B.zero (B.ofRat 1 128) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a2 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 1 8) (B.ofRat 7 8) B.zero (B.ofRat 1 16) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a3 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 7 8) (B.ofRat 31 32) B.zero (B.ofRat 1 128) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a4 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 31 32) (B.ofRat 1009 1024) B.zero (B.ofRat 1 512) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4b0 : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
    B.zero delta0 delta0 (B.sub B.one delta1) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4b1 : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
    delta0 pQuad pQuad (B.sub B.one delta1) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4b2 : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
    delta0 pQuad delta0 pQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall

end YuHalf.Cert.Check2Eval
