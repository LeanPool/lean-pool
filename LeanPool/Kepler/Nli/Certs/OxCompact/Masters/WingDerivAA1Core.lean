/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Certs.OxCompact.Masters.WingDerivAA1Core — Zero-Mathlib Pure-`Nat` `AA1`
Checkers for `oxDerivTarget .d4Full` (`y4pin`) and `oxDerivTarget .d2` (`d1`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `WingAA1Core` and `LpCompact.FlatCoreV2`.
Zero `FlatJet56`, zero `SJet56`, zero `sqrt` witness arguments in leaves!

1. `aaSqrtConst`: self-verifying pure-`Nat` constant `sqrt` enclosure via `natIsqrt`.
2. `aaSqrtPos`: self-verifying pure-`Nat` linear affine `sqrt` enclosure via
   `f(z) = z - (k/P^2)*z^2` on `[sLo, sHi]` (zero `Real.sqrt` derivative needed!).
3. `aaAtanHiPi2`: sound pure-`Nat` upper bound on `pi/2 + arctan(t)` reusing
   `FlatCoreV2Kernel.siAtanValue56K`.
4. `checkD4FullTree` & `checkD2DerivTree`: zero-waste explicit `WingSplitTree` checkers.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingAA1Core
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 OxDebtCfg)
open Kepler.Nli.Engines.LpCompact (SI siAddK siAtanValue56K)


/-! ## 1. Self-Verifying Pure-`Nat` `sqrt` and `atan` Upper Bound for `AA6` -/

/-- Numerical parameter for exact certificate evaluation for upstream entry `aaPSSqNat`. -/
def aaPSSqNat : Nat := 5192296858534827628530496329220096
/-- Signed fixed-scale interval enclosure of pi divided by two. -/
def aaPi2SI : SI := .pos 113187804032455044 113187804032455045

/-- One integer Newton update toward the square root of a natural number. -/
def wdNatSqrtStep (n x : Nat) : Nat :=
  Nat.shiftRight (Nat.add x (Nat.div n x)) 1

/-- Run the bounded integer square-root iteration. -/
def wdNatSqrtLoop (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
      let y := wdNatSqrtStep n x
      Bool.casesOn (Nat.ble x y) (wdNatSqrtLoop n fuel y) x

/-- Initial power-of-two estimate for the integer square-root iteration. -/
def wdNatSqrtGuess (n : Nat) : Nat → Nat → Nat
  | 0, g => g
  | fuel + 1, g =>
      Bool.casesOn (Nat.ble (Nat.mul g g) n) g (wdNatSqrtGuess n fuel (Nat.shiftLeft g 4))

/-- Compute the integer floor of the square root. -/
def wdNatIsqrt (n : Nat) : Nat :=
  Bool.casesOn (Nat.beq n 0) (wdNatSqrtLoop n 40 (wdNatSqrtGuess n 32 1)) 0

/-- Multiply by a positive natural coefficient and truncate at scale 2⁵⁶. -/
@[inline] def aaMulPosNatTrunc56 (k : Nat) (x : AASN) : AASN :=
  AASN.casesOn x
    (fun a => .pos (Nat.shiftRight (Nat.mul k a) 56))
    (fun a => .neg (Nat.shiftRight (Nat.mul k a) 56))

/-- Round a nonnegative quotient upward at the squared affine scale. -/
@[inline] def aaCeilDivPSSq (a : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.add a aaPSSqNat) (Nat.succ Nat.zero)) aaPSSqNat

/-- Self-verifying constant `AA6` enclosure for `sqrt(X)` when `X > 0`. -/
def aaSqrtConst (X : AA6) : Option AA6 :=
  let c := AA6.casesOn X (fun c _ => c) (fun c _ _ _ _ _ _ _ => c)
  let r := aaRad X
  Option.casesOn (aaSubPosOpt c r) none fun l =>
  let h := Nat.add l (Nat.add r r)
  let nLo := Nat.shiftLeft l 56
  let nHi := Nat.shiftLeft h 56
  let sLo := wdNatIsqrt nLo
  let sHi := Nat.add (wdNatIsqrt nHi) 1
  if Nat.ble (Nat.mul sLo sLo) nLo && Nat.ble nHi (Nat.mul sHi sHi) && Nat.ble 1 sLo then
    let mid := Nat.shiftRight (Nat.add sLo sHi) 1
    some (.const (.pos mid) (Nat.sub sHi mid))
  else none

/-- Compute a fixed-scale square-root enclosure of positive endpoints. -/
def aaSqrtPosFin (c a0 a1 a2 a3 a4 a5 : AASN) (e k gLo gHi : Nat) : Option AA6 :=
  if Nat.ble gLo gHi then
    let mid := Nat.shiftRight (Nat.add gLo gHi) 1
    let eInv := Nat.sub gHi mid
    let c1 := aaSAdd (.pos mid) (aaMulPosNatTrunc56 k c)
    let b0 := aaMulPosNatTrunc56 k a0
    let b1 := aaMulPosNatTrunc56 k a1
    let b2 := aaMulPosNatTrunc56 k a2
    let b3 := aaMulPosNatTrunc56 k a3
    let b4 := aaMulPosNatTrunc56 k a4
    let b5 := aaMulPosNatTrunc56 k a5
    let ea := Nat.add (Nat.add eInv 7) (aaCeilShift56 (Nat.mul k e))
    some (.aff c1 b0 b1 b2 b3 b4 b5 ea)
  else none

/-- Compute the affine square-root enclosure with positivity checks. -/
def aaSqrtPosK (c a0 a1 a2 a3 a4 a5 : AASN) (e sLo sHi k : Nat) : Option AA6 :=
  let cLo := aaCeilDivPSSq (Nat.mul k (Nat.mul sLo sLo))
  let cHi := aaCeilDivPSSq (Nat.mul k (Nat.mul sHi sHi))
  if Nat.ble 1 k && Nat.ble cLo sLo && Nat.ble cHi sHi then
    let gl := Nat.sub sLo cLo
    let gh := Nat.sub sHi cHi
    aaSqrtPosFin c a0 a1 a2 a3 a4 a5 e k
      (Bool.casesOn (Nat.ble gl gh) gh gl)
      (aaCeilDiv aaPSSqNat (Nat.shiftLeft k 2))
  else none

/-- Compute the square-root enclosure for a signed input interval. -/
def aaSqrtPosS (c a0 a1 a2 a3 a4 a5 : AASN) (e l r sLo sHi : Nat) : Option AA6 :=
  if Nat.ble (Nat.mul sLo sLo) (Nat.shiftLeft l 56) &&
      Nat.ble (Nat.shiftLeft (Nat.add l (Nat.add r r)) 56) (Nat.mul sHi sHi) &&
      Nat.ble 1 sLo then
    aaSqrtPosK c a0 a1 a2 a3 a4 a5 e sLo sHi (Nat.div aaPSSqNat (Nat.add sLo sHi))
  else none

/-- Self-verifying linear `AA6` enclosure for `sqrt(X)` via `g(z) = z - (k/P^2)*z^2`. -/
def aaSqrtPos (X : AA6) : Option AA6 :=
  AA6.casesOn X
    (fun _ _ => aaSqrtConst X)
    (fun c a0 a1 a2 a3 a4 a5 e =>
      let r := Nat.add e (Nat.add (Nat.add (aaAbs a0) (aaAbs a1))
                 (Nat.add (Nat.add (aaAbs a2) (aaAbs a3)) (Nat.add (aaAbs a4) (aaAbs a5))))
      Option.casesOn (aaSubPosOpt c r) none fun l =>
      let nLo := Nat.shiftLeft l 56
      let nHi := Nat.shiftLeft (Nat.add l (Nat.add r r)) 56
      aaSqrtPosS c a0 a1 a2 a3 a4 a5 e l r (wdNatIsqrt nLo) (Nat.add (wdNatIsqrt nHi) 1))

/-- Singleton `SI` representing an upper bound on `X : AA6`. -/
def aaHiToSI (X : AA6) : SI :=
  let c := AA6.casesOn X (fun c _ => c) (fun c _ _ _ _ _ _ _ => c)
  let r := aaRad X
  match aaSAdd c (.pos r) with
  | .pos n => Bool.casesOn (Nat.beq n 0) (.pos n n) .zero
  | .neg n => Bool.casesOn (Nat.beq n 0) (.neg n n) .zero

/-- Upper endpoint of `I : SI` as a pure `AASN`. -/
def siHiAASN (I : SI) : AASN :=
  match I with
  | .zero => .pos 0
  | .pos _ hi => .pos hi
  | .neg _ hi => .neg hi
  | .mix _ hi => .pos hi

/-- Upper bound `AA6` constant on `pi/2 + arctan(t)` for any `t` enclosed by `T`. -/
def aaDihHiConst (T : AA6) : AA6 :=
  .const (siHiAASN (siAddK aaPi2SI (siAtanValue56K (aaHiToSI T)))) 0

/-! ## 2. Pre-Packed `WingDerivAA1Cfg` & Flat Evaluators -/

/-- Edge weighting flags and packed coefficients for the wing derivative evaluator. -/
structure WingDerivAA1Cfg where
  /-- Whether edge coordinate 0 uses affine dihedral weighting. -/
  lm0 : Bool
  /-- Whether edge coordinate 1 uses affine dihedral weighting. -/
  lm1 : Bool
  /-- Whether edge coordinate 2 uses affine dihedral weighting. -/
  lm2 : Bool
  /-- Whether edge coordinate 3 uses affine dihedral weighting. -/
  lm3 : Bool
  /-- Whether edge coordinate 4 uses affine dihedral weighting. -/
  lm4 : Bool
  /-- Whether edge coordinate 5 uses affine dihedral weighting. -/
  lm5 : Bool
  /-- Whether the piecewise affine bump term is active. -/
  hasBump : Bool
  /-- Intercept of the negated and scaled affine dihedral weight. -/
  ng0 : AA6
  /-- Slope of the negated and scaled affine dihedral weight. -/
  dc1 : AA6
  /-- Packed azimuth coefficient from the negated gamma-four scale. -/
  cm : AA6
  /-- Coefficient of the first dihedral term in the checker target. -/
  cB : AA6
  /-- Packed coefficient of the sum of the four wing edge lengths. -/
  cBb : AA6
  /-- Packed coefficient of the tetrahedron volume term. -/
  cVol : AA6
  /-- Slope of the affine bump on its active length interval. -/
  bSlope : AA6
  /-- Intercept of the affine bump on its active length interval. -/
  bInter : AA6

/-- Precompute affine arithmetic constants for the wing derivative certificate. -/
def packWingDerivAA1Cfg (cfg : OxDebtCfg) : WingDerivAA1Cfg :=
  let negG := Bool.casesOn cfg.gHalf aaNegOne aaNegHalf
  let ng0 := aaMul aaGchi0 negG
  let dc1 := aaMul aaGchi1 negG
  let cm := aaMul aa4Mm1Pi negG
  let cB := aaPackQR cfg.cB
  let cBb := aaPackQR cfg.cBb
  let cVol := aaPackQR (Bool.casesOn cfg.gHalf ⟨1, 11⟩ ⟨1, 23⟩)
  let bSlope := aaPackQR ⟨62500, 106928⟩
  let bInter := aaPackQR ⟨-157500, 106928⟩
  ⟨cfg.lmMask 0, cfg.lmMask 1, cfg.lmMask 2, cfg.lmMask 3, cfg.lmMask 4, cfg.lmMask 5,
   cfg.hasBump, ng0, dc1, cm, cB, cBb, cVol, bSlope, bInter⟩

/-- Flat-coordinate pure-`Nat` `AA1` evaluator for `oxDerivTarget .d4Full cfg`. -/
noncomputable def evalD4FullAA1Flat (p : WingDerivAA1Cfg)
    (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) : Option AA6 :=
  let yx0 := aaVarAndSqr 0 l0 h0; let y0 := yx0.1; let x0 := yx0.2
  let yx1 := aaVarAndSqr 1 l1 h1; let y1 := yx1.1; let x1 := yx1.2
  let yx2 := aaVarAndSqr 2 l2 h2; let y2 := yx2.1; let x2 := yx2.2
  let yx3 := aaVarAndSqr 3 l3 h3; let y3 := yx3.1; let x3 := yx3.2
  let yx4 := aaVarAndSqr 4 l4 h4; let y4 := yx4.1; let x4 := yx4.2
  let yx5 := aaVarAndSqr 5 l5 h5; let y5 := yx5.1; let x5 := yx5.2
  let t18 := aaSub (aaAdd x1 x2) x3
  let t22 := aaSub (aaAdd x0 x2) x4
  let t25 := aaAdd x0 x1
  let t26 := aaSub t25 x5
  let d31 := aaMul (aaScale4 x0) (aaMul x1 x2)
  let D := aaAdd (aaSub (aaSub (aaSub d31 (aaMul x0 (aaSqr t18)))
                               (aaMul x1 (aaSqr t22)))
                        (aaMul x2 (aaSqr t26)))
                 (aaMul (aaMul t18 t22) t26)
  let S := aaAdd (aaAdd t25 x2) (aaAdd (aaAdd x3 x4) x5)
  let dX1 := aaAdd (aaMul (aaSub x3 x5) (aaSub x0 x2)) (aaMul x4 (aaSub (aaSub S (aaScale2 x4)) (aaScale3 x1)))
  let dX2 := aaAdd (aaMul (aaSub x3 x4) (aaSub x0 x1)) (aaMul x5 (aaSub (aaSub S (aaScale2 x5)) (aaScale3 x2)))
  let dX3 := aaAdd (aaMul (aaSub x4 x2) (aaSub x1 x5)) (aaMul x0 (aaSub (aaSub S (aaScale2 x0)) (aaScale3 x3)))
  let dX4 := aaAdd (aaMul (aaSub x5 x0) (aaSub x2 x3)) (aaMul x1 (aaSub (aaSub S (aaScale2 x1)) (aaScale3 x4)))
  let dX5 := aaAdd (aaMul (aaSub x3 x1) (aaSub x0 x4)) (aaMul x2 (aaSub (aaSub S (aaScale2 x2)) (aaScale3 x5)))
  let abA := aaAdd y3 y1; let acA := aaAdd y3 y2; let bcA := aaAdd y1 y2
  let Ua := aaMul (aaMul (aaAdd abA y2) (aaSub abA y2)) (aaMul (aaSub acA y1) (aaSub bcA y3))
  let abB := aaAdd y3 y4; let acB := aaAdd y3 y5; let bcB := aaAdd y4 y5
  let Ub := aaMul (aaMul (aaAdd abB y5) (aaSub abB y5)) (aaMul (aaSub acB y4) (aaSub bcB y3))
  match aaInvPos Ua, aaInvPos Ub, aaSqrtConst D with
  | some invUa, some invUb, some sD =>
      let mkC (lmk : Bool) (yk : AA6) : AA6 :=
        Bool.casesOn lmk p.cm (aaAdd p.ng0 (aaMul yk p.dc1))
      let c0 := aaAdd (mkC p.lm0 y0) p.cB
      let c1 := mkC p.lm1 y1
      let c2 := mkC p.lm2 y2
      let c3 := mkC p.lm3 y3
      let c4 := mkC p.lm4 y4
      let c5 := mkC p.lm5 y5
      let opp := aaMul (aaSub (aaMul c0 y3) (aaMul c3 y0)) y0
      let numA := aaAdd (aaMul (aaMul (aaSub (aaMul c1 y3) (aaMul c3 y1)) y1) dX5)
                        (aaMul (aaMul (aaSub (aaMul c2 y3) (aaMul c3 y2)) y2) dX4)
      let numB := aaAdd (aaMul (aaMul (aaSub (aaMul c4 y3) (aaMul c3 y4)) y4) dX2)
                        (aaMul (aaMul (aaSub (aaMul c5 y3) (aaMul c3 y5)) y5) dX1)
      let alg4 := aaAdd (aaMul (aaMul y3 dX3) p.cVol)
                        (aaScale2 (aaSub (aaSub opp (aaMul numA invUa)) (aaMul numB invUb)))
      Bool.casesOn p.hasBump (some alg4)
        (some (aaAdd alg4 (aaMul (aaAdd (aaMul y3 p.bSlope) p.bInter) sD)))
  | _, _, _ => none

/-- Lower-bound flat-coordinate pure-`Nat` `AA1` evaluator for `oxDerivTarget .d2 cfg`
(uses `aaSqrtPos` + `aaDihHiConst` since `dc1 < 0` and `sqrt(Delta) > 0`). -/
noncomputable def evalD2DerivAA1Flat (p : WingDerivAA1Cfg)
    (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) : Option AA6 :=
  let yx0 := aaVarAndSqr 0 l0 h0; let y0 := yx0.1; let x0 := yx0.2
  let yx1 := aaVarAndSqr 1 l1 h1; let y1 := yx1.1; let x1 := yx1.2
  let yx2 := aaVarAndSqr 2 l2 h2; let y2 := yx2.1; let x2 := yx2.2
  let yx3 := aaVarAndSqr 3 l3 h3; let y3 := yx3.1; let x3 := yx3.2
  let yx4 := aaVarAndSqr 4 l4 h4; let y4 := yx4.1; let x4 := yx4.2
  let yx5 := aaVarAndSqr 5 l5 h5; let y5 := yx5.1; let x5 := yx5.2
  let t18 := aaSub (aaAdd x1 x2) x3
  let t22 := aaSub (aaAdd x0 x2) x4
  let t25 := aaAdd x0 x1
  let t26 := aaSub t25 x5
  let d31 := aaMul (aaScale4 x0) (aaMul x1 x2)
  let D := aaAdd (aaSub (aaSub (aaSub d31 (aaMul x0 (aaSqr t18)))
                               (aaMul x1 (aaSqr t22)))
                        (aaMul x2 (aaSqr t26)))
                 (aaMul (aaMul t18 t22) t26)
  let S := aaAdd (aaAdd t25 x2) (aaAdd (aaAdd x3 x4) x5)
  let dX0 := aaAdd (aaMul (aaSub x5 x4) (aaSub x2 x1)) (aaMul x3 (aaSub (aaSub S (aaScale2 x3)) (aaScale3 x0)))
  let dX1 := aaAdd (aaMul (aaSub x3 x5) (aaSub x0 x2)) (aaMul x4 (aaSub (aaSub S (aaScale2 x4)) (aaScale3 x1)))
  let dX2 := aaAdd (aaMul (aaSub x3 x4) (aaSub x0 x1)) (aaMul x5 (aaSub (aaSub S (aaScale2 x5)) (aaScale3 x2)))
  let dX3 := aaAdd (aaMul (aaSub x4 x2) (aaSub x1 x5)) (aaMul x0 (aaSub (aaSub S (aaScale2 x0)) (aaScale3 x3)))
  let dX4 := aaAdd (aaMul (aaSub x5 x0) (aaSub x2 x3)) (aaMul x1 (aaSub (aaSub S (aaScale2 x1)) (aaScale3 x4)))
  let dX5 := aaAdd (aaMul (aaSub x3 x1) (aaSub x0 x4)) (aaMul x2 (aaSub (aaSub S (aaScale2 x2)) (aaScale3 x5)))
  let abA := aaAdd y1 y0; let acA := aaAdd y1 y5; let bcA := aaAdd y0 y5
  let Ua := aaMul (aaMul (aaAdd abA y5) (aaSub abA y5)) (aaMul (aaSub acA y0) (aaSub bcA y1))
  let abB := aaAdd y1 y2; let acB := aaAdd y1 y3; let bcB := aaAdd y2 y3
  let Ub := aaMul (aaMul (aaAdd abB y3) (aaSub abB y3)) (aaMul (aaSub acB y2) (aaSub bcB y1))
  match aaInvPos Ua, aaInvPos Ub, aaSqrtPos D with
  | some invUa, some invUb, some sD =>
      match aaInvPos sD, aaInvPos y1 with
      | some invsD, some invy1 =>
          let t := aaMul (aaSub (.const (.pos 0) 0) dX4) (aaMul (.const (.pos (Nat.shiftLeft 1 55)) 0) (aaMul invsD invy1))
          let dihHi := aaDihHiConst t
          let mkC (lmk : Bool) (yk : AA6) : AA6 :=
            Bool.casesOn lmk p.cm (aaAdd p.ng0 (aaMul yk p.dc1))
          let c1 := mkC p.lm1 y1
          let mkCd (lmk : Bool) (yk : AA6) : AA6 :=
            Bool.casesOn (p.lm1 && lmk)
              (aaSub (aaMul (mkC lmk yk) y1) (aaMul c1 yk))
              (aaMul p.ng0 (aaSub y1 yk))
          let c0B := aaAdd (mkC p.lm0 y0) p.cB
          let cd0 := aaSub (aaMul c0B y1) (aaMul c1 y0)
          let cd2 := mkCd p.lm2 y2
          let cd3 := mkCd p.lm3 y3
          let cd4 := mkCd p.lm4 y4
          let cd5 := mkCd p.lm5 y5
          let opp := aaMul cd4 y4
          let numA := aaAdd (aaMul (aaMul cd0 y0) dX2) (aaMul (aaMul cd5 y5) dX3)
          let numB := aaAdd (aaMul (aaMul cd2 y2) dX0) (aaMul (aaMul cd3 y3) dX5)
          let alg2 := aaAdd (aaMul (aaMul y1 dX1) p.cVol)
                            (aaScale2 (aaSub (aaSub opp (aaMul numA invUa)) (aaMul numB invUb)))
          let tailC := aaAdd p.cBb (aaMul dihHi p.dc1)
          some (aaAdd alg2 (aaMul tailC sD))
      | _, _ => none
  | _, _, _ => none

/-! ## 3. Explicit `WingSplitTree` Checkers -/

/-- Replay the full fourth-axis derivative certificate on one box branch. -/
noncomputable def checkD4FullTreeAux (p : WingDerivAA1Cfg) :
    WingSplitTree → QR → QR → QR → QR → QR → QR → QR → QR → QR → QR → QR → QR → Bool
  | .leaf, l0, l1, l2, l3, l4, l5, h0, h1, h2, h3, h4, h5 =>
      Option.casesOn (evalD4FullAA1Flat p l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) false aaPosB
  | .node dim mid tl tr, l0, l1, l2, l3, l4, l5, h0, h1, h2, h3, h4, h5 =>
      match dim with
      | 0 => checkD4FullTreeAux p tl l0 l1 l2 l3 l4 l5 mid h1 h2 h3 h4 h5 &&
             checkD4FullTreeAux p tr mid l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
      | 1 => checkD4FullTreeAux p tl l0 l1 l2 l3 l4 l5 h0 mid h2 h3 h4 h5 &&
             checkD4FullTreeAux p tr l0 mid l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
      | 2 => checkD4FullTreeAux p tl l0 l1 l2 l3 l4 l5 h0 h1 mid h3 h4 h5 &&
             checkD4FullTreeAux p tr l0 l1 mid l3 l4 l5 h0 h1 h2 h3 h4 h5
      | 3 => checkD4FullTreeAux p tl l0 l1 l2 l3 l4 l5 h0 h1 h2 mid h4 h5 &&
             checkD4FullTreeAux p tr l0 l1 l2 mid l4 l5 h0 h1 h2 h3 h4 h5
      | 4 => checkD4FullTreeAux p tl l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 mid h5 &&
             checkD4FullTreeAux p tr l0 l1 l2 l3 mid l5 h0 h1 h2 h3 h4 h5
      | _ => checkD4FullTreeAux p tl l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 mid &&
             checkD4FullTreeAux p tr l0 l1 l2 l3 l4 mid h0 h1 h2 h3 h4 h5

/-- Verify the full fourth-axis derivative certificate at its root box. -/
noncomputable def checkD4FullTree (cfg : OxDebtCfg) (t : WingSplitTree) (root : CBox6) : Bool :=
  checkD4FullTreeAux (packWingDerivAA1Cfg cfg) t
    (root.lo 0) (root.lo 1) (root.lo 2) (root.lo 3) (root.lo 4) (root.lo 5)
    (root.hi 0) (root.hi 1) (root.hi 2) (root.hi 3) (root.hi 4) (root.hi 5)

/-- Replay the second-axis derivative certificate on one box branch. -/
noncomputable def checkD2DerivTreeAux (p : WingDerivAA1Cfg) :
    WingSplitTree → QR → QR → QR → QR → QR → QR → QR → QR → QR → QR → QR → QR → Bool
  | .leaf, l0, l1, l2, l3, l4, l5, h0, h1, h2, h3, h4, h5 =>
      Option.casesOn (evalD2DerivAA1Flat p l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) false aaPosB
  | .node dim mid tl tr, l0, l1, l2, l3, l4, l5, h0, h1, h2, h3, h4, h5 =>
      match dim with
      | 0 => checkD2DerivTreeAux p tl l0 l1 l2 l3 l4 l5 mid h1 h2 h3 h4 h5 &&
             checkD2DerivTreeAux p tr mid l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
      | 1 => checkD2DerivTreeAux p tl l0 l1 l2 l3 l4 l5 h0 mid h2 h3 h4 h5 &&
             checkD2DerivTreeAux p tr l0 mid l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
      | 2 => checkD2DerivTreeAux p tl l0 l1 l2 l3 l4 l5 h0 h1 mid h3 h4 h5 &&
             checkD2DerivTreeAux p tr l0 l1 mid l3 l4 l5 h0 h1 h2 h3 h4 h5
      | 3 => checkD2DerivTreeAux p tl l0 l1 l2 l3 l4 l5 h0 h1 h2 mid h4 h5 &&
             checkD2DerivTreeAux p tr l0 l1 l2 mid l4 l5 h0 h1 h2 h3 h4 h5
      | 4 => checkD2DerivTreeAux p tl l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 mid h5 &&
             checkD2DerivTreeAux p tr l0 l1 l2 l3 mid l5 h0 h1 h2 h3 h4 h5
      | _ => checkD2DerivTreeAux p tl l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 mid &&
             checkD2DerivTreeAux p tr l0 l1 l2 l3 l4 mid h0 h1 h2 h3 h4 h5

/-- Verify the second-axis derivative certificate at its root box. -/
noncomputable def checkD2DerivTree (cfg : OxDebtCfg) (t : WingSplitTree) (root : CBox6) : Bool :=
  checkD2DerivTreeAux (packWingDerivAA1Cfg cfg) t
    (root.lo 0) (root.lo 1) (root.lo 2) (root.lo 3) (root.lo 4) (root.lo 5)
    (root.hi 0) (root.hi 1) (root.hi 2) (root.hi 3) (root.hi 4) (root.hi 5)

end Kepler.Nli.OxCompact.Masters
