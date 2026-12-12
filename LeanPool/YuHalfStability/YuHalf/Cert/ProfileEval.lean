/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Ball96

/-!
# `YuHalf.Cert.ProfileEval`: Certified Gaussian Isoperimetric Profile `S_iso` (Computational Core)

Pure Lean 4 core (`YuHalf.Cert.Ball96` only — zero Mathlib imports).
Implements certified enclosures of:
* `expNeg32 u`: `exp(-u)` on `u ∈ [0, 4]` via degree-31 Horner polynomial + remainder `2⁻⁵⁰`
  (`4³² / 32! ≈ 7.01 × 10⁻¹⁷ < 2⁻⁵³`).
* `erfInt32 e`: `∫₀ᵉ exp(-t²) dt` on `e ∈ [0, 2]` via degree-31 odd Horner polynomial + remainder `2⁻⁵⁰`
  (`2 · 4³² / 32! ≈ 1.40 × 10⁻¹⁶ < 2⁻⁵²`).
* `YValDerivLeft c`: `(Y(c), Y'(c))` on `c ∈ [1/256, 1/2]` (`Y(c) = exp(-e²)`, `Y'(c) = 2 √π e` where
  `∫₀ᵉ exp(-t²) dt = (√π / 2)(1 - 2c)`), using an untrusted 60-bit fixed-point Newton guess verified
  *a posteriori* by monotonicity of `erfInt32` at exact radius-0 bracket endpoints `[e_lo, e_hi] ⊆ [0, 2]`.
* `A1`, `A2`, `rhoIso`, `kap0Iso`, `SValPt`, `SDerivPt`, `SValDerivPt`, `SD2Encl` matching
  `refs/adel_090_1_gm/cert_yu_gm_arb.py` (lines 81–86, 435–556) verbatim, with `B.withStrict` and
  kernel-verified pre-evaluated rational tables eliminating call-by-name WHNF re-evaluation.
-/

@[expose] public section

namespace YuHalf.Cert.ProfileEval

/-! ## Exact Knots and Collar Constants -/

/-- `a₁ = 1 / 256`. -/
def cA1 : B := B.ofRat 1 256

/-- `a₂ = 1 / 4`. -/
def cA2 : B := B.ofRat 1 4

/-- `c_collar = 1 / 512`. -/
def cHalfCollar : B := B.ofRat 1 512

/-- `x_small_ratio = 1 / 500 = 0.002`. -/
def xSmallRatio : B := B.ofRat 1 500

/-! ## Pre-Evaluated Exact Horner Coefficient Tables (Kernel-Verified) -/

/-- Pre-evaluated `B.inv (B.ofInt (k + 1))` for `k = 0..30`, eliminating 124 192-bit divisions per `expNeg32`! -/
def invIntB : Nat → B
  | 0  => ⟨6277101735386680763835789423286894578616619782057578463232, 3, true⟩
  | 1  => ⟨6277101735386680763835789423247280497359487613260806488064, 3, true⟩
  | 2  => ⟨6277101735386680763835789423234075803607110223661882496341, 3, true⟩
  | 3  => ⟨6277101735386680763835789423227473456730921528862420500480, 3, true⟩
  | 4  => ⟨6277101735386680763835789423223512048605208311982743302963, 3, true⟩
  | 5  => ⟨6277101735386680763835789423220871109854732834062958504618, 3, true⟩
  | 6  => ⟨6277101735386680763835789423218984725032964635548826505801, 3, true⟩
  | 7  => ⟨6277101735386680763835789423217569936416638486663227506688, 3, true⟩
  | 8  => ⟨6277101735386680763835789423216469545270607037529983840711, 3, true⟩
  | 9  => ⟨6277101735386680763835789423215589232353781878223388907929, 3, true⟩
  | 10 => ⟨6277101735386680763835789423214868976330924929699811235653, 3, true⟩
  | 11 => ⟨6277101735386680763835789423214268762978544139263496508757, 3, true⟩
  | 12 => ⟨6277101735386680763835789423213760890141914239663537893691, 3, true⟩
  | 13 => ⟨6277101735386680763835789423213325570567660040006430509348, 3, true⟩
  | 14 => ⟨6277101735386680763835789423212948293603306400303604109585, 3, true⟩
  | 15 => ⟨6277101735386680763835789423212618176259496965563631009792, 3, true⟩
  | 16 => ⟨6277101735386680763835789423212326896250253346675419451151, 3, true⟩
  | 17 => ⟨6277101735386680763835789423212067980686481240997009176803, 3, true⟩
  | 18 => ⟨6277101735386680763835789423211836319392579883284747352387, 3, true⟩
  | 19 => ⟨6277101735386680763835789423211627824228068661343711710412, 3, true⟩
  | 20 => ⟨6277101735386680763835789423211439185745891841492298510531, 3, true⟩
  | 21 => ⟨6277101735386680763835789423211267696216640187081922874274, 3, true⟩
  | 22 => ⟨6277101735386680763835789423211111118820366937402884249867, 3, true⟩
  | 23 => ⟨6277101735386680763835789423210967589540449791863765510826, 3, true⟩
  | 24 => ⟨6277101735386680763835789423210835542602926017967776270909, 3, true⟩
  | 25 => ⟨6277101735386680763835789423210713653122134842063786203293, 3, true⟩
  | 26 => ⟨6277101735386680763835789423210600792491772642152684288834, 3, true⟩
  | 27 => ⟨6277101735386680763835789423210495993335007742235232511122, 3, true⟩
  | 28 => ⟨6277101735386680763835789423210398421706295594036225683597, 3, true⟩
  | 29 => ⟨6277101735386680763835789423210307354852830922383819311240, 3, true⟩
  | 30 => ⟨6277101735386680763835789423210222163280234939225116575810, 3, true⟩
  | k  => B.inv (B.ofInt (Int.ofNat (k + 1)))

private theorem invIntB_fin : ∀ kf : Fin 31,
    invIntB kf.val = B.inv (B.ofInt (Int.ofNat (kf.val + 1))) := by
  decide +kernel

theorem invIntB_eq (k : Nat) : invIntB k = B.inv (B.ofInt (Int.ofNat (k + 1))) := by
  by_cases h : k < 31
  · exact invIntB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 31 := ⟨k - 31, by omega⟩
    rfl

/-- Pre-evaluated `B.ofRat (2m - 1) ((2m + 1) * m)` for `k = m - 1 ∈ 0..30`. -/
def erfRatioB : Nat → B
  | 0  => ⟨6277101735386680763835789423234075803607110223661882496341, 1, true⟩
  | 1  => ⟨6277101735386680763835789423231434864856634745742097697996, 1, true⟩
  | 2  => ⟨6277101735386680763835789423226530264320037429605354501071, 1, true⟩
  | 3  => ⟨6277101735386680763835789423223071892146795732329445836572, 1, true⟩
  | 4  => ⟨6277101735386680763835789423220631024513780517888432613860, 1, true⟩
  | 5  => ⟨6277101735386680763835789423218839618508213235663124044353, 1, true⟩
  | 6  => ⟨6277101735386680763835789423217475617175550076737520906747, 1, true⟩
  | 7  => ⟨6277101735386680763835789423216404816379664011110381272124, 1, true⟩
  | 8  => ⟨6277101735386680763835789423215542900095001606680936543046, 1, true⟩
  | 9  => ⟨6277101735386680763835789423214834678425074598817736108402, 1, true⟩
  | 10 => ⟨6277101735386680763835789423214242666745831930983656738022, 1, true⟩
  | 11 => ⟨6277101735386680763835789423213740575228449043679539549088, 1, true⟩
  | 12 => ⟨6277101735386680763835789423213309447620465440019130235854, 1, true⟩
  | 13 => ⟨6277101735386680763835789423212935284052811447210403199248, 1, true⟩
  | 14 => ⟨6277101735386680763835789423212607527312922467668793167863, 1, true⟩
  | 15 => ⟨6277101735386680763835789423212318069583306570345473646343, 1, true⟩
  | 16 => ⟨6277101735386680763835789423212060583098944895120483168965, 1, true⟩
  | 17 => ⟨6277101735386680763835789423211830058276528495238470005781, 1, true⟩
  | 18 => ⟨6277101735386680763835789423211622478198209399242659514464, 1, true⟩
  | 19 => ⟨6277101735386680763835789423211434584807302162959337212972, 1, true⟩
  | 20 => ⟨6277101735386680763835789423211263708088052939304937394361, 1, true⟩
  | 21 => ⟨6277101735386680763835789423211107639322671976298905613769, 1, true⟩
  | 22 => ⟨6277101735386680763835789423210964535725983469618252346166, 1, true⟩
  | 23 => ⟨6277101735386680763835789423210832847767466349112756082339, 1, true⟩
  | 24 => ⟨6277101735386680763835789423210711263132315407242139339222, 1, true⟩
  | 25 => ⟨6277101735386680763835789423210598663045916751588323875354, 1, true⟩
  | 26 => ⟨6277101735386680763835789423210494087895793834964006115163, 1, true⟩
  | 27 => ⟨6277101735386680763835789423210396709923335731787120300658, 1, true⟩
  | 28 => ⟨6277101735386680763835789423210305811346839995745642932048, 1, true⟩
  | 29 => ⟨6277101735386680763835789423210220766697077628025793580147, 1, true⟩
  | 30 => ⟨6277101735386680763835789423210141028449191145740637780161, 1, true⟩
  | k  =>
    let m := Nat.add k 1
    B.ofRat (Int.ofNat (Nat.sub (Nat.mul 2 m) 1)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) m)

private theorem erfRatioB_fin : ∀ kf : Fin 31,
    erfRatioB kf.val =
      let m := Nat.add kf.val 1
      B.ofRat (Int.ofNat (Nat.sub (Nat.mul 2 m) 1)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) m) := by
  decide +kernel

theorem erfRatioB_eq (k : Nat) :
    erfRatioB k =
      let m := Nat.add k 1
      B.ofRat (Int.ofNat (Nat.sub (Nat.mul 2 m) 1)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) m) := by
  by_cases h : k < 31
  · exact erfRatioB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 31 := ⟨k - 31, by omega⟩
    rfl

/-! ## Certified 32-Term Series for `exp(-u)` (`u ∈ [0, 4]`) and `∫₀ᵉ exp(-t²) dt` (`e ∈ [0, 2]`) -/

/-- Backward Horner loop for `∑_{j=0}^{31} (-u)^j / j!`. -/
def expNegHorner (u : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    expNegHorner u k (B.sub B.one (B.mul (B.mul u (invIntB k)) acc))

/-- Certified enclosure of `Real.exp (-u)` for `u ∈ [0, 4]` (`R` padded by `2⁴⁶ / 2⁹⁶ = 2⁻⁵⁰ > 4³²/32!`). -/
def expNeg32 (u : B) : B :=
  let okDom := band (B.nonneg u) (B.le u B.four)
  let poly := expNegHorner u 31 B.one
  ⟨poly.M, Nat.add poly.R (Nat.shiftLeft 1 46), band okDom poly.ok⟩

/-- Backward Horner loop for `∑_{j=0}^{31} (-w)^j / ((2j + 1) · j!)`. -/
def erfIntHorner (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    erfIntHorner w k (B.sub B.one (B.mul (B.mul w (erfRatioB k)) acc))

/-- Certified enclosure of `∫₀ᵉ exp(-t²) dt` for `e ∈ [0, 2]` (`R` padded by `2⁴⁶ / 2⁹⁶ = 2⁻⁵⁰ > 2·4³²/32!`). -/
def erfInt32 (e : B) : B :=
  bsel (B.exactEq e B.zero) B.zero
    (let okDom := band (B.nonneg e) (B.le e B.two)
     let w := B.sq e
     let q := erfIntHorner w 31 B.one
     let poly := B.mul e q
     ⟨poly.M, Nat.add poly.R (Nat.shiftLeft 1 46), band okDom poly.ok⟩)

/-! ## Fast Untrusted 60-Bit Fixed-Point Newton Guess + Certified Monotone Bracket -/

/-- Untrusted 60-bit fixed-point Horner approximation to `2⁶⁰ · exp(-u)` for `u = u60 / 2⁶⁰ ∈ [0, 4]`. -/
def expNeg60Loop (u60 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    expNeg60Loop u60 k
      (Nat.sub (Nat.shiftLeft 1 60)
        (Nat.div (Nat.mul u60 acc) (Nat.shiftLeft (k + 1) 60)))

/-- Untrusted 60-bit fixed-point Horner approximation to `2⁶⁰ · (∫₀ˣ exp(-t²) dt) / x`. -/
def erfQ60Loop (w60 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let m := k + 1
    let num := 2 * m - 1
    let den := (2 * m + 1) * m
    erfQ60Loop w60 k
      (Nat.sub (Nat.shiftLeft 1 60)
        (Nat.div (Nat.mul (Nat.mul w60 num) acc) (Nat.shiftLeft den 60)))

/-- One untrusted 60-bit fixed-point Newton step for `∫₀ˣ exp(-t²) dt = t60 / 2⁶⁰` with `nTerms` terms. -/
def newtonStep60 (t60 x60 nTerms : Nat) : Nat :=
  let s60 := Nat.shiftLeft 1 60
  let two60 := Nat.shiftLeft 2 60
  let w60 := Nat.shiftRight (Nat.mul x60 x60) 60
  let fx60 := Nat.shiftRight (Nat.mul x60 (erfQ60Loop w60 nTerms s60)) 60
  let dfx60 := B.natMax 1 (expNeg60Loop w60 nTerms s60)
  let raw :=
    bsel (Nat.blt t60 fx60)
      (Nat.sub x60 (Nat.div (Nat.shiftLeft (Nat.sub fx60 t60) 60) dfx60))
      (Nat.add x60 (Nat.div (Nat.shiftLeft (Nat.sub t60 fx60) 60) dfx60))
  B.natMin two60 raw

/-- Fast untrusted guess returning `x · 2⁹⁶` for `∫₀ˣ exp(-t²) dt ≈ T` (zero soundness proof needed!). -/
def newtonErfGuess96 (T : B) : Nat :=
  let t60 := B.natMin (Nat.shiftLeft 2 60) (Nat.shiftRight (B.loNat T) 36)
  let x1 := newtonStep60 t60 t60 12
  let x2 := newtonStep60 t60 x1 12
  let x3 := newtonStep60 t60 x2 16
  let x4 := newtonStep60 t60 x3 20
  let x5 := newtonStep60 t60 x4 24
  let x6 := newtonStep60 t60 x5 28
  let x7 := newtonStep60 t60 x6 30
  let x8 := newtonStep60 t60 x7 31
  Nat.shiftLeft x8 36

/-- Certified enclosure of `e ∈ [0, 2]` solving `∫₀ᵉ exp(-t²) dt = (√π / 2)(1 - 2c)` on `c ∈ [1/256, 1/2]`. -/
def erfcinv2c (c : B) : B :=
  bsel (B.exactEq c B.half) B.zero
    (let T := B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two c))
     let tLo := T.lowerBall
     let tHi := T.upperBall
     let pad : Nat := Nat.shiftLeft 1 54
     let narrow := bsel (Nat.blt (Nat.shiftLeft 1 50) T.R) false true
     let gLo := Nat.add B.cO (newtonErfGuess96 tLo)
     let gHi := bsel narrow gLo (Nat.add B.cO (newtonErfGuess96 tHi))
     let eLo : B := ⟨B.natMax B.cO (Nat.sub gLo pad), 0, T.ok⟩
     let eHi : B := ⟨B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add gHi pad), 0, T.ok⟩
     let okBracket :=
       band (band (B.nonneg eLo) (B.le eLo eHi))
         (band (B.le eHi B.two)
           (band (B.le (erfInt32 eLo) tLo) (B.le tHi (erfInt32 eHi))))
     B.hull ⟨eLo.M, 0, okBracket⟩ ⟨eHi.M, 0, okBracket⟩)

/-- Certified `(Y(c), Y'(c))` for `Y(c) = √(2π) I(c) = exp(-e²)` and `Y'(c) = 2 √π e` on `c ∈ [1/256, 1/2]`. -/
def YValDerivLeft (c : B) : B × B :=
  bsel (B.exactEq c B.half) (B.one, B.zero)
    (let e := erfcinv2c c
     (expNeg32 (B.sq e), B.mul (B.mul B.two B.fastSqrtPi) e))

/-- Certified `Y(c) = exp(-e²)` alone on `c ∈ [1/256, 1/2]` (used in `SD2Encl`). -/
def YValLeft (c : B) : B :=
  bsel (B.exactEq c B.half) B.one (expNeg32 (B.sq (erfcinv2c c)))

/-! ## Closed-Form Concave Symmetric Profile `S_iso` (`[0, 1] → [0, 1]`) -/

/-- Profile value and derivative at the first collar join. -/
def y1Pair : B × B := YValDerivLeft cA1
/-- Profile value and derivative at the second collar join. -/
def y2Pair : B × B := YValDerivLeft cA2

/-- Profile value at the first collar join. -/
def cY1 : B := y1Pair.1
/-- Profile derivative at the first collar join. -/
def cY1p : B := y1Pair.2
/-- Profile value at the second collar join. -/
def cY2 : B := y2Pair.1
/-- Profile derivative at the second collar join. -/
def cY2p : B := y2Pair.2

/-- Intercept of the tangent at the first collar join. -/
def wY1 : B := B.sub cY1 (B.mul cA1 cY1p)
/-- Intercept of the tangent at the second collar join. -/
def wY2 : B := B.sub cY2 (B.mul cA2 cY2p)

/-- `ρ_iso = (Y(a₂) - a₂ Y'(a₂)) / ((Y(a₂) - a₂ Y'(a₂)) - (Y(a₁) - a₁ Y'(a₁)))`. -/
def rhoIso : B := B.div wY2 (B.sub wY2 wY1)

/-- `κ₀ = Y'(a₂) + ρ_iso · (Y'(a₁) - Y'(a₂))`. -/
def kap0Iso : B := B.add cY2p (B.mul rhoIso (B.sub cY1p cY2p))

/-- Pre-evaluated `B` literals equal to `(cY1, cY1p, rhoIso, kap0Iso)` (verified by `decide +kernel` below). -/
def fastCY1 : B := ⟨6277101735386680763835789423209969737930580404449304037901, 329224915923922973, true⟩
/-- Precomputed dyadic enclosure of the derivative at the first collar join. -/
def fastCY1p : B := ⟨6277101735386680763835789423735943984201840835686832699982, 63859380440145810, true⟩
/-- Precomputed dyadic enclosure of the isoperimetric profile scale. -/
def fastRhoIso : B := ⟨6277101735386680763835789423287541036302375724045104879676, 1076369110199685333, true⟩
/-- Precomputed dyadic enclosure of the central profile parameter. -/
def fastKap0Iso : B := ⟨6277101735386680763835789423739161472143824930763788875278, 5549822604476489967, true⟩

theorem fastCY1_eq : fastCY1 = cY1 := by decide +kernel
theorem fastCY1p_eq : fastCY1p = cY1p := by decide +kernel
theorem fastRhoIso_eq : fastRhoIso = rhoIso := by decide +kernel
theorem fastKap0Iso_eq : fastKap0Iso = kap0Iso := by decide +kernel

/-- Evaluate `(S_iso(p), S_iso'(p))` simultaneously at an exact radius-0 point `p0 ∈ [0, 1]`. -/
def SValDerivExactPt (p0 : B) : B × B :=
  let okPt := band p0.ok (band (Nat.beq p0.R 0) (band (B.nonneg p0) (B.le p0 B.one)))
  let isRight := B.lt B.half p0
  let p := bsel isRight (B.sub B.one p0) p0
  let resLeft : B × B :=
    bsel (B.exactEq p B.zero) (B.zero, fastKap0Iso)
      (bsel (B.exactEq p B.half) (B.one, B.zero)
        (bsel (B.le p cA1) (B.mul fastKap0Iso p, fastKap0Iso)
          (let yp := YValDerivLeft p
           bsel (B.le cA2 p) yp
             (B.sub (B.mul fastKap0Iso p) (B.mul fastRhoIso (B.sub (B.add fastCY1 (B.mul fastCY1p (B.sub p cA1))) yp.1)),
              B.sub fastKap0Iso (B.mul fastRhoIso (B.sub fastCY1p yp.2))))))
  let sv := resLeft.1
  let sdv := bsel isRight (B.neg resLeft.2) resLeft.2
  (⟨sv.M, sv.R, band okPt sv.ok⟩, ⟨sdv.M, sdv.R, band okPt sdv.ok⟩)

/-- Evaluate `S_iso(p)` at an exact radius-0 point `p0 ∈ [0, 1]`. -/
def SValExactPt (p0 : B) : B :=
  (SValDerivExactPt p0).1

/-- Evaluate `S_iso'(p)` at an exact radius-0 point `p0 ∈ [0, 1]`. -/
def SDerivExactPt (p0 : B) : B :=
  (SValDerivExactPt p0).2

/-- Simultaneous sound enclosure of `(S_iso(c), S_iso'(c))` on ANY ball `c` enclosing a real `x ∈ [0, 1]`. -/
def SValDerivPt (c : B) : B × B :=
  let cl := c.lower01
  let ch := c.upper01
  bsel (B.exactEq cl ch) (SValDerivExactPt cl)
    (let pl := SValDerivExactPt cl
     let ph := SValDerivExactPt ch
     let lo := B.min pl.1 ph.1
     let hi := bsel (band (B.lt cl B.half) (B.lt B.half ch)) B.one (B.max pl.1 ph.1)
     (B.hull lo hi, B.hull ph.2 pl.2))

/-- Sound enclosure of concave symmetric `S_iso(c)` on ANY ball `c` enclosing a real `x ∈ [0, 1]`. -/
def SValPt (c : B) : B :=
  (SValDerivPt c).1

/-- Sound enclosure of non-increasing `S_iso'(c)` on ANY ball `c` enclosing a real `x ∈ [0, 1]`. -/
def SDerivPt (c : B) : B :=
  (SValDerivPt c).2

/-- Lambda-free interval union helper (`⟨0, 0, false⟩` acts as identity when `cur.ok = false`!). -/
def mergeB (cur nxt : B) : B :=
  bsel cur.ok (B.hull cur nxt) nxt

/-- Certified enclosure of piecewise `S_iso''(u) ≤ 0` across all smooth pieces intersecting `[uLo, uHi] ⊆ [0, 1]`. -/
def SD2Encl (uLo uHi : B) : B :=
  let ul := uLo.lower01
  let uh := uHi.upper01
  let okOrd := B.le ul uh
  let wPair :=
    bsel (B.le uh B.half) (ul, uh)
      (bsel (B.le B.half ul) ((B.sub B.one uh).lower01, (B.sub B.one ul).upper01)
        ((B.min ul (B.sub B.one uh).lower01).lower01, B.half))
  let wLo := wPair.1
  let wHi := wPair.2
  let isPt := B.exactEq wLo wHi
  let acc0 : B := ⟨0, 0, false⟩
  let acc1 :=
    bsel (bor (B.lt wLo cA1) (band isPt (B.exactEq wLo cA1)))
      (mergeB acc0 B.zero)
      acc0
  let twoPi := B.mul B.two B.fastPi
  let acc2 :=
    bsel (bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
              (band isPt (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))))
      (let pLo := (B.max wLo cA1).lower01
       let pHi := (B.min wHi cA2).upper01
       let yLo := YValLeft pLo
       let yHi := bsel (B.exactEq pLo pHi) yLo (YValLeft pHi)
       let twoPiRho := B.mul twoPi fastRhoIso
       mergeB acc1 (B.hull (B.neg (B.div twoPiRho yLo)) (B.neg (B.div twoPiRho yHi))))
      acc1
  let acc3 :=
    bsel (bor (B.lt cA2 wHi) (band isPt (B.exactEq wHi cA2)))
      (let pLo := (B.max wLo cA2).lower01
       let pHi := wHi.upper01
       let yLo := YValLeft pLo
       let yHi :=
         bsel (B.exactEq pHi B.half) B.one
           (bsel (B.exactEq pLo pHi) yLo (YValLeft pHi))
       mergeB acc2 (B.hull (B.neg (B.div twoPi yLo)) (B.neg (B.div twoPi yHi))))
      acc2
  ⟨acc3.M, acc3.R, band okOrd acc3.ok⟩

end YuHalf.Cert.ProfileEval
