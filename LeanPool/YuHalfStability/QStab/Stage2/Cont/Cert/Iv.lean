/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

/-!
# C-B5 certificate: interval arithmetic core (computational, no Mathlib)

Fixed-point outward-rounded intervals for the kernel checker of `(C)` Lemma `continuationcert`
(`QStab/Stage2/Cont/CertIface.lean`, contract `continuation_cert`; design `scratch/cb5/DESIGN.md`).

* `Iv`: an interval `[lo/S, hi/S]` with `Int` endpoints at scale `S = 2^64` and a validity flag `ok`
  (`ok = false` means "no information", e.g. the explicit value `Iv.bad`). Among the arithmetic primitives on
  valid operands only `inv` produces it, namely for an interval that is not strictly positive (it then returns
  `Iv.bad`); the other primitives propagate the operands' flags, and the elementary evaluators below inherit
  this. The integration evaluators also conjoin admissibility guards into `ok` (`pieceI`: `a ≤ lo ≤ hi`;
  `topI`: `t_K ≤ s0_lo`; `FI`: `s_hi ≤ s0_lo` and `k ≤ K`), so they can return `ok = false` on valid inputs, e.g.
  `(pieceI 1 0 0).ok = false` and `(FI jtab (Iv.pt 1)).ok = false` (regressions in `IvTest.lean`).
  The real semantics (`Iv.mem`, in `IvSound.lean`) is *weak*: `I.mem x :↔ (I.ok = true → lo/S ≤ x ≤ hi/S)`,
  so every operation is sound without side conditions and the final tests `posB`/`negB` demand `ok`.
* All operations round outward (floor for lower ends, ceil for upper ends) and call the kernel-accelerated
  `Nat`/`Int` primitives directly. `isqrt` is Newton's iteration with fuel from a decision-tree guess; its
  result is only *proposed*: `sqrtLoN`/`sqrtHiN` validate it a posteriori (`r² ≤ N`, resp. `N ≤ r²`) with
  trivially valid fallbacks.
* Elementary evaluators: `sigM`, `sigP` (`σ_∓ = (1 ∓ x)/2`), `rs` (`σ^{-1/2}`), `phiOf`, `dphiOf`, `ddphiOf`
  (`φ, φ', φ''` from `σ_∓^{-1/2}`), `DI` (`D(x) = √(1+√(1-x²))`), `eI` (`e(s)`), `sOfI` (`s(x)`), `s0I`.
* J-table interface: `JT` (binary search tree of numerators of partial midpoint/trapezoid sums at the
  grid `t_k = k/4096`), `stepOK`/`tabOK` (kernel step checks), `pieceI`/`topI` (partial and top pieces),
  `FI` (enclosure of `F` on an interval `X ⊆ [0, 1)`), `FsupI` (enclosure of `F(1) = J(s0)`).
-/

@[expose] public section

namespace QStab.Cont.Cert

/-- The scale `S = 2^64`. -/
def S : Nat := 18446744073709551616

/-- `S^2 = 2^128`. -/
def S2 : Nat := 340282366920938463463374607431768211456

/-! ## `Int` helpers (constructor cases, no instances) -/

/-- `a ≤ b`. -/
def ile : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.ble a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc a, Int.negSucc b => Nat.ble b a

/-- `a < b`. -/
def ilt : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.blt a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc a, Int.negSucc b => Nat.blt b a

/-- Minimum. -/
def imin (a b : Int) : Int := cond (ile a b) a b

/-- Maximum. -/
def imax (a b : Int) : Int := cond (ile a b) b a

/-- `⌊x / S⌋`. -/
def fdS : Int → Int
  | Int.ofNat n => Int.ofNat (Nat.div n S)
  | Int.negSucc n => Int.negSucc (Nat.div n S)

/-- `⌈x / S⌉`. -/
def cdS : Int → Int
  | Int.ofNat n => Int.ofNat (Nat.div (Nat.add n 18446744073709551615) S)
  | Int.negSucc n => Int.negOfNat (Nat.div (Nat.succ n) S)

/-- `⌊x / d⌋` (meaningful for `d > 0`). -/
def fdN (x : Int) (d : Nat) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat (Nat.div n d)
  | Int.negSucc n => Int.negSucc (Nat.div n d)

/-- `⌈x / d⌉` (meaningful for `d > 0`). -/
def cdN (x : Int) (d : Nat) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat (Nat.div (Nat.add n (Nat.sub d 1)) d)
  | Int.negSucc n => Int.negOfNat (Nat.div (Nat.succ n) d)

/-! ## Intervals -/

/-- The interval `[lo/S, hi/S]` (meaningful only when `ok = true`). -/
structure Iv where
  /-- lower numerator -/
  lo : Int
  /-- upper numerator -/
  hi : Int
  /-- validity flag -/
  ok : Bool

namespace Iv

/-- The exact point `n / S`. -/
def pt (n : Nat) : Iv := ⟨Int.ofNat n, Int.ofNat n, true⟩

/-- The interval `[lo/S, hi/S]` (valid). -/
def cst (lo hi : Int) : Iv := ⟨lo, hi, true⟩

/-- No information. -/
def bad : Iv := ⟨0, 0, false⟩

/-- The point `1`. -/
def one : Iv := pt S

/-- Sum. -/
def add (a b : Iv) : Iv := ⟨Int.add a.lo b.lo, Int.add a.hi b.hi, a.ok && b.ok⟩

/-- Difference. -/
def sub (a b : Iv) : Iv := ⟨Int.sub a.lo b.hi, Int.sub a.hi b.lo, a.ok && b.ok⟩

/-- Negation. -/
def neg (a : Iv) : Iv := ⟨Int.neg a.hi, Int.neg a.lo, a.ok⟩

/-- Doubling. -/
def dbl (a : Iv) : Iv := ⟨Int.add a.lo a.lo, Int.add a.hi a.hi, a.ok⟩

/-- Product (four corner products, outward rounded). -/
def mul (a b : Iv) : Iv :=
  let p1 := Int.mul a.lo b.lo
  let p2 := Int.mul a.lo b.hi
  let p3 := Int.mul a.hi b.lo
  let p4 := Int.mul a.hi b.hi
  ⟨fdS (imin (imin p1 p2) (imin p3 p4)), cdS (imax (imax p1 p2) (imax p3 p4)), a.ok && b.ok⟩

/-- Square. -/
def sq (a : Iv) : Iv :=
  let p1 := Int.mul a.lo a.lo
  let p2 := Int.mul a.hi a.hi
  cond (ile 0 a.lo) ⟨fdS p1, cdS p2, a.ok⟩
    (cond (ile a.hi 0) ⟨fdS p2, cdS p1, a.ok⟩ ⟨0, cdS (imax p1 p2), a.ok⟩)

/-- Inverse of a positive interval (`ok = false` unless `0 < lo` and `0 < hi`). -/
def inv (a : Iv) : Iv :=
  match a.lo, a.hi with
  | Int.ofNat (Nat.succ n), Int.ofNat (Nat.succ m) =>
      ⟨Int.ofNat (Nat.div S2 (Nat.succ m)), Int.ofNat (Nat.div (Nat.add S2 n) (Nat.succ n)), a.ok⟩
  | _, _ => bad

/-- Newton's iteration `x ↦ ⌊(x + ⌊n/x⌋)/2⌋` for the floor square root, while it decreases. -/
def isqrtAux : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, n, x =>
    let y := Nat.shiftRight (Nat.add x (Nat.div n x)) 1
    cond (Nat.blt y x) (isqrtAux fuel n y) x

/-- Initial guess `2^(2i+2) ≥ √n` for `n ∈ [2^(4i), 2^(4i+4))` (decision tree for `2^64 ≤ n < 2^192`). -/
def guess (n : Nat) : Nat :=
  cond (Nat.blt n 18446744073709551616) 4294967296
  (cond (Nat.ble 6277101735386680763835789423207666416102355444464034512896 n) (Nat.succ n)
  (cond (Nat.blt n 340282366920938463463374607431768211456)
    (cond (Nat.blt n 79228162514264337593543950336)
      (cond (Nat.blt n 1208925819614629174706176)
        (cond (Nat.blt n 4722366482869645213696)
          (cond (Nat.blt n 295147905179352825856)
            (17179869184)
            (68719476736))
          (cond (Nat.blt n 75557863725914323419136)
            (274877906944)
            (1099511627776)))
        (cond (Nat.blt n 309485009821345068724781056)
          (cond (Nat.blt n 19342813113834066795298816)
            (4398046511104)
            (17592186044416))
          (cond (Nat.blt n 4951760157141521099596496896)
            (70368744177664)
            (281474976710656))))
      (cond (Nat.blt n 5192296858534827628530496329220096)
        (cond (Nat.blt n 20282409603651670423947251286016)
          (cond (Nat.blt n 1267650600228229401496703205376)
            (1125899906842624)
            (4503599627370496))
          (cond (Nat.blt n 324518553658426726783156020576256)
            (18014398509481984)
            (72057594037927936)))
        (cond (Nat.blt n 1329227995784915872903807060280344576)
          (cond (Nat.blt n 83076749736557242056487941267521536)
            (288230376151711744)
            (1152921504606846976))
          (cond (Nat.blt n 21267647932558653966460912964485513216)
            (4611686018427387904)
            (18446744073709551616)))))
    (cond (Nat.blt n 1461501637330902918203684832716283019655932542976)
      (cond (Nat.blt n 22300745198530623141535718272648361505980416)
        (cond (Nat.blt n 87112285931760246646623899502532662132736)
          (cond (Nat.blt n 5444517870735015415413993718908291383296)
            (73786976294838206464)
            (295147905179352825856))
          (cond (Nat.blt n 1393796574908163946345982392040522594123776)
            (1180591620717411303424)
            (4722366482869645213696)))
        (cond (Nat.blt n 5708990770823839524233143877797980545530986496)
          (cond (Nat.blt n 356811923176489970264571492362373784095686656)
            (18889465931478580854784)
            (75557863725914323419136))
          (cond (Nat.blt n 91343852333181432387730302044767688728495783936)
            (302231454903657293676544)
            (1208925819614629174706176))))
      (cond (Nat.blt n 95780971304118053647396689196894323976171195136475136)
        (cond (Nat.blt n 374144419156711147060143317175368453031918731001856)
          (cond (Nat.blt n 23384026197294446691258957323460528314494920687616)
            (4835703278458516698824704)
            (19342813113834066795298816))
          (cond (Nat.blt n 5986310706507378352962293074805895248510699696029696)
            (77371252455336267181195264)
            (309485009821345068724781056)))
        (cond (Nat.blt n 24519928653854221733733552434404946937899825954937634816)
          (cond (Nat.blt n 1532495540865888858358347027150309183618739122183602176)
            (1237940039285380274899124224)
            (4951760157141521099596496896))
          (cond (Nat.blt n 392318858461667547739736838950479151006397215279002157056)
            (19807040628566084398385987584)
            (79228162514264337593543950336)))))))

/-- Proposed floor square root (never trusted). -/
def isqrt (n : Nat) : Nat := cond (Nat.beq n 0) 0 (isqrtAux 80 n (guess n))

/-- Validated lower root: `r` with `r² ≤ n·S` (so `r/S ≤ √(n/S)`). -/
def sqrtLoN (n : Nat) : Nat :=
  let N := Nat.mul n S
  let r := isqrt N
  cond (Nat.ble (Nat.mul r r) N) r 0

/-- Validated upper root: `r` with `n·S ≤ r²` (so `√(n/S) ≤ r/S`). -/
def sqrtHiN (n : Nat) : Nat :=
  let N := Nat.mul n S
  let r := isqrt N
  cond (Nat.ble N (Nat.mul r r)) r
    (cond (Nat.ble N (Nat.mul (Nat.succ r) (Nat.succ r))) (Nat.succ r) (Nat.succ N))

/-- Square root (`Real.sqrt` is monotone on `ℝ`, negative parts clamp to `0`). -/
def sqrt (a : Iv) : Iv :=
  ⟨Int.ofNat (sqrtLoN a.lo.toNat), Int.ofNat (sqrtHiN a.hi.toNat), a.ok⟩

/-- Division by a positive natural number `d`. -/
def divNat (a : Iv) (d : Nat) : Iv := ⟨fdN a.lo d, cdN a.hi d, a.ok⟩

/-- Multiplication by a natural number. -/
def mulNat (a : Iv) (n : Nat) : Iv := ⟨Int.mul a.lo (Int.ofNat n), Int.mul a.hi (Int.ofNat n), a.ok⟩

/-- Intersection of two enclosures of the same number (keeps the valid one if only one is valid). -/
def meet (a b : Iv) : Iv := cond a.ok (cond b.ok ⟨imax a.lo b.lo, imin a.hi b.hi, true⟩ a) b

/-- Monotone hull `[a.lo, b.hi]` (for `f` nondecreasing, `a ∋ f(l)`, `b ∋ f(h)`). -/
def hullUp (a b : Iv) : Iv := ⟨a.lo, b.hi, a.ok && b.ok⟩

/-- Antitone hull `[b.lo, a.hi]` (for `f` nonincreasing, `a ∋ f(l)`, `b ∋ f(h)`). -/
def hullDn (a b : Iv) : Iv := ⟨b.lo, a.hi, a.ok && b.ok⟩

/-- Certified positivity. -/
def posB (a : Iv) : Bool := a.ok && ilt 0 a.lo

/-- Certified negativity. -/
def negB (a : Iv) : Bool := a.ok && ilt a.hi 0

/-- Certified nonnegativity. -/
def nonnegB (a : Iv) : Bool := a.ok && ile 0 a.lo

end Iv

open Iv

/-! ## Elementary evaluators -/

/-- `σ_-(x) = (1 - x)/2`. -/
def sigM (X : Iv) : Iv := divNat (sub one X) 2

/-- `σ_+(x) = (1 + x)/2`. -/
def sigP (X : Iv) : Iv := divNat (add one X) 2

/-- `σ^{-1/2} = 1/√σ`. -/
def rs (A : Iv) : Iv := inv (sqrt A)

/-- Cube. -/
def cube (A : Iv) : Iv := mul (sq A) A

/-- Fifth power. -/
def pow5 (A : Iv) : Iv := mul (sq (sq A)) A

/-- `φ = (σ_-^{-1/2} - σ_+^{-1/2})/4` from `A ∋ σ_-^{-1/2}`, `B ∋ σ_+^{-1/2}`. -/
def phiOf (A B : Iv) : Iv := divNat (sub A B) 4

/-- `φ' = (σ_-^{-3/2} + σ_+^{-3/2})/16`. -/
def dphiOf (A B : Iv) : Iv := divNat (add (cube A) (cube B)) 16

/-- `φ'' = 3 (σ_-^{-5/2} - σ_+^{-5/2})/64`. -/
def ddphiOf (A B : Iv) : Iv := divNat (mulNat (sub (pow5 A) (pow5 B)) 3) 64

/-- `D(x) = √(1 + √(1 - x²))`. -/
def DI (X : Iv) : Iv := sqrt (add one (sqrt (sub one (sq X))))

/-- `e(s) = 2 √(1 + s^6 / ((1 - s^4) √(1 - s^4)))`. -/
def eI (X : Iv) : Iv :=
  let s2 := sq X
  let s4 := sq s2
  let om := sub one s4
  dbl (sqrt (add one (mul (mul s4 s2) (inv (mul om (sqrt om))))))

/-- `s(x) = √(√((1 - x)/2))`. -/
def sOfI (X : Iv) : Iv := sqrt (sqrt (sigM X))

/-- `s0 = √(√(1/2))`. -/
def s0I : Iv := sqrt (sqrt (pt 9223372036854775808))

/-! ## The J-table and the enclosure of `F` -/

/-- Grid size `N = 4096`. -/
def NG : Nat := 4096

/-- Grid step numerator `S / N = 2^52`. -/
def GS : Nat := 4503599627370496

/-- `K = ⌊s0 N⌋ = 3444`. -/
def KT : Nat := 3444

/-- Grid point numerator `k S / N`. -/
def gridN (k : Nat) : Nat := Nat.mul k GS

/-- Midpoint numerator `(2k+1) S / (2N)`. -/
def midN (k : Nat) : Nat := Nat.mul (Nat.add (Nat.mul 2 k) 1) 2251799813685248

/-- A binary search tree of table entries: `get k` returns `(lo_k, hi_k)`, numerators (scale `S`) of
lower/upper bounds for `J(t_k)` (only the differences `lo_{k'} - lo_k`, `hi_{k'} - hi_k` are used). -/
inductive JT where
  /-- an entry -/
  | leaf (lo hi : Nat)
  /-- indices `< split` go left -/
  | node (split : Nat) (l r : JT)

/-- Table lookup. -/
def JT.get : JT → Nat → Nat × Nat
  | .leaf lo hi, _ => (lo, hi)
  | .node s l r, k => cond (Nat.blt k s) (JT.get l k) (JT.get r k)

/-- Step `k` given `e0 ∋ e(t_k)`, `e1 ∋ e(t_{k+1})`: `lo_{k+1} - lo_k ≤ ⌊e_lo(m_k)/N⌋` (midpoint rule) and
`hi_{k+1} - hi_k ≥ ⌈(e_hi(t_k) + e_hi(t_{k+1}))/(2N)⌉` (trapezoid rule). -/
def stepOK' (t : JT) (k : Nat) (e0 e1 : Iv) : Bool :=
  let a := JT.get t k
  let b := JT.get t (Nat.succ k)
  let em := eI (pt (midN k))
  em.ok && e0.ok && e1.ok &&
  Nat.ble b.1 (Nat.add a.1 (Nat.div em.lo.toNat 4096)) &&
  Nat.ble (Nat.add a.2 (Nat.div (Nat.add (Nat.add e0.hi.toNat e1.hi.toNat) 8191) 8192)) b.2

/-- Step `k` of the table check. -/
def stepOK (t : JT) (k : Nat) : Bool :=
  stepOK' t k (eI (pt (gridN k))) (eI (pt (gridN (Nat.succ k))))

/-- Steps `k, …, k + n - 1`, sharing the grid-point evaluations (`e0 ∋ e(t_k)`). -/
def tabOK (t : JT) : Nat → Nat → Iv → Bool
  | 0, _, _ => true
  | n + 1, k, e0 =>
    let e1 := eI (pt (gridN (Nat.succ k)))
    stepOK' t k e0 e1 && tabOK t n (Nat.succ k) e1

/-- `a + 2 ⌊(b - a)/2⌋`. -/
def evenDown (a b : Nat) : Nat := Nat.add a (Nat.mul 2 (Nat.div (Nat.sub b a) 2))

/-- Enclosure of `∫_{a/S}^{s} e` for every `s ∈ [lo/S, hi/S]` (needs `a ≤ lo ≤ hi ≤ s0·S`): midpoint rule on
`[a, evenDown a lo]` (lower) and trapezoid rule on `[a, hi]` (upper). -/
def pieceI (a lo hi : Nat) : Iv :=
  let b := evenDown a lo
  let em := eI (pt (Nat.div (Nat.add a b) 2))
  let ea := eI (pt a)
  let eh := eI (pt hi)
  ⟨fdS (Int.mul em.lo (Int.ofNat (Nat.sub b a))),
   cdN (Int.mul (Int.add ea.hi eh.hi) (Int.ofNat (Nat.sub hi a))) 36893488147419103232,
   em.ok && ea.ok && eh.ok && Nat.ble a lo && Nat.ble lo hi⟩

/-- Enclosure of the top piece `∫_{t_K}^{s0} e`: midpoint rule on `[t_K, evenDown t_K s0_lo]` and trapezoid
rule on `[t_K, s0]` with the exact end value `e(s0) = 2√2 = √8`. -/
def topI : Iv :=
  let s0 := s0I
  let tK := Nat.mul KT GS
  let b := evenDown tK s0.lo.toNat
  let em := eI (pt (Nat.div (Nat.add tK b) 2))
  let eK := eI (pt tK)
  let e8 := sqrt (pt 147573952589676412928)
  ⟨fdS (Int.mul em.lo (Int.ofNat (Nat.sub b tK))),
   cdN (Int.mul (Int.add eK.hi e8.hi) (Int.ofNat (Nat.sub s0.hi.toNat tK))) 36893488147419103232,
   s0.ok && em.ok && eK.ok && e8.ok && Nat.ble tK s0.lo.toNat⟩

/-- Enclosure of `F(1) = J(s0) = (J(t_K) - J(t_0)) + ∫_{t_K}^{s0} e`. -/
def FsupI (t : JT) : Iv :=
  let z := JT.get t KT
  let a := JT.get t 0
  add ⟨Int.subNatNat z.1 a.1, Int.subNatNat z.2 a.2, true⟩ topI

/-- Enclosure of `F(x)` for every `x ∈ X ⊆ [0, 1)`: `F(0) = 0`; otherwise, with `s = s(x) ∈ [s_lo, s_hi]`,
`k = ⌊s_lo N⌋`, `F(x) = ∫_s^{s0} e = (J(t_K) - J(t_k)) + ∫_{t_K}^{s0} e - ∫_{t_k}^{s} e`. -/
def FI (t : JT) (X : Iv) : Iv :=
  cond (ile X.hi 0) ⟨0, 0, X.ok⟩
  (let sI := sOfI X
   let slo := sI.lo.toNat
   let shi := sI.hi.toNat
   let k := Nat.div slo GS
   let z := JT.get t KT
   let a := JT.get t k
   let r := sub (add ⟨Int.subNatNat z.1 a.1, Int.subNatNat z.2 a.2, true⟩ topI) (pieceI (Nat.mul k GS) slo shi)
   ⟨r.lo, r.hi, r.ok && X.ok && sI.ok && Nat.ble shi s0I.lo.toNat && Nat.ble k KT⟩)

end QStab.Cont.Cert
