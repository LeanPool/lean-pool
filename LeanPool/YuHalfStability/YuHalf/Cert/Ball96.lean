/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

/-!
# `YuHalf.Cert.Ball96`: Outward-Rounded 96-Bit Fixed-Point Ball Arithmetic (Computational Core)

Pure Lean 4 core (`Init` only — zero Mathlib imports) so that certificate shards replayed with
`decide +kernel` compile in seconds and exercise only GMP-backed kernel `Nat` primitives.

A ball `a = ⟨M, R, ok⟩ : B` denotes, when `ok = true`, the closed real interval with
* midpoint `m = (M - 2^192) / 2^96`, and
* radius `r = R / 2^96`
(`ok = false` means "no information"; see `YuHalf.Cert.Bmem` in `YuHalf/Cert/Ball96Sound.lean`).

With `O = 2^192` (`B.cO`) and `S = 2^96` (`B.cS`), every saturating `Nat.sub` whose mathematical
value could be negative folds its reversed residual into the radius, making all raw operations
sound for every input ball without range assumptions. Both `B.sqrt` and `B.sqrtNonneg` use
endpoint monotonicity `[√lo, √hi]` with an untrusted bit-scaled Newton guess whose error is
bounded *a posteriori* by `sqrtE s N = ⌊|s² - N| / s⌋ + 1` (`≤ 2` ulps of `2⁻⁹⁶` across `[2⁻⁹⁶, 2⁶⁰]`).
-/

@[expose] public section

namespace YuHalf.Cert

/-- Short-circuiting Boolean conjunction via `Bool.casesOn` (kernel-friendly). -/
def band (x y : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) x false (Bool.casesOn (motive := fun _ => Bool) y false true)

/-- Short-circuiting Boolean disjunction via `Bool.casesOn`. -/
def bor (x y : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) x (Bool.casesOn (motive := fun _ => Bool) y false true) true

/-- Conditional `if c then t else e` via `Bool.casesOn`. -/
def bsel {α : Type} (c : Bool) (t e : α) : α :=
  Bool.casesOn (motive := fun _ => α) c e t

/-- Outward-rounded 96-bit fixed-point ball: `m = (M - 2^192) / 2^96`, `r = R / 2^96`. -/
structure B where
  /-- Fixed-point midpoint in the shifted encoding. -/
  M : Nat
  /-- Nonnegative radius in fixed-point units. -/
  R : Nat
  /-- Whether the midpoint and radius can be used as a certified enclosure. -/
  ok : Bool
  deriving Repr, DecidableEq

namespace B

/-- `S = 2^96`. -/
def cS : Nat := 79228162514264337593543950336

/-- `O = 2^192`. -/
def cO : Nat := 6277101735386680763835789423207666416102355444464034512896

/-- `2O = 2^193`. -/
def cO2 : Nat := 12554203470773361527671578846415332832204710888928069025792

/-- `O² + O·S = 2^384 + 2^288`. -/
def cC : Nat := 39402006196394479212279040100640937041489525912620828916095114244346177922294558328854730231778075137819161365839872

/-- `2O² + O·S = 2^385 + 2^288`. -/
def cC2 : Nat := 78804012392788958424558080200784550846569265183086275584043407648591899693791768940268996486662990778625789356146688

/-- `|M - O| = |m| · 2^96`. -/
def am (a : B) : Nat := Nat.add (Nat.sub a.M cO) (Nat.sub cO a.M)

/-! ## Exact & Outward-Rounded Constants -/

/-- Exact `0`. -/
def zero : B := ⟨cO, 0, true⟩

/-- Exact `1`. -/
def one : B := ⟨Nat.add cO cS, 0, true⟩

/-- Exact `2`. -/
def two : B := ⟨Nat.add cO (Nat.shiftLeft cS 1), 0, true⟩

/-- Exact `3`. -/
def three : B := ⟨Nat.add cO (Nat.mul 3 cS), 0, true⟩

/-- Exact `4`. -/
def four : B := ⟨Nat.add cO (Nat.shiftLeft cS 2), 0, true⟩

/-- Exact `1/2`. -/
def half : B := ⟨Nat.add cO (Nat.shiftRight cS 1), 0, true⟩

/-- Outward-rounded ball enclosing `(n : ℝ) / (d : ℝ)` (also valid for `d = 0`, where `n / 0 = 0`). -/
def ofRat (n : Int) (d : Nat) : B :=
  match n with
  | Int.ofNat k =>
    ⟨Nat.add cO (Nat.div (Nat.shiftLeft k 96) d),
      bsel (Nat.beq (Nat.mod (Nat.shiftLeft k 96) d) 0) 0 1, true⟩
  | Int.negSucc k =>
    ⟨Nat.sub cO (Nat.div (Nat.shiftLeft (Nat.add k 1) 96) d),
      Nat.add (bsel (Nat.beq (Nat.mod (Nat.shiftLeft (Nat.add k 1) 96) d) 0) 0 1)
        (Nat.sub (Nat.div (Nat.shiftLeft (Nat.add k 1) 96) d) cO), true⟩

/-- Exact (for `e ≤ 96`) or 1-ulp enclosure of `n / 2^e`. -/
def ofDyadic (n : Int) (e : Nat) : B :=
  ofRat n (Nat.shiftLeft 1 e)

/-- Exact integer ball `(n : ℝ)`. -/
def ofInt (n : Int) : B :=
  ofRat n 1

/-! ## Interval-Bound Constructor (`fromShifted`) for `hull`, `min`, `max`, `sqrt` -/

/-- Construct a ball enclosing any `x` with `loShift - shift ≤ x · 2^96 + 2^192 ≤ hiExact`. -/
def fromShifted (loShift hiExact shift : Nat) (k : Bool) : B :=
  ⟨Nat.shiftRight (Nat.sub (Nat.add loShift hiExact) shift) 1,
    Nat.add
      (Nat.add (Nat.shiftRight (Nat.sub (Nat.add hiExact shift) loShift) 1) 2)
      (Nat.add (Nat.sub shift (Nat.add loShift hiExact))
        (Nat.sub loShift (Nat.add hiExact shift))),
    k⟩

/-- Strict minimum of two natural numbers, used by the kernel evaluator. -/
def natMin (x y : Nat) : Nat := bsel (Nat.blt x y) x y

/-- Strict maximum of two natural numbers, used by the kernel evaluator. -/
def natMax (x y : Nat) : Nat := bsel (Nat.blt x y) y x

/-- Raw convex hull enclosing `[min x y, max x y]` for `x ∈ a`, `y ∈ b`. -/
def hullR (a b : B) (k : Bool) : B :=
  fromShifted
    (natMin (Nat.add a.M b.R) (Nat.add b.M a.R))
    (natMax (Nat.add a.M a.R) (Nat.add b.M b.R))
    (Nat.add a.R b.R)
    k

/-- Raw enclosure of `max x y`. -/
def maxR (a b : B) (k : Bool) : B :=
  fromShifted
    (natMax (Nat.add a.M b.R) (Nat.add b.M a.R))
    (natMax (Nat.add a.M a.R) (Nat.add b.M b.R))
    (Nat.add a.R b.R)
    k

/-- Raw enclosure of `min x y`. -/
def minR (a b : B) (k : Bool) : B :=
  fromShifted
    (natMin (Nat.add a.M b.R) (Nat.add b.M a.R))
    (natMin (Nat.add a.M a.R) (Nat.add b.M b.R))
    (Nat.add a.R b.R)
    k

/-! ## Raw Field Operations -/

/-- Raw sum `x + y`. -/
def addR (a b : B) (k : Bool) : B :=
  ⟨Nat.sub (Nat.add a.M b.M) cO, Nat.add (Nat.add a.R b.R) (Nat.sub cO (Nat.add a.M b.M)), k⟩

/-- Raw negation `-x`. -/
def negR (a : B) (k : Bool) : B :=
  ⟨Nat.sub cO2 a.M, Nat.add a.R (Nat.sub a.M cO2), k⟩

/-- Raw difference `x - y`. -/
def subR (a b : B) (k : Bool) : B :=
  addR a (negR b true) k

/-- Raw product `x * y`. -/
def mulR (a b : B) (k : Bool) : B :=
  ⟨Nat.shiftRight (Nat.sub (Nat.add (Nat.mul a.M b.M) cC) (Nat.shiftLeft (Nat.add a.M b.M) 192)) 96,
    Nat.add
      (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (am a) b.R) (Nat.mul (Nat.add (am b) b.R) a.R)) 96) 3)
      (Nat.shiftRight (Nat.sub (Nat.shiftLeft (Nat.add a.M b.M) 192) (Nat.add (Nat.mul a.M b.M) cC)) 96), k⟩

/-- Validity of `inv`: `r < |m|` (ball strictly avoids `0`). -/
def invV (a : B) : Bool := Nat.blt a.R (am a)

/-- Denominator `|M - O|² - R²` of symmetric `1 / x` enclosure. -/
def invD (a : B) : Nat := Nat.sub (Nat.mul (am a) (am a)) (Nat.mul a.R a.R)

/-- Raw symmetric inverse `1 / x` (valid when `invV a = true`). -/
def invR (a : B) (k : Bool) : B :=
  ⟨Nat.sub (Nat.add cO (Nat.div (Nat.shiftLeft (Nat.sub a.M cO) 192) (invD a)))
      (Nat.div (Nat.shiftLeft (Nat.sub cO a.M) 192) (invD a)),
    Nat.add (Nat.add (Nat.div (Nat.shiftLeft a.R 192) (invD a)) 3)
      (Nat.sub (Nat.div (Nat.shiftLeft (Nat.sub cO a.M) 192) (invD a))
        (Nat.add cO (Nat.div (Nat.shiftLeft (Nat.sub a.M cO) 192) (invD a)))), k⟩

/-! ## Endpoint Square Root (`sqrt` and `sqrtNonneg`) -/

/-- Untrusted bit-scaled initial guess `≈ 2^{⌊log₂ N / 2⌋}` for `√N` (pure `Nat` shifts/comparisons). -/
def initSqrt (N : Nat) : Nat :=
  let s7 := bsel (Nat.blt (Nat.shiftRight N 192) 1) 0 96
  let N7 := Nat.shiftRight N (Nat.shiftLeft s7 1)
  let s6 := bsel (Nat.blt (Nat.shiftRight N7 128) 1) 0 64
  let N6 := Nat.shiftRight N7 (Nat.shiftLeft s6 1)
  let s5 := bsel (Nat.blt (Nat.shiftRight N6 64) 1) 0 32
  let N5 := Nat.shiftRight N6 (Nat.shiftLeft s5 1)
  let s4 := bsel (Nat.blt (Nat.shiftRight N5 32) 1) 0 16
  let N4 := Nat.shiftRight N5 (Nat.shiftLeft s4 1)
  let s3 := bsel (Nat.blt (Nat.shiftRight N4 16) 1) 0 8
  let N3 := Nat.shiftRight N4 (Nat.shiftLeft s3 1)
  let s2 := bsel (Nat.blt (Nat.shiftRight N3 8) 1) 0 4
  let N2 := Nat.shiftRight N3 (Nat.shiftLeft s2 1)
  let s1 := bsel (Nat.blt (Nat.shiftRight N2 4) 1) 0 2
  let N1 := Nat.shiftRight N2 (Nat.shiftLeft s1 1)
  let s0 := bsel (Nat.blt (Nat.shiftRight N1 2) 1) 0 1
  Nat.shiftLeft 1 (Nat.add s7 (Nat.add s6 (Nat.add s5 (Nat.add s4 (Nat.add s3 (Nat.add s2 (Nat.add s1 s0)))))))

/-- One untrusted Heron/Newton step. -/
def nstep (N x : Nat) : Nat := Nat.shiftRight (Nat.add x (Nat.div N x)) 1

/-- Seven untrusted Heron/Newton steps from `initSqrt N`. -/
def newton (N : Nat) : Nat :=
  nstep N (nstep N (nstep N (nstep N (nstep N (nstep N (nstep N (initSqrt N)))))))

/-- A posteriori error bound `⌊|s² - N| / s⌋ + 1 > |√N - s|` for `s > 0`. -/
def sqrtE (s N : Nat) : Nat :=
  let s2 := Nat.mul s s
  Nat.add (Nat.div (Nat.add (Nat.sub s2 N) (Nat.sub N s2)) s) 1

/-- Validity of positive integer `√(X · S)`: either `X = 0` or `0 < newton (X · S)`. -/
def sqrtPtV (X : Nat) : Bool :=
  bsel (Nat.beq X 0) true (Nat.blt 0 (newton (Nat.shiftLeft X 96)))

/-- Certified integer lower bound `≤ √(X · 2^96)` when `sqrtPtV X = true`. -/
def sqrtLoNat (X : Nat) : Nat :=
  let N := Nat.shiftLeft X 96
  let s := newton N
  bsel (Nat.beq X 0) 0 (Nat.sub s (sqrtE s N))

/-- Certified integer upper bound `≥ √(X · 2^96)` when `sqrtPtV X = true`. -/
def sqrtHiNat (X : Nat) : Nat :=
  let N := Nat.shiftLeft X 96
  let s := newton N
  bsel (Nat.beq X 0) 0 (Nat.add s (sqrtE s N))

/-- `loNat a = max(0, M - (cO + R))` (`max(0, m - r) · 2^96`). -/
def loNat (a : B) : Nat := Nat.sub a.M (Nat.add cO a.R)

/-- `hiNat a = max(0, (M + R) - cO)` (`max(0, m + r) · 2^96`). -/
def hiNat (a : B) : Nat := Nat.sub (Nat.add a.M a.R) cO

/-- Validity of `sqrtNonneg` (valid for ALL real balls; only checks `s > 0` at nonzero endpoints). -/
def sqrtNonnegV (a : B) : Bool :=
  band (sqrtPtV (loNat a)) (sqrtPtV (hiNat a))

/-- Validity of strict `sqrt`: additionally certifies `r < m` (`0 < x` for all `x ∈ a`). -/
def sqrtV (a : B) : Bool :=
  band (Nat.blt a.R (Nat.sub a.M cO)) (sqrtNonnegV a)

/-- Construct a nonnegative ball enclosing `[lo / 2^96, hi / 2^96]` with zero negative spillover:
for `lo ≤ hi`, `mid = ⌊(lo + hi + 1) / 2⌋ ≥ lo` and `rad = mid - lo`, so `M - R = cO + lo ≥ cO`
exactly (`fromNonnegBounds 0 0 true = zero` with `R = 0`), and `M + R = cO + 2·mid - lo ≥ cO + hi`. -/
def fromNonnegBounds (lo hi : Nat) (k : Bool) : B :=
  let mid := Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1
  let rad := natMax (Nat.sub mid lo) (Nat.sub hi mid)
  ⟨Nat.add cO mid, rad, k⟩

/-- Raw endpoint enclosure of `Real.sqrt x` (`= √(max(0, x))` in Mathlib). -/
def sqrtNonnegR (a : B) (k : Bool) : B :=
  fromNonnegBounds (sqrtLoNat (loNat a)) (sqrtHiNat (hiNat a)) k

/-- Raw endpoint enclosure of `Real.sqrt x` on strictly positive balls. -/
def sqrtR (a : B) (k : Bool) : B :=
  sqrtNonnegR a k

/-! ## Checked Operations -/

/-- Interval addition that propagates the validity of both input balls. -/
def add (a b : B) : B := addR a b (band a.ok b.ok)
/-- Interval negation that preserves the input validity flag. -/
def neg (a : B) : B := negR a a.ok
/-- Interval subtraction that propagates the validity of both input balls. -/
def sub (a b : B) : B := subR a b (band a.ok b.ok)

/-- Raw square `x²` via endpoint bounds `[max(0, |m| - r)², (|m| + r)²]`, exact `0` at `0`. -/
def sqR (a : B) (k : Bool) : B :=
  let loAbs := Nat.sub (am a) a.R
  let hiAbs := Nat.add (am a) a.R
  bsel (Nat.beq hiAbs 0)
    ⟨cO, 0, k⟩
    (fromNonnegBounds
      (Nat.shiftRight (Nat.mul loAbs loAbs) 96)
      (Nat.add (Nat.shiftRight (Nat.mul hiAbs hiAbs) 96) 1)
      k)

/-- Raw product `x * y` for nonnegative balls (`cO + R ≤ M`), exact `0` when either factor is `0`. -/
def mulNonnegR (a b : B) (k : Bool) : B :=
  let loA := loNat a
  let hiA := hiNat a
  let loB := loNat b
  let hiB := hiNat b
  bsel (bor (Nat.beq hiA 0) (Nat.beq hiB 0))
    ⟨cO, 0, k⟩
    (fromNonnegBounds
      (Nat.shiftRight (Nat.mul loA loB) 96)
      (Nat.add (Nat.shiftRight (Nat.mul hiA hiB) 96) 1)
      k)

/-- Test whether the encoded interval lies in the nonnegative half-line. -/
def isNonnegRaw (a : B) : Bool :=
  bsel (Nat.blt a.M (Nat.add cO a.R)) false true

/-- Outward-rounded product of two valid balls. -/
def mul (a b : B) : B :=
  let k := band a.ok b.ok
  bsel (band (isNonnegRaw a) (isNonnegRaw b)) (mulNonnegR a b k) (mulR a b k)

/-- Outward-rounded square of a ball. -/
def sq (a : B) : B := sqR a a.ok
/-- Outward-rounded inverse when the interval passes the nonzero guard. -/
def inv (a : B) : B := invR a (band a.ok (invV a))
/-- Outward-rounded quotient computed using the guarded inverse. -/
def div (a b : B) : B := mul a (inv b)
/-- Smallest enclosing ball up to the fixed-point rounding. -/
def hull (a b : B) : B := hullR a b (band a.ok b.ok)
/-- Outward-rounded enclosure of the pointwise maximum. -/
def max (a b : B) : B := maxR a b (band a.ok b.ok)
/-- Outward-rounded enclosure of the pointwise minimum. -/
def min (a b : B) : B := minR a b (band a.ok b.ok)
/-- Square-root enclosure with the interval clipped to the nonnegative half-line. -/
def sqrtNonneg (a : B) : B := sqrtNonnegR a (band a.ok (sqrtNonnegV a))
/-- Square-root enclosure with a strict positivity guard for the input interval. -/
def sqrt (a : B) : B := sqrtR a (band a.ok (sqrtV a))

/-- Exact `5`. -/
def five : B := ⟨Nat.add cO (Nat.mul 5 cS), 0, true⟩

/-- Exact `6`. -/
def six : B := ⟨Nat.add cO (Nat.mul 6 cS), 0, true⟩

/-- Exact `8`. -/
def eight : B := ⟨Nat.add cO (Nat.shiftLeft cS 3), 0, true⟩

/-- Raw intersection of two enclosures of the same real number `x`. -/
def interR (a b : B) (k : Bool) : B :=
  fromShifted
    (natMax (Nat.add a.M b.R) (Nat.add b.M a.R))
    (natMin (Nat.add a.M a.R) (Nat.add b.M b.R))
    (Nat.add a.R b.R)
    k

/-- Checked intersection of two enclosures of the same real `x`. -/
def inter (a b : B) : B := interR a b (band a.ok b.ok)

/-- Optional intersection: tightens `a` with `b` when `b.ok = true`, otherwise keeps `a`. -/
def interOpt (a b : B) : B := bsel b.ok (interR a b a.ok) a

/-- Exact radius-0 upper bound `|m| + r` on `|x|` for all `x ∈ a`. -/
def absMax (a : B) : B := ⟨Nat.add cO (Nat.add (am a) a.R), 0, a.ok⟩

/-- Exact radius-0 upper endpoint ball `m + r` (valid when `a.ok = true`). -/
def upperBall (a : B) : B := ⟨Nat.add a.M a.R, 0, a.ok⟩

/-- Lower endpoint ball `m - r` (radius `0` whenever `a.M ≥ a.R`, residual folded otherwise). -/
def lowerBall (a : B) : B := ⟨Nat.sub a.M a.R, Nat.sub a.R a.M, a.ok⟩

/-- Exact radius-0 `[0, 1]`-clamped lower endpoint `min(1, max(0, m - r))` for `x ∈ a ∩ [0, 1]`. -/
def lower01 (a : B) : B := ⟨Nat.add cO (natMin cS (loNat a)), 0, a.ok⟩

/-- Exact radius-0 `[0, 1]`-clamped upper endpoint `min(1, max(0, m + r))` for `x ∈ a ∩ [0, 1]`. -/
def upper01 (a : B) : B := ⟨Nat.add cO (natMin cS (hiNat a)), 0, a.ok⟩

/-- Exact equality of two radius-0 valid balls (`a = b` as exact singletons). -/
def exactEq (a b : B) : Bool :=
  band (band a.ok b.ok) (band (band (Nat.beq a.R 0) (Nat.beq b.R 0)) (Nat.beq a.M b.M))

/-- Exact radius-0 midpoint `⌊(a.M + b.M) / 2⌋`: `lbOf (midPt a b) = ubOf (midPt a b)`,
guaranteeing zero gap between `[lbOf a, ubOf m]` and `[lbOf m, ubOf b]` on any split,
and exact `(a + b) / 2` for dyadics with denominator `2^e` (`e < 96`). -/
def midPt (a b : B) : B :=
  ⟨Nat.shiftRight (Nat.add a.M b.M) 1, 0, band a.ok b.ok⟩

/-- Enclosure of `Real.pi` from Mathlib's 20-digit bounds `3.14159265358979323846 < π < ...47`. -/
def pi : B :=
  hull
    (ofRat 314159265358979323846 100000000000000000000)
    (ofRat 314159265358979323847 100000000000000000000)

/-- Enclosure of `√π`. -/
def sqrtPi : B := sqrt pi

/-- Pre-evaluated `B` literals equal to `pi` and `sqrtPi` (verified by `decide +kernel`). -/
def fastPi : B := ⟨6277101735386680763835789423456569029414586529694743167930, 396140816, true⟩
/-- Precomputed dyadic enclosure of the square root of π for kernel evaluation. -/
def fastSqrtPi : B := ⟨6277101735386680763835789423348094677850931320519514128480, 111749262, true⟩

theorem fastPi_eq : fastPi = pi := by decide +kernel
theorem fastSqrtPi_eq : fastSqrtPi = sqrtPi := by decide +kernel

/-- Lambda-free top-level strict `Nat` identity: reduces `n` to a GMP `nat_lit` once without `fvar`s. -/
def normNat : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.succ m

/-- Lambda-free top-level strict `B` identity (`normB a = a` by `cases a; simp [normB]`). -/
def normB (a : B) : B :=
  ⟨normNat a.M, normNat a.R, a.ok⟩

/-- Force Lean's call-by-name kernel WHNF to reduce `n : Nat` once to an atomic GMP `nat_lit`
before passing it to `k`, preventing exponential DAG re-evaluation across loops and projections!
Mathematically `withNat n k = k n` by `cases n <;> rfl`. -/
def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

/-- Force strict call-by-value WHNF reduction of `a : B` (`M`, `R`, `ok`) once before passing to `k`.
Mathematically `withStrict a k = k a` by `rcases a with ⟨_ | m, _ | r, _ | _⟩ <;> rfl`. -/
def withStrict {α : Type} (a : B) (k : B → α) : α :=
  match a with
  | ⟨m0, r0, true⟩  => withNat m0 fun m => withNat r0 fun r => k ⟨m, r, true⟩
  | ⟨m0, r0, false⟩ => withNat m0 fun m => withNat r0 fun r => k ⟨m, r, false⟩

/-- Force strict call-by-value WHNF reduction of a pair `(a, b) : B × B` before passing to `k`. -/
def withStrict2 {α : Type} (ab : B × B) (k : B → B → α) : α :=
  match ab with
  | (a0, b0) =>
    withStrict a0 fun a =>
    withStrict b0 fun b =>
    k a b

/-! ## Certified Comparisons -/

/-- `0 < x` for all `x ∈ a` (`a.ok` and `cO + R < M`). -/
def pos (a : B) : Bool := band a.ok (Nat.blt (Nat.add cO a.R) a.M)

/-- `0 ≤ x` for all `x ∈ a` (`a.ok` and `cO + R ≤ M`). -/
def nonneg (a : B) : Bool := band a.ok (bsel (Nat.blt a.M (Nat.add cO a.R)) false true)

/-- `x < y` for all `x ∈ a, y ∈ b` (`a.ok`, `b.ok`, and `a.M + a.R + b.R < b.M`). -/
def lt (a b : B) : Bool := band (band a.ok b.ok) (Nat.blt (Nat.add a.M (Nat.add a.R b.R)) b.M)

/-- `x ≤ y` for all `x ∈ a, y ∈ b` (`a.ok`, `b.ok`, and `a.M + a.R + b.R ≤ b.M`). -/
def le (a b : B) : Bool :=
  band (band a.ok b.ok) (bsel (Nat.blt b.M (Nat.add a.M (Nat.add a.R b.R))) false true)

/-- `x < 0` for all `x ∈ a`. -/
def negPred (a : B) : Bool := lt a zero

/-- `x ≤ 0` for all `x ∈ a`. -/
def nonpos (a : B) : Bool := le a zero

end B

end YuHalf.Cert
