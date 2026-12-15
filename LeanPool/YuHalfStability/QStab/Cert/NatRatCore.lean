/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

/-!
# Exact rational arithmetic over `Nat` for kernel-checked certificates: computational core (toolkit)

This file imports nothing beyond Lean core, so that certificate files (which only need the checker) load
instantly; the real-number semantics and soundness lemmas are in `QStab.Cert.NatRat`.

* `NQ`: a nonnegative rational `n / d`, stored as two `Nat`s with a proof of `0 < d` (not necessarily reduced),
  with addition, multiplication, truncated subtraction `max 0 (x - y)`, powers, comparisons, `max`/`min`,
  halving and `gcd` normalisation. All operations call the kernel-accelerated `Nat` primitives directly
  (`Nat.add`, `Nat.mul`, …): under `decide +kernel` this is about 3× faster than going through the
  `HAdd`/`HMul` instances, and about 20× faster than Mathlib's `ℚ` (measured in `scratch/w7/bench_*.lean`).
* `ZP`: a signed integer `p - n` stored as two `Nat`s (no `Int` in the hot path).
* `iroot k t`: an *unchecked candidate* for the floor `k`-th root of `t`, by Newton's iteration from above with
  fuel `200`. It may exhaust its fuel and is NOT necessarily the floor root (e.g. `iroot 512 (2^4608) = 624`,
  while the floor root is `512`; regression `iroot_not_floor_regression` in `QStab.Cert.NatRatTest`). No
  property of `iroot` is used anywhere.
* `ru k x`: a *validated* upper `k`-th root of `x` on the grid `2^{-40} ℕ`, for positive degree `k`: the
  candidate `m = iroot k ⌊2^{40k} x⌋ + 1` is kept only if the exact power check `⌊2^{40k} x⌋ < m^k` succeeds,
  otherwise the always valid fallback `⌊2^{40k} x⌋ + 1` is used; hence `x < (ru k x)^k` for every `0 < k`
  (`ru_spec` in `QStab.Cert.NatRat`). It agrees with the upper root `(⌊⌊2^{40k} x⌋^{1/k}⌋ + 1) / 2^{40}` of
  `small_noise.py` whenever the Newton candidate is the floor root, which is not guaranteed.
-/

@[expose] public section

namespace QStab.Cert

/-! ## Nonnegative rationals -/

/-- A nonnegative rational `n / d` with `0 < d` (not necessarily reduced). -/
structure NQ where
  /-- numerator -/
  n : Nat
  /-- denominator -/
  d : Nat
  /-- the denominator is positive -/
  hd : 0 < d

namespace NQ

/-- The natural number `k`. -/
def ofNat (k : Nat) : NQ := ⟨k, 1, Nat.one_pos⟩

/-- Sum. -/
def add (x y : NQ) : NQ :=
  ⟨Nat.add (Nat.mul x.n y.d) (Nat.mul y.n x.d), Nat.mul x.d y.d, Nat.mul_pos x.hd y.hd⟩

/-- Product. -/
def mul (x y : NQ) : NQ := ⟨Nat.mul x.n y.n, Nat.mul x.d y.d, Nat.mul_pos x.hd y.hd⟩

/-- Truncated difference `max 0 (x - y)`. -/
def tsub (x y : NQ) : NQ :=
  ⟨Nat.sub (Nat.mul x.n y.d) (Nat.mul y.n x.d), Nat.mul x.d y.d, Nat.mul_pos x.hd y.hd⟩

/-- Power. -/
def pow (x : NQ) (k : Nat) : NQ := ⟨Nat.pow x.n k, Nat.pow x.d k, Nat.pow_pos x.hd⟩

/-- Half. -/
def half (x : NQ) : NQ := ⟨x.n, Nat.mul 2 x.d, Nat.mul_pos Nat.two_pos x.hd⟩

/-- `x ≤ y`. -/
def ble (x y : NQ) : Bool := Nat.ble (Nat.mul x.n y.d) (Nat.mul y.n x.d)

/-- `x < y`. -/
def blt (x y : NQ) : Bool := Nat.blt (Nat.mul x.n y.d) (Nat.mul y.n x.d)

/-- Maximum. -/
def max (x y : NQ) : NQ := cond (ble x y) y x

/-- Minimum. -/
def min (x y : NQ) : NQ := cond (ble x y) x y

/-- Division of numerator and denominator by their `gcd` (same value). -/
def norm (x : NQ) : NQ :=
  ⟨Nat.div x.n (Nat.gcd x.n x.d), Nat.div x.d (Nat.gcd x.n x.d),
    Nat.div_pos (Nat.le_of_dvd x.hd (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ x.hd)⟩

end NQ

/-! ## Signed integers as differences of naturals -/

/-- The integer `p - n`. -/
structure ZP where
  /-- positive part -/
  p : Nat
  /-- negative part -/
  n : Nat

namespace ZP

/-- Sum. -/
def add (x y : ZP) : ZP := ⟨Nat.add x.p y.p, Nat.add x.n y.n⟩

/-- Negation. -/
def neg (x : ZP) : ZP := ⟨x.n, x.p⟩

/-- Product with a natural number. -/
def mulNat (x : ZP) (c : Nat) : ZP := ⟨Nat.mul x.p c, Nat.mul x.n c⟩

/-- `x ≤ T` for a natural number `T`. -/
def leNat (x : ZP) (T : Nat) : Bool := Nat.ble x.p (Nat.add T x.n)

end ZP

/-! ## Integer root candidates and validated `2^{-40}`-grid upper roots (cf. `small_noise.py`) -/

/-- Newton's step `x ↦ ⌊((k-1)x + ⌊t / x^{k-1}⌋) / k⌋` for `k`-th roots of `t`, iterated while it strictly
decreases and for at most `fuel` steps. The result is an unchecked candidate: if the fuel runs out first it need
not be the floor root. -/
def irootAux (k t : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    let y := Nat.div (Nat.add (Nat.mul (Nat.sub k 1) x) (Nat.div t (Nat.pow x (Nat.sub k 1)))) k
    cond (Nat.blt y x) (irootAux k t fuel y) x

/-- An unchecked candidate for the floor `k`-th root of `t` (`0` for `t = 0`): `irootAux` with fuel `200`,
started at the power of two `2^{⌊log₂ t / k⌋ + 1} > t^{1/k}` (for `0 < k`). The fuel may run out before the
iteration converges, so the result is NOT necessarily the floor root: `iroot 512 (2^4608) = 624`, while
`⌊(2^4608)^{1/512}⌋ = 512` (`QStab.Cert.iroot_not_floor_regression`). Only used to *propose* roots: every use
is validated by an exact power check (`ruOfT`). -/
def iroot (k t : Nat) : Nat :=
  cond (Nat.beq t 0) 0 (irootAux k t 200 (Nat.pow 2 (Nat.add (Nat.div (Nat.log2 t) k) 1)))

/-- A validated upper `k`-th root of `t`: the candidate `m = iroot k t + 1` if the exact power check `t < m^k`
succeeds, otherwise the fallback `t + 1`; for `0 < k` either way `t < (ruOfT k t)^k` (`ruOfT_spec`). -/
def ruOfT (k t : Nat) : Nat :=
  let m := Nat.add (iroot k t) 1
  cond (Nat.blt t (Nat.pow m k)) m (Nat.add t 1)

/-- Numerator of the validated upper root of `x`: `ruOfT k ⌊2^{40k} x⌋`. -/
def ruNum (k : Nat) (x : NQ) : Nat :=
  ruOfT k (Nat.div (Nat.mul x.n (Nat.pow 2 (Nat.mul 40 k))) x.d)

/-- A validated upper `k`-th root of `x` on the grid `2^{-40} ℕ`: `ru k x = ruOfT k ⌊2^{40k} x⌋ / 2^{40}`, so
that `x < (ru k x)^k` for every `0 < k` (`ru_spec`). It equals the upper root `(⌊⌊2^{40k} x⌋^{1/k}⌋ + 1) / 2^{40}`
of `small_noise.py` whenever the Newton candidate `iroot` is the floor root, which is not guaranteed. -/
def ru (k : Nat) (x : NQ) : NQ := ⟨ruNum k x, Nat.pow 2 40, Nat.pow_pos Nat.two_pos⟩

end QStab.Cert
