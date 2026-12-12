/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.NatRatCore
public import LeanPool.YuHalfStability.QStab.Cert.BB

/-!
# The bulk certificate: the checker (computable part)

A faithful transcription of `refs/check/programs/small_noise.py` into exact `Nat`-based rational arithmetic
(`QStab.Cert.NQ`), run on the stored bisection tree by `QStab.Cert.BTree.check` (Lean core only, no Mathlib):

* `clip`: `w₀ := max(w₀, a₀²)`, `w₁ := min(w₁, caps(a₀, a₁))` with `caps` the minimum of `1`, the two convex
  caps `max_{a ∈ {a₀,a₁}} (1 - a + a²)`, `max_{a ∈ {a₀,a₁}} (a² + ru(3(1-a)³))`, and the positive root
  `(-(1 - c'a₁²) + ru((1 - c'a₁²)² + 4c'))/(2c')` (`c' = 1435/10000`);
* `splitBox`: bisect the longer side (`a₁ - a₀ ≥ w₁ - w₀` splits `a`);
* `leafOK`: the box is empty (`w₁ < w₀`), or `glow > 0` (`glowOK`), or it is excluded by the low-influence cap
  (`exclOK`: `w₀ > 0`, `3a₁² ≤ w₀`, `w₀ > kup(a₁²/w₀)²`).

`ru(x, k)` is the validated `2^{-40}`-grid upper root `QStab.Cert.ru`. Truncated subtraction `NQ.tsub` stands for
Python's exact subtraction; it agrees with it wherever the Python program does not fail an assertion, and it is
also what the soundness proofs need (`max 0 (x - y) ≥ x - y`).

`kupOK` evaluates the Bernstein coefficients of `K_β(t)` on the 64 intervals `[βj/64, β(j+1)/64]` exactly, as
integers: with `β = p/q` (reduced), `D = 64³q⁴` and `F(x) = D·K_β(βx/64) = k₀ + k₁x + k₂x² + k₃x³`, the scaled
Bernstein coefficients on `[j, j+1]` are `3F(j)`, `3F(j) + F'(j)`, `3F(j+1) - F'(j+1)`, `3F(j+1)` (the same
rational numbers as `kup` computes, times `3D`). The checker compares all of them with a threshold `T` and also
checks the power guard `T² · den(w₀) < (3 D N_H)² · num(w₀)`; when both pass, `w₀ > (max(0, max v)/N_H)²`, i.e.
`kup(β)/N_H < √w₀` on `[0, β]` (`kupTestT_sound`). This is a sufficient exclusion test. `T = kupT …` is an
unchecked candidate (intended: the largest natural number satisfying the power guard, for which the test would
also be necessary), computed by the fuel-limited Newton iteration `iroot 2`, which may overshoot; only the power
guard is validated, and that is all soundness uses.
-/

@[expose] public section

namespace QStab.Cert.Bulk

open QStab.Cert

/-- A box `[a₀, a₁] × [w₀, w₁]`. -/
structure Box where
  /-- lower `a` -/
  a0 : NQ
  /-- upper `a` -/
  a1 : NQ
  /-- lower `W` -/
  w0 : NQ
  /-- upper `W` -/
  w1 : NQ

/-! ## Constants -/

/-- `1`. -/
def one : NQ := NQ.ofNat 1

/-- `c' = 1435/10000`. -/
def cst : NQ := ⟨1435, 10000, by decide⟩

/-- `1/(2c') = 10000/2870`. -/
def inv2c : NQ := ⟨10000, 2870, by decide⟩

/-- `c₁(1 - ρ²) = (1/8)(15/16) = 15/128` (`ρ = 1/4`). -/
def gainC : NQ := ⟨15, 128, by decide⟩

/-- `c₂ρ² = (5/128)(1/16) = 5/2048`. -/
def lossC2 : NQ := ⟨5, 2048, by decide⟩

/-- `c₃ρ⁴ = (21/1024)(1/256) = 21/262144`. -/
def lossC3 : NQ := ⟨21, 262144, by decide⟩

/-- `τρ⁴` with `τ = tauU = 1 - 7071067/10⁷ - c₁ - c₂ - c₃ = 8665839/80000000`. -/
def tauC : NQ := ⟨8665839, 20480000000, by decide⟩

/-! ## Clipping and splitting -/

/-- The convex cap `1 - a + a²`. -/
def cap1Q (a : NQ) : NQ := NQ.tsub (NQ.add one (NQ.mul a a)) a

/-- The convex cap `a² + ru(3(1-a)³)`. -/
def convCap (a : NQ) : NQ :=
  NQ.add (NQ.mul a a) (ru 2 (NQ.mul (NQ.ofNat 3) (NQ.pow (NQ.tsub one a) 3)))

/-- `1 - c'a₁²` (truncated at `0`). -/
def rootB (a1 : NQ) : NQ := NQ.tsub one (NQ.mul cst (NQ.mul a1 a1))

/-- The positive-root cap `(-B + ru(B² + 4c'))/(2c')`, `B = 1 - c'a₁²`. -/
def rootCap (a1 : NQ) : NQ :=
  NQ.mul (NQ.tsub (ru 2 (NQ.add (NQ.mul (rootB a1) (rootB a1)) (NQ.mul (NQ.ofNat 4) cst))) (rootB a1)) inv2c

/-- `caps(a₀, a₁)` of `small_noise.py`. -/
def capsQ (a0 a1 : NQ) : NQ :=
  NQ.min one (NQ.min (NQ.max (cap1Q a0) (cap1Q a1)) (NQ.min (NQ.max (convCap a0) (convCap a1)) (rootCap a1)))

/-- Clip a box: `w₀ := max(w₀, a₀²)`, `w₁ := min(w₁, caps(a₀, a₁))` (reduced fractions). -/
def clip (b : Box) : Box :=
  ⟨b.a0, b.a1, NQ.norm (NQ.max b.w0 (NQ.mul b.a0 b.a0)), NQ.norm (NQ.min b.w1 (capsQ b.a0 b.a1))⟩

/-- Bisect the longer side (`a₁ - a₀ ≥ w₁ - w₀` splits `a`), as `small_noise.py`. -/
def splitBox (b : Box) : Box × Box :=
  cond (NQ.ble (NQ.tsub b.w1 b.w0) (NQ.tsub b.a1 b.a0))
    (let m := NQ.norm (NQ.half (NQ.add b.a0 b.a1))
     (⟨b.a0, m, b.w0, b.w1⟩, ⟨m, b.a1, b.w0, b.w1⟩))
    (let m := NQ.norm (NQ.half (NQ.add b.w0 b.w1))
     (⟨b.a0, b.a1, b.w0, m⟩, ⟨b.a0, b.a1, m, b.w1⟩))

/-! ## The monotone lower bound `glow` -/

/-- `E₂(a₀, w₁) = 3w₁² - 2a₀⁴` (truncated at `0`). -/
def E2Q (a0 w1 : NQ) : NQ :=
  NQ.tsub (NQ.mul (NQ.ofNat 3) (NQ.pow w1 2)) (NQ.mul (NQ.ofNat 2) (NQ.pow a0 4))

/-- `E₃(a₀, w₁) = 15w₁³ - 30w₁a₀⁴ + 16a₀⁶` (truncated at `0`). -/
def E3Q (a0 w1 : NQ) : NQ :=
  NQ.tsub (NQ.add (NQ.mul (NQ.ofNat 15) (NQ.pow w1 3)) (NQ.mul (NQ.ofNat 16) (NQ.pow a0 6)))
    (NQ.mul (NQ.ofNat 30) (NQ.mul w1 (NQ.pow a0 4)))

/-- `ru(1 - w₀)`, an upper bound for `√(1 - W)`. -/
def sQ (w0 : NQ) : NQ := ru 2 (NQ.tsub one w0)

/-- `ru(15 w₁³ (1 - w₀))`, an upper bound for `√(5!! W³ (1 - W))`. -/
def S2Q (w0 w1 : NQ) : NQ := ru 2 (NQ.mul (NQ.mul (NQ.ofNat 15) (NQ.pow w1 3)) (NQ.tsub one w0))

/-- `ru(945 w₁⁵ (1 - w₀))`, an upper bound for `√(9!! W⁵ (1 - W))`. -/
def S3Q (w0 w1 : NQ) : NQ := ru 2 (NQ.mul (NQ.mul (NQ.ofNat 945) (NQ.pow w1 5)) (NQ.tsub one w0))

/-- `Σ_{j=2}^{4} C(4,j) ℓ^{4-j} r^j`. -/
def sum4Q (ell r : NQ) : NQ :=
  NQ.add (NQ.add (NQ.mul (NQ.ofNat 6) (NQ.mul (NQ.pow ell 2) (NQ.pow r 2)))
    (NQ.mul (NQ.ofNat 4) (NQ.mul ell (NQ.pow r 3)))) (NQ.pow r 4)

/-- `Σ_{j=2}^{6} C(6,j) ℓ^{6-j} r^j`. -/
def sum6Q (ell r : NQ) : NQ :=
  NQ.add (NQ.add (NQ.add (NQ.add
    (NQ.mul (NQ.ofNat 15) (NQ.mul (NQ.pow ell 4) (NQ.pow r 2)))
    (NQ.mul (NQ.ofNat 20) (NQ.mul (NQ.pow ell 3) (NQ.pow r 3))))
    (NQ.mul (NQ.ofNat 15) (NQ.mul (NQ.pow ell 2) (NQ.pow r 4))))
    (NQ.mul (NQ.ofNat 6) (NQ.mul ell (NQ.pow r 5)))) (NQ.pow r 6)

/-- The upper bound for `P₂`: `E + 4ρ² ru(15 w₁³ (1-w₀)) + Σ_{j=2}^{4} C(4,j) ℓ^{4-j} r^j` with
`E = E₂(a₀, w₁)`, `ℓ = ru(E, 4)`, `r = 3ρ ru(1-w₀)`. -/
def P2Q (a0 w0 w1 : NQ) : NQ :=
  NQ.add (NQ.add (E2Q a0 w1) (NQ.mul ⟨1, 4, by decide⟩ (S2Q w0 w1)))
    (sum4Q (ru 4 (E2Q a0 w1)) (NQ.mul ⟨3, 4, by decide⟩ (sQ w0)))

/-- The upper bound for `P₃`: `E + 6ρ² ru(945 w₁⁵ (1-w₀)) + Σ_{j=2}^{6} C(6,j) ℓ^{6-j} r^j` with
`E = E₃(a₀, w₁)`, `ℓ = ru(E, 6)`, `r = 5ρ ru(1-w₀)`. -/
def P3Q (a0 w0 w1 : NQ) : NQ :=
  NQ.add (NQ.add (E3Q a0 w1) (NQ.mul ⟨3, 8, by decide⟩ (S3Q w0 w1)))
    (sum6Q (ru 6 (E3Q a0 w1)) (NQ.mul ⟨5, 4, by decide⟩ (sQ w0)))

/-- The gain `c₁(1-ρ²)(1-w₁)`. -/
def gainQ (b : Box) : NQ := NQ.mul gainC (NQ.tsub one b.w1)

/-- The losses `c₂ρ² max(0, P₂-1) + c₃ρ⁴ max(0, P₃-1) + τρ⁴ P₃`. -/
def lossQ (b : Box) : NQ :=
  NQ.add (NQ.add (NQ.mul lossC2 (NQ.tsub (P2Q b.a0 b.w0 b.w1) one))
    (NQ.mul lossC3 (NQ.tsub (P3Q b.a0 b.w0 b.w1) one))) (NQ.mul tauC (P3Q b.a0 b.w0 b.w1))

/-- `glow(a₀, a₁, w₀, w₁) > 0`, i.e. loss < gain. -/
def glowOK (b : Box) : Bool := NQ.blt (lossQ b) (gainQ b)

/-! ## The low-influence exclusion -/

/-- The checks at the grid point `g` (`F` and `F'` by Horner): `3F(g) ≤ T`, `3F(g) + F'(g) ≤ T` if `g ≠ 64`,
`3F(g) - F'(g) ≤ T` if `g ≠ 0`. -/
def kupAt (k0 k1 k2 k3 : ZP) (T g : Nat) : Bool :=
  let F := ZP.add (ZP.mulNat (ZP.add (ZP.mulNat (ZP.add (ZP.mulNat k3 g) k2) g) k1) g) k0
  let F' := ZP.add (ZP.mulNat (ZP.add (ZP.mulNat (ZP.mulNat k3 3) g) (ZP.mulNat k2 2)) g) k1
  let F3 := ZP.mulNat F 3
  ZP.leNat F3 T && (Nat.beq g 64 || ZP.leNat (ZP.add F3 F') T) &&
    (Nat.beq g 0 || ZP.leNat (ZP.add F3 (ZP.neg F')) T)

/-- `kupAt` at `g = G, G-1, …, 0`. -/
def kupLoop (k0 k1 k2 k3 : ZP) (T : Nat) : Nat → Bool
  | 0 => kupAt k0 k1 k2 k3 T 0
  | g + 1 => kupAt k0 k1 k2 k3 T (g + 1) && kupLoop k0 k1 k2 k3 T g

/-- `k₀ = 64³q⁴e₀` of `F(x) = 64³q⁴ K_{p/q}(px/(64q)) = k₀ + k₁x + k₂x² + k₃x³`, with
`e = (e₀, …, e₆)` of (M) Sec. 7.4 (`e₁, e₄, e₅ < 0`). -/
def kupK0 (q : Nat) : ZP := ⟨Nat.mul (Nat.mul 262144 (Nat.pow q 4)) 3487476486, 0⟩

/-- `k₁ = 64²q²p(e₁q + e₃p)`. -/
def kupK1 (p q : Nat) : ZP :=
  ZP.mulNat ⟨Nat.mul 1459014320 p, Nat.mul 214438410 q⟩ (Nat.mul (Nat.mul 4096 (Nat.pow q 2)) p)

/-- `k₂ = 64qp²(e₂q + e₄p)`. -/
def kupK2 (p q : Nat) : ZP :=
  ZP.mulNat ⟨Nat.mul 1507452800 q, Nat.mul 4285317120 p⟩ (Nat.mul (Nat.mul 64 q) (Nat.pow p 2))

/-- `k₃ = p³(e₅q + e₆p)`. -/
def kupK3 (p q : Nat) : ZP :=
  ZP.mulNat ⟨Nat.mul 5060755456 p, Nat.mul 2928765440 q⟩ (Nat.pow p 3)

/-- `X = (3 · 64³q⁴ · N_H)² · num(w₀)`. -/
def kupX (q : Nat) (w0 : NQ) : Nat :=
  Nat.mul (Nat.pow (Nat.mul (Nat.mul 3 (Nat.mul 262144 (Nat.pow q 4))) 4042912500) 2) w0.n

/-- The threshold `T`, intended to be the largest natural number with `T² · d < X`. It is computed with the
unchecked Newton candidate `iroot`, so maximality is not guaranteed; `kupTestT` validates `T² · d < X`, which is
all that soundness (`kupTestT_sound`) uses. -/
def kupT (X d : Nat) : Nat := iroot 2 (Nat.sub (Nat.div (Nat.sub (Nat.add X d) 1) d) 1)

/-- The exclusion test for `β = p/q` with a given threshold `T`. -/
def kupTestT (p q : Nat) (w0 : NQ) (T : Nat) : Bool :=
  Nat.blt (Nat.mul (Nat.mul T T) w0.d) (kupX q w0) &&
    kupLoop (kupK0 q) (kupK1 p q) (kupK2 p q) (kupK3 p q) T 64

/-- The exclusion test for `β = p/q`. -/
def kupTest (p q : Nat) (w0 : NQ) : Bool := kupTestT p q w0 (kupT (kupX q w0) w0.d)

/-- `β = a₁²/w₀ = p/q`, reduced. -/
def kupPQ (a1 w0 : NQ) : Nat × Nat :=
  let p0 := Nat.mul (Nat.mul a1.n a1.n) w0.d
  let q0 := Nat.mul (Nat.mul a1.d a1.d) w0.n
  (Nat.div p0 (Nat.gcd p0 q0), Nat.div q0 (Nat.gcd p0 q0))

/-- `w₀ > kup(a₁²/w₀)²` in integer form (see the module docstring). -/
def kupOK (a1 w0 : NQ) : Bool := kupTest (kupPQ a1 w0).1 (kupPQ a1 w0).2 w0

/-- The exclusion test of `small_noise.py`: `w₀ > 0`, `3a₁² ≤ w₀` and `w₀ > kup(a₁²/w₀)²`. -/
def exclOK (b : Box) : Bool :=
  Nat.blt 0 b.w0.n && NQ.ble (NQ.mul (NQ.ofNat 3) (NQ.mul b.a1 b.a1)) b.w0 && kupOK b.a1 b.w0

/-! ## The leaf test and the root box -/

/-- A (clipped) box is settled if it is empty, `glow > 0` on it, or it is excluded. -/
def leafOK (b : Box) : Bool := NQ.blt b.w1 b.w0 || glowOK b || exclOK b

/-- The initial box `[0, 9/10] × [0, 1]`. -/
def rootBox : Box := ⟨NQ.ofNat 0, ⟨9, 10, by decide⟩, NQ.ofNat 0, NQ.ofNat 1⟩

/-- The checker on a stored tree. -/
def bulkCheck (t : BTree) : Bool := BTree.check clip splitBox leafOK t rootBox

end QStab.Cert.Bulk
