/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Cert.Ball96

/-!
# `YuHalf.Cert.Jet`: Compositional Univariate Normalized Taylor Jets (Orders 2 and 4)

Pure Lean 4 core (`YuHalf.Cert.Ball96` only — zero Mathlib imports).

A normalized Taylor jet represents `[f(x), f'(x), f''(x)/2!, ..., f^(K)(x)/K!]`:
* `Jet2`: order `K = 2` (`(c0, c1, c2)`), used for `G_jet`, `psi_jet`, and order-1 monotonicity checks.
* `Jet4`: order `K = 4` (`(c0, c1, c2, c3, c4)`), used for `G_taylor(..., order=4)` in Check 2 Region 4a.

All operations (`const`, `var`, `add`, `neg`, `sub`, `scale`, `mul`, `div`, `sqrt`) match `tj_mul`, `tj_div`,
and `tj_sqrt` in `refs/adel_090_1_gm/cert_yu_gm_arb.py` (lines 209–242) verbatim. Their soundness against
`ContDiffAt ℝ K` and `iteratedDeriv k f x / k!` is proved once in `YuHalf/Cert/JetSound.lean`.
-/

@[expose] public section

namespace YuHalf.Cert

/-! ## Order-2 Normalized Taylor Jets `[f, f', f''/2]` -/

structure Jet2 where
  c0 : B
  c1 : B
  c2 : B
  deriving Repr, DecidableEq

namespace Jet2

def ok (a : Jet2) : Bool :=
  band a.c0.ok (band a.c1.ok a.c2.ok)

def const (c : B) : Jet2 :=
  ⟨c, B.zero, B.zero⟩

/-- Identity variable `t ↦ x + t` at `t = 0`, i.e. `[x, 1, 0]`. -/
def var (x : B) : Jet2 :=
  ⟨x, B.one, B.zero⟩

def add (a b : Jet2) : Jet2 :=
  ⟨B.add a.c0 b.c0, B.add a.c1 b.c1, B.add a.c2 b.c2⟩

def neg (a : Jet2) : Jet2 :=
  ⟨B.neg a.c0, B.neg a.c1, B.neg a.c2⟩

def sub (a b : Jet2) : Jet2 :=
  ⟨B.sub a.c0 b.c0, B.sub a.c1 b.c1, B.sub a.c2 b.c2⟩

def scale (s : B) (a : Jet2) : Jet2 :=
  ⟨B.mul s a.c0, B.mul s a.c1, B.mul s a.c2⟩

def addConst (s : B) (a : Jet2) : Jet2 :=
  ⟨B.add s a.c0, a.c1, a.c2⟩

def mul (a b : Jet2) : Jet2 :=
  ⟨B.mul a.c0 b.c0,
    B.add (B.mul a.c0 b.c1) (B.mul a.c1 b.c0),
    B.add (B.add (B.mul a.c0 b.c2) (B.mul a.c1 b.c1)) (B.mul a.c2 b.c0)⟩

def div (a b : Jet2) : Jet2 :=
  let q0 := B.div a.c0 b.c0
  let q1 := B.div (B.sub a.c1 (B.mul q0 b.c1)) b.c0
  let q2 := B.div (B.sub (B.sub a.c2 (B.mul q0 b.c2)) (B.mul q1 b.c1)) b.c0
  ⟨q0, q1, q2⟩

def sqrt (a : Jet2) : Jet2 :=
  let s0 := B.sqrt a.c0
  let two_s0 := B.mul B.two s0
  let s1 := B.div a.c1 two_s0
  let s2 := B.div (B.sub a.c2 (B.mul s1 s1)) two_s0
  ⟨s0, s1, s2⟩

end Jet2

/-! ## Order-4 Normalized Taylor Jets `[f, f', f''/2!, f'''/3!, f''''/4!]` -/

structure Jet4 where
  c0 : B
  c1 : B
  c2 : B
  c3 : B
  c4 : B
  deriving Repr, DecidableEq

namespace Jet4

def ok (a : Jet4) : Bool :=
  band a.c0.ok (band a.c1.ok (band a.c2.ok (band a.c3.ok a.c4.ok)))

def const (c : B) : Jet4 :=
  ⟨c, B.zero, B.zero, B.zero, B.zero⟩

/-- Identity variable `t ↦ x + t` at `t = 0`, i.e. `[x, 1, 0, 0, 0]`. -/
def var (x : B) : Jet4 :=
  ⟨x, B.one, B.zero, B.zero, B.zero⟩

def add (a b : Jet4) : Jet4 :=
  ⟨B.add a.c0 b.c0, B.add a.c1 b.c1, B.add a.c2 b.c2, B.add a.c3 b.c3, B.add a.c4 b.c4⟩

def neg (a : Jet4) : Jet4 :=
  ⟨B.neg a.c0, B.neg a.c1, B.neg a.c2, B.neg a.c3, B.neg a.c4⟩

def sub (a b : Jet4) : Jet4 :=
  ⟨B.sub a.c0 b.c0, B.sub a.c1 b.c1, B.sub a.c2 b.c2, B.sub a.c3 b.c3, B.sub a.c4 b.c4⟩

def scale (s : B) (a : Jet4) : Jet4 :=
  ⟨B.mul s a.c0, B.mul s a.c1, B.mul s a.c2, B.mul s a.c3, B.mul s a.c4⟩

def addConst (s : B) (a : Jet4) : Jet4 :=
  ⟨B.add s a.c0, a.c1, a.c2, a.c3, a.c4⟩

def mul (a b : Jet4) : Jet4 :=
  let m0 := B.mul a.c0 b.c0
  let m1 := B.add (B.mul a.c0 b.c1) (B.mul a.c1 b.c0)
  let m2 := B.add (B.add (B.mul a.c0 b.c2) (B.mul a.c1 b.c1)) (B.mul a.c2 b.c0)
  let m3 := B.add (B.add (B.add (B.mul a.c0 b.c3) (B.mul a.c1 b.c2)) (B.mul a.c2 b.c1)) (B.mul a.c3 b.c0)
  let m4 := B.add
    (B.add (B.add (B.add (B.mul a.c0 b.c4) (B.mul a.c1 b.c3)) (B.mul a.c2 b.c2)) (B.mul a.c3 b.c1))
    (B.mul a.c4 b.c0)
  ⟨m0, m1, m2, m3, m4⟩

def div (a b : Jet4) : Jet4 :=
  let q0 := B.div a.c0 b.c0
  let q1 := B.div (B.sub a.c1 (B.mul q0 b.c1)) b.c0
  let q2 := B.div (B.sub (B.sub a.c2 (B.mul q0 b.c2)) (B.mul q1 b.c1)) b.c0
  let q3 := B.div
    (B.sub (B.sub (B.sub a.c3 (B.mul q0 b.c3)) (B.mul q1 b.c2)) (B.mul q2 b.c1))
    b.c0
  let q4 := B.div
    (B.sub (B.sub (B.sub (B.sub a.c4 (B.mul q0 b.c4)) (B.mul q1 b.c3)) (B.mul q2 b.c2)) (B.mul q3 b.c1))
    b.c0
  ⟨q0, q1, q2, q3, q4⟩

def sqrt (a : Jet4) : Jet4 :=
  let s0 := B.sqrt a.c0
  let two_s0 := B.mul B.two s0
  let s1 := B.div a.c1 two_s0
  let s2 := B.div (B.sub a.c2 (B.mul s1 s1)) two_s0
  let s3 := B.div (B.sub (B.sub a.c3 (B.mul s1 s2)) (B.mul s2 s1)) two_s0
  let s4 := B.div
    (B.sub (B.sub (B.sub a.c4 (B.mul s1 s3)) (B.mul s2 s2)) (B.mul s3 s1))
    two_s0
  ⟨s0, s1, s2, s3, s4⟩

end Jet4

end YuHalf.Cert
