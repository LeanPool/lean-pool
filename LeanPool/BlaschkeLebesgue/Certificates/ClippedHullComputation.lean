/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.TrigProgramComputation

/-! # Executable clipped-hull formulas

The input environment contains `R` and `x = 1-e`. Shared intermediate values
are evaluated once. Every operation is interpreted by the proved interval and
jet evaluators; the real formula identities are proved in `ClippedHullExpressions`.
-/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.ClippedHull

open FixedPoint

/-- Build a sum node in the clipped-hull expression program. -/
local instance exprAdd : Add Expr := ⟨Expr.add⟩
/-- Build a difference node in the clipped-hull expression program. -/
local instance exprSub : Sub Expr := ⟨Expr.sub⟩
/-- Build a product node in the clipped-hull expression program. -/
local instance exprMul : Mul Expr := ⟨Expr.mul⟩
/-- Encode division in the clipped-hull program as multiplication by an inverse. -/
local instance exprDiv : Div Expr := ⟨fun a b ↦ .mul a (.inv b)⟩
/-- Encode a natural numeral as a rational constant in the clipped-hull program. -/
local instance exprNat (n : ℕ) : OfNat Expr n := ⟨Expr.rational n⟩

local notation "X" => Expr.var
local notation "C" => Expr.rational
local notation "sq" => Expr.sq
local notation "rt" => Expr.sqrt

/-- Initial register environment with radius at index zero and squared edge length at index
one. -/
def inputEnv {α : Type*} (R x : α) : ℕ → α := pushEnv R (fun _ ↦ x)

/-- Final state: `F,phi,phiHalf,phiArg,gamma,gammaArg,theta,thetaArg,q,k,m,r,s,t,R,x`. -/
def baseProgram : TrigProgram := [
  .algebra (sq (X 0)), -- t
  .algebra (rt (X 2)), -- s
  .algebra (rt (1 - X 3 / 4)), -- r
  .algebra (rt (X 2 - X 4 / 4)), -- m
  .algebra (rt (1 - 1 / (4 * X 3))), -- k
  .algebra (rt (X 4 * (4 - X 6) - 1)), -- q
  .algebra (X 4 / 2), -- thetaArg
  .asin 0, -- theta
  .algebra (1 / (2 * X 8)), -- gammaArg
  .acos 0, -- gamma
  .algebra ((1 - X 11 / 2) / (2 * X 7 * X 6)), -- phiArg
  .acos 0, -- phiHalf
  .algebra (2 * X 0), -- phi
  .algebra (X 11 / 2 - sq (X 11) * X 11 / 24 - X 10 * X 5), -- F
]

/-- Final state: `combinedDx, innerDx, outerDx, F, phi, phiHalf, phiArg, gamma, gammaArg, theta,
thetaArg, q, k, m, r, s, t, R, x`. -/
def dxTail : TrigProgram := [
  -- outerDx
  .algebra ((2 - X 15) * X 8 / (4 * X 12 * (4 * X 13 - X 15)) - (4 - X 15) * X 1 / (16 * X 12)),
  -- innerDx
  .algebra (X 2 * (C (-1/16) * X 13 + X 7 / (8 * X 12)) + (X 16 + 6 - 8 * X 15) * X 9 / (4 * X 13 *
      (4 * X 14 - X 16)) - (6 * X 14 - X 14 * X 16 - 2) * X 7 / (2 * X 12 * X 9 * (4 * X 14 - X
      16)) - (2 * X 15 * X 10) * (1 - 2 * X 14) * X 5 / (X 13 * X 9 * (4 * X 14 - X 16))),
  .algebra ((47 * X 0 - X 1) / 46), -- combinedDx
]

/-- Final state: `baseline, innerBase, outerBase, pi, combined, inner, outer, b, z, T, Psi,
PsiArg, V, VArg, U, UArg, F, phi, phiHalf, phiArg, gamma, gammaArg, theta, thetaArg, q, k, m, r,
s, t, R, x`. -/
def volumeTail : TrigProgram := [
  .algebra (X 12 / (4 * X 14 * X 11 * X 9)), -- UArg
  .acos 0, -- U
  .algebra ((2 * sq (X 11) - X 17) / (2 * sq (X 11))), -- VArg
  .acos 0, -- V
  .algebra ((1 - 2 * X 17) * X 16 / (4 * X 18 * X 13 * X 14)), -- PsiArg
  .acos 0, -- Psi
  .algebra (X 18 * X 14), -- T
  .algebra (X 20 - X 21 - X 20 * X 21 / 3), -- z
  .algebra (C (1/2) - 3 / (8 * X 22) - X 17 * X 12 / 2 - X 0), -- b
  -- outer
  .algebra ((C (-4) * X 7 - 2 * X 22 * X 23 * X 5 + (C (-3) * X 21 / 2 + sq (X 21) * X 21 / 8) * X
      10 + X 2 / 2 + (4 * X 22 * X 23 + 3 / (2 * X 23)) * X 3) / 3),
  .algebra (C (4/3) * X 8 - 2 * X 2 * X 6 + X 11 * X 10 - X 3 / 6 - 4 * X 1 * X 4), -- inner
  .algebra ((47 * X 0 - X 1) / 46), -- combined
  .pi, -- pi
  .algebra (8 * X 0 / 3 - X 0 / X 27), -- outerBase
  .algebra (8 * X 1 / 3 - 3 * X 1 / X 28 - 4 * X 1 * X 23 * X 18), -- innerBase
  .algebra ((47 * X 0 - X 1) / 46 + 6 * X 3), -- baseline
]

/-- The shared trigonometric prelude followed by the edge derivative computations. -/
def dxProgram : TrigProgram := baseProgram ++ dxTail
/-- The shared trigonometric prelude followed by the volume computations. -/
def volumeProgram : TrigProgram := baseProgram ++ volumeTail

/-- The three scalar edge derivatives, in any representation used by the program. -/
@[ext] structure Derivatives (α : Type*) where
  /-- Derivative of the outer-volume edge term in squared edge length. -/
  outer : α
  /-- Derivative of the inner-volume edge term in squared edge length. -/
  inner : α
  /-- Derivative of the weighted edge term in squared edge length. -/
  combined : α
  deriving DecidableEq, Inhabited

/-- The scalar edge-volume terms and radius baseline returned by the volume program. -/
@[ext] structure Volumes (α : Type*) where
  /-- The outer-volume edge term. -/
  outer : α
  /-- The inner-volume edge term. -/
  inner : α
  /-- The weighted inner and outer edge term. -/
  combined : α
  /-- The weighted volume evaluated at zero deficit on all edges. -/
  baseline : α
  deriving DecidableEq, Inhabited

/-- Read the three derivative results from their output registers. -/
def dxOut {α : Type*} (env : ℕ → α) : Derivatives α := ⟨env 2, env 1, env 0⟩
/-- Read the edge contributions and baseline from their output registers. -/
def volumeOut {α : Type*} (env : ℕ → α) : Volumes α := ⟨env 6, env 5, env 4, env 0⟩

/-- Evaluate the edge derivative program on interval inputs. -/
def dxInterval (p n : ℕ) (R x : Interval) : Option (Derivatives Interval) :=
  (TrigProgram.interval p n dxProgram (inputEnv R x)).map dxOut

/-- Enclose values and first two derivatives of the edge derivative outputs along an input
path. -/
def dxJet (p n : ℕ) (R x : Jet) : Option (Derivatives Jet) :=
  (TrigProgram.jet p n dxProgram (inputEnv R x)).map dxOut

/-- Evaluate the edge-volume and baseline program on interval inputs. -/
def volumeInterval (p n : ℕ) (R x : Interval) : Option (Volumes Interval) :=
  (TrigProgram.interval p n volumeProgram (inputEnv R x)).map volumeOut

/-- Enclose edge-volume and baseline jets along an interval input path. -/
def volumeJet (p n : ℕ) (R x : Jet) : Option (Volumes Jet) :=
  (TrigProgram.jet p n volumeProgram (inputEnv R x)).map volumeOut

end BlaschkeLebesgue.Certificates.ClippedHull
