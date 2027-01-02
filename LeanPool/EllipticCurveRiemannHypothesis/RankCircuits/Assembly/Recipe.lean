/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.Cash
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Positivity and definitions for strip costs -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology

/-- Game-global parameters. -/
structure Recipe where
  /-- The Boolean flag for the rank case; when false, `N = 1`. -/
  rank : Bool
  /-- The positive natural number `N`, equal to `1` outside the rank case. -/
  N : ℕ
  /-- The jitter size, the reciprocal of an even integer, at most `1/10`. -/
  η : ℝ
  pos : 1 ≤ N
  test : rank = false → N = 1
  jitter : 0 < η
  small : η ≤ 1/10
  integer : ∃ k : ℕ, η = (2 * k : ℝ)⁻¹

namespace Recipe
variable (d : Recipe)

theorem casts : 1 ≤ (d.N : ℝ) := by exact_mod_cast d.pos

/-- The fee: `η^2` for a rank recipe and `1` otherwise. -/
def fee : ℝ := if d.rank then d.η^2 else 1

end Recipe

/-- Data for one slot, before realization in station.
`x` is log-frequency left endpoint. `ℓ` length.
`m` weight. `C` clip. `b` bank. `σ` sign. -/
structure Strip where
  /-- The log-frequency left endpoint of the strip. -/
  x : ℝ
  /-- The positive length of the strip, at most `1/10`. -/
  ℓ : ℝ
  /-- The positive weight of the strip. -/
  m : ℝ
  /-- The positive clip level of the strip. -/
  C : ℝ
  /-- The bank of the strip, at least `1000 * (1 + C)`. -/
  b : ℝ
  /-- The sign of the strip, equal to `1` or `-1`. -/
  σ : ℝ
  pos : 0 < ℓ
  short : ℓ ≤ 1/10
  weight : 0 < m
  clip : 0 < C
  bank : 1000 * (1+C) ≤ b
  sign : σ = 1 ∨ σ = -1

namespace Strip

variable (q : Strip)

/-- Left frequency. -/
def s := exp q.x

/-- The half-open interval `(x, x+ℓ]` of the strip. -/
def band := Set.Ioc q.x (q.x + q.ℓ)

/-- Thickness coefficient, i.e. actual thickness / ε. -/
def amp := 8 * q.b * q.m * √q.s

/-- The logarithm `log (2 N / (η ℓ))`. -/
def taxLog (d : Recipe) := log (2 * d.N / (d.η * q.ℓ))

/-- The inverse square of `1 + C`. -/
def tail := ((1+q.C)^2)⁻¹

/-- The quantity `ℓ * (b*m)^2 * taxLog d`. -/
def diag (d : Recipe) := q.ℓ * (q.b*q.m)^2 * q.taxLog d

/-- The quantity `ℓ * m * b * (b/N + tail + √η)`. -/
def lin (d : Recipe) := q.ℓ * q.m * q.b * (q.b/d.N + q.tail + √d.η)

/-- The cost `N * diag + lin + fee` of a strip. -/
def cost (d : Recipe) := d.N * q.diag d + q.lin d + d.fee

theorem bank_one : 1 ≤ q.b := by cash [q.bank, q.clip]
theorem s_pos : 0 < q.s := exp_pos _
theorem amp_pos : 0 < q.amp := by cash [q.bank_one, q.weight, q.s_pos] unfold [amp]

end Strip
end OAI.NumberTheory.RankCircuits.Assembly
