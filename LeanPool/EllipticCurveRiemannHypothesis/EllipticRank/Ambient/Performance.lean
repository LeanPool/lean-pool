/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Production
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Input

/-! # Performances and their inputs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits NSA Growth

open OAI.NumberTheory.EllipticRank.FQ

/-- FQ input side conditions. -/
structure Runnable (f : Hy Frame) (G : Scale) (A : ℝˢ) : Prop where
  ready : Oracle.Ready
  age : 1 ≤ A ∧ A ≺ ★((f.s.J : ℝ))
  width : Oracle.width ≤ ★((f.s.M : ℝ))
  L_mod : ★(f.s.L) ≼ₐ[G.v] 1
  g_large : 1 ≺ₐ[G.v] ★((f.s.G : ℝ))
  marks_light : G.Light (I := ★(f.Label)) ★(f.labels)
  places_test : Testable ★(f.K.V)

theorem runnable (x : Input) : Runnable x.f x.G x.A :=
  { ready := x.ready
    age := x.age
    width := x.width
    L_mod := x.L_mod
    g_large := x.g_large
    marks_light := x.marks_light
    places_test := x.places_test }

/-- The frame `p.frame` of the production `p`. -/
@[internal] def frameOf (p : Hy Production) : Hy Frame := ★(p.frame)

/-- A viewing at one precision. -/
structure Performance where
  /-- The production viewed, given as an element of `Hy Production`. -/
  p : Hy Production
  /-- The scale `G` at which the frame of `p` is run. -/
  G : Scale
  /-- The real parameter `A` with which the frame of `p` is runnable at scale `G`. -/
  A : ℝˢ
  run : Runnable (frameOf p) G A

/-- The input of the performance `z`: its run data with frame `frameOf z.p`, scale `z.G` and `z.A`.
-/
abbrev Performance.input (z : Performance) : FQ.Input :=
  { z.run with f := frameOf z.p, G := z.G, A := z.A }

/-- Standardize with `z.p` named `P`. -/
scoped syntax &"pstd" (" with" (ppSpace colGt ident)+)? : tactic
open Lean in
macro_rules
| `(tactic| pstd $[with $hs:ident*]?) => do
  let z := Lean.mkIdent `z
  `(tactic| std_named [$(Lean.mkIdent `P) := ($z).p] $[with $hs*]?)

theorem Performance.label (z : Performance) :
    z.input.P = fixed Nat.Primes := by
  pstd
  rfl

end OAI.NumberTheory.EllipticRank.Casting
