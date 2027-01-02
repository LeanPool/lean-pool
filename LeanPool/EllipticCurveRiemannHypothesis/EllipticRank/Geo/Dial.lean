/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.SAM.Clock
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Folio
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Clarity

/-! # Internal constants and clock dial -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth

open scoped SAM.Clock

/-- The internal real corresponding to `p.N`. -/
@[internal] def Nbar (p : ★(Stage)) : ℝˢ := ★(p.N)
/-- The internal real corresponding to `p.A`. -/
@[internal] def Abar (p : ★(Stage)) : ℝˢ := ★((p.A : ℝ))
/-- The internal real corresponding to `p.precision`. -/
@[internal] def reso (p : ★(Stage)) : ℝˢ := ★(p.precision)

/-- Synchronize stage sizes with SAM parameters. -/
class Track (p : ★(Stage)) (G : Scale) where
  /-- The SAM clock at scale `G` matching the stage sizes of `p`. -/
  dial : SAM.Clock G
  rate : Nbar p = (dial.q : ℝˢ)^128
  turn : ★(2*p.half) = dial.N
  tolerance : ★(p.e.s^2) ≤ (dial.M : ℝˢ)⁻¹

/-- The dial of the `Track` structure for stage `p` at scale `G`. -/
abbrev meter (p : ★(Stage)) (G : Scale) [Track p G] := Track.dial p (G:=G)

/-- The internal type of steps at stage `p`. -/
@[internal] abbrev Steps (p : ★(Stage)) : NSA.Obj := ★(Step p)

/-- The internal number of rows of stage `p`. -/
@[internal] def Rows (p : ★(Stage)) : ℕˢ := ★(p.rows)
/-- The internal number of tests of stage `p`. -/
@[internal] def tests (p : ★(Stage)) : ℕˢ := ★(p.tests)
/-- The internal dimension `p.e.d` of stage `p`. -/
@[internal] def bands (p : ★(Stage)) : ℕˢ := ★(p.e.d)

/-- The internal number of columns of the step `f`. -/
@[internal] def cols {p : ★(Stage)} (f : Steps p) : ℕˢ := ★(f.r.cols)

namespace Track

open scoped Stage Rise

variable (p : ★(Stage))

@[scoped trop_trigger Abar] theorem A_rule : Abar p = Nbar p ^ 500 := by
  standardize; exact p.cast_A

@[scoped trop_trigger hnatCast] theorem rows_rule :
    (Rows p : ℝˢ) = Abar p ^ 64 := by standardize; exact p.cast_rows

@[scoped trop_trigger reso] theorem reso_rule : reso p = Abar p ^ 4000 := by
  standardize; rfl

@[scoped trop_trigger hnatCast] theorem tests_rule :
    (tests p : ℝˢ) = Abar p ^ 400 := by standardize; exact p.cast_tests

@[scoped trop_trigger hnatCast] theorem bands_rule :
    (bands p : ℝˢ) = Nbar p ^ 200 := by standardize; exact p.cast_d

@[scoped trop_trigger hnatCast] theorem cols_rule {p : ★(Stage)} (f : Steps p) :
    (cols f : ℝˢ) ≤ Rows p := by
  standardize
  exact f.r.cols_le.trans (mul_le_of_le_one_left (by positivity) f.r.beta_rule.2)

instance : HFinite (Steps p) := by unfold Steps; standardize; infer_instance

@[scoped trop_trigger hnatCast] theorem step_rule :
    (hcard (Steps p) : ℝˢ) ≤ Abar p ^ 3 := by
  standardize
  rw [Nat.card_eq_fintype_card]
  exact p.card_step

theorem bands_dyadic : ∃ k : ℕˢ, bands p = 2^k := by
  standardize
  obtain ⟨i,e⟩ := p.dyadic
  exact ⟨i*200,show p.n^200 = _ by rw [e,pow_mul]; simp⟩

theorem tests_dyadic : ∃ k : ℕˢ, tests p = 2^k := by
  standardize
  obtain ⟨i,e⟩ := p.dyadic
  exact ⟨i*500*400,by unfold Stage.tests Stage.A; rw [e,pow_mul,pow_mul]; simp⟩

variable (G : Scale) [Track p G]
theorem link : Nbar p = ((meter p G).q : ℝˢ)^128 := rate

instance : G.Small (Steps p) := .of_mod (by trop [link p G])

instance : G.Small (HFin (Rows p)) := Scale.small_hFin (by trop [link p G])

instance {p : ★(Stage)} (G : Scale) [Track p G] (f : Steps p) : G.Small (HFin (cols f)) :=
  Scale.small_hFin (by trop [link p G])

theorem rows_pow : Rows p = (meter p G).q ^ (4096000 : ℕ) := by
  apply hnatCast_inj (α:=ℝ) |>.mp
  rw [rows_rule,A_rule,link p G,hnatCast_pow,←pow_mul,←pow_mul]

end Track
end OAI.NumberTheory.EllipticRank.Geo
