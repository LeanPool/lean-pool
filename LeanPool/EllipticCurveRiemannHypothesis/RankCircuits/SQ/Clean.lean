/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Project

/-! # Legality of sources, losses and entry maps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees HX.Sizes

variable {z : Station} (k : Setup z)

open scoped Classical in
/-- Source cut at width b, by evaluation. -/
def source (b) (Z : k.space.Sub) := (z.ev k.B b).preimage Z

open scoped Classical in
/-- Length deficit of the source. -/
def loss (b : ℝˢ) (Z : k.space.Sub) : z.G.R :=
  (z.V b).dim * (Z.dim / k.space.dim) - (k.source b Z).dim

open scoped Classical in
/-- Length deficit at expansion width. -/
abbrev debt := k.loss k.W.v

open scoped Classical in
/-- Stable global cut with controlled slope everywhere away from it. -/
structure Regular (C : ℝˢ) (Z : k.space.Sub) : Prop where
  fixed : k.Fixed Z
  nonneg : 0 ≤ C
  small : k.f.Mod C
  bound (U : k.space.Sub) :
    k.globalSec.d U ≤ₐ[k.T.v] k.globalSec.d Z + C * Z.delta U

open scoped Classical in
/-- A regular cut that packs with affordable length deficit. -/
structure Clean (C : ℝˢ) (Z : k.space.Sub) : Prop extends k.Regular C Z where
  mod_debt : k.f.Mod (k.debt Z)

open scoped Classical in
/-- Evaluation followed by expansion twist. -/
def enter (s : Slot) : z.V k.W.v ⟶ₕ z.X s :=
  (z.ver s (z.powMat k.p₀ (- (k.offset : ℤˢ)))).comp (z.ev s k.W.v)

open scoped Classical in
/-- The map `ey` followed by the vertical action of the power matrix with exponent `-offset`. -/
def enterY (s : Slot) (p : HPrime) : z.Vy k.W.v p ⟶ₕ z.Y s p (k.coat p) :=
  (z.verY s p .canon (k.coat p) (z.powMat k.p₀ (- (k.offset : ℤˢ)))).comp
    (z.ey s p k.W.v)

open scoped Classical in
/-- Loose representative on a slot. -/
def loose (s : Slot) (Z : k.space.Sub) :=
  (k.enter s).image (k.source k.W.v Z)

section

open scoped Classical in
@[legal] theorem legal_source : Legal k.source := by unfold source; legal
open scoped Classical in
@[legal] theorem legal_loss : Legal k.loss := by unfold loss; legal
open scoped Classical in
@[legal] theorem legal_debt : Legal k.debt := by unfold debt; legal
open scoped Classical in
@[legal] theorem legal_enter : Legal k.enter := by unfold enter; legal
open scoped Classical in
@[legal] theorem legal_enterY : Legal k.enterY := by unfold enterY; legal
open scoped Classical in
@[legal] theorem legal_loose : Legal k.loose := by unfold loose; legal

end

open scoped Classical in
theorem exp_width : z.Width k.W.v := by trop

variable {b : ℝˢ}

open scoped Classical in
theorem loss_eq (hb : z.Width b) (Z) :
    k.loss b Z = z.G.res b * (Z.dim / z.G.res k.len) - (k.source b Z).dim := by
  rw [loss,z.dim_V hb,k.dim_space]

open scoped Classical in
theorem debt_eq (Z) :
    k.debt Z = k.corr.c * Z.dim - (k.source k.W.v Z).dim := by
  rw [debt,k.loss_eq k.exp_width]
  change _ = (z.G.res k.m)⁻¹ * _ - _
  have e : z.G.res k.len = z.G.res k.m * z.G.res k.W.v := by
    rw [k.len_eq,Scale.res_mul (by trop) (by trop)]
  rw [e]
  have p : z.G.res k.W.v ≠ 0 := by xrtrop
  field_simp

open scoped Classical in
theorem source_mono (b) : Monotone (k.source b) :=
  fun _ _ h => (z.ev k.B b).preimage_mono h

open scoped Classical in
theorem source_top (b) : k.source b ⊤ = ⊤ := by simp [source]

open scoped Classical in
theorem source_bot (hb : z.Width b) (le : b ≤ k.len) : k.source b ⊥ = ⊥ := by
  have e := z.ev_inj k.live_B hb (by change b ≤ₐ[z.G.v] k.len; trop only [le])
  simpa [source] using Hom.ker_eq_bot_iff.mpr e

open scoped Classical in
theorem loss_top (b) : k.loss b ⊤ = 0 := by
  have h : k.space.dim ≠ 0 := by xrtrop
  rw [loss,source_top,Sub.dim_top,Sub.dim_top,div_self h,mul_one,sub_self]

open scoped Classical in
theorem loss_bot (hb : z.Width b) (le : b ≤ k.len) : k.loss b ⊥ = 0 := by
  simp [loss,k.source_bot hb le]

open scoped Classical in
theorem debt_top : k.debt ⊤ = 0 := k.loss_top _

open scoped Classical in
theorem debt_bot : k.debt ⊥ = 0 := k.loss_bot k.exp_width (by trop)

open scoped Classical in
theorem loose_mono (s) : Monotone (k.loose s) :=
  fun _ _ h => (k.enter s).image_mono (k.source_mono _ h)

open scoped Classical in
theorem loose_bot (s) : k.loose s ⊥ = ⊥ := by
  rw [loose, k.source_bot k.exp_width (by trop), Hom.image_bot]

variable {s : Slot}

open scoped Classical in
theorem neg_fare : z.fare k.p₀ (- (k.offset : ℤˢ)) = -z.fare k.p₀ k.offset := by
  xtrop +cash only []

open scoped Classical in
theorem enter_surj (hs : s.Good k.f) : (k.enter s).Surjective := by
  have live : z.Live s := by trop
  exact ((z.action live).pow_bijective (by trop only [k.neg_fare])).2.comp
      (z.ev_surj live k.exp_width (by trop))

open scoped Classical in
theorem loose_top (hs : s.Good k.f) : k.loose s ⊤ = ⊤ := by
  rw [loose,k.source_top,Hom.image_top]
  exact Hom.range_eq_top_iff.mpr (k.enter_surj hs)

variable {X : k.space.Sub} {C C' : ℝˢ}

open scoped Classical in
theorem clean_bot (p : 0 ≤ C) (m : k.f.Mod C) : k.Clean C ⊥ where
  fixed := ScalarStableFor.bot
  nonneg := p
  small := m
  bound U := by rw [Bundle.d_bot]; xrtrop only [k.globalSec_upper U,p]
  mod_debt := by rw [debt_bot]; rtrop

open scoped Classical in
theorem clean_top (p : 0 ≤ C) (m : k.f.Mod C) : k.Clean C ⊤ where
  fixed := ScalarStableFor.top
  nonneg := p
  small := m
  bound U := by rw [Bundle.d_top,k.globalSec_vol]; xrtrop only [k.globalSec_upper U,p]
  mod_debt := by rw [debt_top]; rtrop

variable {k}

open scoped Classical in
theorem Regular.mono (h : k.Regular C X) (le : C ≤ C') (m : k.f.Mod C') : k.Regular C' X :=
  ⟨h.fixed,h.nonneg.trans le,m,fun U => by xrtrop only [h.bound U,le]⟩

open scoped Classical in
theorem Clean.up (h : k.Clean C X) (le : C ≤ C') (m : k.f.Mod C') : k.Clean C' X :=
  ⟨h.toRegular.mono le m,h.mod_debt⟩

open scoped Classical in
theorem Regular.mod_height (h : k.Regular C X) :
    k.f.Mod ((k.globalSec.d X).val / k.len) := by
  have t := h.bound ⊥
  rw [Bundle.d_bot] at t
  xrtrop only [t,h.small,k.globalSec_upper X,k.dim_space]

open scoped Classical in
theorem Regular.mod_d (h : k.Regular C X) : k.T.Mod (k.globalSec.d X) := by
  xtrop only [h.mod_height]

end OAI.NumberTheory.RankCircuits.SQ.Setup
