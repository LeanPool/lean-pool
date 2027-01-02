/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Net
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pool.Flags

/-! # High and low parameters for a triple of slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees

variable {z : Station}

namespace Setup

open scoped Classical in
/-- Three cards: one high, two low (possibly identical).
All parameters fixed while varying target flags. -/
structure Trio (k : Setup z) where
  /-- The high slot of the triple. -/
  H : Slot
  /-- The two low slots, indexed by `Bool` and possibly identical. -/
  L : Bool → Slot
  /-- The live span `A`, at least `1`. -/
  A : ℝˢ
  /-- The live tilt parameter `κ` of the trio. -/
  κ : ℝˢ
  /-- The live coefficient of the high slot, with `40*A*αH` at most one quarter. -/
  αH : ℝˢ
  /-- The live coefficients of the low slots, with `8*A*αL i` at most one quarter. -/
  αL : Bool → ℝˢ
  goodH : H.Good k.g
  goodL (i) : (L i).Good k.g
  cross (i) : z.PoolCross (L i) H
  cap : k.Live A
  one : 1 ≤ A
  tilt : k.Live κ
  coefH : k.Live αH
  coefL (i) : k.Live (αL i)
  activeH : 40*A*αH ≤ 1/4
  activeL (i) : 8*A*αL i ≤ 1/4

namespace Trio

variable {k : Setup z} (q : k.Trio)

open scoped Classical in
/-- The quantity `40 * q.A * q.αH`. -/
def pH := 40*q.A*q.αH
open scoped Classical in
/-- The quantity `8 * q.A * q.αL i`. -/
def pL (i) := 8*q.A*q.αL i

open scoped Classical in
theorem mod_A : z.G.Mod q.A := by trop only [q.cap]
open scoped Classical in
/-- The mesh of `k` at scale `q.A`. -/
abbrev grid := k.mesh q.A q.mod_A

open scoped Classical in
/-- The sum `f false + f true` of the two values of `f`. -/
def both (f : Bool → ℝˢ) := f false + f true

open scoped Classical in
/-- Regularity coefficient for output. -/
def C := 100*q.A*q.κ + 2*(q.pH*q.H.nu + both fun i => q.pL i * (q.L i).nu)

open scoped Classical in
/-- RHS allowances in Euler inequality. -/
def error :=
  q.pH * (k.tax q.H + q.κ * q.A * q.H.mu) +
  (both fun i => q.pL i * (k.tax (q.L i) + q.κ * q.A * (q.L i).mu)) +
  q.pH * q.H.mu * (both fun i => q.pL i * (q.L i).nu * HitSide.lo.error (q.L i) q.H) +
  q.pH * q.H.mu * q.pH * q.H.nu +
  (both fun i => q.pL i * (q.L i).mu) * (q.pH*q.H.nu + both fun i => q.pL i * (q.L i).nu)

open scoped Classical in
/-- The type of flags of the object at the high slot `q.H`. -/
abbrev High := (z.X q.H).Flag
open scoped Classical in
/-- The type of flags of the object at the low slot `q.L i`. -/
abbrev Low (i) := (z.X (q.L i)).Flag

open scoped Classical in
/-- Squared distance in the pool between low i and high. -/
def through (i) (L : q.Low i) (H : q.High) : ℝˢ :=
  (((z.poolLow (q.L i) q.H).map L).nd ((z.poolHigh (q.L i) q.H).map H)).val ^ 2

open scoped Classical in
/-- Objective for global flag `Z` with representatives `RH, RL`. -/
def objective (TH : q.High) (TL : ∀ i, q.Low i)
    (Z : k.space.Flag) (RH : q.High) (RL : ∀ i, q.Low i) : ℝˢ :=
  (k.height Z).val + q.κ * Z.nnorm.val ^ 2 / 2 +
  q.αH * q.H.nu * ((z.weave q.H RH).nd (z.weave q.H TH)).val ^ 2 / 2 +
  (both fun i => q.αL i * (q.L i).nu *
    ((z.weave (q.L i) (RL i)).nd (z.weave (q.L i) (TL i))).val ^ 2 / 2)

open scoped Classical in
/-- Good target on a single card. Paid on all cuts. -/
structure Target (s : Slot) (T : (z.X s).Flag) : Prop where
  grid : T.On q.grid
  paid : k.PaidFlag s T

open scoped Classical in
/-- Capped global flag and capped representatives, admissible as
competitor for objective. -/
structure Team (Z : k.space.Flag) (RH : q.High) (RL : ∀ i, q.Low i) : Prop where
  box : Z.box q.A
  boxH : RH.box q.A
  boxL (i) : (RL i).box q.A
  portraitH : k.Portrait q.H Z RH
  portraitL (i) : k.Portrait (q.L i) Z (RL i)

open scoped Classical in
/-- Sweep guarantees. -/
structure Response (TH : q.High) (TL : ∀ i, q.Low i)
    (Z : k.space.Flag) (RH : q.High) (RL : ∀ i, q.Low i) : Prop extends q.Team Z RH RL where
  grid : Z.On q.grid
  gridH : RH.On q.grid
  gridL (i) : (RL i).On q.grid
  clean : k.CleanFlag q.C Z
  optimal (P YH YL) (team : q.Team P YH YL) (x : z.G.R) (lo : 0 ≤ x) (hi : x ≤ 1) :
    q.objective TH TL Z RH RL + q.κ * x.val * (P.nowe Z (-x)).val
      ≤ₐ[k.g.v] q.objective TH TL P YH YL
  euler : ∃ c : ℝˢ, 0 ≤ c ∧ c ≼ 1 ∧
    q.κ * (k.deficit Z).val +
    q.αH * (((k.body q.H 0).dg TH).val - ((k.body q.H 0).dg RH).val) +
    (both fun i =>
      q.αL i * (((k.body (q.L i) 0).dg (TL i)).val - ((k.body (q.L i) 0).dg (RL i)).val) +
      q.αH * q.αL i * q.H.mu * (q.L i).nu *
        (q.through i (RL i) TH - q.through i (TL i) TH + ((RL i).nd (TL i)).val ^ 2) / 2)
    ≤ₐ[k.g.v] c * q.error

end Trio
end Setup

open scoped Classical in
/-- VF sweep seam. -/
class VFSweep : Prop where
  sweep {z : Station} {k : Setup z} (q : k.Trio) {I : NSA.Obj.{0}} [Testable I]
      (TH : I → q.High) (TL : I → ∀ i, q.Low i)
      (lh : Legal TH) (ll : ∀ i, Legal (fun j => TL j i)) :
    ∃ (Z : I → k.space.Flag) (RH : I → q.High) (RL : I → ∀ i, q.Low i),
      Legal Z ∧ Legal RH ∧ (∀ i, Legal (fun j => RL j i)) ∧
      ∀ j, q.Target q.H (TH j) → (∀ i, q.Target (q.L i) (TL j i)) →
        q.Response (TH j) (TL j) (Z j) (RH j) (RL j)

end OAI.NumberTheory.RankCircuits.SQ
