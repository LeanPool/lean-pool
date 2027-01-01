/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Bundle
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Scale
public import Mathlib.Algebra.BigOperators.Expect

/-! # Palettes and coupons -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv
open Gems
open scoped BigOperators

/-- Finite random seed (with fair bit for padding). -/
structure Roll where
  /-- The finite nonempty type of outcomes of the random seed. -/
  Ω : Type
  [fintype : Fintype Ω]
  [nonempty : Nonempty Ω]
  /-- The fair bit read from each random outcome, used for padding. -/
  bit : Ω → Bool
  fair (f : Bool → ℝ) : 2 * (𝔼 t, f (bit t)) = f false + f true

attribute [instance] Roll.fintype Roll.nonempty

variable {g : Grid}

/-- A cash coupon. Its applications/tests always use fresh instances of the noise keys.
The same random choice is used in joint coupons. -/
structure Coupon (C : Catalog.{0, 0} g) (r : Roll) where
  /-- The source shape to which the coupon's tests are applied. -/
  src : Shape g
  /-- The shape of the fresh noise adjoined to the source before testing. -/
  fog : Shape g
  /-- The bundle of catalog keys on the shape `fog` supplying the noise. -/
  noise : Bundle C fog
  /-- The target shape of the coupon test for each random outcome `t`. -/
  dst : r.Ω → Shape g
  /-- The homomorphism from `src.prod fog` to `dst t` applied for each random outcome `t`. -/
  test : (t : r.Ω) → (src.prod fog).Hom (dst t)
  /-- The real number `S` attached to the coupon. -/
  S : ℝ

namespace Coupon

variable {C : Catalog.{0, 0} g} {r : Roll}

/-- The product of a finite family of coupons. -/
abbrev pi {ι : Type} [Fintype ι] (d : ι → Coupon C r) : Coupon C r where
  src := .pi fun i => (d i).src
  fog := .pi fun i => (d i).fog
  noise := .pi fun i => (d i).noise
  dst t := .pi fun i => (d i).dst t
  test t := {
    toFun x i := (d i).test t (x.1 i, x.2 i)
    map_add' x y := funext fun i => map_add ((d i).test t) (x.1 i, x.2 i) (y.1 i, y.2 i)
    map_smul' a x := funext fun i => map_smul ((d i).test t) a (x.1 i, x.2 i) }
  S := ∑ i, (d i).S

/-- Padding for unused cargo: read it half the time (designed for nominal cash value zero). -/
abbrev pad (C : Catalog.{0, 0} g) (r : Roll) (α : Shape g) : Coupon C r where
  src := α
  fog := .empty g
  noise := .nil C
  dst _ := α
  test t := if r.bit t then LinearMap.fst _ _ _ else 0
  S := 0

/-- Roll-averaged entropy of coupon measurement. Input bundle from the target catalog;
noise keys mapped there by renaming. -/
def ask {K : Clock} {W : Catalog g} (d : Coupon C r)
    (ρ : Rename C.Sym W.Sym) (p : Db W.Sym K) (x : Bundle W d.src) : ℝ :=
  𝔼 t, p.ent (x.ctx.prod (ρ.ctx d.noise.ctx)) (fun u j => d.test t (u.1 j, u.2 j))

end Coupon

/-- Palette of primitives and coupons, with scale bound constraints.
Includes primitive rates and costs and enough free keys of rate zero.
`accept` specifies the coupons the bank needs to honor. -/
structure Palette where
  /-- The grid over which the shapes and catalog of the palette are defined. -/
  g : Grid
  /-- The catalog of keys and slots over the grid `g`. -/
  C : Catalog.{0,0} g
  /-- The clock of the palette. -/
  K : Clock
  /-- The scale parameters of the palette. -/
  s : Scale
  /-- The real primitive rate of each catalog slot. -/
  rate : C.Slot → ℝ
  /-- The real primitive cost of each catalog slot. -/
  cost : C.Slot → ℝ
  /-- The finite random seed used by coupons of the palette. -/
  roll : Roll
  /-- The predicate specifying which coupons the bank needs to honor. -/
  accept : Coupon C roll → Prop
  pads (α : Shape g) (h : α.vol ≤ s.M) : accept (.pad C roll α)

  wt_nn (v) : 0 ≤ K.wt v
  wt_le : ∑ v, K.wt v ≤ s.l

  vol_le (k) : (C.shape k).vol ≤ s.M
  rate_nn (a) : 0 ≤ rate a
  rate_le (a) : rate a ≤ (s.M : ℝ) ^ 4
  cost_nn (a) : 0 ≤ cost a
  cost_le (a) : cost a ≤ (s.M : ℝ) ^ 4

  zero (α : Shape g) (h : α.vol ≤ s.M) : ∃ k : C.Key,
    Nonempty ((C.shape k).Iso α) ∧ rate (.key k) = 0 ∧ cost (.key k) = 0

  src_le {d} (h : accept d) : d.src.vol ≤ s.M
  noise_le {d} (h : accept d) : d.noise.l.size ≤ s.M
  S_le {d} (h : accept d) : |d.S| ≤ (s.M : ℝ) ^ 5

end OAI.NumberTheory.EllipticRank.Inv
