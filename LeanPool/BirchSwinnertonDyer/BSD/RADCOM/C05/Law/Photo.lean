/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Law.Moment
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Law.Call
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.Chain
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Basic

/-! # Lane and step decks of a path -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open Energy Filter Topology

variable {v : Dims kindBlocks}

/-- One instance photographed in paired coordinates. -/
structure Photo (O : Orchard v) (n : ℕ) where
  basic : O.Basic
  /-- The substitution into `v` from the paired dimensions `jointDims n`. -/
  Z : Subst v (jointDims n)
  /-- The orchard stage of the photo. -/
  stage : O.Stage
  /-- The chain of terms whose steps are the photographed intervals. -/
  chain : FChain O.Term
  ok (e) : O.Interval stage (chain.lo e) (chain.hi e)
  pos (e) : 0 < O.r stage (chain.hi e) - O.r stage (chain.lo e)

variable {n : ℕ}

namespace Photo
variable {O : Orchard v} (p : Photo O n)

/-- The deck of lanes with the orchard weights. -/
abbrev lane : Deck where
  α := O.Lane
  w := O.w
  nonneg s := (p.basic.w_pos s).le
  sum := p.basic.weight_sum

/-- The deck of chain edges weighted by their rank increments. -/
abbrev step : Deck where
  α := p.chain.ι
  w e := O.r p.stage (p.chain.hi e) - O.r p.stage (p.chain.lo e)
  nonneg e := (p.pos e).le
  sum := by rw [p.chain.telesc, p.basic.r_top, p.basic.r_bot, sub_zero]

/-- The pullback along `p.Z` of the form `O.g s` of the lane. -/
def color (s : O.Lane) : Palette n := p.Z.pull (O.g s)

/-- The call on the edge `e` at the probe pushed through `p.Z` and price `t`. -/
def call (e : p.chain.ι) (x : Test n) (t : ℝ) : ℝ :=
  O.call p.stage (p.chain.lo e) (p.chain.hi e) (p.Z.probe x) t

end Photo

/-- Sequence of photos at fixed dimension. -/
structure Album {v : ℕ → Dims kindBlocks} (O : ∀ i, Orchard (v i)) (n : ℕ) where
  /-- The photo of the orchard `O i` at each index `i`. -/
  atIndex (i : ℕ) : Photo (O i) n

namespace Album

variable {v : ℕ → Dims kindBlocks} {O : ∀ i, Orchard (v i)}

instance : CoeFun (Album O n) (fun _ => ∀ i, Photo (O i) n) := ⟨atIndex⟩

variable (P : Album O n)

/-- The lane deck of the `i`-th path. -/
abbrev D (i : ℕ) : Deck := (P i).lane
/-- The step deck of the `i`-th path. -/
abbrev E (i : ℕ) : Deck := (P i).step
/-- The labelling of lanes by their colors. -/
def G : Labels n P.D := fun i => (P i).color

/-- Moment comparison with call-price realization on step labels. -/
structure Success (l : Filter ℕ) (β : ℝ) (M : ℕ → ℝ)
    (H : Labels n P.E) : Prop where
  moments : Moments l β M P.G H
  err (x : Test n) (t : ℝ) :
    Tendsto (fun i => ∑ e, |(P i).call e x t -
      (P.E i).w e * max (t + eval (H i e) x) 0|) l (𝓝 0)

end Album

end OAI.NumberTheory.BSD.RADCOM.C05.Law
