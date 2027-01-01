/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Menu.Usher
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Frost.Coat
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Bounds and marks for letters -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Rect

open Frost Real NumberField Module DeskTheory Usher

variable {K L J : Type} [Field K] [NumberField K] {S : Scene}
  {P : Setup K S} {α : Type}

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)
local notation "ΣK" => Gal(K/ℚ)

/-- The predicate that each component `p.1 j` fits within `u j` and the last component `p.2` fits
within `v`, in the sense of `Frost.Fits`. -/
def bound (k : Kit K) (u : J → ℝ) (v : ℝ) (p : Letter K L J) : Prop :=
  (∀ j, Frost.Fits k (u j) (p.1 j)) ∧ Frost.Fits k v p.2

theorem fits_mono {k : Kit K} {u v : ℝ} {x : Rod K L}
    (h : Frost.Fits k u x) (l : u ≤ v) : Frost.Fits k v x :=
  fun i => (h i).trans (exp_le_exp.mpr l)

theorem bound_mono {k : Kit K} {u u' : J → ℝ} {v v' : ℝ} {p : Letter K L J}
    (h : bound k u v p) (l : ∀ j, u j ≤ u' j) (l' : v ≤ v') : bound k u' v' p :=
  ⟨fun j => fits_mono (h.1 j) (l j),fits_mono h.2 l'⟩

variable [IsGalois ℚ K] [Fintype L] [Fintype J]

variable (P)

/-- The mark on letters obtained as the conjunction over `σ` and `i` of the pullback of the hue
along the coordinate `i` of `form A d σ`. -/
def mark (n : ℕ) (s : Stamp) (A : Cols K L J) (d : 𝓞 K) :
    Mark P (Letter K L J) :=
  Mark.all fun σ => Mark.all fun i =>
    (hue P n s σ).pull ((Pi.evalAddMonoidHom _ i).comp (form A d σ))

/-- A batch of letters on a desk, obeying the mark and box constraints
(for stripes take a coherent denominator). Here `u,v` are raw log widths. -/
abbrev Batch (k : Kit K) (n : ℕ) (s : Stamp) (A : Cols K L J) (d : 𝓞 K)
    (u : J → ℝ) (v : ℝ) :=
  Load (mark P n s A d) (bound k u v)

end Rect
end OAI.NumberTheory.EllipticRank.Casting
