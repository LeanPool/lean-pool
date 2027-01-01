/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bard.Joule
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Raising stamps of bales -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally

namespace Archive

open MW Arena ScaleSeq
variable (z : Archive) [z.Ukulele]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Harp Sync
open scoped Cabinet

local notation "C" => z.harpCab
local notation "R" => z.harpRotor
local notation "G" => z.main.G
local notation "g" => gS.v

open Cabinet (Ink)
namespace Bale

variable {z} {u v w : Rod z.E} {α β : Ink}

/-- Placement paid in both signs: charge β along u, α along v. -/
def Stamp (x : z.Bale) (u v : Rod z.E) (α β : Ink) (price : ℝˢ) :=
  ∃ p q : z.Bale,
    (R).Places u baleCap ((C).lamp v α) β x.flag p.flag ∧
    (R).Places u baleCap ((C).lamp v (-α)) (-β) x.flag q.flag ∧
    p.cost + q.cost ≤ₐ[g] 2*price

omit [z.Ukulele] in
theorem Stamp.raise {x : z.Bale} {a b : ℝˢ}
    (s : x.Stamp u v α β a) (e : a ≤ₐ[g] b) :
    x.Stamp u v α β b :=
  let ⟨_,_,m,n,t⟩ := s; ⟨_,_,m,n,by trop only [t,e]⟩

end Bale

end Archive
end OAI.NumberTheory.RankCircuits
