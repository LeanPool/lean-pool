/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.PriceStage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.ArcUtter

/-! # Safe bids and debits -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool Harp.Arc ScaleSeq
variable (z : Archive) [z.Ukulele]
variable {I A : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I}
  {a : QPack z.E I A}
variable {w : ℝˢ}

/-- A safe shift. -/
structure Safe (v : Line z.E) (t : ℕˢ) : Prop where
  ring : Ringing (v + Pattern.cast z.E t)
  size : heightS.Mod t

/-- Fraction score, unnormalized. -/
def scoreRoll [topS.Small A] (P : Pool z.E I) (X : z.Z.Pt)
    (a : QPack z.E I A) (t : A ⟶ᵢ ℕˢ) :=
  z.windfall X (rolled (P.lines a) t)

@[legal] lemma legal_scoreRoll [topS.Small A] :
    Legal (z.scoreRoll (A:=A) (I:=I)) := by unfold scoreRoll; legal

/-- The family of fraction scores fits a budget D. -/
structure Bid (g : Scale) (P : Pool z.E I) (X : z.Z.Pt)
    (w : ℝˢ) (a : QPack z.E I A) (D : topS.R) : Prop extends z.Debit g P w a where
  price : BeatPrice g w
  stage : z.Stage g X
  mod : g.Mod D.val
  bound [topS.Small A] (t : A ⟶ᵢ ℕˢ) (safe : ∀ i, z.Safe (P.line (a i)) (t i)) :
    (z.scoreRoll P X a t / topS.res w : topS.R) ≤ₐ[g.v] D

variable {z} {t : ℕˢ} {v : Line z.E}
omit [z.Ukulele] in
lemma Safe.vivid (s : z.Safe v t) (sv : Soft v) :
    Vivid (v + Pattern.cast z.E t) :=
  ⟨sv.add (Pattern.soft_cast _ s.size),s.ring⟩

omit [z.Ukulele] in
lemma Safe.inv (s : z.Safe v t) (sv : Soft v) :
    Vivid (frac v t) :=
  (s.vivid sv).inv

omit [z.Ukulele] in
lemma Debit.vivid (debit : z.Debit g P w a)
    {t : A ⟶ᵢ ℕˢ} (safe : ∀ i, z.Safe (P.line (a i)) (t i)) (j) :
    Vivid (rolled (P.lines a) t j) := by
  rcases UnionObj.cases j with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [Arc.first]; exact Vivid.one
  · rw [later,lines_apply]; exact (safe i).inv (debit.clear i).soft

end OAI.NumberTheory.RankCircuits.Archive
