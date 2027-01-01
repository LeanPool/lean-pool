/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Rack

/-! # Duets of rows -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth

/-- Horizontal and vertical pair at given level; (level,h-copy,v-copy). -/
abbrev StdDuet (r : Rack) := r.Level × r.Copy × r.Copy

/-- The row of index `i` of a standard duet: level, boolean `i = 0` and the corresponding copy. -/
def StdDuet.slot {r : Rack} (d : StdDuet r) (i : Fin 2) : r.Row :=
  (d.1, decide (i=0), if i=0 then d.2.1 else d.2.2)

lemma StdDuet.inj {r : Rack} (d : StdDuet r) : Function.Injective d.slot := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [slot]

/-- Duets: a level and two copies, as an internal type. -/
abbrev Duet := Level ×ᵢ Copy ×ᵢ Copy

/-- The internal row of a duet at index `i`. -/
@[internal] def duetRow (d : Duet) (i : fixed (Fin 2)) : Row := ★(StdDuet.slot d i)

lemma duetRow_inj (d : Duet) : Function.Injective (duetRow d) := by
  intro i j; standardize; exact fun h => StdDuet.inj _ h

@[simp] lemma duetRow_level (d i) : rowLevel (duetRow d i) = ifst d := by
  standardize; rfl
@[simp] lemma duetRow_true (d) : rowBit (duetRow d 0) = std true := by
  standardize; rfl
@[simp] lemma duetRow_false (d) : rowBit (duetRow d 1) = std false := by
  standardize; rfl

/-- The internal duet with level `l` and copies `h` and `v`. -/
@[internal] def duet (l : Level) (h v : Copy) : Duet := ipair l (ipair h v)

@[simp] lemma duetRow_h (l h v) :
    duetRow (duet l h v) 0 = row l (std true) h := by standardize; rfl
@[simp] lemma duetRow_v (l h v) :
    duetRow (duet l h v) 1 = row l (std false) v := by standardize; rfl

/-- Predicate that the level of `b` is one more than that of `a`. -/
def StdDuet.Next {r : Rack} (a b : StdDuet r) : Prop :=
  b.1.val = a.1.val + 1

lemma StdDuet.Next.ne {r : Rack} {a b : StdDuet r} (h : a.Next b) (i j) :
    a.slot i ≠ b.slot j := by
  intro e
  have : a.1.val = b.1.val := congrArg (fun x => x.1.val) e
  unfold Next at h; omega

/-- Predicate that the level of `b` is one more than that of `a`, for internal duets. -/
@[internal] def Adjacent (a b : Duet) : Prop :=
  hval (ifst b) = hval (ifst a) + 1

lemma Adjacent.ne {a b : Duet} (h : Adjacent a b) (i j) :
    duetRow a i ≠ duetRow b j := by
  standardize with h; exact StdDuet.Next.ne h i j

end OAI.NumberTheory.RankCircuits.Crystal.Deck
