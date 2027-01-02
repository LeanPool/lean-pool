/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Dock.Letter
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Dock.Clear
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Messages of matrices and the operators that realise them -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {I : Type} [Fintype I]
/-- A message: for each embedding, a matrix over `k₀.K` indexed by the elements of `Gal(k₀.K/ℚ)`. -/
abbrev Msg (k₀ : StationField) (p : Nat.Primes) (I : Type) :=
  FinEmb k₀.K p → Gal(k₀.K/ℚ) → Matrix I I k₀.K

/-- At every chip `c`, the operator `r c` is a letter for the message `M c.v` in the cabin of `c` at
the stamp `s`. -/
def Note (s : Stamp) (r : A.Rod I I) (M : Msg k₀ p I) :=
  ∀ c : A.Chip, (c.room s).Letter (r c) (M c.v)

/-- The canonical operator realising the message `M`, built chip by chip with `Cabin.poem` at the
stamp `s`. -/
def poem (s : Stamp) (M : Msg k₀ p I) : A.Rod I I :=
  fun c => (c.room s).poem (M c.v)

end Atlas
end

namespace Params
variable (z : Params) {p : HPrime}

/-- The internal predicate that the operator `r` realises the message `M` at the slot `s`. -/
@[internal] def Note (s : Slot) (r : z.Pen p) (M : z.localMat p) :=
  ★[A := z.atlas p,f := z.finite](letI := @Fintype.ofFinite _ f; A.Note s r M)

/-- The internal canonical operator realising the message `M` at the slot `s`. -/
@[internal] def poem (s : Slot) (M : z.localMat p) : z.Pen p :=
  ★[A := z.atlas p,f := z.finite](letI := @Fintype.ofFinite _ f; A.poem s M)

lemma note_poem (s) (A : z.localMat p) : z.Note s (z.poem s A) A := by
  astd; intro c; exact Cabin.letter_poem ..

lemma note_nib (s) (A : z.mat) : z.Note s (z.nib A) (z.vertical p A) := by
  astd; intro c; exact Cabin.letter_float ..

lemma note_zero (s) : z.Note (p := p) s 0 0 := by
  astd; intro c; exact Cabin.letter_zero _

lemma note_one (s) : z.Note (p := p) s 1 1 := by
  simpa [nib_one,show z.vertical p 1 = 1 by standardize; rfl] using z.note_nib (p := p) s 1

namespace Note
variable {z}
variable {s t : Slot} {A B : z.localMat p} {r q : z.Pen p}

variable (h : z.Note s r A)
include h

lemma add (k : z.Note s q B) : z.Note s (r+q) (A+B) := by
  astd with h k; exact fun c => (h c).add (k c)
lemma sub (k : z.Note s q B) : z.Note s (r-q) (A-B) := by
  astd with h k; exact fun c => (h c).sub (k c)
lemma mul (k : z.Note s q B) : z.Note s (r*q) (A*B) := by
  astd with h k; exact fun c => (h c).mul (k c)
lemma mono (l : t ≤ s) : z.Note t r A := by
  astd with h l; exact fun c => (h c).mono (c.room_part l)

lemma agree (k : z.Note s q A) (K) : (r-q).Sends K (z.ghost s) := by
  astd with h k; intro c x _; exact (h c).agree (k c) x

lemma stable (a : Mode) (int : z.OkLocal A) (co : a.IsSep ∨ z.Coherent A) :
    r.Sends (z.berth s a) (z.berth s a) := by
  rw [←Rod.pull_iff]
  astd with h int co
  exact fun c => (h c).stable _ (int _) (co.imp_right (fun t => t _))

end Note

end Params
end OAI.NumberTheory.RankCircuits.Square
