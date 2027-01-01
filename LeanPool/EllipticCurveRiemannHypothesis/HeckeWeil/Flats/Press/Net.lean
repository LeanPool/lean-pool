/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Lane
public import Mathlib.Analysis.Real.Sqrt

/-! # Ports and their reversal -/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical in
/-- Bundled finite type for indexing. -/
structure Alphabet where
  /-- The underlying finite type of the alphabet. -/
  ty : Type
  [fin : Fintype ty]

open scoped Classical in
attribute [instance] Alphabet.fin

open scoped Classical in
instance : CoeSort Alphabet Type := ⟨Alphabet.ty⟩

open scoped Classical in
/-- Bundle an index type. -/
abbrev alphabet (α : Type) [Fintype α] : Alphabet := ⟨α⟩

open scoped Classical in
/-- Signed direction at a position: `false` outgoing. -/
@[oom_inline] abbrev Port (D : Type) := D × Bool

open scoped Classical in
/-- Opposite port. -/
def rev {D : Type} (p : Port D) : Port D := (p.1, !p.2)

open scoped Classical in
@[simp] theorem rev_rev {D : Type} (p : Port D) : rev (rev p) = p := by simp [rev]

open scoped Classical in
/-- Raw public graph. Image base plus **left** translation of lane.
Type parameter order directions, bases, lanes. -/
structure Frame (D B X : Type) where
  /-- The map sending a base and port to the neighbouring base and lane translation. -/
  dart : B → Port D → B × X

open scoped Classical in
/-- Graph plus cable widths in bits (marked on both ends). -/
structure Fabric (D B X : Type) where
  /-- The underlying port graph of the fabric. -/
  graph : Frame D B X
  /-- The cable width in bits at each vertex and port. -/
  w : B × X → Port D → ℕ

variable {D B X Y : Type}

namespace Frame

variable (g : Frame D B X) [AddCommGroup X]

open scoped Classical in
/-- Position at far end of cable. -/
def send (p : Port D) (z : B × X) : B × X :=
  ((g.dart z.1 p).1, (g.dart z.1 p).2 + z.2)

open scoped Classical in
/-- Opposite ports lead back. -/
def Good : Prop := ∀ p z, g.send (rev p) (g.send p z) = z

open scoped Classical in
/-- Follow ports in order. -/
def walk : List (Port D) → B × X → B × X
  | [] => id
  | p :: ps => walk ps ∘ g.send p

end Frame

open scoped Classical in
/-- Potential coefficients. -/
structure Weight where
  /-- The first potential coefficient `a`, at least `1`. -/
  a : ℝ
  /-- The second potential coefficient `b`, which is nonnegative. -/
  b : ℝ
  a_ge : 1 ≤ a
  b_nn : 0 ≤ b

namespace Fabric

variable (f : Fabric D B X)

open scoped Classical in
/-- Consistency of marked cable ends. -/
def Good [AddCommGroup X] : Prop :=
  f.graph.Good ∧ ∀ z p, f.w z p = f.w (f.graph.send p z) (rev p)

variable [Fintype D] [Fintype B] [Fintype X]

open scoped Classical in
/-- Total width at position (count both ends on loops). -/
def load (z : B × X) := ∑ p, f.w z p

open scoped Classical in
/-- Total internal cable width. -/
def W : ℕ := ∑ z, ∑ d, f.w z (d, false)

open scoped Classical in
/-- Total width on port over lanes. -/
def total (b : B) (p : Port D) : ℕ := ∑ x, f.w (b, x) p

open scoped Classical in
/-- Mean width on port over lanes. -/
def mean (b : B) (p : Port D) : ℝ := f.total b p / Fintype.card X

open scoped Classical in
/-- Positive load somewhere on the base. -/
def live (b : B) := 0 < ∑ p, f.total b p

open scoped Classical in
/-- Position count over live bases. -/
def n : ℕ := #{b | f.live b} * Fintype.card X

open scoped Classical in
/-- Global flag rounding up the mean live load. -/
def level : ℕ := (∑ b, ∑ p, f.total b p) / f.n + 1

open scoped Classical in
/-- Sum of squared loads. -/
def energy : ℝ := ∑ z, (f.load z : ℝ) ^ 2

open scoped Classical in
/-- Load-spread term: √n times ℓ² norm of loads (by Cauchy would dominate the load sum). -/
def V : ℝ := Real.sqrt (f.n * f.energy)

open scoped Classical in
/-- Potential for contraction estimates. -/
def potential (w : Weight) : ℝ := w.a * f.W + w.b * f.V

open scoped Classical in
/-- Role 0 (none): total load; others components. -/
def vol (z : B × X) : Option (Port D) → ℕ
  | none => f.load z
  | some p => f.w z p

open scoped Classical in
/-- Volume per lane on average (for forecasting). -/
def rate (b : B) : Option (Port D) → ℝ
  | none => ∑ p, f.mean b p
  | some p => f.mean b p

variable {k : ℕ} (s : Fabric D B (Y × Vec k)) [Fintype Y]

open scoped Classical in
/-- Error in forecasting packet volume by base mean. -/
def err (b : B) (p : Option (Port D)) (u : ℕ) (y : Y) (r : Vec k) : ℝ :=
  ∑ i ∈ packet u r, ((s.vol (b, y, i) p : ℝ) - s.rate b p)

open scoped Classical in
/-- Total squared packet error. -/
def loss : ℝ :=
  ∑ b, ∑ p, ∑ u ∈ range (k + 1), ∑ y, ∑ r ∈ heads k u, (s.err b p u y r) ^ 2

open scoped Classical in
/-- Mixer target: total forecast square error controlled by energy. -/
def Mixed : Prop := s.loss ≤ 8 * (k + 1) * s.energy

end Fabric

end OAI.NumberTheory.HeckeWeil.Flats.Press
