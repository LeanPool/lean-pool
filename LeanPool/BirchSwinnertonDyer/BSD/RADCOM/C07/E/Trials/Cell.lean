/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.BoxDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Formula
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.QGroup
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.QScalar
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Trial widths and cells -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet OAI.NumberTheory.HeckeWeil.AR

/-- Clock rectangle in log-frequency × age. -/
def rect (B : Box) : Set (ℝ × ℝ) :=
  B.carrier ×ˢ Ico 0 B.h

/-- Width pair for a trial, specified via positive rational roots. -/
@[ext]
structure Width where
  /-- The positive rational root specifying the first width of the pair. -/
  y : ℚ
  /-- The positive rational root specifying the second width of the pair. -/
  z : ℚ
  y_pos : 0 < y
  z_pos : 0 < z

namespace Width

/-- The square of the width parameter `y`. -/
def a (w : Width) : ℚ := w.y ^ 2
/-- The square of the width parameter `z`. -/
def c (w : Width) : ℚ := w.z ^ 2

lemma a_pos (w : Width) : 0 < w.a := pow_pos w.y_pos _
lemma c_pos (w : Width) : 0 < w.c := pow_pos w.z_pos _

instance : Inhabited Width := ⟨⟨1, 1, one_pos, one_pos⟩⟩

/-- Legality of parameters `e`, `l` for a width and box: nonnegativity, a slope bound and a
smallness condition. -/
structure Legal (w : Width) (B : Box) (e l : ℝ) : Prop where
  nonneg : 0 ≤ e
  slope : B.nuHi ≤ l
  small : e * (1 / (B.nuLo * w.a) + 1 / w.c) < 1 / 4

end Width

/-- Trial parameters. Positive/negative sign is separate. -/
structure Trial where
  /-- The natural number parameter `n` of the trial. -/
  n : ℕ
  /-- The real parameter `e` of the trial. -/
  e : ℝ
  /-- The real parameter `l` of the trial. -/
  l : ℝ

/-- Atomic events of a cell: a box clock, or the success of a trial at an index in `Fin 4` with a
sign. -/
inductive Bit
  | clock (A : Box)
  | success (t : Trial) (i : Fin 4) (s : Bool)

/-- Positive lattice expressions in the atomic events. -/
abbrev Expr := PosExpr Bit

/-- The expression consisting of the clock atom of the box `A`. -/
abbrev clock (A : Box) : Expr := .var (.clock A)

/-- Success indicator; true for positive choice of sign. -/
abbrev success (t : Trial) (i : Fin 4) (s : Bool) : Expr := .var (.success t i s)

/-- The constant `1/100`. -/
def δ : ℝ := 1 / 100

/-- The quantity `max (e - l*x.2) 0 / exp x.1`. -/
def D (e l : ℝ) (x : ℝ × ℝ) : ℝ :=
  max (e - l * x.2) 0 / Real.exp x.1

/-- The quantity `sqrt (exp x.1) * D e l x`. -/
def d (e l : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.sqrt (Real.exp x.1) * D e l x

/-- The coefficient `(2+4δ+δ²)/8 * (c + exp x.1 * a) * D e l x / (a*c)` of a width. -/
def Width.A (w : Width) (e l : ℝ) (x : ℝ × ℝ) : ℝ :=
  ((2 + 4 * δ + δ^2) / 8) * (w.c + Real.exp x.1 * w.a) * D e l x / (w.a * (w.c : ℝ))

/-- The number `δ^2 / (8*y*z)` attached to a width. -/
def Width.b (w : Width) : ℝ := δ^2 / (8 * w.y * w.z)

/-- Axis in the quaternion. Positive test label is `qb i`. -/
def axis (i : Fin 4) : ℍ := - star (qb i)

/-- The mean of the values of `f` at `true` and `false`. -/
def bipolar (f : Bool → ℝ) : ℝ :=
  (f true + f false) / 2

/-- The difference `f true - f false` divided by `4*b`. -/
def Width.signal (w : Width) (f : Bool → ℝ) : ℝ :=
  (f true - f false) / (4 * w.b)

/-- A trial cell: a box, a sequence of widths, a normalization `ρ`, a host object and a cut for each
atomic event. -/
structure Cell (C : Sheet) where
  /-- The box of the trial cell. -/
  box : Box
  /-- The sequence of width pairs of the cell. -/
  w : ℕ → Width
  /-- The normalization `ρ` of the cell. -/
  ρ : ℝ
  /-- The host object of the cell. -/
  host : C.Ob
  /-- The cut assigned to each atomic event. -/
  gen : Bit → C.Cut

namespace Cell

variable {C : Sheet}

/-- Primal vanishing cut. -/
def kern (c : Cell C) : Expr → C.Cut :=
  PosExpr.kern c.host.full ⊥ c.gen

/-- The cut of the clock atom of the box `A`. -/
abbrev clk (c : Cell C) (A : Box) := c.gen (.clock A)
/-- The cut of the success atom for trial `t`, index `i` and sign `s`. -/
abbrev win (c : Cell C) (t : Trial) (i : Fin 4) (s : Bool) := c.gen (.success t i s)

/-- Legality of the trial `t` for the cell, using its width at index `t.n` and the cell's box. -/
abbrev Legal (c : Cell C) (t : Trial) : Prop :=
  (c.w t.n).Legal c.box t.e t.l

variable [C.Length]

/-- Event measure expressed in terms of cut (colength divided by multiplier). -/
def mass (c : Cell C) (X : C.Cut) : ℝ :=
  (c.host.rk - len X) / c.ρ

/-- A good cell: positive normalization, recurring widths, correct ranks and masses, and the clock
and success cut laws. -/
structure Good (c : Cell C) : Prop where
  ρ_pos : 0 < c.ρ
  repeat_width (w : Width) : ∃ᶠ n in atTop, c.w n = w
  rank : c.host.rk = c.ρ * c.box.mass
  gen_le (i) : c.gen i ≤ c.host.full
  imp {e f : Expr} (h : e.Implies f) : c.kern f ≤ c.kern e
  clock_mass {A} (h : A ≤ c.box) : c.mass (c.clk A) = A.mass
  clock_le {A B} (ha : A ≤ B) (hb : B ≤ c.box) :
    c.clk B ≤ c.clk A
  clock_disj {A B} (ha : A ≤ c.box) (hb : B ≤ c.box) (h : A.Disj B.band) :
    c.clk A ⊔ c.clk B = c.host.full
  moment_one {A} (ha : A ≤ c.box) {t} (ht : c.Legal t) (i) :
    bipolar (fun s => c.mass (c.clk A ⊔ c.win t i s)) =
      ∫ x in rect A, (c.w t.n).A t.e t.l x
  moment_pair {A} (ha : A ≤ c.box) {t u} (ht : c.Legal t) (hu : c.Legal u)
      (hne : t.n ≠ u.n) (i) :
    bipolar (fun s => bipolar (fun r => c.mass (c.clk A ⊔ c.win t i s ⊔ c.win u i r))) =
      ∫ x in rect A, (c.w t.n).A t.e t.l x * (c.w u.n).A u.e u.l x
  moment_dot {A} (ha : A ≤ c.box) {t u} (ht : c.Legal t) (hu : c.Legal u)
      (hne : t.n ≠ u.n) :
    (∑ i, (c.w t.n).signal (fun s =>
      (c.w u.n).signal (fun r => c.mass (c.clk A ⊔ c.win t i s ⊔ c.win u i r)))) =
      ∫ x in rect A, d t.e t.l x * d u.e u.l x

end Cell
end OAI.NumberTheory.BSD.RADCOM.Trials
