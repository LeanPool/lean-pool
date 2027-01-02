/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Grid
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Bound

/-!
# Price tests

Numerical requirements for full restriction systems are bundled
as upper bounds on prices indexed by fixed tests.
We need to track entire price vectors when passing to associated
graded and optimizing with scalarized objectives; in particular
the prices are relevant also for systems that do **not** satisfy
these bounds.

This file defines the index and target. The target shown is per unit
wall factor; the actual prices are absolute.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- A grid test: a width matrix, a box, a finite set of sites with row vectors, a dyadic level and a
set of grid cells. -/
@[ext] structure GridTest (E : Curve) where
  /-- The width matrix. -/
  A : HMat ℕ
  /-- The box. -/
  B : Box
  /-- The finite set of sites. -/
  I : Finset ℕ
  /-- The row vector at each site. -/
  v : ℕ → QRow ℕ
  /-- The dyadic level of the grid. -/
  n : ℕ
  /-- The set of grid cells, as assignments of grid points to the sites. -/
  cells : Set (I → E.grid (2 ^ n))

namespace GridTest
variable {E : Curve} (r : GridTest E)

/-- Valid test for axes `s`. At diagonal widths can use
any family of distinct axes, indexed by an arbitrary finite set
of naturals (including empty). At any PD width can use
a single column. -/
structure Valid (s : Finset ℕ) : Prop where
  valid : (WallDom.rat s).Valid r.A
  pd : r.A.PosDefOn s
  row (i) : i ∈ r.I → PacketRow s (r.v i)
  shape : r.I.card = 1 ∨ r.A.Diagonal ∧ ∃ f : ℕ → ℕ,
    Set.MapsTo f r.I s ∧ Set.InjOn f r.I ∧
    ∀ i ∈ r.I, r.v i = QMat.unitRow (f i)
  pos : 0 < r.n

/-- Spans. -/
def a (s : Finset ℕ) (i : ℕ) : ℝ := r.A.span s (r.v i)

/-- Target bound per unit wall factor, with constant `K`. -/
def target (s : Finset ℕ) (K : ℝ) : ℝ :=
  (r.A.restr s).detP * r.B.mass * PacketGrid.bound r.B K (r.a s) r.I r.n

end GridTest

/-- A diagonal estimate test. Uses the stronger `DiagBound`
formulation with suffixes and anchors. -/
@[ext] structure DBTest (E : Curve) where
  /-- The matrix `A` at which the test is posed. -/
  A : HMat ℕ
  /-- The box of the test. -/
  B : Box
  /-- The real width `w` of the test. -/
  w : ℝ
  /-- The row vector `v` of the test. -/
  v : QRow ℕ
  /-- The real parameter `c` of the test. -/
  c : ℝ
  /-- The real parameter `u` of the test. -/
  u : ℝ
  /-- The real parameter `t` of the test. -/
  t : ℝ
  /-- The finite set of dyadic anchors. -/
  anchors : Finset E.dyadic
  /-- The real value assigned to each dyadic element. -/
  d : E.dyadic → ℝ
  /-- The finite set of diagonal bound test rectangles. -/
  tests : Finset (DiagBound.Test E.dyadic)

namespace DBTest
variable {E : Curve} (r : DBTest E)

/-- Validity. The horizontal width must be rational; there is no
rationality requirement on packet depths. -/
structure Valid (s : Finset ℕ) : Prop where
  valid : (WallDom.rat s).Valid r.A
  pd : r.A.PosDefOn s
  row : PacketRow s r.v
  pos : 0 < r.c
  rat : RatReal r.c
  diag : DiagBound.Valid r.B (r.A.span s r.v) r.c r.u r.t r.anchors r.d
  allowed : ∀ x ∈ r.tests, DiagBound.Allowed r.B (fun _ => True) r.u r.t r.anchors r.d x

/-- Target bound per unit wall factor. -/
def target (s : Finset ℕ) : ℝ :=
  (r.A.restr s).detP * r.B.mass * r.c *
    DiagBound.frac r.B (r.A.span s r.v) r.c r.u r.t r.anchors r.d

end DBTest

/-- All price tests. -/
inductive PRTest (E : Curve)
  | grid : GridTest E → PRTest E
  | db : DBTest E → PRTest E

namespace PRTest
variable {E : Curve}

/-- Validity of a price test on the axis set `s`, according to whether it is a grid or diagonal
test. -/
def Valid (r : PRTest E) (s : Finset ℕ) : Prop :=
  match r with
  | .grid g => g.Valid s
  | .db d => d.Valid s

/-- The target price of a test: that of the underlying grid or diagonal test. -/
def target (r : PRTest E) (s : Finset ℕ) (K : ℝ) : ℝ :=
  match r with
  | .grid g => g.target s K
  | .db d => d.target s

end PRTest

end OAI.NumberTheory.BSD.RADCOM
