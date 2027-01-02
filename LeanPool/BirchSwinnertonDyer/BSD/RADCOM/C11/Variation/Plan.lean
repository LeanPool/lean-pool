/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Cell
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Levels
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.LevelsApprox

/-! # Data and estimates for the knot argument -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

/-- A position: a quaternionic probe column and a real parameter. -/
abbrev Position (D : Type) := QCol D × ℝ

/-- The full data of a finite-knot variational problem: cell, forms, flags, level grids, probes and
the potential `J`. -/
structure Plan (L : Type*) [RankLat L] (D : Type) where
  /-- The variational cell. -/
  c : Cell L D
  /-- The parameter `β`. -/
  β : Beta
  /-- The Euler form on probes. -/
  e : QEuler D
  /-- The Hermitian test matrix. -/
  Y : HMat D
  /-- The target flag `T`. -/
  T : F L
  /-- The flag `P` whose cuts give the nodes. -/
  P : F L
  /-- A grid of levels `t`. -/
  t : Levels
  /-- A grid of levels `g` defining the bins. -/
  g : Levels
  /-- A grid of levels `k` giving the knots. -/
  k : Levels
  /-- The base probe column. -/
  x : QCol D
  /-- The probe column `u`. -/
  u : QCol D
  /-- A probe column for each bin. -/
  v : Fin g.n → QCol D
  /-- A real-valued potential on positions. -/
  J : Position D → ℝ
  /-- Bound on the interior boundaries -/
  R : ℝ
  /-- Allowing twists; then we require F=T and lowest knot 0 -/
  twisting : Prop

/-- The secant slope `a * (k (j+1) + k j) + b` of a quadratic over the edge `j`. -/
def secant (k : Levels) (a b : ℝ) (j : Fin k.n) :=
  a * (k j.succ + k j.castSucc) + b

namespace Plan
variable (s : Plan L D)

/-- The index type of bins. -/
abbrev Bin := Fin s.g.n
/-- The index type of knots. -/
abbrev Knot := Fin (s.k.n + 1)
/-- The index type of edges between consecutive knots. -/
abbrev Edge := Fin s.k.n
/-- The index type of nodes, the grid points of `g` in reversed order. -/
abbrev Stage := (Fin (s.g.n + 1))ᵒᵈ

/-- The cut of `P` at the grid level of stage `n`. -/
def node (n : s.Stage) : L := cut s.P (s.g n.ofDual)
/-- The stage at the lower end of bin `i`. -/
abbrev lo (i : s.Bin) : s.Stage := OrderDual.toDual i.succ
/-- The stage at the upper end of bin `i`. -/
abbrev hi (i : s.Bin) : s.Stage := OrderDual.toDual i.castSucc
/-- The lattice element at the lower node of bin `i`. -/
abbrev A (i : s.Bin) := s.node (s.lo i)
/-- The lattice element at the upper node of bin `i`. -/
abbrev B (i : s.Bin) := s.node (s.hi i)

/-- The length of bin `i`, `len B - len A`. -/
def mass (i : s.Bin) := len (s.B i) - len (s.A i)
/-- The increment of the vertical degree across bin `i`. -/
def inc (i : s.Bin) := s.c.d.deg (s.B i) - s.c.d.deg (s.A i)
/-- The grid level at the start of bin `i`. -/
def score (i : s.Bin) := s.g i.castSucc

/-- The constant `β⁻¹`. -/
def a : ℝ := s.β.val⁻¹
/-- The curvature `a * Y.quad u`. -/
def curve := s.a * s.Y.quad s.u
/-- The vector `Y.mat * v i` for bin `i`. -/
def offset (i : s.Bin) := s.Y.mat * s.v i
/-- The fee `a * Y.quad (v i)` of bin `i`. -/
def fee (i : s.Bin) := s.a * s.Y.quad (s.v i)
/-- The drift `2 * a * ⟪u, offset i⟫` of bin `i`. -/
def drift (i : s.Bin) := 2 * s.a * ⟪s.u, s.offset i⟫
/-- The secant strike of bin `i` over each knot edge, from the curvature and drift. -/
def z (i : s.Bin) := secant s.k s.curve (s.drift i)
/-- Twice the pairing of the degree increment matrix applied to `x` with the offset of bin `i`. -/
def mix (i : s.Bin) := 2 * ⟪(s.inc i).mat * s.x, s.offset i⟫

/-- The degree of the test at `Y` charged by the flag `T` with coefficient 1. -/
abbrev vertical := (s.c.test s.Y).charge s.T 1

/-- A flag `f` is a bid at `p` if it is regular, attains the potential bound, has knot-supported
displacement and respects twisting. -/
structure Bid (p : Position D) (f : F L) : Prop where
  reg : (s.c.h p.1).FinReg f
  le : s.J p ≤ (s.c.h p.1).fd f + p.2 * len f - s.curve * dist s.T f ^ 2
  knots : ∀ᵐ r ∂(displ s.T f), r ∈ Set.range s.k ∧ r ≤ s.k.hi - 1
  eq : s.twisting → f = s.T

/-- Validity conditions on a plan: cell hypotheses, positivity, support and optimality of the cuts,
and bounds on the grids. -/
structure Valid : Prop where
  base : s.c.Base
  fit : s.c.Fit s.β
  dual : s.c.Dual s.β s.e
  y : 0 ≤ s.Y
  direction : s.Y.mat * s.u = (2:ℝ)⁻¹ • s.x
  pos : 0 < s.curve
  support : s.t.Supports s.T
  charge : s.c.d.FinReg s.T
  winner (r : ℝ) : s.c.d.Reg (cut s.P r)
  best (r : ℝ) {U : L} : s.c.d.Reg U →
    s.vertical.score r U ≤ s.vertical.score r (cut s.P r)
  bins : 0 < s.g.n
  bot : cut s.P s.g.hi = ⊥
  top : cut s.P s.g.lo = ⊤
  mesh : s.g.mesh ≤ 1
  edges : 0 < s.k.n
  twists (i) : ¬ s.twisting → s.v i = 0
  low : s.twisting → s.k.lo = 0
  bound (i j) : |s.z i j| ≤ s.R
  nonneg : 0 ≤ s.R
  cont : Continuous s.J
  bid (p) : ∃ f, s.Bid p f

/-- The mesh error `R * g.mesh * total L`. -/
def err : ℝ := s.R * s.g.mesh * total L

/-- The target inequality: Euler term, potential and net bin terms minus the error are at most the
probe value at the rounded `P`. -/
def Estimate : Prop :=
  s.e s.x.cov s.Y + s.J (s.x,0) +
      (∑ i, (s.mix i - s.fee i * s.mass i)) - s.err ≤
    (s.c.probe s.x).fd (s.g.round s.P)

end Plan

/-- The statement that every valid plan satisfies its estimate. -/
def KnotTheorem : Prop :=
  ∀ {L : Type*} [RankLat L] {D : Type} [Finite D] (s : Plan L D), s.Valid → s.Estimate

/-- Charge penalties from flag levels. -/
def charges (t : Levels) (T : F L) : Pens (Fin t.n) L :=
  ⟨t.jump, fun i => cut T (t i.succ)⟩

/-- The sequence `z` with `-N` prepended. -/
def lower (N : ℝ) {n : ℕ} (z : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons (-N) z
/-- The sequence `z` with `N` appended. -/
def higher (N : ℝ) {n : ℕ} (z : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.snoc z N

/-- The gap between consecutive entries of `z` extended by the endpoints `-N` and `N`. -/
def width (N : ℝ) {n : ℕ} (z : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  higher N z j - lower N z j

/-- The position with its parameter increased by `N`. -/
def translate (N : ℝ) (p : Position D) : Position D :=
  (p.1, N + p.2)

namespace Plan
variable (s : Plan L D)

/-- The first knot in the move ordering, the last index. -/
abbrev first : s.Knot := Fin.last _

/-- Use the high strike only in the first step of the bin. -/
def strike (i : s.Bin) (j : s.Knot) :=
  if j = s.first then s.g i.succ else s.score i

/-- The move on bin `i` at knot `j`, with mass the knot width and rest split between the two ends.
-/
def move (N : ℝ) (i : s.Bin) (j : s.Knot) : Move s.Stage where
  lo := s.lo i
  hi := s.hi i
  mass := width N (s.z i) j
  rest := Pi.single (s.lo i) (N + lower N (s.z i) j) +
    Pi.single (s.hi i) (N - higher N (s.z i) j)

/-- The offer for bin `i` at knot `j`: a rate, penalties from `T` and the twist `v i + k j • u`. -/
def offer (i : s.Bin) (j : s.Knot) : Offer D L (Fin s.t.n) where
  rate := s.t.hi - s.strike i j
  pen := charges s.t s.T
  twist := s.v i + s.k j • s.u

/-- The index of a step: a bin together with a knot. -/
abbrev Step := s.Bin × s.Knot

/-- The change in horizontal pressure along the move for bin `i` and knot `j`. -/
abbrev changeAt (N : ℝ) (i : s.Bin) (j : s.Knot) :=
  delta s.c.h s.node (s.move N i j)

/-- The change at the translated position, minus `N` times the bin mass at knot 0. -/
def centered (N : ℝ) (p : Position D) (i : s.Bin) (j : s.Knot) :=
  s.changeAt N i j (translate N p) - if j = 0 then N * s.mass i else 0

/-- The transport direction of the offer for bin `i` and knot `j`. -/
def flow (i : s.Bin) (j : s.Knot) := dir s.a s.Y (s.offer i j).twist

/-- The sum of the knot level `k j` and the score of bin `i`. -/
def rent (i : s.Bin) (j : s.Knot) := s.k j + s.score i

/-- The required lower bound at `p`: Euler term plus potential plus the lowest-knot term minus the
error. -/
def due (p : Position D) :=
  s.e p.1.cov s.Y + s.J p + s.curve * s.k.lo^2 * total L - s.err

/-- The divergence inequality on `Ω` for the fields `d` with the step flows, rents and due amount.
-/
def Balance (Ω : Set (Position D)) (d : Position D → s.Bin → s.Knot → ℝ) :=
  DivBound Ω
    (fun p => ∑ i, ∑ j, d p i j • s.flow i j)
    (fun p => (∑ i, ∑ j, d p i j * s.rent i j) - s.due p)

/-- The preimage under translation by `N` of the region of size `2 * N`. -/
def Zone (N : ℝ) : Set (Position D) := translate N ⁻¹' region s.a (2*N)

end Plan

/-- Core path inequality at finite width. -/
def FiniteBalance : Prop :=
  ∀ {L : Type*} [RankLat L] {D : Type} [Finite D] (s : Plan L D),
  s.Valid → ∀ N > s.R, s.Balance (s.Zone N) (s.centered N)

end OAI.NumberTheory.BSD.RADCOM.Variation
