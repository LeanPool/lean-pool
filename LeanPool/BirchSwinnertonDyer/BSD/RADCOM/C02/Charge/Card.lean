/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Inner
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Plain

/-! # Charge cards: matrix data for tests -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Charge
open OAI.NumberTheory.RankCircuits Bose Aero
open OAI.NumberTheory.Transcendence.Tensor
open Filter
open scoped Topology

variable {S α : Type}

/-- Archimedean ledger rendering of a scored device. -/
def warm (t : ℝ) (P : Market S ℂ) (D : Device S (α → ℂ)) : Ledger P α :=
  post P D.loc fun i a => (Real.exp (t * D.w i) : ℂ) * D.val i a

/-- Width-positive formula. -/
def lse {I : Type} [Fintype I] (d : ℝ) (a : I → ℝ) : ℝ :=
  d * Real.log (∑ i, Real.exp (a i / d))

/-- A family over `t : ℕ+` of matrices with row and column weights, a row score cap `Δ`, a base
distance `H` and a budget condition. -/
structure Card (K : Type) where
  /-- The common finite alphabet indexing the columns of `Y` alongside `col t`. -/
  X : Type
  /-- The column index type at parameter `t`. -/
  col (t : ℕ+) : Type
  /-- The row index type at parameter `t`. -/
  row (t : ℕ+) : Type
  [xf : Fintype X]
  [xn : Nonempty X]
  [colF (t) : Fintype (col t)]
  [colN (t) : Nonempty (col t)]
  [rowF (t) : Fintype (row t)]
  [rowN (t) : Nonempty (row t)]
  /-- The matrix at parameter `t`, with rows `row t` and columns `col t × X`. -/
  Y (t : ℕ+) : Matrix (row t) (col t × X) K
  /-- The weight of each column at parameter `t`. -/
  a (t : ℕ+) : col t → ℝ
  /-- The weight of each row at parameter `t`. -/
  m (t : ℕ+) : row t → ℝ
  /-- Row score cap. -/
  Δ : ℝ
  /-- Base distance. -/
  H : ℝ
  /-- The real number constrained by the card's budget condition. -/
  budget : ℝ

attribute [instance] Card.xf Card.xn Card.colF Card.colN Card.rowF Card.rowN

namespace Card

variable {K L : Type} (C : Card K)

/-- Matrices over `L` with rows `C.row t` and columns `C.col t × C.X`. -/
abbrev Mat (L : Type) (t : ℕ+) := Matrix (C.row t) (C.col t × C.X) L

/-- The log-sum-exp `lse` of the column weights `C.a t` at scale `C.H`. -/
def meter (t : ℕ+) : ℝ := lse C.H (C.a t)

/-- The two-site device with values the entries of `Z` and weights the column and row weights of `C`
scaled by `s` and `r`. -/
abbrev render (t : ℕ+) (Z : C.Mat L t) (x : α → C.X)
    (p q : S) (s r : ℝ) : Device S (α → L) where
  X := C.col t × C.row t
  loc := (Layout.atom p _).prod (Layout.atom q _)
  w ij := s * C.a t ij.1 + r * C.m t ij.2
  isScore :=
    (Layout.isScore_atom p (fun i => s * C.a t i)).prod
      (Layout.isScore_atom q (fun j => r * C.m t j))
  val ij k := Z ij.2 (ij.1, x k)

/-- Actual device, over K. Allows *separate* scalings for col/row scores. -/
abbrev dev (t : ℕ+) (x : α → C.X) (p q : S) (s r : ℝ) : Device S (α → K) :=
  C.render t (C.Y t) x p q s r

/-- Archimedean ledger, net of meter. -/
def arch (P : Market S ℂ) (t : ℕ+) (Z : C.Mat ℂ t) (x : α → C.X)
    (p q : S) (s : ℝ) : Ledger P α :=
  warm t P (C.render t Z x p q s s) + coin (-(s * C.meter t))

variable [Field K]

/-- Cold/finite ledger, net of meter. Takes any market but intended
for a sector market (e.g. `Inner.market`). -/
def ledger [Field L] (σ : K →+* L) (P : Market S L) (t : ℕ+) (x : α → C.X)
    (p q : S) (s r : ℝ) : Ledger P α :=
  mint P ((C.dev t x p q s r).map (fun f k => σ (f k))) + coin (-(s * C.meter t))

/-- Arch comparison data. Throughout these comparisons, the sites are
separated by the indicated width (logical distance `s * C.H`). -/
structure Ideal (σ : K →+* ℂ) where
  /-- The complex matrix of the comparison data at parameter `t`. -/
  Z (t : ℕ+) : C.Mat ℂ t
  /-- The real cap constant of the comparison data. -/
  cap : ℝ
  /-- The error term at parameter `t`, tending to zero. -/
  ε (t : ℕ+) : ℝ
  tends : Tendsto ε atTop (𝓝 0)
  compare {α S : Type} [Finite α] (t : ℕ+) (x : α → C.X)
      (u : QPrice S (NormedField.toAbsoluteValue ℂ) false (1/(t : ℝ)))
      (p q : S) (s : ℝ) (hs : 0 ≤ s) (hd : u.dist p q = s * C.H + 1/(t : ℝ)) :
    let ctrl := stamp (plain u) q x
    let better := C.arch (plain u) t (Z t) x p q s
    let real := C.arch (plain u) t ((C.Y t).map σ) x p q s
    ctrl ≤ real + coin (ε t) ∧
    better ≤ ctrl + coin (s * C.Δ + ε t) ∧
    better ≤ real + coin cap ∧ real ≤ better + coin cap ∧
    (s = 1 → real ≤ better + coin (C.budget + ε t))

/-- Admissible matrix cards. Sites are not part of the card. -/
structure Good : Prop where
  pos : 0 < C.H
  nonneg : 0 ≤ C.budget
  col_poly : (fun t => Real.log (Fintype.card (C.col t))) =O[atTop] (fun t => Real.log (t : ℝ))
  row_poly : (fun t => Real.log (Fintype.card (C.row t))) =O[atTop] (fun t => Real.log (t : ℝ))
  bounded : ∃ M : ℝ, ∀ t i, |C.a t i| ≤ M
  range (t j) : C.m t j ∈ Set.Icc 0 C.Δ
  integral (t j i) : IsIntegral ℤ (C.Y t j i)
  growth (σ : K →+* ℂ) : ∃ M : ℝ, ∀ t j i, ‖σ (C.Y t j i)‖ ≤ Real.exp (t * M)
  ideal (σ : K →+* ℂ) : Nonempty (C.Ideal σ)
  inner {L : Type} [Field L] (d : Aero.Inner K L) : ∃ M : ℝ,
    ∀ {S : Scene} (i : d.State S) {α : Type} (x : α → C.X) (t : ℕ+)
      (p q : S.Site) (s r δ : ℝ) (_ : 0 ≤ s) (_ : 0 ≤ r)
      (_ : |i.price.dist p q - s * C.H| ≤ δ),
      let hit := C.ledger d.σ (d.market i) t x p q s r
      let ctrl := stamp (d.market i) q x
      let drift := δ * Real.log (Fintype.card (C.col t))
      ctrl ≤ hit + coin (drift + d.k * M / i.t) ∧ hit ≤ ctrl + coin (drift + r * C.Δ)

end Card
end OAI.NumberTheory.BSD.RADCOM.Charge
