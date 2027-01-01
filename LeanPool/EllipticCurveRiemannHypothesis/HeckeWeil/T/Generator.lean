/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Defs
public import LeanPool.ExtendedRiemannHypothesis.Price.View.Expansion
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Scored prices and generators

A generator is a rows-by-columns matrix, with columns represented by a separating cloud View
(on temperature sites). This is sparse: the full product layout on site alphabets may include
"non-column" tuples; their coefficients in the full product tensor are zero.

Scores are given as totals, required to be sums of site scores. How these sums are realized
is immaterial for scoring the tensor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S X : Type}

/-- Total score. -/
inductive Score (V : View S X) : (X → ℝ) → Prop
  | const (c : ℝ) : V.Score (fun _ => c)
  | site (a : S) {s} : V.Has a s → V.Score s
  | add {s t} : V.Score s → V.Score t → V.Score (fun x => s x + t x)

variable {V : View S X} {s : X → ℝ}

lemma Score.comap {Y : Type} {W : View S Y} (hs : V.Score s)
    (f : Y → X) (h : V.comap f ≤ W) : W.Score (s ∘ f) := by
  induction hs with
  | const => exact .const _
  | site a hs => exact .site a fun _ _ he => hs (h he)
  | add _ _ i j => exact .add i j

lemma Score.map {B : Type} (hs : V.Score s) (f : S → B) : (V.map f).Score s := by
  induction hs with
  | const => exact .const _
  | site a hs => exact .site (f a) fun _ _ he => hs (he _ rfl)
  | add _ _ i j => exact .add i j

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis (View scaleBot)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Type} [Field K]

variable {X R : Type}

namespace Tariff

open scoped Classical in
/-- Scored vector norm: weight basis vectors by exp(score/λ) before computing magnitude. -/
def Fs (C : Tariff K) (s : X → ℝ) (T : X → K) : ℝ :=
  C.magnitude (fun x => Real.exp (s x / C.lam) * C.abv (T x))

open scoped Classical in
/-- Cost bound for a local operation between dense tensors. -/
def toll {Y : Type} (C : Tariff K) (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) : WithBot ℝ :=
  C.charge (⨆ x, C.Fs t (mv A x) / C.Fs s x)

open scoped Classical in
/-- Tariff hypothesis for the generator/score API. In the ultra case no extra
conditions; trivial valuation is allowed. -/
class Full (C : Tariff K) : Prop where
  full : C.arch → ∃ e : K ≃+* ℂ, ∀ a, ‖e a‖ = C.abv a

end Tariff

namespace Price

variable {C : Tariff K}

open scoped Classical in
/-- Quote on sparse tensor, via dense tensor. -/
def vval [Finite X] (P : Price E C) (V : View E X) (T : X → K) : WithBot ℝ :=
  P.val V.layout (V.expand T)

end Price

open scoped Classical in
/-- Coordinate box: intersection of sitewise conditions. -/
def Box {S : Type} (V : View S X) (B : Set X) : Prop :=
  ∀ x, (∀ a, ∃ y ∈ B, V.rel a x y) → x ∈ B

namespace Price
variable {C : Tariff K}

open scoped Classical in
/-- Sector supremum, with boxes to allow extra sitewise projections. -/
def score [Finite X] (P : Price E C) (V : View E X) (s : X → ℝ) (T : X → K) : WithBot ℝ :=
  sSup {r | ∃ (n : ℕ) (_ : 0 < n) (B : Set (Fin n → X)) (_ : Box (V.pow n) B) (b : ℝ),
    (∀ x ∈ B, tpow T n x ≠ 0 → ∑ i, s (x i) = b) ∧
    r = scaleBot (n : ℝ)⁻¹ (P.vval (V.pow n) (B.indicator (tpow T n)) + ↑b)}

end Price

open scoped Classical in
/-- Application placement space: hub-axis × plane of transverse coordinates. -/
abbrev Site := WithLp 2 (ℝ × Plane)

open scoped Classical in
/-- Hub site (on the axis). -/
def hub (J : ℝ) : Site := WithLp.toLp 2 (J, 0)

open scoped Classical in
/-- Cloud site for a literal temperature, at scale `r` (typically 1/√N). -/
def cloud (r : ℝ) (a : Plane) : Site := WithLp.toLp 2 (0, r • a)

open scoped Classical in
/-- Generator with row set R. -/
structure Gen (K R : Type) where
  /-- The finite type indexing the columns of the generator. -/
  X : Type
  [fin : Finite X]
  /-- The view representing the columns in the plane, required to separate them. -/
  view : View Plane X
  sep : view.Separates
  /-- The real score of each column, satisfying `view.Score`. -/
  s : X → ℝ
  hs : view.Score s
  /-- The coefficient matrix of the generator, with rows in `R` and columns in `X`. -/
  mat : Matrix R X K

open scoped Classical in
attribute [instance] Gen.fin

namespace Gen

variable {D : Type}

open scoped Classical in
/-- Occupied temperatures (nontrivial legs). -/
def supp (g : Gen K R) : Set Plane := g.view.supp

open scoped Classical in
/-- Full row rank. -/
def Full (g : Gen K R) : Prop := LinearIndependent K g.mat

open scoped Classical in
/-- Map coefficients. -/
def map {L : Type} (g : Gen K R) (f : K → L) : Gen L R :=
  { g with mat := g.mat.map f }

open scoped Classical in
/-- Shift scores uniformly. -/
def shift (g : Gen K R) (c : ℝ) : Gen K R :=
  { g with s := fun x => g.s x + c
           hs := .add g.hs (.const _) }

open scoped Classical in
/-- Relocate temperatures (merging legs as needed). -/
def move (g : Gen K R) (f : Plane → Plane) : Gen K R :=
  { g with
    view := g.view.map f
    sep := fun _ _ h => g.sep (fun a => h (f a) _ rfl)
    hs := g.hs.map f }

open scoped Classical in
/-- Left multiplication. -/
def left [Fintype R] (A : Matrix D R K) (g : Gen K R) : Gen K D :=
  { g with mat := A * g.mat }

open scoped Classical in
/-- Extract rows. -/
def rows (g : Gen K R) (f : D → R) : Gen K D :=
  { g with mat := g.mat.submatrix f id }

open scoped Classical in
/-- Product, with row pairs and column pairs. -/
def prod (g : Gen K R) (h : Gen K D) : Gen K (R × D) where
  X := g.X × h.X
  view := g.view.prod h.view
  sep := fun _ _ k => Prod.ext (g.sep (fun a => (k a).1)) (h.sep (fun a => (k a).2))
  s x := g.s x.1 + h.s x.2
  hs := .add (g.hs.comap Prod.fst fun _ _ _ e => e.1) (h.hs.comap Prod.snd fun _ _ _ e => e.2)
  mat := g.mat.kronecker h.mat

open scoped Classical in
/-- Append tag(s) already determined by the column. -/
def append (g : Gen K R) (V : View Plane g.X) : Gen K R :=
  { g with
    view := g.view ⊔ V
    sep := fun _ _ k => g.sep (fun a => (k a).1)
    hs := g.hs.comap id fun _ _ _ e => e.1 }

open scoped Classical in
/-- Take a subset of columns (not necessarily via projection!). -/
def restrict (g : Gen K R) [Finite X] (f : X ↪ g.X) : Gen K R where
  X := X
  view := g.view.comap f
  sep := fun _ _ k => f.injective (g.sep k)
  s := g.s ∘ f
  hs := g.hs.comap f le_rfl
  mat := g.mat.submatrix id f

open scoped Classical in
/-- Unit basis, wire to temperature a. -/
def wire (K R : Type) [Field K] [Finite R] (a : Plane) : Gen K R where
  X := R
  view := View.atom a R
  sep := fun _ _ k => k a rfl
  s _ := 0
  hs := .const _
  mat := 1

open scoped Classical in
/-- Combined view for pricing with column scale r and row placement a. -/
def place (g : Gen K R) (r : ℝ) (a : Site) : View Site (R × g.X) :=
  (View.atom a R).prod (g.view.map (cloud r))

open scoped Classical in
/-- Matrix as tensor. -/
def tensor (g : Gen K R) : R × g.X → K := fun i => g.mat i.1 i.2

open scoped Classical in
/-- Expand columns into the free layout. -/
def dense (g : Gen K R) : Matrix R g.view.Space K :=
  Matrix.of (fun i => g.view.expand (g.mat i))

open scoped Classical in
/-- Extend score over free column layout. -/
def Extends (g : Gen K R) (s : g.view.Space → ℝ) : Prop :=
  g.view.layout.view.Score s ∧ s ∘ g.view.encode = g.s

end Gen

namespace Price

variable {C : Tariff K}

open scoped Classical in
/-- Scored price with rows at hub; includes rent. -/
def hubPrice [Finite R] (P : Price Site C) (r : ℝ) (g : Gen K R) (J : ℝ) : WithBot ℝ :=
  P.score (g.place r (hub J)) (g.s ∘ Prod.snd) g.tensor

open scoped Classical in
/-- Hub volume per row (only used for full row rank). -/
def vol [Finite R] (P : Price Site C) (r : ℝ) (g : Gen K R) : ℝ :=
  if Nonempty R then
    limUnder atTop (fun J => (P.hubPrice r g J).unbotD 0 - (J + C.c) * Real.log (Nat.card R))
  else 0

open scoped Classical in
/-- Hub total volume. -/
def total [Finite R] (P : Price Site C) (r : ℝ) (g : Gen K R) : ℝ :=
  Nat.card R * P.vol r g

end Price
end OAI.NumberTheory.HeckeWeil.T
