/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Sum

/-!
# Comparisons, tiling, laws

* `Gen.Gets`: price comparison replacing one generator by another in
  any context. The context can absorb background generators or summands.
* `Gen.Tiled` for generators amenable to low-loss dense manipulations.
* `Law` for taking expectations of quantities on prices; `Law.Good` for
  strip theorem.

`Law` is used in several settings and doesn't itself require measures:
just linearity, monotonicity on bounded functions, and bounded convergence
on cylindrical functions (enough for scores and volumes). See System for
laws from actual thermal measures.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open MeasureTheory Filter Topology

variable {S X I R K : Type}

open scoped Classical in
/-- Each label fiber is rectangular (realizes any combination of its site data). -/
def Tiles (V : View S X) (b : X → I) : Prop :=
  ∀ i (x : S → X), (∀ a, b (x a) = i) → ∃ y, b y = i ∧ ∀ a, V.rel a y (x a)

namespace Gen

open scoped Classical in
/-- Tiles, with label visible at zero temperature and score constant per tile. -/
structure TilesBy (g : Gen K R) (b : g.X → I) : Prop where
  tiles : Tiles g.view b
  tag : g.view.Has 0 b
  const : ∀ ⦃x y⦄, b x = b y → g.s x = g.s y

open scoped Classical in
/-- Can tile using at most k tiles. -/
def Tiled (g : Gen K R) (k : ℕ) : Prop := ∃ b : g.X → Fin k, g.TilesBy b

open scoped Classical in
/-- Confined to temperatures in s (and zero). -/
def In (g : Gen K R) (s : Finset Plane) : Prop :=
  g.supp ⊆ insert 0 (s : Set Plane)

open scoped Classical in
/-- Modify coefficients. -/
def set (g : Gen K R) (T : Matrix R g.X K) : Gen K R := { g with mat := T }

open scoped Classical in
/-- Replace scores. -/
def rescore (g : Gen K R) (s : g.X → ℝ) (hs : g.view.Score s) : Gen K R :=
  { g with s, hs }

open scoped Classical in
/-- Column bijection preserving legs, scores and coefficients. -/
structure Iso (g h : Gen K R) (e : g.X ≃ h.X) : Prop where
  rel : ∀ a x y, g.view.rel a x y ↔ h.view.rel a (e x) (e y)
  s : ∀ x, g.s x = h.s (e x)
  tensor : ∀ i x, g.mat i x = h.mat i (e x)

open scoped Classical in
/-- Produce a generator from a sparse view on abstract legs and their positions/scores.
Useful for placement interpolation. -/
def placed [Finite X] {V : View S X} (hV : V.Separates) (T : Matrix R X K) (f : S → Plane)
    (s : X → ℝ) (hs : (V.map f).Score s) : Gen K R where
  X := X
  view := V.map f
  sep := fun _ _ h => hV (fun a => h (f a) _ rfl)
  s := s
  hs := hs
  mat := T

open scoped Classical in
/-- Adjoin an isolated class. -/
def opRel (R : X → X → Prop) : Option X → Option X → Prop
  | none, none => True
  | some x, some y => R x y
  | _, _ => False

open scoped Classical in
/-- Optional active tag. -/
def opt (s : Finset Plane) (V : View Plane X) : View Plane (Option X) where
  rel a x y := a ∈ insert 0 s → opRel (V.rel a) x y
  equivalence a := {
    refl := by
      rintro (_ | x) _
      · trivial
      · exact V.refl a x
    symm := by
      rintro (_ | x) (_ | y) h ha
      all_goals specialize h ha
      all_goals first | exact h | exact V.symm h
    trans := by
      rintro (_ | x) (_ | y) (_ | z) h k ha
      all_goals specialize h ha; specialize k ha
      all_goals first | exact False.elim h | exact False.elim k | trivial | exact V.trans h k }
  fin := (insert 0 s).finite_toSet.subset (by
    rintro _ ⟨_, _, h⟩
    exact (Classical.not_imp.mp h).1)

variable [Field K]

open scoped Classical in
/-- Test in auxiliary context (scores u, legs V; inactive background B;
active input A paired with generator on rows; active-branch score offset c). -/
def test {C : Tariff K} [Finite X]
    (P : Price Site C) (r : ℝ) (s : Finset Plane)
    (V : View Site X) (u : X → ℝ) (A : Matrix X R K) (B : X → K)
    (g : Gen K R) (c : ℝ) : WithBot ℝ :=
  P.score (V.prod ((opt s g.view).map (cloud r)))
    (fun i => u i.1 + i.2.elim 0 (fun x => g.s x + c))
    (fun i => i.2.elim (B i.1) (fun x => ∑ᶠ j, A i.1 j * g.mat j x))

open scoped Classical in
/-- Context-monotone generator comparison: replacing h by g shifted back
by the cost c, optionally inside active branch, never increases scored price.
Both generators are confined to the indicated temperatures (zero always implicit)
and an active/inactive tag may be required at these temperatures. -/
structure Gets (C : Tariff K) (r : ℝ) (s : Finset Plane) (c : ℝ) [Finite R]
    (g h : Gen K R) : Prop where
  outIn : g.In s
  inIn : h.In s
  bound (P : Price Site C) {X : Type} [Finite X] {V : View Site X} {u : X → ℝ}
    (hV : V.Separates) (hu : V.Score u) (A B) {t} (ht : s ⊆ t) (a : ℝ) :
    test P r t V u A B g (a - c) ≤ test P r t V u A B h a

end Gen

variable [Field K]

open scoped Classical in
/-- Unit loss multiplier. -/
def tariffUnit (r t : ℝ) (s : Finset Plane) : ℝ :=
  |r| * width (insert 0 s) + (s.card + 2 : ℝ) * t

open scoped Classical in
/-- Unit loss at this tariff (typically multiply by log tag count). -/
def Tariff.unit (C : Tariff K) (r : ℝ) (s : Finset Plane) : ℝ :=
  tariffUnit r C.c s

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {C : Tariff K}

namespace Price

open scoped Classical in
/-- Measurable for σ-algebra generated by unscored prices. -/
def Cyl (f : Price E C → ℝ) : Prop :=
  Measurable[(MeasurableSpace.comap coords inferInstance)] f

open scoped Classical in
/-- Scored quote, in ℝ. -/
def scoreReal [Finite X] (P : Price E C) (V : View E X) (s : X → ℝ) (T : X → K) : ℝ :=
  (P.score V s T).unbotD 0

open scoped Classical in
/-- Hub quote, in ℝ. -/
def hubReal [Finite R] (P : Price Site C) (r : ℝ) (g : Gen K R) (J : ℝ) : ℝ :=
  (P.hubPrice r g J).unbotD 0

end Price

open scoped Classical in
/-- Bounded function. -/
def Bounded {A : Type*} (f : A → ℝ) : Prop := ∃ M, ∀ a, |f a| ≤ M

open scoped Classical in
/-- Integration on prices, extended linearly for convenience. -/
structure Law (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Type} [Field K] (C : Tariff K) where
  /-- The nonempty set of prices on which the law is supported. -/
  support : Set (Price E C)
  nonempty : support.Nonempty
  /-- The linear expectation functional on real functions of prices. -/
  avg : (Price E C → ℝ) →ₗ[ℝ] ℝ
  const (a : ℝ) : avg (fun _ => a) = a
  mono {f g} : Bounded f → Bounded g → (∀ P ∈ support, f P ≤ g P) → avg f ≤ avg g
  dct {f : ℕ → Price E C → ℝ} {g} :
    (∀ n, Price.Cyl (f n)) →
    (∃ M, ∀ n p, |f n p| ≤ M) →
    (∀ P, Tendsto (fun n => f n P) atTop (𝓝 (g P))) →
    Tendsto (fun n => avg (f n)) atTop (𝓝 (avg g))

namespace Law

open scoped Classical in
/-- Point mass. -/
def dirac (P : Price E C) : Law E C where
  support := {P}
  nonempty := Set.singleton_nonempty _
  avg := LinearMap.proj P
  const _ := rfl
  mono _ _ h := h _ rfl
  dct _ _ h := h P

open scoped Classical in
/-- Average scored quote. -/
def score [Finite X] (L : Law E C) (V : View E X) (s : X → ℝ) (T : X → K) : ℝ :=
  L.avg fun P => P.scoreReal V s T

open scoped Classical in
/-- Average hub quote. -/
def hubReal [Finite R] (L : Law Site C) (r : ℝ) (g : Gen K R) (J : ℝ) : ℝ :=
  L.avg fun P => P.hubReal r g J

open scoped Classical in
/-- Average volume (per row). -/
def vol [Finite R] (L : Law Site C) (r : ℝ) (g : Gen K R) : ℝ :=
  L.avg fun P => P.vol r g

open scoped Classical in
/-- Total volume in law. -/
def total [Finite R] (L : Law Site C) (r : ℝ) (g : Gen K R) : ℝ :=
  Nat.card R * L.vol r g

open scoped Classical in
/-- Support consists of exact prices. -/
def Exact (L : Law E (Tariff.cold K)) : Prop :=
  ∀ P ∈ L.support, ∃ H : ExactPrice E K, H.toPrice = P

end Law

open scoped Classical in
/-- Point mass at exact price. -/
def ExactPrice.law (H : ExactPrice E K) : Law E (Tariff.cold K) := .dirac H.toPrice

open scoped Classical in
theorem ExactPrice.exact_law (H : ExactPrice E K) : H.law.Exact := by
  intro P h
  change P = H.toPrice at h
  exact ⟨H, h.symm⟩

open scoped Classical in
/-- Embedding of rows of strip (all row pairs except O × P). -/
def stripIndex {I O H P : Type} : (I × (H ⊕ P)) ⊕ (O × H) → (I ⊕ O) × (H ⊕ P)
  | .inl (i, x) => (.inl i, x)
  | .inr (o, h) => (.inr o, .inl h)

namespace Law

open scoped Classical in
/-- Translation invariance for scores, and strip lower bound on total
volume of restricted product (second factor square and tiled). -/
structure Good (L : Law Site C) : Prop where
  transl {X : Type} [Finite X] {V : View Site X} {s : X → ℝ}
      (hV : V.Separates) (hs : V.Score s) (T : X → K) (e : Site) :
    L.score (V.map (· + e)) s T = L.score V s T
  strip {I O H P : Type} [Finite I] [Finite O] [Finite H] [Finite P]
      {g : Gen K (I ⊕ O)} {h : Gen K (H ⊕ P)} {s : Finset Plane}
      (hg : g.Full) (hh : h.Full) (ig : g.In s) (ih : h.In s)
      (card : Nat.card h.X = Nat.card (H ⊕ P)) {k : ℕ} (tile : h.Tiled k) (r : ℝ) :
    Nat.card (H ⊕ P) * L.total r (g.rows Sum.inl) + Nat.card I * L.total r h +
      Nat.card H * (L.total r g - L.total r (g.rows Sum.inl)) +
      Nat.card O * L.total r (h.rows Sum.inl) -
      (1000 * C.unit r s * Real.log (k + 2)) * Nat.card (I ⊕ O) * Nat.card (H ⊕ P) ≤
    L.total r ((g.prod h).rows stripIndex)

end Law

end OAI.NumberTheory.HeckeWeil.T
