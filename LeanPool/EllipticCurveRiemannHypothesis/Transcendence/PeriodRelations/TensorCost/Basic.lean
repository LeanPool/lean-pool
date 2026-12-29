/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Flat.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat

open Filter

/-! ### Rules of the price -/

open scoped Classical in
def det (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

open scoped Classical in
/-- A directed side of a convex polygon: nontrivial maximal edge, polygon
on the left. A segment as polygon gives both directions. -/
def Side (K : Set Plane) (a b : Plane) : Prop :=
  a ≠ b ∧ a ∈ K ∧ b ∈ K ∧ ∀ x ∈ K,
    0 ≤ det (b - a) (x - a) ∧ (det (b - a) (x - a) = 0 → x ∈ segment ℝ a b)

open scoped Classical in
def halfPerimeter (K : Set Plane) : ℝ :=
  (∑ᶠ e : {e : Plane × Plane // Side K e.1 e.2}, dist e.val.1 e.val.2) / 2

open scoped Classical in
def Δ (S : Finset Plane) : ℝ :=
  halfPerimeter (convexHull ℝ (S : Set Plane))

open scoped Classical in
/-- Leg layout for an agreement tensor. -/
abbrev broadcast (S : Finset Plane) (A : Type) :=
  Layout.shared (fun x : S => (x : Plane)) A

open scoped Classical in
def readable {X A : Type} (L : Layout Plane X) (t : X → ℂ) (f : X → A)
    (S : Finset Plane) : Prop :=
  ∀ s ∈ S, ∀ x y, t x ≠ 0 → t y ≠ 0 → L.rel s x y → f x = f y

open scoped Classical in
def extended {X A : Type} (t : X → ℂ) (f : X → A) (S : Finset Plane) :
    X × (S → A) → ℂ :=
  fun (x, y) => if y = (fun _ => f x) then t x else 0

open scoped Classical in
/-- In real-bound form. `FTP L t c` reads “the price of t placed
according to L is ≤ c”. -/
structure Rules : Prop where
  sides_finite (S : Finset Plane) :
    Set.Finite {e : Plane × Plane | Side (convexHull ℝ (S : Set Plane)) e.1 e.2}
  delta_eq_width (S : Finset Plane) : Δ S = width S

  -- Local rules
  zero {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (c : ℝ) :
    FTP L 0 c
  price {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ) :
    t ≠ 0 → ∃ p : ℝ, 0 ≤ p ∧ ∀ c, (FTP L t c ↔ p ≤ c)
  single {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp.Subsingleton) (t : X → ℂ) : FTP L t 0
  reindex {X X' : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (t : X → ℂ) (e : X' ≃ X) (c : ℝ) :
    FTP (L.comap e) (t ∘ e) c ↔ FTP L t c
  res {X X' : Type} [Finite X] [Finite X'] [Nonempty X] [Nonempty X']
    {L : Layout Plane X} {L' : Layout Plane X'} {t : X → ℂ} {t' : X' → ℂ} {c : ℝ} :
    L.Res t L' t' → FTP L t c → FTP L' t' c
  product {X X' : Type} [Finite X] [Finite X'] [Nonempty X] [Nonempty X']
    {L : Layout Plane X} {L' : Layout Plane X'} {t : X → ℂ} {t' : X' → ℂ} {c c' : ℝ} :
    FTP L t c → FTP L' t' c' → FTP (L.prod L') (tmul t t') (c + c')

  -- Sums
  sum {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    {S : Finset Plane} (hS : L.supp ⊆ S) {I : Type} [Fintype I] [Nonempty I]
    (t : I → X → ℂ) (c : I → ℝ) (b : ℝ)
    (ht : ∀ i, FTP L (t i) (c i)) (hb : ∀ i, c i ≤ b) :
    FTP L (∑ i, t i) (b + Δ S * bits I) ∧
    (0 < Δ S →
      let p := Δ S * Real.logb 2 (∑ i, (2 : ℝ) ^ (c i / Δ S))
      FTP L (∑ i, t i) p ∧ p ≤ b + Δ S * bits I)

  -- Cloning
  agreement (S : Finset Plane) (A : Type) [Finite A] [Nonempty A] (c : ℝ) :
    FTP (broadcast S A) (shared S A ℂ) c ↔ Δ S * bits A ≤ c
  payback {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (t : X → ℂ) (S : Finset Plane) (A : Type) [Finite A] [Nonempty A] (c : ℝ) :
    FTP (L.prod (broadcast S A)) (tmul t (shared S A ℂ)) (c + Δ S * bits A) ↔ FTP L t c
  move {X A : Type} [Finite X] [Finite A] [Nonempty X] [Nonempty A]
    (L : Layout Plane X) (a b : Plane) (t : X × A → ℂ) (c : ℝ) :
    FTP (L.prod (Layout.atom a A)) t c →
    FTP (L.prod (Layout.atom b A)) t (c + dist a b * bits A)

  -- Copying
  copy {X A : Type} [Finite X] [Finite A] [Nonempty X] [Nonempty A]
    {L : Layout Plane X} {t : X → ℂ} {f : X → A} {S : Finset Plane} {c : ℝ}
    (ht : FTP L t c) (hS : S.Nonempty) (hr : readable L t f S)
    (h : ℕ) (hh : (f '' Function.support t).ncard ≤ h) (S' : Finset Plane) :
    FTP (L.prod (broadcast S' A)) (extended t f S')
      (c + (Δ (S ∪ S') - Δ S) * Real.logb 2 h)

  -- Limits
  closed {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (c : ℝ) :
    IsClosed {t : X → ℂ | FTP L t c}

/-! ### The test -/

open scoped Classical in
def plus : Plane := !₂[1/2, 0]
open scoped Classical in
def minus : Plane := !₂[-1/2, 0]
open scoped Classical in
def u (η : ℝ) : Plane := !₂[0, η]
open scoped Classical in
def v (η : ℝ) : Plane := !₂[-1/2, 4 * η]
open scoped Classical in
def w (η : ℝ) : Plane := !₂[1/2, 4 * η]
open scoped Classical in
def triangle (η : ℝ) : Finset Plane := {u η, v η, w η}

open scoped Classical in
structure Test where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1
  Pass : Type
  [passGroup : AddCommGroup Pass]
  [passFinite : Fintype Pass]
  Sym : Type
  [symGroup : AddCommGroup Sym]
  [symFinite : Fintype Sym]

open scoped Classical in
attribute [instance] Test.passGroup Test.passFinite Test.symGroup Test.symFinite

namespace Test

variable (t : Test)

open scoped Classical in
/-- Pass symbols; then endpoint symbols; then the three inputs. -/
abbrev X := (t.Pass × t.Pass) × (t.Sym × t.Sym) × t.Sym × t.Sym × t.Sym

open scoped Classical in
def sites : Layout Plane t.X :=
  (Layout.wire plus minus _).prod
    ((Layout.wire plus minus _).prod (Layout.triple (u t.η) (v t.η) (w t.η) _))

open scoped Classical in
def Y : t.X → ℂ := fun ((j, k), (x, y), p, q, r) =>
  if j = k ∧ x = y ∧ x = p + q + r then 1 else 0

open scoped Classical in
def value : ℝ :=
  bits (t.Pass × t.Sym) +
    (Δ (triangle t.η) + (Real.sqrt (1/4 + t.η^2) - 1/2)) * bits t.Sym

end Test

/-! ### The barrier -/

open scoped Classical in
def fro {X : Type} [Fintype X] (f : X → ℂ) : ℝ :=
  Real.sqrt (∑ x, ‖f x‖ ^ 2)

open scoped Classical in
def K (L : ℝ) := (2 : ℝ) ^ (L ^ 2)

open scoped Classical in
def Q (L : ℝ) := ⌊Real.sqrt (K L)⌋₊

open scoped Classical in
def mass {I : Type} (F : MvPolynomial I ℤ) : ℝ :=
  ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|

open scoped Classical in
/-- Certification at price c. Bounds on total degrees, log coefficient
norms, log parameter magnitudes are respectively D, M, H. -/
def Certified {X : Type} (L : Layout Plane X) (x : X → ℂ) (c D M H : ℝ) : Prop :=
  ∃ (I : Type) (F : X → MvPolynomial I ℤ) (a : I → ℂ),
    (∀ i, ((F i).totalDegree : ℝ) ≤ D) ∧
    (∀ i, Real.logb 2 (1 + mass (F i)) ≤ M) ∧
    (∀ j, Real.logb 2 (max 1 ‖a j‖) ≤ H) ∧
    (∀ z : I → ℂ, FTP L (fun i => MvPolynomial.aeval z (F i)) c) ∧
    (∀ i, x i = MvPolynomial.aeval a (F i))

open scoped Classical in
/-- **thm:T (price barrier).** Even a certain inverse polynomial
tolerance on the relative error suffices. -/
structure Barrier : Prop where
  rules : Rules
  test (t : Test) (c : ℝ) : FTP t.sites t.Y c ↔ t.value ≤ c
  result (size degree logMass logMagnitude : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ b : ℕ, ∀ᶠ L : ℝ in atTop, ∀ t : Test,
      bits t.X ≤ size.eval L →
      ∀ (x G E : t.X → ℂ),
        (∀ i, t.Y i = (x i).re + G i + E i) →
        (∀ i, ∃ z : ℤ, G i = 2 ^ Q L * (z : ℂ)) →
        fro E / fro t.Y ≤ 1 / L ^ b →
        ∀ c : ℝ, Certified t.sites x c (degree.eval L) (logMass.eval L)
          (logMagnitude.eval (K L)) →
        t.value - C * L ^ 2 ≤ c

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost
