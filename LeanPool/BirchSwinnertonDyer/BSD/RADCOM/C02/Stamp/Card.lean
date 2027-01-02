/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Layout
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Compare

/-!
# Cards and their contractions

Contraction after translating a generator, quotes in a context, and the order by average cost.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.HeckeWeil.T.Gen

variable {K : Type} [Field K] {R A : Type}

open scoped Classical in
/-- Contraction, after translating left generator. Separation is `J`. -/
def contract (dir : Plane) (J : ℝ) [Fintype R] (x : Gen K R) (y : Gen K (R × A)) :
    Gen K A :=
  { ((x.move (· - J • dir)).prod y) with
    mat := Matrix.of fun a p => ∑ r, x.mat r p.1 * y.mat (r, a) p.2 }

open scoped Classical in
/-- Quote in a pairing with an arbitrary context. -/
def pin {C : Tariff K} (P : Price Site C) (z g : Gen K A) : WithBot ℝ :=
  P.score ((z.view.prod g.view).map (cloud 1)) (fun p => z.s p.1 + g.s p.2)
    (fun p => ∑ᶠ a, z.mat a p.1 * g.mat a p.2)

open scoped Classical in
/-- `g` is no more expensive than the average cost of `h` and `k`, plus `cost/2`,
in every context. The formulation with two copies allows cutting powers
one at a time; a single inequality implies the cone inequality. -/
def Mid (C : Tariff K) (g h k : Gen K A) (cost : ℝ) : Prop :=
  ∀ (P : Price Site C) (z : Gen K A),
    pin P z g + pin P z g ≤ pin P z h + pin P z k + ↑cost

open scoped Classical in
/-- `g` is no more expensive than `h` plus the cost, in every context. -/
def Cheaper (C : Tariff K) (g h : Gen K A) (cost : ℝ) : Prop :=
  ∀ (P : Price Site C) (z : Gen K A), pin P z g ≤ pin P z h + ↑cost

open scoped Classical in
/-- All ordinary sites at zero. -/
def Centered (g : Gen K R) : Prop := g.In ∅

open scoped Classical in
/-- A matrix sending `g` to `h` whose entries have cost bounded by `b` minus the score difference.
-/
structure PushMatrix (C : Tariff K) (g h : Gen K R) (b : ℝ)
    (M : Matrix h.X g.X K) : Prop where
  cost (y x) : C.scalar (M y x) ≤ ↑(b - h.s y + g.s x)
  acts (r y) : ∑ᶠ x, M y x * g.mat r x = h.mat r y

open scoped Classical in
/-- Both centered, and `g` can be converted to `h`. -/
structure Pushes (C : Tariff K) (g h : Gen K R) (b : ℝ) : Prop where
  left : g.Centered
  right : h.Centered
  exists_matrix : ∃ M, PushMatrix C g h b M

open scoped Classical in
/-- Each of `g` and `h` pushes to the other within cost `b`. -/
structure Close (C : Tariff K) (g h : Gen K R) (b : ℝ) : Prop where
  fwd : Pushes C g h b
  rev : Pushes C h g b

open scoped Classical in
/-- Column price is counted on `sites`; all columns of the two summands are
disjoint on *every* such site. Can equivalently compare the supports in the
dense tensors. -/
structure Split (g : Gen K R) (sites : Finset Plane)
    (A B : Matrix R g.X K) : Prop where
  supp : g.supp ⊆ sites
  disjoint (p) (hp : p ∈ sites) (u v x y) :
    A u x ≠ 0 → B v y ≠ 0 → ¬ g.view.rel p x y
  total : g.mat = A + B

end OAI.NumberTheory.HeckeWeil.T.Gen

namespace OAI.NumberTheory.BSD.RADCOM

open scoped Classical in
/-- Concatenate the layouts in a list from left to right. Empty terminator. -/
def Layout.fold {τ : Type*} {E : Type*} (L : E → Layout τ) : List E → Layout τ
  | [] => empty
  | e :: l => L e ++ₗ Layout.fold L l

namespace Stamp

open scoped Classical in
/-- Parameters for marking. `dir` points from left to right. -/
structure Decor (τ : Type) where
  /-- The finite nonempty alphabet of each type. -/
  alpha : τ → Type
  [finite : ∀ t, Fintype (alpha t)]
  [nonempty : ∀ t, Nonempty (alpha t)]
  /-- The point of the plane assigned to each type. -/
  site : τ → Plane
  /-- The unit direction vector, pointing from left to right. -/
  dir : Plane
  unit : ‖dir‖ = 1

open scoped Classical in
attribute [instance] Decor.finite Decor.nonempty

variable {τ : Type} {L M : Layout τ} {K : Type}

open scoped Classical in
/-- The letters of the layout `L` over the decoration's alphabet. -/
abbrev Decor.Let (D : Decor τ) (L : Layout τ) := L.Letters D.alpha

open scoped Classical in
/-- `Gen` whose row index consists of layout letters. -/
abbrev Card (K : Type) (D : Decor τ) (L : Layout τ) :=
  Gen K (D.Let L)

namespace Decor

variable (D : Decor τ)

open scoped Classical in
/-- Place layout letters. -/
def view (L : Layout τ) : View Plane (D.Let L) :=
  View.pi fun i => View.atom (D.site (L.tag i)) _

open scoped Classical in
/-- The plane point `-(a • D.dir)`. -/
def spot (a : ℝ) : Plane := -(a • D.dir)

open scoped Classical in
/-- Permutation sends letter `x` to letter `e.relabel x`. -/
def rename (e : Hom L M) (g : Card K D L) : Card K D M :=
  g.rows (e.relabel D.alpha).symm

variable [Field K]

open scoped Classical in
/-- Unmodified quote: interpret layout legs as ordinary. -/
def quote {C : Tariff K} (P : Price Site C) (g : Card K D L) : WithBot ℝ :=
  P.score (((D.view L).prod g.view).map (cloud 1)) (g.s ∘ Prod.snd) g.tensor

open scoped Classical in
/-- The product of two cards reindexed to the concatenated layout. -/
def prod (g : Card K D L) (h : Card K D M) : Card K D (L ++ₗ M) :=
  (g.prod h).rows (pack L M D.alpha).symm

open scoped Classical in
/-- Identity for layout `L` (layout letters exposed at zero). -/
def idCard (K : Type) [Field K] (L : Layout τ) : Card K D L :=
  Gen.wire K _ 0

open scoped Classical in
/-- Tensor product over a list of layouts. -/
def prodList {E : Type*} (leg : E → Layout τ) (g : ∀ e, Card K D (leg e)) :
    (l : List E) → Card K D (Layout.fold leg l)
  | [] => D.idCard K empty
  | e :: l => D.prod (g e) (prodList leg g l)

open scoped Classical in
/-- Sum over within-type permutations, recording the permutation at each mark. -/
def mark (a : ℝ) (g : Card K D L) : Card K D L :=
  let X := Hom L L
  { g.prod ((Gen.wire K X 0).prod (Gen.wire K X (D.spot a))) with
    mat := Matrix.of fun u p =>
      if p.2.1 = p.2.2 then (D.rename p.2.1 g).mat u p.1 else 0 }

open scoped Classical in
/-- Rental for permutation marks. -/
def _root_.OAI.NumberTheory.BSD.RADCOM.Stamp.rent (a : ℝ) (L : Layout τ) : ℝ :=
  a * Real.log (Nat.card (Hom L L))

end Decor

/-! ## World-indexed cards -/

open scoped Classical in
/-- Nonarchimedean tariffs, with rational scalars asymptotically free.
Asymptotic upper cost zero on all rationals implies asymptotic lower cost
zero on nonzero rationals by applying to the inverses. -/
structure Setup (K : Type) [Field K] [CharZero K] (I : Type 1) where
  /-- The ultrafilter on the indices. -/
  u : Ultrafilter I
  /-- The non-archimedean tariff at each index. -/
  C : I → Tariff K
  na : ∀ i, ¬ (C i).arch
  rat (q : ℚ) (ε : ℝ) (h : 0 < ε) : ∀ᶠ i in u, (C i).scalar q ≤ ↑ε

variable [Field K] {I : Type 1} {R : I → Type}

open scoped Classical in
/-- Sites stay bounded. -/
def Caged (u : Ultrafilter I) (g : ∀ i, Gen K (R i)) : Prop :=
  ∃ B, ∀ᶠ i in u, ∀ p ∈ (g i).supp, ‖p‖ ≤ B

open scoped Classical in
/-- Nonzero. -/
def Live (u : Ultrafilter I) (g : ∀ i, Gen K (R i)) : Prop :=
  ∀ᶠ i in u, (g i).mat ≠ 0

variable [CharZero K]

open scoped Classical in
/-- For every `c > b`, the generators `g i` and `h i` are eventually `c`-close. -/
def SeqClose (S : Setup K I) (g h : ∀ i, Gen K (R i)) (b : ℝ) : Prop :=
  ∀ c : ℝ, b < c → ∀ᶠ i in S.u, Gen.Close (S.C i) (g i) (h i) c

open scoped Classical in
/-- A setup index together with a price on the sites for its tariff. -/
abbrev Setup.Pair (S : Setup K I) := Σ i, Price Site (S.C i)

open scoped Classical in
/-- A sample, i.e., a joint ultrafilter on (index, price). -/
structure Spec (S : Setup K I) where
  /-- The ultrafilter on pairs, projecting to the setup's ultrafilter. -/
  u : Ultrafilter S.Pair
  map : u.map Sigma.fst = S.u

end Stamp
end OAI.NumberTheory.BSD.RADCOM
