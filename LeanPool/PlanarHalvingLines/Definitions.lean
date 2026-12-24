/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat

/-! # Definitions for halving lines, k-sets and rotating sweeps -/

@[expose] public section

namespace Halving

open Finset

/-- A point in the real plane, with coordinates in the order used in the determinant. -/
abbrev Pt := ℝ × ℝ

/-- The signed area determinant of the ordered points, twice the oriented triangle area. -/
def orient (p q r : Pt) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Any three distinct points of the finite configuration have nonzero area determinant. -/
def NoThreeCollinear (S : Finset Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0

/-- The line determined by the distinct points leaves equally many points on each open side. -/
def IsHalving (S : Finset Pt) (p q : Pt) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    2 * (S.filter fun r => 0 < orient p q r).card + 2 = S.card ∧
    2 * (S.filter fun r => orient p q r < 0).card + 2 = S.card

open Classical in
/-- The unordered endpoint pairs defining halving lines of the configuration. -/
noncomputable def halvingLines (S : Finset Pt) : Finset (Finset Pt) :=
  (S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsHalving S p q

/-- The supremum of the halving-line counts for general-position configurations of size `n`. -/
noncomputable def h (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset Pt, S.card = n ∧ NoThreeCollinear S ∧ (halvingLines S).card = k}

/-- A subset of size `k` strictly separated from its complement by an affine line. -/
def IsKSet (S : Finset Pt) (k : ℕ) (T : Finset Pt) : Prop :=
  T ⊆ S ∧ T.card = k ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    (∀ p ∈ T, a * p.1 + b * p.2 < c) ∧ ∀ p ∈ S, p ∉ T → c < a * p.1 + b * p.2

open Classical in
/-- All size-`k` subsets of the configuration that are strictly separable by a line. -/
noncomputable def kSets (S : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (S.powersetCard k).filter fun T => IsKSet S k T

noncomputable section

/-- A planar configuration with distinct horizontal coordinates, indexed by its points. -/
structure Sweep (ι : Type*) where
  /-- Horizontal coordinate of each labelled point. -/
  x : ι → ℝ
  /-- Vertical coordinate of each labelled point. -/
  y : ι → ℝ
  /-- Distinct labels have distinct horizontal coordinates. -/
  hx : Function.Injective x

namespace Sweep

variable {ι : Type*} [Fintype ι] (C : Sweep ι)

/-- The signed sweep coordinate of the point at slope `s`. -/
def val (i : ι) (s : ℝ) : ℝ := s * C.x i - C.y i

/-- The slope at which all sweep coordinates are distinct. -/
def Generic (s : ℝ) : Prop := Function.Injective fun i => C.val i s

open Classical in
/-- The `k` points with highest sweep coordinate at a generic slope. -/
def marked (k : ℕ) (s : ℝ) : Finset ι :=
  univ.filter fun i => (univ.filter fun j => C.val i s < C.val j s).card < k

/-- The point is marked at one generic slope and unmarked at another in the interval. -/
def ActiveOn (k : ℕ) (I : Set ℝ) (i : ι) : Prop :=
  ∃ s t, s ∈ I ∧ t ∈ I ∧ C.Generic s ∧ C.Generic t ∧
    i ∈ C.marked k s ∧ i ∉ C.marked k t

open Classical in
/-- The fraction of points whose mark varies across generic slopes in the interval. -/
def activityOn (k : ℕ) (I : Set ℝ) : ℝ :=
  ((univ.filter (C.ActiveOn k I)).card : ℝ) / Fintype.card ι

end Sweep

end

end Halving
