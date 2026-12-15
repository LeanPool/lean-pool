/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Explicit corollaries statement in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT
open scoped Pointwise

namespace LogRank

open Classical in
/-- Exponent for collecting at most h letters of the highest weight. -/
def level (i : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => f b
  | h + 1, b => 1 + (i + 2) * level i f h ((i + 1) * b + 1)

open Classical in
/-- The word-degree bound after `i` stages of the explicit collection recursion. -/
def degree : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, b => level (i + 1) (degree i) b b

open Classical in
/-- The covering ratio supplied by the explicit word-degree bound. -/
def ratio (c b : ℕ) := 64 ^ (4 * (degree c (b + 1) + 1))
open Classical in
/-- The upper-scale bound used at one stage of the explicit local argument. -/
def upper (u : ℕ) := 64 ^ (2 * u + 5)

open Classical in
/-- The covering budget after a prescribed number of enlargement stages. -/
def covers (c k : ℕ) : ℕ → ℕ
  | 0 => k ^ 7
  | d + 1 => (covers c k d) ^ 9 * ratio c (covers c k d)

open Classical in
/-- The accumulated cost of the recursive enlargement steps at input scale `m`. -/
def cost (c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, m => cost c d (4 * m) * (8 * upper (10 * m + c + 10))

open Classical in
/-- The depth of the explicit iteration at covering parameter `k`. -/
def depth (k : ℕ) := 2 * k + 1
open Classical in
/-- The precision parameter for the explicit chart construction. -/
def precision (k : ℕ) := 1000000000000 ^ (depth k + 1)
open Classical in
/-- The chart budget obtained from the explicit recursion and final covering ratio. -/
def chartParam (k : ℕ) :=
  ratio (k ^ explicitRankExponent) (covers (k ^ explicitRankExponent) k (k ^ explicitRankExponent))
open Classical in
/-- The test bound for constructing a chart with budget `p` and input parameter `k`. -/
def tests (k p : ℕ) := 100000000000 * p ^ 304 * precision k
open Classical in
/-- The search width for the explicit chart and collection parameters. -/
def width (k p c : ℕ) := (p ^ 35 * (p ^ 126 * tests k p)) * (c + 1)
open Classical in
/-- The factor controlling errors in the explicit construction at chart budget `p`. -/
def tolerance (p : ℕ) := 2 * p ^ 120
open Classical in
/-- The starting scale combining the width and tolerance bounds. -/
def start (k p c : ℕ) := (width k p c + 1) * (tolerance p * p + 1)
open Classical in
/-- The final scale used in the explicit construction. -/
def lastScale (k : ℕ) := upper (start k (chartParam k) (k ^ explicitRankExponent))
open Classical in
/-- The power of the original set needed to supply the explicit construction's window. -/
def windowPower (k : ℕ) :=
  4 * (cost (k ^ explicitRankExponent) (k ^ explicitRankExponent) (1000 * lastScale k) * (4 *
      lastScale k))

open Classical in
/-- The progression, its generators and its finite kernel lie in this power. -/
def power (k : ℕ) := windowPower k * 4
open Classical in
/-- The number of colours allowed by the power-cover bound. -/
def colours (k : ℕ) := k ^ power k
open Classical in
/-- The common denominator used in the explicit loss bounds. -/
def denominator (k : ℕ) :=
  2 ^ (128 * (depth k + 1)) * precision k * precision k * (colours k + 1)
open Classical in
/-- The number of scale halvings available in the explicit argument. -/
def halvings (k : ℕ) := denominator k * 10000000000 ^ depth k
open Classical in
/-- The explicit size bound used to obtain the finite-index conclusion. -/
def size (k : ℕ) := 2 ^ (k ^ explicitCoverExponent) * ((2 ^ (chartParam k ^
    explicitPackingExponent)) ^ (halvings k + 1))
open Classical in
/-- The explicit index bound obtained from the colour and size bounds. -/
def index (k : ℕ) := colours k * size k
open Classical in
/-- The power bound appearing in the explicit doubling corollary. -/
def doublingPower (k : ℕ) := (2 * k ^ 4) ^ 2 * index ((2 * k ^ 4) ^ 6)

end LogRank

open LogRank

open Classical in
/-- Global logarithmic class and number of generators, with arbitrary covering
centres in the cube. All the bounds are integers. -/
def LogRankSubgroup : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (U : Subgroup G) (I : Subgroup U) (_ : I.Normal),
        Finite I ∧ (I.map U.subtype : Set G) ⊆ (↑(A ^ power k) : Set G) ∧
        (∃ T : Finset G, T ⊆ A ^ power k ∧ Subgroup.closure (T : Set G) = U) ∧
        (∃ _ : Group.IsNilpotent (U ⧸ I),
          2 ^ Group.nilpotencyClass (U ⧸ I) ≤ ⌊K⌋₊^2) ∧
        (∃ T : Finset (U ⧸ I), 2 ^ T.card ≤ ⌊K⌋₊^2 ∧
          Subgroup.closure (T : Set (U ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := U))).card ≤ index k

namespace LogRank

open Classical in
/-- The integral covering parameter obtained from a real growth exponent. -/
def growthParam (d : ℝ) := 25^⌈d⌉₊
open Classical in
/-- The least permitted radius threshold in the explicit growth corollary. -/
def radius (d : ℝ) :=
  let p := growthParam d
  max 16 ((5 * index p * (2 * power p)) ^ 2)

open Classical in
/-- Both the subgroup and its finite kernel are normal in the ambient group. -/
def Structure (G : Type) [Group G] (M D : ℕ) (T : Set G) : Prop :=
  ∃ (V : Subgroup G) (_ : V.Normal) (N : Subgroup V) (_ : N.Normal),
    V.FiniteIndex ∧ V.index ≤ M.factorial ∧
    Finite N ∧ (N.map V.subtype).Normal ∧ (N.map V.subtype : Set G) ⊆ T ∧
    ∃ _ : Group.IsNilpotent (V ⧸ N), 2 ^ Group.nilpotencyClass (V ⧸ N) ≤ D

end LogRank

open Classical in
/-- The explicit structural conclusion for a finite set with a prescribed doubling bound. -/
def ExplicitDoubling : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k := max 2 ⌈K⌉₊
    let M := doublingPower k
    ∀ (G : Type) [Group G] [DecidableEq G] (A S : Finset G),
      A.Nonempty → ((A * A).card : ℝ) ≤ K * A.card →
      (1 : G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → S ^ M ⊆ A →
      Structure (Subgroup.closure (S : Set G)) M ((2 * k ^ 4) ^ 12) Set.univ

open Classical in
/-- The structural conclusion from a one-scale relative polynomial growth bound. -/
def ExplicitGrowth : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ r : ℕ, radius d ≤ r → ((S ^ r).card : ℝ) ≤ (r : ℝ) ^ d * S.card →
    Structure G (index (growthParam d)) (2^⌊30 * d⌋₊) (↑(S ^ r))

open Classical in
/-- The finite-index nilpotency conclusion from a one-scale absolute polynomial growth bound. -/
def ExplicitAbsoluteGrowth : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ r : ℕ, radius d ≤ r → ((S ^ r).card : ℝ) ≤ (r : ℝ) ^ d →
    ∃ (H : Subgroup G) (_ : Group.IsNilpotent H), H.FiniteIndex ∧
      H.index ≤ (index (growthParam d)).factorial * (⌊(r : ℝ) ^ d⌋₊).factorial ∧
      Group.nilpotencyClass H ≤ ⌊30 * d⌋₊ + 1

open Classical in
/-- The explicit Margulis lemma for isometric actions with bounded covering numbers. -/
def ExplicitMargulis : Prop :=
  ∀ (X : Type) [MetricSpace X] (G : Type) [Group G] [MulAction G X],
    (∀ g : G, Isometry (fun y : X => g • y)) →
    ∀ K : ℕ, 1 ≤ K →
      (∀ y : X, ∃ F : Finset X, F.card ≤ K ∧
        Metric.ball y 4 ⊆ ⋃ z ∈ F, Metric.ball z 1) →
      ∀ x : X, (∀ t : ℝ, 0 < t → {g : G | dist (g • x) x < t}.Finite) →
        let k := max 2 K
        let M := doublingPower k
        Structure (Subgroup.closure {g : G | dist (g • x) x < 2 / (M : ℝ)})
          M ((2 * k ^ 4) ^ 12) Set.univ

end BGT
