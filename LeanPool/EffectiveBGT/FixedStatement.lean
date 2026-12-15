/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.ExplicitCorollariesStatement
public import LeanPool.EffectiveBGT.TotalGroup

/-! # Fixed statement in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Fixed
open scoped Pointwise
open LogRank

open Classical in
/-- The bound on the number of symbols in the collection argument. -/
def alphabet (c b : ℕ) := (2 * b + 2) ^ (c + 1)
open Classical in
/-- The factor controlling word degrees in one collection step. -/
def degreeFactor (c b : ℕ) := (2 * b + 2) * (c + 1) + (1 + (1 + 2 * c + (3 + 2 * c) * c)) + 2
open Classical in
/-- The initial exponent for the collection bound. -/
def base (c b : ℕ) := (alphabet c b + 1) * (degreeFactor c b) ^ c + b + 1
open Classical in
/-- The collection exponent after `d` iterations. -/
def exponent (c b d : ℕ) := 12 ^ d * base c b
open Classical in
/-- The accumulated cost of the collection procedure at the specified depth and scale. -/
def price (c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, m => price c d (4 * m) * (16 * (10 * m + c + 10) ^ 2)

open Classical in
/-- The parameter used in the quantitative chart at doubling constant `k`. -/
def param (k : ℕ) :=
  64 ^ (2 * exponent (k ^ explicitRankExponent) (k ^ 7) (k ^ explicitRankExponent))
open Classical in
/-- The chart scale fixed by the starting width and tolerance. -/
def scale (k : ℕ) := 2 * (start k (param k) (k ^ explicitRankExponent)) ^ 2
open Classical in
/-- The maximum word length used by the fixed-scale construction. -/
def length (k : ℕ) := 4 * (price (k ^ explicitRankExponent) (k ^ explicitRankExponent) (1000 *
    scale k) * (4 * scale k)) * 4
open Classical in
/-- The number of steps available for losses in the fixed-scale argument. -/
def steps (k : ℕ) := 300 * (depth k + 1) + k * length k + 1
open Classical in
/-- The cardinality loss in passing to the fixed-scale structure. -/
def loss (k : ℕ) :=
  2 ^ (k ^ explicitCoverExponent) * (2 ^ ((param k) ^ explicitPackingExponent)) ^ (steps k + 1)
open Classical in
/-- The combined cover count from the word length and cardinality loss. -/
def count (k : ℕ) := k ^ length k * loss k
open Classical in
/-- The power threshold used in the fixed-scale doubling statement. -/
def threshold (k : ℕ) := (2 * k ^ 4) ^ 2 * count ((2 * k ^ 4) ^ 6)
open Classical in
/-- The radius threshold for the fixed-scale polynomial growth theorem. -/
def minimumRadius (d : ℝ) :=
  let p := growthParam d
  max 16 ((5 * count p * (2 * length p)) ^ 2)

open Classical in
/-- The structure theorem giving a progression with logarithmic rank after passing to a quotient.
-/
def LogRankProgression : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (P : Finset G) (r : ℕ), P.Nonempty ∧ P ⊆ A ^ length k ∧
        A.card ≤ loss k * P.card ∧ 2 ^ r ≤ ⌊K⌋₊^2 ∧
        CosetNormal (Global.total G) P r r ((4 : ℝ) ^ r)

open Classical in
/-- The logarithmic-rank bound on subgroups of the torsion-free quotient in the conclusion. -/
def LogRankSubgroup : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (U : Subgroup G) (I : Subgroup U) (_ : I.Normal),
        Finite I ∧ (I.map U.subtype : Set G) ⊆ (↑(A ^ length k) : Set G) ∧
        (∃ T : Finset G, T ⊆ A ^ length k ∧ Subgroup.closure (T : Set G) = U) ∧
        (∃ _ : Group.IsNilpotent (U ⧸ I),
          2 ^ Group.nilpotencyClass (U ⧸ I) ≤ ⌊K⌋₊^2) ∧
        (∃ T : Finset (U ⧸ I), 2 ^ T.card ≤ ⌊K⌋₊^2 ∧
          Subgroup.closure (T : Set (U ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := U))).card ≤ count k

open Classical in
/-- The fixed-scale structure conclusion from a quantitative doubling bound. -/
def ExplicitDoubling : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k := max 2 ⌈K⌉₊
    let M := threshold k
    ∀ (G : Type) [Group G] [DecidableEq G] (A S : Finset G),
      A.Nonempty → ((A * A).card : ℝ) ≤ K * A.card →
      (1 : G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → S ^ M ⊆ A →
      Structure (Subgroup.closure (S : Set G)) M ((2 * k ^ 4) ^ 12) Set.univ

open Classical in
/-- The fixed-scale structure conclusion from a one-scale relative growth bound. -/
def ExplicitGrowth : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ r : ℕ, minimumRadius d ≤ r → ((S ^ r).card : ℝ) ≤ (r : ℝ) ^ d * S.card →
    Structure G (count (growthParam d)) (2^⌊30 * d⌋₊) (↑(S ^ r))

open Classical in
/-- The fixed-scale finite-index conclusion from a one-scale absolute growth bound. -/
def ExplicitAbsoluteGrowth : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ r : ℕ, minimumRadius d ≤ r → ((S ^ r).card : ℝ) ≤ (r : ℝ) ^ d →
    ∃ (H : Subgroup G) (_ : Group.IsNilpotent H), H.FiniteIndex ∧
      H.index ≤ (count (growthParam d)).factorial * (⌊(r : ℝ) ^ d⌋₊).factorial ∧
      Group.nilpotencyClass H ≤ ⌊30 * d⌋₊ + 1

open Classical in
/-- The fixed-scale Margulis statement for isometric actions. -/
def ExplicitMargulis : Prop :=
  ∀ (X : Type) [MetricSpace X] (G : Type) [Group G] [MulAction G X],
    (∀ g : G, Isometry (fun y : X => g • y)) →
    ∀ K : ℕ, 1 ≤ K →
      (∀ y : X, ∃ F : Finset X, F.card ≤ K ∧
        Metric.ball y 4 ⊆ ⋃ z ∈ F, Metric.ball z 1) →
      ∀ x : X, (∀ t : ℝ, 0 < t → {g : G | dist (g • x) x < t}.Finite) →
        let k := max 2 K
        let M := threshold k
        Structure (Subgroup.closure {g : G | dist (g • x) x < 2 / (M : ℝ)})
          M ((2 * k ^ 4) ^ 12) Set.univ

end BGT.Fixed
