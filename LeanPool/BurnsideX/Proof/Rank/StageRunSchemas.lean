/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Primitive
public import LeanPool.BurnsideX.Proof.Semicanonical.OrdinaryScanBand
public import LeanPool.BurnsideX.Proof.Semicanonical.MeasureTableData
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Fin.Rev

/-! # Finite families of turns in a ranked presentation -/

@[expose] public section
namespace BurnsideX.Proof.StageRaw

open ART -- Pinned upstream proof declarations
open scoped symmDiff

/-- Exactly the preceding-stage data and current relators used by a winner run.
This implementation record contains no assumptions or theorem fields. -/
class Input (n r : ℕ) where
  /-- The canonical representatives from the preceding stage. -/
  canonical : (m : ℕ) → Set (FreeGroup (Fin m))
  /-- The normal-form map used to reduce words at the preceding stage. -/
  normal : (m : ℕ) → FreeGroup (Fin m) → FreeGroup (Fin m)
  /-- The relators introduced at the rank of the run. -/
  relators : (m : ℕ) → Set (FreeGroup (Fin m))
  /-- The relators accumulated before the rank of the run. -/
  oldRelators : (m : ℕ) → Set (FreeGroup (Fin m))
  /-- The binary sequence used by the certification thresholds. -/
  sequence : ℕ → Bool

-- The dictionary holds data only; its accessors are transparent aliases.
attribute [reducible] Input.canonical Input.normal Input.relators Input.oldRelators Input.sequence

/-- The word has no factor consisting of this many copies of an absent primitive period. -/
@[reducible] def free {m : ℕ} (n : ℕ) (R : Set (FreeGroup (Fin m))) (exponent : ℕ)
    (x : FreeGroup (Fin m)) : Prop :=
  ∀ a : FreeGroup (Fin m), IsPrimitive a → a ^ n ∉ R →
    ¬(List.replicate exponent a.toWord).flatten <:+: x.toWord

/-- Three free correcting words whose product satisfies the rank relation. -/
@[reducible] def triangle {m : ℕ} (n : ℕ) (R : Set (FreeGroup (Fin m)))
    (d₁ d₂ d₃ : FreeGroup (Fin m)) : Prop :=
  free n R 15 d₁ ∧ free n R 15 d₂ ∧ free n R 15 d₃ ∧
    d₁ * d₂ * d₃⁻¹ ∈ Subgroup.normalClosure R

/-- A periodic occurrence maximal among all periodic occurrences containing it. -/
@[reducible] def maximal (m n r : ℕ) (ctx : Input n r) (A : FreeGroup (Fin m))
    (L u R : List (Fin m × Bool)) : Prop :=
  0 < r ∧ A.toWord = L ++ u ++ R ∧
    (∃ a : FreeGroup (Fin m), ∃ K : ℕ, a ^ n ∈ ctx.relators m ∧
      u <+: (List.replicate K a.toWord).flatten) ∧
    ∀ L' u' R' : List (Fin m × Bool), A.toWord = L' ++ u' ++ R' →
      (∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ ctx.relators m ∧
        u' <+: (List.replicate K b.toWord).flatten) →
      L'.length ≤ L.length → L.length + u.length ≤ L'.length + u'.length → u'.length ≤ u.length

/-- Apply the inverse relator at a maximal occurrence and normalize the result. -/
@[reducible] def turn (m n r : ℕ) (ctx : Input n r) (A B : FreeGroup (Fin m)) : Prop :=
  A ∈ ctx.canonical m ∧
    ∃ L u R : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
      maximal m n r ctx A L u R ∧ a ^ n ∈ ctx.relators m ∧
      u <+: (List.replicate K a.toWord).flatten ∧
      B = ctx.normal m (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)

/-- The two occurrences are separated by a gap containing fifteen copies of a relator period. -/
@[reducible] def isolated (m n r : ℕ) (ctx : Input n r) (A : FreeGroup (Fin m))
    (x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) : Prop :=
  maximal m n r ctx A x.1 x.2.1 x.2.2 ∧ maximal m n r ctx A y.1 y.2.1 y.2.2 ∧
    ∃ M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m), d ^ n ∈ ctx.relators m ∧
      y.1 = x.1 ++ x.2.1 ++ M ∧ x.2.2 = M ++ y.2.1 ++ y.2.2 ∧
      (List.replicate 15 d.toWord).flatten <:+: M

end BurnsideX.Proof.StageRaw
namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations
open StageRaw
open scoped symmDiff

/-- Structure and transport laws for an ordered family of turns on a word. -/
structure RankTurnFamilyHypotheses {ι : Type*} [LinearOrder ι]
    (m n r : ℕ) [ctx : Input n r] (E : ι → ι → Prop) [DecidableRel E] (S : Finset ι)
    (lengths : ι → ℕ) (cores : ι → List (Fin m × Bool)) (coreRoots : ι → FreeGroup (Fin m))
    (A : FreeGroup (Fin m))
    (occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (roots : ι → FreeGroup (Fin m)) (leftCaps rightCaps : ι → List (Fin m × Bool)) : Prop where
  canonical : A ∈ ctx.canonical m
  symmetric : ∀ i j, E i j → E j i
  irrefl : ∀ i, ¬E i i
  adjacent : ∀ i ∈ S, ∀ j ∈ S, E i j → ∀ k ∈ S, i < k → k < j → False
  degree_bound : ∀ j ∈ S, (S.filter (E j)).card ≤ 2
  maximal : ∀ j ∈ S, maximal m n r ctx A (occ j).1 (occ j).2.1 (occ j).2.2
  relator : ∀ j ∈ S, roots j ^ n ∈ ctx.relators m
  fractional : ∀ j ∈ S, ∃ K : ℕ, (occ j).2.1 <+: (List.replicate K (roots j).toWord).flatten
  period_length : ∀ j ∈ S, (roots j).toWord.length = lengths j
  ordered : ∀ i ∈ S, ∀ j ∈ S, i < j → (occ i).1.length < (occ j).1.length
  separated : ∀ i ∈ S, ∀ j ∈ S, i < j → ¬E i j → isolated m n r ctx A (occ i) (occ j)
  lower : ∀ j ∈ S, (16 + 31 * (S.filter (E j)).card) * lengths j ≤ (occ j).2.1.length
  upper : ∀ j ∈ S, (occ j).2.1.length ≤ (n - (60 + 31 * (S.filter (E j)).card)) * lengths j
  core_relator : ∀ j ∈ S, coreRoots j ^ n ∈ ctx.relators m
  core_period_length : ∀ j ∈ S, (coreRoots j).toWord.length = lengths j
  core_fractional : ∀ j ∈ S, ∃ K : ℕ, cores j <+: (List.replicate K (coreRoots j).toWord).flatten
  core_long : ∀ j ∈ S, 16 * lengths j ≤ (cores j).length
  core_decomposition : ∀ j ∈ S, (occ j).2.1 = leftCaps j ++ cores j ++ rightCaps j
  reserve_left : ∀ i ∈ S, ∀ j ∈ S, E i j → i < j → 31 * lengths j ≤ (leftCaps j).length
  reserve_right : ∀ i ∈ S, ∀ j ∈ S, E i j → j < i → 31 * lengths j ≤ (rightCaps j).length
  /-- Irrelevant inactive entries are fixed, so they cannot create spurious
  differences between two proof paths ending with the same active family. -/
  inactive : ∀ j, j ∉ S → occ j = ([], [], []) ∧ roots j = 1 ∧ leftCaps j = [] ∧ rightCaps j = []

/-- The behavior of a family's left and right boundaries under an individual turn. -/
structure RankTurnFamilySideHypotheses {ι : Type*} [LinearOrder ι]
    (m n r : ℕ) [ctx : Input n r] (lengths : ι → ℕ) (words : Finset ι → FreeGroup (Fin m))
    (familyOcc : Finset ι → ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset ι → ι → FreeGroup (Fin m))
    (T : Finset ι) (i : ι)
    (occ : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (root : FreeGroup (Fin m)) : Prop where
  canonical : words T ∈ ctx.canonical m
  maximal : maximal m n r ctx (words T) occ.1 occ.2.1 occ.2.2
  relator : root ^ n ∈ ctx.relators m
  fractional : ∃ K : ℕ, occ.2.1 <+: (List.replicate K root.toWord).flatten
  period_length : root.toWord.length = lengths i
  lower : 16 * lengths i ≤ occ.2.1.length
  output : words (if i ∈ T then T.erase i else insert i T) = ctx.normal m
    (FreeGroup.mk occ.1 * (root ^ n)⁻¹ * FreeGroup.mk occ.2.1 * FreeGroup.mk occ.2.2)
  unprocessed : i ∉ T → occ = familyOcc T i ∧ root = familyRoots T i
  processed : i ∈ T →
    (n - 30) * lengths i < (familyOcc (T.erase i) i).2.1.length + occ.2.1.length ∧
    (familyOcc (T.erase i) i).2.1.length + occ.2.1.length < (n + 30) * lengths i

/-- The occurrence-wise comparison between a source word and the result of one turn. -/
structure RankTurnOccurrenceTransportHypotheses {ι : Type*} [LinearOrder ι]
    (m n r : ℕ) [ctx : Input n r] (E : ι → ι → Prop) (i j : ι) (d : ℕ) (B : FreeGroup (Fin m))
    (oldOcc : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (oldRoot : FreeGroup (Fin m)) (core oldLeft oldRight : List (Fin m × Bool))
    (newOcc : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (newRoot : FreeGroup (Fin m)) (newLeft newRight : List (Fin m × Bool)) : Prop where
  maximal : maximal m n r ctx B newOcc.1 newOcc.2.1 newOcc.2.2
  relator : newRoot ^ n ∈ ctx.relators m
  fractional : ∃ K : ℕ, newOcc.2.1 <+: (List.replicate K newRoot.toWord).flatten
  period_length : newRoot.toWord.length = d
  core_decomposition : newOcc.2.1 = newLeft ++ core ++ newRight
  before_context : j < i → newOcc.1 = oldOcc.1 ∧ newLeft = oldLeft
  after_context : i < j → newOcc.2.2 = oldOcc.2.2 ∧ newRight = oldRight
  noninteracting : ¬E i j → newOcc.2.1 = oldOcc.2.1 ∧ newRoot = oldRoot ∧ newLeft = oldLeft
      ∧ newRight = oldRight
  length_lower_change : oldOcc.2.1.length < newOcc.2.1.length + 31 * d
  length_upper_change : newOcc.2.1.length < oldOcc.2.1.length + 31 * d

/-- A triangle diagram describing how normalization replaces an occurrence by its complement. -/
structure RankComplementDiagramHypotheses (m n r : ℕ) [ctx : Input n r]
    (L V : List (Fin m × Bool)) (B p d₁ d₂ d₃ e root : FreeGroup (Fin m))
    (middle tail : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (d : ℕ) : Prop where
  triangle : triangle n (ctx.oldRelators m) d₁ d₂ d₃
  free_right : free n (ctx.oldRelators m) 15 e
  left : L = p.toWord ++ d₁.toWord
  raw : V = d₂.toWord ++ middle ++ e.toWord
  word : B.toWord = p.toWord ++ d₃.toWord ++ middle ++ tail
  maximal : maximal m n r ctx B observer.1 observer.2.1 observer.2.2
  relator : root ^ n ∈ ctx.relators m
  fractional : ∃ K : ℕ, observer.2.1 <+: (List.replicate K root.toWord).flatten
  period_length : root.toWord.length = d
  contains_start : observer.1.length ≤ p.toWord.length + d₃.toWord.length
  contains_end : p.toWord.length + d₃.toWord.length + middle.length ≤
    observer.1.length + observer.2.1.length

/-- A family of marked occurrences and word values for each set of processed labels. -/
structure RankCertificationFamilyHypotheses (m n r N : ℕ) [ctx : Input n r] (A : FreeGroup (Fin m))
    (E : Fin N → Fin N → Prop) [DecidableRel E] (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)) : Prop where
  source : words ∅ = A
  graph : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i
  ordered : StrictMono (fun i => (familyOcc ∅ i).1.length)
  complete : Set.range (familyOcc ∅) = {t | maximal m n r ctx A t.1 t.2.1 t.2.2 ∧
    ∃ a : FreeGroup (Fin m), a ^ n ∈ ctx.relators m ∧ ∃ K : ℕ,
      t.2.1 <+: (List.replicate K a.toWord).flatten ∧ 78 * a.toWord.length ≤ t.2.1.length}
  original_bounds : ∀ i,
    78 * lengths i ≤ (familyOcc ∅ i).2.1.length ∧
      (familyOcc ∅ i).2.1.length ≤ (n - 122) * lengths i
  stage : ∀ T, RankTurnFamilyHypotheses m n r E (Finset.univ \ T) lengths cores coreRoots
    (words T) (familyOcc T) (familyRoots T) (familyLeft T) (familyRight T)
  face : ∀ T, ∀ i ∈ Finset.univ \ T, turn m n r ctx (words T) (words (insert i T)) ∧
    words (insert i T) = ctx.normal m
      (FreeGroup.mk (familyOcc T i).1 * (familyRoots T i ^ n)⁻¹ *
        FreeGroup.mk (familyOcc T i).2.1 * FreeGroup.mk (familyOcc T i).2.2) ∧
    ∀ j ∈ (Finset.univ \ T).erase i,
      RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j) (words (insert i T))
        (familyOcc T j) (familyRoots T j) (cores j) (familyLeft T j) (familyRight T j)
        (familyOcc (insert i T) j) (familyRoots (insert i T) j)
        (familyLeft (insert i T) j) (familyRight (insert i T) j)
  sides : ∀ T i, RankTurnFamilySideHypotheses m n r lengths words familyOcc familyRoots
    T i (sideOcc T i) (sideRoots T i)

/-- The positive and complemented occurrences for each choice of processed labels. -/
structure RankCertificationSignedFamilyHypotheses (m n r N : ℕ) [ctx : Input n r]
    (E : Fin N → Fin N → Prop) (lengths : Fin N → ℕ)
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)) : Prop where
  side : ∀ T j, RankTurnFamilySideHypotheses m n r lengths words familyOcc familyRoots
    T j (signedOcc T j) (signedRoots T j)
  ordered : ∀ T, StrictMono (fun j => (signedOcc T j).1.length)
  core_relator : ∀ j b, sideCoreRoots j b ^ n ∈ ctx.relators m
  core_period_length : ∀ j b, (sideCoreRoots j b).toWord.length = lengths j
  core_fractional : ∀ j b, ∃ K : ℕ,
    sideCores j b <+: (List.replicate K (sideCoreRoots j b).toWord).flatten
  core_long : ∀ j b, 16 * lengths j ≤ (sideCores j b).length
  core_decomposition : ∀ T j, (signedOcc T j).2.1 = signedLeft T j ++
    sideCores j (if j ∈ T then true else false) ++ signedRight T j
  face : ∀ T i, i ∉ T → ∀ j, j ≠ i →
    RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j) (words (insert i T))
      (signedOcc T j) (signedRoots T j) (sideCores j (if j ∈ T then true else false))
      (signedLeft T j) (signedRight T j) (signedOcc (insert i T) j) (signedRoots (insert i T) j)
      (signedLeft (insert i T) j) (signedRight (insert i T) j)
  processed_diagram : ∀ T j, j ∈ T →
    ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n r (familyOcc (T.erase j) j).1
        ((familyRoots (T.erase j) j ^ n)⁻¹ * FreeGroup.mk (familyOcc (T.erase j) j).2.1).toWord
        (words T) p d₁ d₂ d₃ e (signedRoots T j) middle tail (signedOcc T j) (lengths j)

/-- A finite scan with an initial choice, local threshold rows and a stopping boundary. -/
structure RankCertificationScanWordHypotheses (m n r N : ℕ) [ctx : Input n r]
    (lengths : Fin N → ℕ) (words : Finset (Fin N) → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (a t : ℕ) (ha : a + 1 < N) (b₁ : Bool) (threshold : ℕ → ℚ)
    (g : ℕ → Bool) (mask : Finset (Fin N)) (W : FreeGroup (Fin m)) : Prop where
  end_pos : 1 ≤ t
  end_bound : a + t < N
  first : g (a + 1) = b₁
  before : ∀ p, p < a → g p = false
  after : ∀ p, a + t < p → g p = false
  mask_eq : mask = Finset.univ.filter (fun i : Fin N => g i.val = true)
  word_eq : W = words mask
  canonical : W ∈ ctx.canonical m
  ordered : StrictMono (fun i => (signedOcc mask i).1.length)
  toggle : ∀ i : Fin N,
    turn m n r ctx W (words (if i ∈ mask then mask.erase i else insert i mask)) ∧
    words (if i ∈ mask then mask.erase i else insert i mask) = ctx.normal m
      (FreeGroup.mk (signedOcc mask i).1 * (signedRoots mask i ^ n)⁻¹ *
        FreeGroup.mk (signedOcc mask i).2.1 * FreeGroup.mk (signedOcc mask i).2.2)
  initial :
    let i : Fin N := ⟨a, by omega⟩
    let j : Fin N := ⟨a + 1, ha⟩
    ((signedOcc mask j).2.1.length : ℚ) / (lengths j : ℚ) ≤
      ((signedOcc (if i ∈ mask then mask.erase i else insert i mask) j).2.1.length : ℚ) /
          (lengths j : ℚ) ∧
    (((signedOcc mask j).2.1.length : ℚ) / (lengths j : ℚ) =
      ((signedOcc (if i ∈ mask then mask.erase i else insert i mask) j).2.1.length : ℚ) /
          (lengths j : ℚ) →
      g a = false)
  rows : ∀ q (hq : 1 ≤ q) (hqt : q < t),
    let j : Fin N := ⟨a + q, by omega⟩
    let k : Fin N := ⟨a + q + 1, by omega⟩
    ((signedOcc mask j).2.1.length : ℚ) / (lengths j : ℚ) ≤ threshold q ∧
      threshold q < ((signedOcc (if k ∈ mask then mask.erase k else insert k mask) j).2.1.length :
          ℚ) /
        (lengths j : ℚ)
  terminal : ∀ hnext : a + t + 1 < N,
    let j : Fin N := ⟨a + t, end_bound⟩
    let k : Fin N := ⟨a + t + 1, hnext⟩
    (((signedOcc mask j).2.1.length : ℚ) / (lengths j : ℚ) ≤ threshold t ↔
      ((signedOcc (if k ∈ mask then mask.erase k else insert k mask) j).2.1.length : ℚ) /
        (lengths j : ℚ) ≤ threshold t)

/-- The admissible neighboring choices determined by the measure rows in a winner run. -/
structure RankWinnerCertifiedPolicyHypotheses (m n s N : ℕ) [ctx : Input n s]
    (sequence : ℕ → Bool) (lengths : Fin N → ℕ)
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop) : Prop where
  interaction : ∀ i j, interacts i j ↔ i ≠ j ∧
    ∃ T : Finset (Fin N), T ⊆ {i, j} ∧
      (((signedLeft T j).length ≠
          (signedLeft (if i ∈ T then T.erase i else insert i T) j).length ∨
        (signedRight T j).length ≠
          (signedRight (if i ∈ T then T.erase i else insert i T) j).length) ∨
      ((signedLeft T i).length ≠
          (signedLeft (if j ∈ T then T.erase j else insert j T) i).length ∨
        (signedRight T i).length ≠
          (signedRight (if j ∈ T then T.erase j else insert j T) i).length))
  right : ∀ j own, allowedRight j own ↔
    (∀ i, ¬j ⋖ i) ∨
    (own = false ∧ ∀ i, j ⋖ i → ¬interacts j i) ∨
    ∃ (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
      (hscan : RankCertificationScanWordHypotheses m n s N lengths words signedOcc signedRoots
        j.val t ha own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0)
        g mask W),
      (∀ i k : Fin N, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → interacts i k) ∧
      ((signedOcc mask ⟨j.val + t, hscan.end_bound⟩).2.1.length : ℚ) /
        (lengths ⟨j.val + t, hscan.end_bound⟩ : ℚ) ≤
          ((n / 2 : ℕ) : ℚ) + 46 + if sequence t then 31 else 0
  left : ∀ j own, allowedLeft j own ↔
    (∀ i, ¬i ⋖ j) ∨
    (own = false ∧ ∀ i, i ⋖ j → ¬interacts i j) ∨
    let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) ×
        List (Fin m × Bool) =>
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
    let inverseWords := fun T : Finset (Fin N) => (words (T.image Fin.rev))⁻¹
    let inverseMarks := fun T k => inverseOcc (signedOcc (T.image Fin.rev) k.rev)
    let inverseRoots := fun T k =>
      (FreeGroup.mk (signedOcc (T.image Fin.rev) k.rev).2.1)⁻¹ *
        (signedRoots (T.image Fin.rev) k.rev)⁻¹ *
          FreeGroup.mk (signedOcc (T.image Fin.rev) k.rev).2.1
    ∃ (ha : j.rev.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
      (hscan : RankCertificationScanWordHypotheses m n s N (fun k => lengths k.rev)
        inverseWords inverseMarks inverseRoots j.rev.val t ha own
        (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0) g mask W),
      (∀ i k : Fin N, i ⋖ k → j.rev.val ≤ i.val → k.val ≤ j.rev.val + t →
        interacts k.rev i.rev) ∧
      ((inverseMarks mask ⟨j.rev.val + t, hscan.end_bound⟩).2.1.length : ℚ) /
        (lengths (⟨j.rev.val + t, hscan.end_bound⟩ : Fin N).rev : ℚ) ≤
          ((n / 2 : ℕ) : ℚ) + 46 + if sequence t then 31 else 0

/-- The signed word cuts and period data used to compare two choices at one label. -/
structure RankWinnerProfileFrameHypotheses (m n r : ℕ) [ctx : Input n r]
    (a shifted : FreeGroup (Fin m)) (positive negative : List (Fin m × Bool))
    (Iu Iv Fu Fv : ℕ) (u₀ v₀ c d : List (Fin m × Bool)) : Prop where
  relator : shifted ^ n ∈ ctx.relators m
  period_length : shifted.toWord.length = a.toWord.length
  positive_prefix : positive <+: (a ^ n).toWord.rotate Iu
  negative_prefix : negative <+: FreeGroup.invRev ((a ^ n).toWord.rotate Iv)
  positive_end : Fu = Iu + positive.length
  negative_end : Fv + negative.length = Iv + (a ^ n).toWord.length
  endpoint_sum : Fu + Fv = Iu + Iv + (a ^ n).toWord.length
  start_arc : Iu < Iv + 46 * a.toWord.length ∧ Iv < Iu + 46 * a.toWord.length
  end_arc : Fu < Fv + 46 * a.toWord.length ∧ Fv < Fu + 46 * a.toWord.length
  midpoint_period : shifted.toWord = a.toWord.rotate ((Iu + Iv + 1) / 2)
  frame : (shifted ^ n).toWord = u₀ ++ d ++ FreeGroup.invRev v₀ ++ c
  start_cap : c.length = (Iu + Iv) % 2
  end_cap : d.length = (Fu + Fv) % 2
  start_cap_short : c.length ≤ 1
  end_cap_short : d.length ≤ 1
  middle_length : u₀.length = (Fu + Fv) / 2 - (Iu + Iv + 1) / 2
  equal_middle_lengths : v₀.length = u₀.length
  one_period : shifted.toWord.length ≤ u₀.length

/-- The rules relating profile scores and tie-breaking data to a winner's choices. -/
structure RankWinnerProfileDecisionHypotheses (m n s N : ℕ) [ctx : Input n s]
    (lengths : Fin N → ℕ)
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool) : Prop where
  winner : ∀ j : Fin N,
    cost j (minimum j (choice j.val)).1 (choice j.val) (minimum j (choice j.val)).2 ≤
      cost j (minimum j (!(choice j.val))).1 (!(choice j.val))
        (minimum j (!(choice j.val))).2
  tie : ∀ j : Fin N,
    cost j (minimum j false).1 false (minimum j false).2 =
      cost j (minimum j true).1 true (minimum j true).2 →
    let U := corners j false
    let V := corners j true
    ∃ removedLeft removedRight capLeft capRight middle : List (Fin m × Bool),
    ∃ cycles Iu Iv Fu Fv : ℕ, ∃ shifted : FreeGroup (Fin m),
    ∃ u₀ v₀ c d : List (Fin m × Bool),
    ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n s (familyOcc V j).1
        ((familyRoots V j ^ n)⁻¹ * FreeGroup.mk (familyOcc V j).2.1).toWord
        (words (insert j V)) p d₁ d₂ d₃ e (signedRoots (insert j V) j) middle tail
        (signedOcc (insert j V) j) (lengths j) ∧
      removedLeft = d₂.toWord ∧ removedRight = e.toWord ∧
      (signedOcc (insert j V) j).1 ++ capLeft = p.toWord ++ d₃.toWord ∧
      ((familyRoots V j ^ n)⁻¹ * FreeGroup.mk (familyOcc V j).2.1).toWord =
        removedLeft ++ middle ++ removedRight ∧
      (signedOcc (insert j V) j).2.1 = capLeft ++ middle ++ capRight ∧
      16 * lengths j ≤ middle.length ∧
      removedLeft.length < 15 * lengths j ∧ removedRight.length < 15 * lengths j ∧
      capLeft.length < 15 * lengths j ∧ capRight.length < 15 * lengths j ∧
      Iu + (signedLeft U j).length = cycles * (familyRoots V j ^ n).toWord.length +
        (signedLeft V j).length ∧
      Iv + removedLeft.length = cycles * (familyRoots V j ^ n).toWord.length +
        capLeft.length ∧
      RankWinnerProfileFrameHypotheses m n s (familyRoots V j) shifted
        (signedOcc U j).2.1 (signedOcc (insert j V) j).2.1 Iu Iv Fu Fv u₀ v₀ c d ∧
      (let leftWords : Finset (List (Fin m × Bool)) :=
        {u₀, FreeGroup.invRev u₀, c ++ u₀, u₀ ++ d,
          FreeGroup.invRev u₀ ++ FreeGroup.invRev c,
          FreeGroup.invRev d ++ FreeGroup.invRev u₀}
       let rightWords : Finset (List (Fin m × Bool)) :=
        {v₀, FreeGroup.invRev v₀, FreeGroup.invRev c ++ v₀, v₀ ++ FreeGroup.invRev d,
          FreeGroup.invRev v₀ ++ c, d ++ FreeGroup.invRev v₀}
       let leftKeys : Finset (ℕ ×ₗ List (Fin m ×ₗ Bool)) :=
         leftWords.image (fun w => toLex (w.length, w.map toLex))
       let rightKeys : Finset (ℕ ×ₗ List (Fin m ×ₗ Bool)) :=
         rightWords.image (fun w => toLex (w.length, w.map toLex))
       ∃ key : ℕ ×ₗ List (Fin m ×ₗ Bool),
         IsLeast (↑(leftKeys ∆ rightKeys) : Set (ℕ ×ₗ List (Fin m ×ₗ Bool))) key ∧
           (choice j.val = false ↔ key ∈ leftKeys))

/-- The family, measure tables and policy data used to compare two winner runs. -/
structure RankWinnerComparisonDataHypotheses (m n s N : ℕ) [ctx : Input n s] (A : FreeGroup (Fin m))
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N)) : Prop where
  family : RankCertificationFamilyHypotheses m n s N A
    (fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
  original_upper : ∀ j : Fin N, (familyOcc ∅ j).2.1.length ≤ (n - 123) * lengths j
  signed : RankCertificationSignedFamilyHypotheses m n s N
    (fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
    lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight
    sideCores sideCoreRoots
  tables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost
  policy : RankWinnerCertifiedPolicyHypotheses m n s N ctx.sequence lengths
    words signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight
  minimum_allowed : ∀ j own, allowedLeft j (minimum j own).1 ∧
    allowedRight j (minimum j own).2
  minimum_le : ∀ j own (p : Bool × Bool), allowedLeft j p.1 ∧ allowedRight j p.2 →
    cost j (minimum j own).1 own (minimum j own).2 ≤ cost j p.1 own p.2
  corner : ∀ j own i, i ∈ corners j own ↔
    (i ⋖ j ∧ (minimum j own).1 = true) ∨ (j ⋖ i ∧ (minimum j own).2 = true)

/-- Comparison data for a winner run together with its certified choices. -/
structure RankWinnerRunHypotheses (m n s N : ℕ) [ctx : Input n s] (A : FreeGroup (Fin m))
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool) : Prop extends
      RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
        signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners,
      RankWinnerProfileDecisionHypotheses m n s N lengths words familyOcc familyRoots
        signedOcc signedRoots signedLeft cost minimum corners choice where

end BurnsideX.Proof
