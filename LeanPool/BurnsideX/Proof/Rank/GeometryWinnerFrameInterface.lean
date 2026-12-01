/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryStageInterface
public import LeanPool.BurnsideX.Proof.Rank.RankOneCorrectionShapeInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRun

/-! # Actual affected winner frames and maximal prefix frames

Product cuts retain one actual preparation and winner history. Prefix cuts
may be enlarged by common-prefix maximality, which only shortens their tail.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual two old triangles belonging to one designated singleton
turn. At rank two the same witnesses retain the shape proved for the selected
rank-one corrections; arbitrary padded triangles do not supply this field.
The cut words are parameters and the correcting data are chosen once. -/
structure RankChosenTurnBoundaryHypotheses (m n s : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (B : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (a P Q : FreeGroup (Fin m)) : Prop where
  diagram : ∃ d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ middle : List (Fin m × Bool),
    IsCanonicalTriangle n (s - 1) d₁ d₂ d₃ ∧
    IsCanonicalTriangle n (s - 1) e₁ e₂ e₃ ∧
    (s = 2 → RankOneCorrectionShapeHypotheses m d₁ d₂ d₃ ∧
      RankOneCorrectionShapeHypotheses m e₁ e₂ e₃) ∧
    L = P.toWord ++ d₁.toWord ∧ R = e₂.toWord ++ Q.toWord ∧
    ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ middle ++ e₁.toWord ∧
    B.toWord = P.toWord ++ d₃.toWord ++ middle ++ e₃.toWord ++ Q.toWord ∧
    (∃ H K p q X : FreeGroup (Fin m),
      H ∈ canonicalWords n (s - 1) ∧ K ∈ canonicalWords n (s - 1) ∧
      triangles (s - 1) H K = (p, q, X, d₁, d₂, d₃)) ∧
    (∃ H K p q X : FreeGroup (Fin m),
      H ∈ canonicalWords n (s - 1) ∧ K ∈ canonicalWords n (s - 1) ∧
      triangles (s - 1) H K = (p, q, X, e₁, e₂, e₃))

/-- The selected first/last changed regions of ONE actual finite winner run.
No assertion is made for arbitrary word factorizations or accidentally equal
literal prefixes. The chosen singleton boundaries persist along that run. -/
structure RankWinnerAffectedRegionHypotheses (m n s : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (C W L R p q : FreeGroup (Fin m)) : Prop where
  run : ∃ (N : ℕ) (lengths : Fin N → ℕ),
    ∃ cores : Fin N → List (Fin m × Bool), ∃ coreRoots : Fin N → FreeGroup (Fin m),
    ∃ words : Finset (Fin N) → FreeGroup (Fin m),
    ∃ familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideCores : Fin N → Bool → List (Fin m × Bool),
    ∃ sideCoreRoots : Fin N → Bool → FreeGroup (Fin m),
    ∃ cost : Fin N → Bool → Bool → Bool → ℚ,
    ∃ interacts : Fin N → Fin N → Prop,
    ∃ allowedLeft allowedRight : Fin N → Bool → Prop,
    ∃ minimum : Fin N → Bool → Bool × Bool,
    ∃ corners : Fin N → Bool → Finset (Fin N), ∃ choice : ℕ → Bool,
      RankWinnerRunHypotheses m n s N C lengths cores coreRoots words familyOcc familyRoots
        familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
        sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice ∧
      let mask := Finset.univ.filter (fun i : Fin N => choice i.val = true);
      W = words mask ∧
      ((mask = ∅ ∧ p = L ∧ q = R) ∨
        ∃ i j : Fin N, ∃ P Qᵢ Pⱼ Q : FreeGroup (Fin m),
          i ∈ mask ∧ j ∈ mask ∧
          (∀ k ∈ mask, i ≤ k ∧ k ≤ j) ∧
          RankChosenTurnBoundaryHypotheses (triangles := triangles) m n s (words {i})
            (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
            (familyRoots ∅ i) P Qᵢ ∧
          RankChosenTurnBoundaryHypotheses (triangles := triangles) m n s (words {j})
            (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
            (familyRoots ∅ j) Pⱼ Q ∧
          (∀ T, T ⊆ mask → i ∈ T → P.toWord <+: (words T).toWord) ∧
          (∀ T, T ⊆ mask → j ∈ T → Q.toWord <:+ (words T).toWord) ∧
          p.toWord <+: L.toWord ∧ p.toWord <+: P.toWord ∧ (p = L ∨ p = P) ∧
          q.toWord <:+ R.toWord ∧ q.toWord <:+ Q.toWord ∧ (q = R ∨ q = Q))

/-- Word decompositions and retained outer pieces around the affected region of a product. -/
structure RankAffectedProductFrameHypotheses (m n s : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (A B p₀ q₀ X C L R W p q M₁ M₂ M₃ : FreeGroup (Fin m)) : Prop where
  left : A.toWord = p.toWord ++ M₁.toWord ++ X.toWord
  right : B.toWord = X⁻¹.toWord ++ M₂.toWord ++ q.toWord
  reduced : FreeGroup.IsReduced (p.toWord ++ M₁.toWord ++ M₂.toWord ++ q.toWord)
  word : W.toWord = p.toWord ++ M₃.toWord ++ q.toWord
  retained_prefix : p.toWord <+: p₀.toWord
  retained_suffix : q.toWord <:+ q₀.toWord
  affected : RankWinnerAffectedRegionHypotheses (triangles := triangles) m n s C W L R p q
  aligned : p = p₀ → q = q₀ → W = rankCanonicalForm n (s - 1) (A * B)

/-- A prefix-output decomposition with the largest retained part of the proposed prefix. -/
structure RankMaximalPrefixFrameHypotheses (m : ℕ)
    (a p₀ W p M₁ M₃ : FreeGroup (Fin m)) : Prop where
  left : a.toWord = p.toWord ++ M₁.toWord
  word : W.toWord = p.toWord ++ M₃.toWord
  retained_prefix : p.toWord <+: p₀.toWord
  maximal_prefix : ∀ P : List (Fin m × Bool), P <+: p₀.toWord → P <+: W.toWord →
    P.length ≤ p.toWord.length

end BurnsideX.Proof
