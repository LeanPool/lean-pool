/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DehnInvariant.Dissection
public import LeanPool.DehnInvariant.EdgeSum
public import LeanPool.DehnInvariant.HilbertThirdProblem
public import LeanPool.DehnInvariant.Similarity
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_dehnSet_eq_edge_sum.{u_1} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
      [MeasurableSpace E] [BorelSpace E] {P : Set E},
      DehnCanon.Library.IsPoly P →
        (interior P).Nonempty →
          DehnCanon.Library.dehnSet P =
            ∑ᶠ (F : Set E) (_ : F ∈ DehnCanon.Library.edges P),
              ENNReal.toReal
                  (((MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure E) :
                      Set E → ENNReal)
                    F) ⊗ₜ[ℚ]
                Submodule.Quotient.mk (DehnCanon.Library.dihedral P F) :=
  _root_.DehnCanon.Library.dehnSet_eq_edge_sum

public theorem problem_dehnSet_eq_of_scissorsCongruent.{u_1} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      [Fact (Module.finrank ℝ E = 3)] {P Q : Set E},
      DehnCanon.Library.IsPoly P →
        DehnCanon.Library.IsPoly Q →
          DehnCanon.Library.ScissorsCongruent P Q →
            DehnCanon.Library.dehnSet P = DehnCanon.Library.dehnSet Q :=
  _root_.DehnCanon.Library.dehnSet_eq_of_scissorsCongruent

public theorem problem_dehnSum_eq_of_scissors.{u_1} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      [Fact (Module.finrank ℝ E = 3)] {κ κ₁ κ₂ : Type} [Finite κ] [Fintype κ₁]
      [Fintype κ₂] {p : κ → Set E} {g : κ → E ≃ᵃⁱ[ℝ] E} {p₁ : κ₁ → Set E}
      {p₂ : κ₂ → Set E},
      (∀ (k : κ), DehnCanon.Library.IsPoly (p k)) →
        (Pairwise fun (i j : κ) ↦ Disjoint (interior (p i)) (interior (p j))) →
          (Pairwise fun (i j : κ) ↦
              Disjoint (α := Set E) (interior ((⇑(g i) : E → E) '' p i))
                (interior ((⇑(g j) : E → E) '' p j))) →
            (∀ (k : κ₁), DehnCanon.Library.IsPoly (p₁ k)) →
              (Pairwise fun (i j : κ₁) ↦ Disjoint (interior (p₁ i)) (interior (p₁ j))) →
                Eq.{u_1 + 1} (α := Set E) (⋃ (k : κ₁), p₁ k) (⋃ (k : κ), p k) →
                  (∀ (k : κ₂), DehnCanon.Library.IsPoly (p₂ k)) →
                    (Pairwise fun (i j : κ₂) ↦
                        Disjoint (interior (p₂ i)) (interior (p₂ j))) →
                      Eq.{u_1 + 1} (α := Set E) (⋃ (k : κ₂), p₂ k)
                          (⋃ (k : κ), (⇑(g k) : E → E) '' p k) →
                        Eq (α := DehnCanon.Library.DehnSpace)
                          (∑ k : κ₁, DehnCanon.Library.dehnSet (p₁ k))
                          (∑ k : κ₂, DehnCanon.Library.dehnSet (p₂ k)) :=
  _root_.DehnCanon.Library.dehnSum_eq_of_scissors

public theorem problem_similarTetra_not_scissorsCongruent_similarCube :
    ∀ {T Q : Set DehnCanon.Library.R3},
      DehnCanon.Library.IsSimilarCopy DehnCanon.Library.tetraSet T →
        DehnCanon.Library.IsSimilarCopy (DehnCanon.Library.cubeSet 1) Q →
          ¬DehnCanon.Library.ScissorsCongruent T Q :=
  _root_.DehnCanon.Library.similarTetra_not_scissorsCongruent_similarCube

public theorem problem_hilbert_third_problem :
    ∃ (A : DehnCanon.Library.R3) (B : DehnCanon.Library.R3) (C : DehnCanon.Library.R3) (D :
      DehnCanon.Library.R3) (D' : DehnCanon.Library.R3),
      Metric.infDist D (↑(affineSpan ℝ {A, B, C}) : Set DehnCanon.Library.R3) = 1 ∧
        Metric.infDist D' (↑(affineSpan ℝ {A, B, C}) : Set DehnCanon.Library.R3) = 1 ∧
          (MeasureTheory.MeasureSpace.volume : Set DehnCanon.Library.R3 → ENNReal)
                ((convexHull ℝ : Set DehnCanon.Library.R3 → Set DehnCanon.Library.R3)
                    {A, B, C, D} :
                  Set DehnCanon.Library.R3) =
              ENNReal.ofReal (1 / 6) ∧
            (MeasureTheory.MeasureSpace.volume : Set DehnCanon.Library.R3 → ENNReal)
                  ((convexHull ℝ : Set DehnCanon.Library.R3 → Set DehnCanon.Library.R3)
                      {A, B, C, D'} :
                    Set DehnCanon.Library.R3) =
                ENNReal.ofReal (1 / 6) ∧
              ¬DehnCanon.Library.ScissorsCongruent (E := DehnCanon.Library.R3)
                    ((convexHull ℝ : Set DehnCanon.Library.R3 → Set DehnCanon.Library.R3)
                      {A, B, C, D})
                    ((convexHull ℝ : Set DehnCanon.Library.R3 → Set DehnCanon.Library.R3)
                      {A, B, C, D'}) ∧
                ¬DehnCanon.Library.EquiComplementable (E := DehnCanon.Library.R3)
                    ((convexHull ℝ : Set DehnCanon.Library.R3 → Set DehnCanon.Library.R3)
                      {A, B, C, D})
                    ((convexHull ℝ : Set DehnCanon.Library.R3 → Set DehnCanon.Library.R3)
                      {A, B, C, D'}) :=
  _root_.DehnCanon.Library.hilbert_third_problem
