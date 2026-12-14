/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Basic helpers for `wallSplitIndices`

The induction of the split of a regular piece at successive first meetings with the next wall (Part
V, Section 8.3), stated for
an abstract family of wall occurrences `Occ w a` (the vertex of the occurrence `a` on the wall
`W_w`), an abstract vertex
sequence `pos` and an abstract slice predicate `Slice i j w`.

* `chain`: if a first-meeting step is available from every start inside the piece with at least two
walls to go and the
  last wall is reached by a final slice, then the walls `v, v + 1, …, v + q'` carry indices
  `c = j 0 < j 1 < … < j q' = c'` with occurrences `a ν`, `a' ν` and every slice satisfying the
  predicate, and
  `a (ν + 1) = a' ν` at the intermediate walls.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.WallSplitIndicesAux

/-- The partial chain of the first `m + 1` wall occurrences, built by induction on `m`. -/
theorem chain_partial {X : Type*} (Occ : ℤ → ℤ → X) (pos : ℕ → X)
    (Slice : ℕ → ℕ → ℤ → Prop) (c c' q' : ℕ) (v u : ℤ)
    (hcc : c < c') (hu : Occ v u = pos c)
    (step : ∀ (i₀ ν : ℕ) (a₀ : ℤ), c ≤ i₀ → i₀ < c' → ν + 1 < q' →
      Occ (v + (ν : ℤ)) a₀ = pos i₀ →
      ∃ (j₁ : ℕ) (b : ℤ), i₀ < j₁ ∧ j₁ < c' ∧ Occ (v + (ν : ℤ) + 1) b = pos j₁ ∧
        Slice i₀ j₁ (v + (ν : ℤ))) :
    ∀ m : ℕ, m < q' → ∃ (j : ℕ → ℕ) (a : ℕ → ℤ), j 0 = c ∧ a 0 = u ∧
      (∀ ν, ν ≤ m → c ≤ j ν ∧ j ν < c' ∧ Occ (v + (ν : ℤ)) (a ν) = pos (j ν)) ∧
      (∀ ν, ν < m → j ν < j (ν + 1) ∧ Slice (j ν) (j (ν + 1)) (v + (ν : ℤ)) ∧
        Occ (v + (ν : ℤ) + 1) (a (ν + 1)) = pos (j (ν + 1))) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ => c, fun _ => u, rfl, rfl, ?_, ?_⟩
    · intro ν hν
      obtain rfl : ν = 0 := by omega
      exact ⟨le_rfl, hcc, by simpa using hu⟩
    · intro ν hν
      omega
  | succ m ih =>
    intro hm
    obtain ⟨j, a, hj0, ha0, hocc, hsl⟩ := ih (by omega)
    obtain ⟨hcj, hjc, hjo⟩ := hocc m le_rfl
    obtain ⟨j₁, b, hjj, hj₁c, hb, hS⟩ := step (j m) m (a m) hcj hjc hm hjo
    obtain ⟨J, hJ1, hJ2⟩ : ∃ J : ℕ → ℕ, J (m + 1) = j₁ ∧ ∀ ν, ν ≤ m → J ν = j ν :=
      ⟨fun ν => if ν = m + 1 then j₁ else j ν, by simp, fun ν hν => by simp; omega⟩
    obtain ⟨A, hA1, hA2⟩ : ∃ A : ℕ → ℤ, A (m + 1) = b ∧ ∀ ν, ν ≤ m → A ν = a ν :=
      ⟨fun ν => if ν = m + 1 then b else a ν, by simp, fun ν hν => by simp; omega⟩
    refine ⟨J, A, ?_, ?_, ?_, ?_⟩
    · rw [hJ2 0 (by omega), hj0]
    · rw [hA2 0 (by omega), ha0]
    · intro ν hν
      by_cases hν' : ν = m + 1
      · subst hν'
        rw [hJ1, hA1]
        exact ⟨le_trans hcj hjj.le, hj₁c, by simpa [add_assoc] using hb⟩
      · have hνm : ν ≤ m := by omega
        rw [hJ2 ν hνm, hA2 ν hνm]
        exact hocc ν hνm
    · intro ν hν
      by_cases hν' : ν = m
      · subst hν'
        rw [hJ2 ν le_rfl, hJ1, hA1]
        exact ⟨hjj, hS, hb⟩
      · have hνm : ν < m := by omega
        rw [hJ2 ν (by omega), hJ2 (ν + 1) (by omega), hA2 (ν + 1) (by omega)]
        exact hsl ν hνm

/-- The chain of wall occurrences of a piece: indices `c = j 0 < … < j q' = c'`, occurrences `a ν`
of `γ(j ν)` on `W_{v+ν}` and
`a' ν` of `γ(j (ν+1))` on `W_{v+ν+1}`, with `a 0 = u`, `a' (q'-1) = u'` and `a (ν+1) = a' ν` at the
  intermediate walls, every
slice satisfying `Slice`. -/
theorem chain {X : Type*} (Occ : ℤ → ℤ → X) (pos : ℕ → X)
    (Slice : ℕ → ℕ → ℤ → Prop) (c c' q' : ℕ) (v u u' : ℤ)
    (hq : 1 ≤ q') (hcc : c < c')
    (hu : Occ v u = pos c)
    (hu' : Occ (v + ((q' - 1 : ℕ) : ℤ) + 1) u' = pos c')
    (step : ∀ (i₀ ν : ℕ) (a₀ : ℤ), c ≤ i₀ → i₀ < c' → ν + 1 < q' →
      Occ (v + (ν : ℤ)) a₀ = pos i₀ →
      ∃ (j₁ : ℕ) (b : ℤ), i₀ < j₁ ∧ j₁ < c' ∧ Occ (v + (ν : ℤ) + 1) b = pos j₁ ∧
        Slice i₀ j₁ (v + (ν : ℤ)))
    (final : ∀ (i₀ : ℕ) (a₀ : ℤ), c ≤ i₀ → i₀ < c' →
      Occ (v + ((q' - 1 : ℕ) : ℤ)) a₀ = pos i₀ →
      Slice i₀ c' (v + ((q' - 1 : ℕ) : ℤ))) :
    ∃ (j : ℕ → ℕ) (a a' : ℕ → ℤ), j 0 = c ∧ j q' = c' ∧ a 0 = u ∧ a' (q' - 1) = u' ∧
      (∀ ν, ν + 1 < q' → a (ν + 1) = a' ν) ∧
      ∀ ν, ν < q' → j ν < j (ν + 1) ∧ Occ (v + (ν : ℤ)) (a ν) = pos (j ν) ∧
        Occ (v + (ν : ℤ) + 1) (a' ν) = pos (j (ν + 1)) ∧ Slice (j ν) (j (ν + 1)) (v + (ν : ℤ)) := by
  obtain ⟨j, a, hj0, ha0, hocc, hsl⟩ :=
    chain_partial Occ pos Slice c c' q' v u hcc hu step (q' - 1) (by omega)
  refine ⟨fun ν => if ν < q' then j ν else c', a, fun ν => if ν + 1 < q' then a (ν + 1) else u',
    ?_, ?_, ha0, ?_, ?_, ?_⟩
  · simp [hj0, show 0 < q' by omega]
  · simp
  · have : ¬ (q' - 1 + 1 < q') := by omega
    simp [this]
  · intro ν hν
    simp [hν]
  · intro ν hν
    by_cases hlast : ν + 1 < q'
    · have hν1 : ν < q' - 1 := by omega
      obtain ⟨h1, h2, h3⟩ := hsl ν hν1
      obtain ⟨-, -, h4⟩ := hocc ν (by omega)
      simp only [hν, hlast, ite_true]
      exact ⟨h1, h4, h3, h2⟩
    · obtain rfl : ν = q' - 1 := by omega
      obtain ⟨h1, h2, h3⟩ := hocc (q' - 1) le_rfl
      simp only [hν, ite_true, ite_false, show q' - 1 + 1 = q' by omega, lt_irrefl]
      exact ⟨h2, h3, hu', final _ _ h1 h2 h3⟩

end AhlbergHoffman.Strict.Improvement.WallSplitIndicesAux
