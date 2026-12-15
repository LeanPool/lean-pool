/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Main
public import LeanPool.RareDistances.Unordered

/-!
Bridge from the main theorem `RareDistances.rareDistancesDiverge` to the statement of the
second question of Erdős Problem 132 as formalized in pull request #4389 to
google-deepmind/formal-conjectures (`FormalConjectures/ErdosProblems/132.lean`).

The three definitions below are adapted from Formal Conjectures PR #4389
(copyright 2026 The Formal Conjectures Authors, licensed under Apache 2.0), with `ℝ²`
written out as `EuclideanSpace ℝ (Fin 2)`. The upstream
project places its corresponding comparator statement in the namespace `Erdos132`.
-/

@[expose] public section

open Filter

namespace RareDistances.FC

/-- The number of unordered pairs of distinct points of `P` at distance exactly `d`. -/
noncomputable def distanceMultiplicity (P : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) : ℕ :=
  (P.offDiag.filter fun p => dist p.1 p.2 = d).card / 2

/-- The set of distances that occur in `P` at least once but between at most `|P|` pairs of
points. -/
noncomputable def lowMultiplicityDistances (P : Finset (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
  {d | 0 < distanceMultiplicity P d ∧ distanceMultiplicity P d ≤ P.card}

/-- The minimum, over all configurations of `n` points in the plane, of the number of
distances that occur at least once but between at most `n` pairs of points. -/
noncomputable def minLowMultiplicityDistances (n : ℕ) : ℕ :=
  sInf {(lowMultiplicityDistances P).ncard |
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (_ : P.card = n)}

/-- `distanceMultiplicity` is the number of unordered pairs at distance `d`. -/
theorem distanceMultiplicity_eq (P : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) :
    distanceMultiplicity P d = (unorderedPairsAt P d).card := by
  have h : (P.offDiag.filter fun p => dist p.1 p.2 = d) = pairsAt P d := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, mem_pairsAt]
    tauto
  unfold distanceMultiplicity
  rw [h, card_pairsAt_eq_two_mul]
  omega

/-- The low-multiplicity distances are the rare distances. -/
theorem lowMultiplicityDistances_eq (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    lowMultiplicityDistances P = ↑(rareSet P) := by
  ext d
  simp only [lowMultiplicityDistances, Set.mem_ofPred_eq, distanceMultiplicity_eq,
    Finset.mem_coe, mem_rareSet, isRare_iff_unordered]

theorem ncard_lowMultiplicityDistances (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (lowMultiplicityDistances P).ncard = rareCount P := by
  rw [lowMultiplicityDistances_eq, Set.ncard_coe_finset]
  rfl

/-- For every `K`, every sufficiently large finite set of points of the plane has more than
`K` distances that occur at least once but between at most `n` pairs of points. -/
theorem rare_distances_unbounded : ∀ K : ℕ, ∃ n₀ : ℕ,
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n₀ ≤ P.card →
      K < (lowMultiplicityDistances P).ncard := by
  intro K
  obtain ⟨n₀, h⟩ := rareDistancesDiverge K
  exact ⟨n₀, fun P hP => by rw [ncard_lowMultiplicityDistances]; exact h P hP⟩

/-- The first question of Erdős Problem 132 for all sufficiently large sets. -/
theorem two_rare_distances_eventually : ∃ n₀ : ℕ,
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n₀ ≤ P.card →
      2 ≤ (lowMultiplicityDistances P).ncard := by
  obtain ⟨n₀, h⟩ := rare_distances_unbounded 1
  exact ⟨n₀, fun P hP => h P hP⟩

/-- The second question of Erdős Problem 132, as stated in that pull request. -/
theorem tendsto_minLowMultiplicityDistances :
    Tendsto minLowMultiplicityDistances atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  obtain ⟨n₀, h⟩ := rare_distances_unbounded K
  refine ⟨n₀, fun n hn => ?_⟩
  have hne : {x | ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (_ : P.card = n),
      (lowMultiplicityDistances P).ncard = x}.Nonempty := by
    obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) n
    exact ⟨_, P, hP, rfl⟩
  obtain ⟨P, hP, hx⟩ := Nat.sInf_mem hne
  unfold minLowMultiplicityDistances
  rw [← hx]
  exact (h P (hP ▸ hn)).le

end RareDistances.FC
