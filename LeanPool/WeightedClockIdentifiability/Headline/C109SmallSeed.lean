/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109AnchorSeed
public import LeanPool.WeightedClockIdentifiability.Headline.C109EnergyModel
public import LeanPool.WeightedClockIdentifiability.Headline.C109GenericChart

/-! Exact Appendix B.1 witnesses expressed as guards on the actual
three-cycle generator and its measured response. -/

@[expose] public section

open Matrix C109IsolatedIncidence C109CycleReduction C109ControlledOrigin
open C109PhysicalReadout C109AnchorSeed C109EnergyModel
open CXS61.SharedRankOneCycles CXS6106n.MatrixObservations
open CXS6106n.ObservationSeparation CXS6106n.SparseDeterminants

namespace C109SmallSeed

theorem labels_bijective : Function.Bijective labels := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [labels,a,b,c,path] at h)
  · intro e
    rcases e with e | e
    · fin_cases e
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · fin_cases e
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩

theorem entry_exact (i k : Fin 5) : Z (seed 0) (labels i) (labels k) = (seedEntries i k : ℝ) := by
  rw [seed_Z, normalized_seed_entries]

theorem signal_exact (i : Fin 5) :
    signal (j (seed 0)) (h (seed 0)) (labels i) = (seedSignals i : ℝ) := by
  rw [seed_j,seed_h]
  exact seed_signals_exact i

theorem canonical_entries (i k : Fin 5) :
    canonicalB (B (seed 0)) (j (seed 0)) (h (seed 0)) (labels i) (labels k) = (beta i k : ℝ) ∧
    canonicalA (B (seed 0)) (j (seed 0)) (h (seed 0)) (labels i) (labels k) = (alpha i k : ℝ) := by
  constructor
  · change (diagonal (signal (j (seed 0)) (h (seed 0))) * Z (seed 0)) (labels i) (labels k) = _
    rw [Matrix.diagonal_mul, signal_exact, entry_exact]
    simp [beta]
  · change (diagonal (signal (j (seed 0)) (h (seed 0))) *
      (Z (seed 0) + Matrix.of (fun _ _ : Control 0 ↦ (1 : ℝ)))) (labels i) (labels k) = _
    rw [Matrix.diagonal_mul, Matrix.add_apply, Matrix.of_apply, signal_exact, entry_exact]
    simp [alpha]

private theorem seed_response_canonical (d : Control 0 → ℝ) :
    response (A (seed 0)) (B (seed 0)) d =
      response (canonicalA (B (seed 0)) (j (seed 0)) (h (seed 0)))
        (canonicalB (B (seed 0)) (j (seed 0)) (h (seed 0))) d :=
  canonical_response _ _ _ _ d (physical_pair (seed 0)) (seed_signal 0)

theorem singleton_gap (i : Control 0) :
    (table (A (seed 0)) (B (seed 0))).singleton1 i ≠
      (table (A (seed 0)) (B (seed 0))).singleton2 i := by
  obtain ⟨k,rfl⟩ := labels_bijective.2 i
  change response (A (seed 0)) (B (seed 0)) (singletonIncrement (labels k) 1) ≠
    response (A (seed 0)) (B (seed 0)) (singletonIncrement (labels k) 2)
  rw [seed_response_canonical, seed_response_canonical]
  unfold response
  simp only [singleton_det,one_mul,(canonical_entries k k).1,(canonical_entries k k).2]
  exact_mod_cast (seed_two_level_gaps.1 k)

theorem pair_gap (i k : Control 0) (hik : i ≠ k) :
    (table (A (seed 0)) (B (seed 0))).pair1 i k ≠
      (table (A (seed 0)) (B (seed 0))).pair2 i k := by
  obtain ⟨i,rfl⟩ := labels_bijective.2 i
  obtain ⟨k,rfl⟩ := labels_bijective.2 k
  have pair_eq (d : ℝ) : pairIncrement (labels i) (labels k) d =
      pairIncrement (labels k) (labels i) d := by
    funext e
    by_cases hi : e = labels i <;> by_cases hk : e = labels k <;>
      simp [pairIncrement,hi,hk]
  change response (A (seed 0)) (B (seed 0)) (pairIncrement (labels i) (labels k) 1) ≠
    response (A (seed 0)) (B (seed 0)) (pairIncrement (labels i) (labels k) 2)
  rw [seed_response_canonical, seed_response_canonical]
  unfold response
  have hlt (p q : Fin 5) (hlt : p < q) :
      (1 + (1 : ℝ) * ((beta p p : ℝ) + (beta q q : ℝ)) + 1 ^ 2 *
          ((beta p p : ℝ) * (beta q q : ℝ) - (beta p q : ℝ) * (beta q p : ℝ))) /
        (1 + 1 * ((alpha p p : ℝ) + (alpha q q : ℝ)) + 1 ^ 2 *
          ((alpha p p : ℝ) * (alpha q q : ℝ) - (alpha p q : ℝ) * (alpha q p : ℝ))) ≠
      (1 + 2 * ((beta p p : ℝ) + (beta q q : ℝ)) + 2 ^ 2 *
          ((beta p p : ℝ) * (beta q q : ℝ) - (beta p q : ℝ) * (beta q p : ℝ))) /
        (1 + 2 * ((alpha p p : ℝ) + (alpha q q : ℝ)) + 2 ^ 2 *
          ((alpha p p : ℝ) * (alpha q q : ℝ) - (alpha p q : ℝ) * (alpha q p : ℝ))) := by
    have hh := seed_two_level_gaps.2 p q hlt
    unfold twoPencil at hh
    exact_mod_cast hh
  have hne : i ≠ k := fun h ↦ hik (congrArg labels h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [pair_det _ _ _ hik, (canonical_entries i i).1, (canonical_entries i i).2,
      (canonical_entries k k).1, (canonical_entries k k).2, (canonical_entries i k).1,
      (canonical_entries i k).2, (canonical_entries k i).1, (canonical_entries k i).2]
    exact hlt i k h
  · rw [pair_eq 1,pair_eq 2]
    simp only [pair_det _ _ _ hik.symm, (canonical_entries i i).1, (canonical_entries i i).2,
      (canonical_entries k k).1, (canonical_entries k k).2, (canonical_entries i k).1,
      (canonical_entries i k).2, (canonical_entries k i).1, (canonical_entries k i).2]
    exact hlt k i h

/-- All fifteen comparison gaps are those of the physical Appendix B.1 seed. -/
theorem nonflat : NonflatTable (· ≠ ·) (table (A (seed 0)) (B (seed 0))) :=
  ⟨singleton_gap,pair_gap⟩

end C109SmallSeed

end
