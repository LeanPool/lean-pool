/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.TrialCoordinates
public import LeanPool.C182DirectionalRank.C182Rank.DiagonalEnergy

/-! Inclusive-threshold Hilbert-space min–max with multiplicity. -/

@[expose] public section
noncomputable section
namespace C182Rank
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem exists_new_low_mode (b : HilbertBasis ι ℂ H) (B : H →L[ℂ] H)
    (hB : B.IsSymmetric) (x : ι → ℝ) (he : ∀ i, B (b i) = (x i : ℂ) • b i)
    (t : ℝ) (V : Submodule ℂ H)
    (trial : ∀ v ∈ V, (inner ℂ v (B v)).re ≤ t * ‖v‖ ^ 2)
    (s : Finset ι) (hlt : s.card < Module.finrank ℂ V) :
    ∃ i ∉ s, x i ≤ t := by
  classical
  obtain ⟨v, hv, hv0, hzero⟩ := exists_nonzero_vanishing_coordinates b V s hlt
  by_contra! hn
  obtain ⟨j, hj⟩ : ∃ j, b.repr v j ≠ 0 := by
    by_contra! hall
    have hz : b.repr v = 0 := by ext i; exact hall i
    exact hv0 (b.repr.injective (by simpa using hz))
  have hjs : j ∉ s := fun hj' => hj (hzero j hj')
  have hr : t * ‖v‖ ^ 2 < (inner ℂ v (B v)).re := by
    apply hasSum_lt (L := SummationFilter.unconditional ι) (f := fun i => t * ‖b.repr v i‖ ^ 2)
      (g := fun i => x i * ‖b.repr v i‖ ^ 2) (i := j)
    · intro i
      by_cases hi : i ∈ s
      · simp [hzero i hi]
      · exact mul_le_mul_of_nonneg_right (hn i hi).le (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right (hn j hjs) (sq_pos_of_pos (norm_pos_iff.mpr hj))
    · exact (spectral_mass_hasSum b v).mul_left t
    · exact spectral_energy_hasSum b B hB x he v
  exact hr.not_ge (trial v hv)

theorem minmax_eigenindex_count (b : HilbertBasis ι ℂ H) (B : H →L[ℂ] H)
    (hB : B.IsSymmetric) (x : ι → ℝ) (he : ∀ i, B (b i) = (x i : ℂ) • b i)
    (t : ℝ) (V : Submodule ℂ H)
    (trial : ∀ v ∈ V, (inner ℂ v (B v)).re ≤ t * ‖v‖ ^ 2) :
    ∃ s : Finset ι, s.card = Module.finrank ℂ V ∧ ∀ i ∈ s, x i ≤ t := by
  classical
  suffices h : ∀ n ≤ Module.finrank ℂ V, ∃ s : Finset ι, s.card = n ∧ ∀ i ∈ s, x i ≤ t from
    h _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨∅, rfl, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨s, hs, hsx⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨i, hi, hix⟩ := exists_new_low_mode b B hB x he t V trial s (hs ▸ hn)
    exact ⟨insert i s, by simp [hi, hs], by simpa [hix] using hsx⟩

end C182Rank
