/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSignedCosts

/-! # Quantitative bounds on the actual local certification measure table -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every pair of boundary bits is represented by an actual mask of the
two possible immediate neighbours. A nonexistent neighbour imposes no
membership condition and contributes no label. -/
theorem exists_cover_neighbour_mask {ι : Type*} [LinearOrder ι] [Fintype ι]
    (j : ι) (l q : Bool) :
    ∃ T : Finset ι, T ⊆ Finset.univ.erase j ∧
      (∀ i, i ⋖ j → (i ∈ T ↔ l = true)) ∧
      (∀ i, j ⋖ i → (i ∈ T ↔ q = true)) := by
  classical
  let T := Finset.univ.filter (fun i => (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ q = true))
  have hjNot : j ∉ T := by
    intro hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨hjj, _⟩ | ⟨hjj, _⟩ <;> exact covBy_irrefl hjj
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i hi
    exact Finset.mem_erase.mpr ⟨fun heq => hjNot (heq ▸ hi), Finset.mem_univ i⟩
  · intro i hij
    constructor
    · intro hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨_, hl⟩ | ⟨hji, _⟩
      · exact hl
      · exact False.elim (lt_asymm hij.lt hji.lt)
    · intro hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl ⟨hij, hl⟩⟩
  · intro i hji
    constructor
    · intro hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hij, _⟩ | ⟨_, hq⟩
      · exact False.elim (lt_asymm hij.lt hji.lt)
      · exact hq
    · intro hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr ⟨hji, hq⟩⟩

section MeasureBounds

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (j : Fin N) (cost : Bool → Bool → Bool → ℚ)
    (hcost : ∀ (own : Bool) (T : Finset (Fin N)) (l q : Bool), T ⊆ Finset.univ.erase j →
      (∀ i, i ⋖ j → (i ∈ T ↔ l = true)) →
      (∀ i, j ⋖ i → (i ∈ T ↔ q = true)) →
      ((signedOcc (if own then insert j T else T) j).2.1.length : ℚ) / (lengths j : ℚ) = cost l
          own q)

include hSigned hcost

/-- Every table entry is the measure of an actual marked side, hence is
at least sixteen. Its denominator is positive by the core relator theorem. -/
theorem rank_certification_measure_ge_sixteen (hn : 0 < n) (hr : 0 < r) (l own q : Bool) :
    16 ≤ cost l own q := by
  obtain ⟨T, hT, hleft, hright⟩ := exists_cover_neighbour_mask j l q
  have hentry := hcost own T l q hT hleft hright
  have hlowNat := (hSigned.side (if own then insert j T else T) j).lower
  have hlow : (16 : ℚ) * (lengths j : ℚ) ≤
      ((signedOcc (if own then insert j T else T) j).2.1.length : ℚ) := by
    exact_mod_cast hlowNat
  have hpos : (0 : ℚ) < lengths j :=
    Nat.cast_pos.mpr (rank_certification_signed_period_length_pos hSigned hn hr j)
  rw [← hentry]
  exact (le_div_iff₀ hpos).mpr hlow

/-- Opposite own-side entries at fixed neighbouring choices are the two
actual sides of one face, so their measures satisfy both strict n±30 budgets. -/
theorem rank_certification_complement_measure_budgets (hn : 30 ≤ n) (hr : 0 < r) (l q : Bool) :
    (n : ℚ) - 30 < cost l false q + cost l true q ∧
      cost l false q + cost l true q < (n : ℚ) + 30 := by
  obtain ⟨T, hT, hleft, hright⟩ := exists_cover_neighbour_mask j l q
  have hjNot : j ∉ T := fun hj => Finset.notMem_erase j Finset.univ (hT hj)
  have hfalse : ((signedOcc T j).2.1.length : ℚ) / (lengths j : ℚ) = cost l false q := by
    simpa only [Bool.false_eq_true, ite_false] using hcost false T l q hT hleft hright
  have htrue : ((signedOcc (insert j T) j).2.1.length : ℚ) / (lengths j : ℚ) = cost l true q := by
    simpa only [ite_true] using hcost true T l q hT hleft hright
  have hsame := ((hSigned.side T j).unprocessed hjNot).1
  have hbudgetNat : (n - 30) * lengths j < (signedOcc T j).2.1.length +
        (signedOcc (insert j T) j).2.1.length ∧
      (signedOcc T j).2.1.length + (signedOcc (insert j T) j).2.1.length < (n + 30) * lengths
          j := by
    simpa only [Finset.erase_insert hjNot, ← hsame] using
      (hSigned.side (insert j T) j).processed (Finset.mem_insert_self j T)
  have hlow : ((n : ℚ) - 30) * (lengths j : ℚ) <
      ((signedOcc T j).2.1.length : ℚ) + ((signedOcc (insert j T) j).2.1.length : ℚ) := by
    have h : ((n - 30 : ℕ) : ℚ) * (lengths j : ℚ) <
        ((signedOcc T j).2.1.length : ℚ) + ((signedOcc (insert j T) j).2.1.length : ℚ) := by
      exact_mod_cast hbudgetNat.1
    simpa only [Nat.cast_sub hn, Nat.cast_ofNat] using h
  have hhigh : ((signedOcc T j).2.1.length : ℚ) + ((signedOcc (insert j T) j).2.1.length : ℚ) <
      ((n : ℚ) + 30) * (lengths j : ℚ) := by
    exact_mod_cast hbudgetNat.2
  have hpos : (0 : ℚ) < lengths j :=
    Nat.cast_pos.mpr (rank_certification_signed_period_length_pos hSigned (by omega) hr j)
  have hsum : cost l false q + cost l true q =
      (((signedOcc T j).2.1.length : ℚ) + ((signedOcc (insert j T) j).2.1.length : ℚ)) /
          (lengths j : ℚ) := by
    rw [← hfalse, ← htrue, add_div]
  exact ⟨by rw [hsum]; exact (lt_div_iff₀ hpos).mpr hlow,
    by rw [hsum]; exact (div_lt_iff₀ hpos).mpr hhigh⟩

/-- At fixed own orientation any two table entries differ by less than
62, including choices of nonexistent boundary bits. Every entry is realized
by an actual mask, so the strict bound is inherited from signed-side transport. -/
theorem rank_certification_measure_variation
    (hE : ∀ i k, E i k ↔ i ⋖ k ∨ k ⋖ i) (hn : 0 < n) (hr : 0 < r)
    (own l q l' q' : Bool) :
    cost l own q < cost l' own q' + 62 ∧ cost l' own q' < cost l own q + 62 := by
  classical
  obtain ⟨T, hT, hleftT, hrightT⟩ := exists_cover_neighbour_mask j l q
  obtain ⟨U, hU, hleftU, hrightU⟩ := exists_cover_neighbour_mask j l' q'
  have hentryT := hcost own T l q hT hleftT hrightT
  have hentryU := hcost own U l' q' hU hleftU hrightU
  have hdiameter := rank_certification_signed_side_diameter hSigned hE hn hr own j T U hT hU
  have hlow : ((signedOcc (if own then insert j T else T) j).2.1.length : ℚ) <
      ((signedOcc (if own then insert j U else U) j).2.1.length : ℚ) + 62 * (lengths j : ℚ) := by
    exact_mod_cast hdiameter.1
  have hhigh : ((signedOcc (if own then insert j U else U) j).2.1.length : ℚ) <
      ((signedOcc (if own then insert j T else T) j).2.1.length : ℚ) + 62 * (lengths j : ℚ) := by
    exact_mod_cast hdiameter.2
  have hpos : (0 : ℚ) < lengths j :=
    Nat.cast_pos.mpr (rank_certification_signed_period_length_pos hSigned hn hr j)
  constructor
  · rw [← hentryT, ← hentryU]
    apply (div_lt_iff₀ hpos).mpr
    simpa only [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos)] using hlow
  · rw [← hentryT, ← hentryU]
    apply (div_lt_iff₀ hpos).mpr
    simpa only [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos)] using hhigh

end MeasureBounds

end BurnsideX.Proof
