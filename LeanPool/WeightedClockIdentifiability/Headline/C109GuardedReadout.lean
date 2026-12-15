/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109CycleGram
public import LeanPool.WeightedClockIdentifiability.ObservationSeparation

/-! Recover the canonical transfer from the full two-amplitude table once
the wrong orientation branches have been excluded by the physical cycles. -/

@[expose] public section

open Matrix CXS61.SharedRankOneCycles CXS6106n.ObservationSeparation
open C109CycleReduction

namespace C109GuardedReadout

variable {E : Type*}

/-- An assignment preserves diagonals and the unordered directed pair at
each two-element support. -/
def Orientation (Z Z' : Matrix E E ℝ) : Prop :=
  (∀ i, Z' i i = Z i i) ∧
  ∀ i j, i ≠ j →
    (Z' i j = Z i j ∧ Z' j i = Z j i) ∨ (Z' i j = Z j i ∧ Z' j i = Z i j)

/-- A nonflat singleton response has a nonzero current–potential product. -/
theorem signal_ne_of_nonflat (data : ObservationTable E) (A B : Matrix E E ℝ)
    (j h : E → ℝ) (hAB : A = B + vecMulVec j h)
    (hv : ValidTable (· ≠ ·) data A B) (hn : NonflatTable (· ≠ ·) data) :
    ∀ i, signal j h i ≠ 0 := by
  intro i hz
  have hh := diagonal_signal A B j h hAB i
  rw [hz, sub_eq_zero] at hh
  apply hn.singleton i
  rw [← hv.singleton_obs1 i, ← hv.singleton_obs2 i, ← hh]
  unfold singletonObservation
  have h1 := hv.singleton_den1 i
  have h2 := hv.singleton_den2 i
  rw [div_self, div_self]
  · simpa only [mul_comm] using h2
  · simpa only [mul_one] using h1

/-- The same physical observation table fixes the signal and the complete
orientation data, including for a competitor outside the reference locus. -/
theorem normalized_orientation (data : ObservationTable E) (A B A' B' : Matrix E E ℝ)
    (j h j' h' : E → ℝ) (hAB : A = B + vecMulVec j h) (hAB' : A' = B' + vecMulVec j' h')
    (hv : ValidTable (· ≠ ·) data A B) (hv' : ValidTable (· ≠ ·) data A' B')
    (hn : NonflatTable (· ≠ ·) data) :
    (∀ i, signal j h i ≠ 0) ∧ signal j' h' = signal j h ∧
      Orientation (normalizedEntries B j h) (normalizedEntries B' j' h') := by
  have hg := signal_ne_of_nonflat data A B j h hAB hv hn
  have hg' := signal_ne_of_nonflat data A' B' j' h' hAB' hv' hn
  obtain ⟨hd, hm⟩ := table_unique (· ≠ ·) data A B A' B' hv hv' hn
  have hs : signal j' h' = signal j h := by
    funext i
    rw [← diagonal_signal A' B' j' h' hAB', ← diagonal_signal A B j h hAB,
      (hd i).1, (hd i).2]
  refine ⟨hg, hs, fun i ↦ ?_, fun i k hik ↦ ?_⟩
  · rw [normalized_diagonal, normalized_diagonal, hs, (hd i).2]
  · obtain ⟨hmA, hmB, _, _⟩ := hm i k hik
    have hMA : pairMinor A' i k = pairMinor A i k := by
      simpa only [pairMinor_eq, principalMinor₂] using hmA
    have hMB : pairMinor B' i k = pairMinor B i k := by
      simpa only [pairMinor_eq, principalMinor₂] using hmB
    have hsum := normalized_pair_sum A' B' j' h' hAB' hg' i k
    rw [hs, (hd i).2, (hd k).2, hMA, hMB, ← normalized_pair_sum A B j h hAB hg] at hsum
    have hp := normalized_entry_quadratic A' B' j' h' hAB' hg' i k
    rw [hs, (hd i).2, (hd k).2, hMA, hMB] at hp
    rcases (normalized_pair_roots_exact A B j h hAB hg i k _).mp hp with he | he
    · exact Or.inl ⟨he, by linarith only [hsum, he]⟩
    · exact Or.inr ⟨he, by linarith only [hsum, he]⟩

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The simultaneous wrong-orientation guard on the reference chart. -/
def Guarded (Z : Matrix (Edge P) (Edge P) ℝ) : Prop :=
  ∀ Z', Orientation Z Z' → Z' ≠ Z →
    ∀ h, cycleStack Z' cycle *ᵥ h = 0 → h a = 0

/-- On the guarded chart, identical readings force the canonical pencils
to agree. The second model has only the stated physical kernel constraint. -/
theorem canonical_pencils_equal (data : ObservationTable (Edge P))
    (A B A' B' : Matrix (Edge P) (Edge P) ℝ) (j h j' h' : Edge P → ℝ)
    (hAB : A = B + vecMulVec j h) (hAB' : A' = B' + vecMulVec j' h')
    (hv : ValidTable (· ≠ ·) data A B) (hv' : ValidTable (· ≠ ·) data A' B')
    (hn : NonflatTable (· ≠ ·) data) (hguard : Guarded (normalizedEntries B j h))
    (hc : cycleStack (normalizedEntries B' j' h') cycle *ᵥ h' = 0) :
    canonicalB B j h = canonicalB B' j' h' ∧ canonicalA B j h = canonicalA B' j' h' := by
  obtain ⟨hg, hs, hO⟩ := normalized_orientation data A B A' B' j h j' h' hAB hAB' hv hv' hn
  have hz : normalizedEntries B' j' h' = normalizedEntries B j h := by
    by_contra hne
    have hg' : ∀ i, signal j' h' i ≠ 0 := hs.symm ▸ hg
    exact (signal_factors_nonzero j' h' hg').2 a (hguard _ hO hne h' hc)
  exact ⟨by simp only [canonicalB, hs, hz], by simp only [canonicalA, hs, hz]⟩

end C109GuardedReadout

end
