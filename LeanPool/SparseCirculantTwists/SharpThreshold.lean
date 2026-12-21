/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SharpPrime
public import LeanPool.SparseCirculantTwists.SharpHamming

/-! Exact least degrees on the first three elementary abelian families. -/

@[expose] public section

noncomputable section
namespace Twist.Sharp

/-- Degrees attained by connected Cayley graphs with no strictly stable
nontrivial character, in the group - order exponent convention. -/
def obstructionDegrees (p k : ℕ) [NeZero p] : Set ℕ :=
  {d | ∃ T : Finset (Cube p k), (cayley T).Connected ∧ (cayley T).degree 0 = d ∧
    ∀ χ : Cube p k →+ ZMod (Fintype.card (Cube p k)), χ ≠ 0 → ¬CharStable T χ}

theorem degree_upper (p k : ℕ) [NeZero p] : k * (p - 1) ∈ obstructionDegrees p k :=
  ⟨jumps p k, connected, degree, fun _ h => hamming_no_stable h⟩

theorem prime_interval {p k d : ℕ} [Fact p.Prime] (hd : d ∈ obstructionDegrees p k) :
    (p - 1) * k ≤ d * (p / 2 + 1 - (p + 3) / 4) := by
  obtain ⟨T, hc, rfl, hn⟩ := hd
  rw [← forbidden_card]
  exact degree_lower hc hn

theorem binary_exact (k : ℕ) : IsLeast (obstructionDegrees 2 k) k := by
  refine ⟨by simpa using degree_upper 2 k, ?_⟩
  intro d hd
  simpa using prime_interval hd

theorem ternary_exact (k : ℕ) : IsLeast (obstructionDegrees 3 k) (2 * k) := by
  refine ⟨by simpa [mul_comm] using degree_upper 3 k, ?_⟩
  intro d hd
  have := prime_interval hd
  norm_num at this
  exact this

theorem quinary_exact (k : ℕ) : IsLeast (obstructionDegrees 5 k) (4 * k) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by simpa [mul_comm] using degree_upper 5 k, ?_⟩
  intro d hd
  have := prime_interval hd
  norm_num at this
  exact this

end Twist.Sharp
