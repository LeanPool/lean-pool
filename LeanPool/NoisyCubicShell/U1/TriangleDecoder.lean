/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TriangleTargetCode
public import LeanPool.NoisyCubicShell.U1.TrianglePartitionEnvelope

/-! # Triangle Decoder -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- A received word indexed by precisely the physical column positions of the open triangle.
-/
abbrev TriangleOutput (N : ℕ) :=
  ↥(triangleGrid N) → Bit

/-- The output pattern of an exact clean bottom word. -/
def triangleReadout {N : ℕ} (u : Child N) : TriangleOutput N := fun p =>
  decodeTriangleRow (finitelySupported u) p.val.2 p.val.1

/-- The Hamming disagreement count for the native local triangle detector. -/
def triangleHamming {N : ℕ} (y : TriangleOutput N) (u : Child N) : ℕ :=
  (univ.filter (fun p => y p ≠ triangleReadout u p)).card

theorem triangleHamming_has_min {N : ℕ} (y : TriangleOutput N) :
    ∃ u : Child N, ∀ v : Child N, triangleHamming y u ≤ triangleHamming y v :=
  by
  have h :=
    Set.exists_min_image (Set.univ : Set (Child N)) (triangleHamming y) (Set.toFinite _)
      Set.univ_nonempty
  obtain ⟨u, _, hu⟩ := h
  exact ⟨u, fun v => hu v (by simp)⟩

/-- Choose a nearest admissible clean word, with arbitrary deterministic tie breaking. -/
def nearestTriangleWord {N : ℕ} (y : TriangleOutput N) : Child N :=
  Classical.choose (triangleHamming_has_min y)

theorem nearestTriangleWord_min {N : ℕ} (y : TriangleOutput N) (u : Child N) :
    triangleHamming y (nearestTriangleWord y) ≤ triangleHamming y u :=
  Classical.choose_spec (triangleHamming_has_min y) u

/-- Finite mass of an event; no independence between detector coordinates is assumed here. -/
def finiteEventMass {Q : Type*} [Fintype Q] (μ : Q → ℝ) (event : Q → Prop) : ℝ := by
  classical exact ∑ q, if event q then μ q else 0

/-- One local target bit read with the nearest-codeword strategy. -/
def nearestTargetError {N : ℕ} (r : ℕ) (u : Child N) (μ : TriangleOutput N → ℝ) : ℝ :=
  finiteEventMass μ (fun y => codeTargetBit r (nearestTriangleWord y) ≠ codeTargetBit r u)

/-- The probability mass of a pairwise contest in which a competitor wins or ties. -/
def triangleContest {N : ℕ} (u v : Child N) (μ : TriangleOutput N → ℝ) : ℝ :=
  finiteEventMass μ (fun y => triangleHamming y v ≤ triangleHamming y u)

/-- All target-changing competitors in the actual triangular code. -/
def oppositeWords {N : ℕ} (r : ℕ) (u : Child N) : Finset (Child N) :=
  univ.filter (fun v => codeTargetBit r v ≠ codeTargetBit r u)

theorem nearestTargetError_le_contests {N : ℕ} (r : ℕ) (u : Child N)
    (μ : TriangleOutput N → ℝ) (hμ : ∀ y, 0 ≤ μ y) :
    nearestTargetError r u μ ≤ ∑ v ∈ oppositeWords r u, triangleContest u v μ := by
  classical
  unfold nearestTargetError triangleContest finiteEventMass
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  by_cases h : codeTargetBit r (nearestTriangleWord y) ≠ codeTargetBit r u
  · rw [ite_eq_left h]
    have hh : nearestTriangleWord y ∈ oppositeWords r u := by simp [oppositeWords, h]
    have e :=
      single_le_sum (f := fun v : Child N =>
        @ite ℝ (triangleHamming y v ≤ triangleHamming y u) (Classical.propDecidable _) (μ y)
          0)
        (fun _ _ => by split <;> [exact hμ y; exact le_rfl]) hh
    rwa [ite_eq_left (nearestTriangleWord_min y u)] at e
  · rw [ite_eq_right h]
    exact sum_nonneg (fun _ _ => by split <;> [exact hμ y; exact le_rfl])

theorem triangleWeight_maximum (N : ℕ) (w : ℕ → ℕ → Bit) : triangleWeight N w ≤ (N + 1) ^ 2 :=
  by
  rw [triangleWeight_eq_grid]
  have hc : (triangleGrid N).card ≤ (N + 1) ^ 2 :=
    by
    have hs :=
      card_le_card
        (filter_subset (fun p : ℕ × ℕ => p.1 + 2 * p.2 ≤ N)
          (range (N + 1) ×ˢ range (N / 2 + 1)))
    change (triangleGrid N).card ≤ _ at hs
    simp only [card_product, card_range] at hs
    exact
      hs.trans
        (by
          rw [pow_two]
          exact Nat.mul_le_mul_left _ (by omega))
  exact
    (show (∑ p ∈ triangleGrid N, if w p.2 p.1 ≠ 0 then (1 : ℕ) else 0) ≤ (triangleGrid N).card
          by
          rw [card_eq_sum_ones]
          exact sum_le_sum (fun _ _ => by split <;> omega)).trans
      hc

theorem weight_le_side_mul_sqrt {N : ℕ} (u : Child N) :
    (codeWeight u : ℝ) / (N + 1 : ℝ) ≤ Real.sqrt (codeWeight u : ℝ) :=
  by
  let w := (codeWeight u : ℝ)
  let n := (N + 1 : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hmax : w ≤ n ^ 2 := by
    unfold w n codeWeight
    exact_mod_cast triangleWeight_maximum N (decodeTriangleRow (finitelySupported u))
  have hh : Real.sqrt w ≤ n := by
    calc
      _ ≤ Real.sqrt (n ^ 2) := Real.sqrt_le_sqrt hmax
      _ = n := by simp [Real.sqrt_sq_eq_abs, abs_of_pos hn]
  apply (div_le_iff₀ hn).2
  nlinarith [Real.sq_sqrt hw, mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg w)]

theorem sum_opposite_partition_le {N : ℕ} (r : ℕ) (u : Child N) (τ : ℝ) :
    ∑ v ∈ oppositeWords r u, Real.exp (-τ * (codeWeight (u - v) : ℝ)) ≤
      trianglePartition N τ :=
  by
  classical
  let D := (oppositeWords r u).image (fun v => u - v)
  have hi : Function.Injective (fun v : Child N => u - v) := fun _ _ e => sub_right_inj.mp e
  have hz (v : Child N) (h : v ∈ oppositeWords r u) : u - v ≠ 0 :=
    by
    intro e
    have e' := sub_eq_zero.mp e
    have hh := (mem_filter.mp h).2
    rw [e'] at hh
    exact hh rfl
  calc
    _ = ∑ q ∈ D, partitionAtom τ q :=
      by
      rw [sum_image (fun _ _ _ _ e => hi e)]
      exact sum_congr rfl fun v hv => by simp [partitionAtom, hz v hv]
    _ ≤ _ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => partitionAtom_nonneg τ q)

end
end U1.OpenFace
