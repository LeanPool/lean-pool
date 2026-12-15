/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkLocalAuxMain

/-!
# Helpers for `primaryBlockWalk_local`: the selected ends, the cost sum and the primary chain of a
block

Source: Part V, (9.3) and Sections 9.2, 9.4 and 9.5.

The columns `i` with `m b - 4 L ≤ i ≤ (m + 1) b + a₁ + 4 L` are the ones read by the sums `K_{h₀}`
at the four possible ends
of the blocks `m, m + 1` and by the primary chain over `[t_m, t_{m+1})`. For a window `[α, β']`
meeting
`[m b, (m + 1) b + a₁]`, the regions of all these columns lie in the tube of radius `40 L + 130`
about `[α, β'] A`
(`block_ae`), so for almost every `x` and `y`, the merge of `x` and `y` along this tube has the same
cost `Z_i` and the same
column walk for each such `i`; the six assertions of `primaryBlockWalk_local` follow.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
open AhlbergHoffman.Strict.Improvement.LinkLocalityAux

namespace AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- For `n` large the lattice constant is at most `n` and the lattice rounding of the wall origins
is at most `1/2`.
-/
theorem exists_scale_bound (g : RoadGeometry f) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → latticeConstant g ≤ n ∧ roundErr g n ≤ 1 / 2 := by
  obtain ⟨m, hm⟩ := exists_nat_ge
    (max (latticeConstant g) (4 * ‖(LinkLtTopAux.coords g : Plane →L[ℝ] (Fin 2 → ℝ))‖))
  refine ⟨⟨m + 1, Nat.succ_pos m⟩, fun n hn => ?_⟩
  have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by
    have h : m + 1 ≤ (n : ℕ) := hn
    exact_mod_cast h
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  refine ⟨(le_max_left _ _).trans (hm.trans (by linarith)), ?_⟩
  unfold roundErr
  rw [div_le_iff₀ hnpos]
  have h4 := (le_max_right _ _).trans (hm.trans (by linarith : (m : ℝ) ≤ n))
  linarith

/-- The sum `K_{h₀}` only reads the costs of the columns within `4 L` of `h₀`. -/
theorem endSum_congr (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (h₀ : ℤ) (x x' : World π.U BlockLabel)
    (h : ∀ i : ℤ, h₀ - blockR L ≤ i → i ≤ h₀ + blockR L → crossingCost π L φ i x' = crossingCost π
      L φ i x) :
    endSum π L φ h₀ x' = endSum π L φ h₀ x := by
  unfold endSum
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
  rw [h i h1 h2]

/-- The selection bit and the selected end only read the two sums at the possible ends. -/
theorem selected_congr (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x x' : World π.U BlockLabel)
    (h0 : endSum π L φ (m * blockLength L) x' = endSum π L φ (m * blockLength L) x)
    (h1 : endSum π L φ (m * blockLength L + blockShift L) x' = endSum π L φ (m * blockLength L +
      blockShift L) x) :
    selectedBit π L φ m x' = selectedBit π L φ m x ∧ selectedEnd π L φ m x' = selectedEnd π L φ m x
      := by
  unfold selectedBit selectedEnd
  rw [h0, h1]
  exact ⟨rfl, rfl⟩

/-- Almost surely, the merge along the tube leaves the selection bits, the selected ends, the cost
sum and the primary
chain of the block `m` unchanged. -/
theorem block_ae (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (hn : latticeConstant g ≤ n) (hr : roundErr g n ≤ 1
    / 2)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i
    = z)
    (α β' : ℝ) (hαβ : α ≤ β') (hα : α ≤ (((m + 1) * blockLength L + blockShift L : ℤ) : ℝ))
    (hβ : ((m * blockLength L : ℤ) : ℝ) ≤ β') (I : Set Plane)
    (hI : I = {z : Plane | ∃ τ ∈ Icc α β', ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ 40 *
    (L : ℝ) + 130})
    (htrack : ∀ c : RoadCopy (Bool × ℤ),
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), Tracks π c x)
    (hcomp : letI := worldMeasurableSpace π.U BlockLabel
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      MeasurePreserving (completionWorld π L .primary) (worldLaw P π.U BlockLabel) (worldLaw P π.U
      (Bool × ℤ))) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      selectedBit π L φ m (mergeWorld I x y) = selectedBit π L φ m x ∧
      selectedBit π L φ (m + 1) (mergeWorld I x y) = selectedBit π L φ (m + 1) x ∧
      selectedEnd π L φ m (mergeWorld I x y) = selectedEnd π L φ m x ∧
      selectedEnd π L φ (m + 1) (mergeWorld I x y) = selectedEnd π L φ (m + 1) x ∧
      ∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x),
          crossingCost π L φ i (mergeWorld I x y) =
        ∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x), crossingCost π L φ i
        x ∧
      primaryBlockWalk π L φ m (mergeWorld I x y) = primaryBlockWalk π L φ m x := by
  let := worldMeasurableSpace π.U BlockLabel
  have hbl : blockLength L = 24 * (L : ℤ) := rfl
  have hsh : blockShift L = 12 * (L : ℤ) := rfl
  have hrR : blockR L = 4 * (L : ℤ) := rfl
  have hB : (m + 1) * blockLength L = m * blockLength L + 24 * (L : ℤ) := by rw [hbl]; ring
  -- the point of the window nearest to the block range
  set B : ℤ := m * blockLength L with hBdef
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hα' : α ≤ (B : ℝ) + 36 * (L : ℝ) := by
    have h := hα
    have e : (m + 1) * blockLength L + blockShift L = B + 36 * (L : ℤ) := by rw [hB, hsh]; ring
    rw [e] at h
    push_cast at h
    exact h
  set τ₀ : ℝ := max α (B : ℝ) with hτ₀
  have hτ1 : α ≤ τ₀ := le_max_left _ _
  have hτ2 : (B : ℝ) ≤ τ₀ := le_max_right _ _
  have hτ3 : τ₀ ≤ β' := max_le hαβ hβ
  have hτ4 : τ₀ ≤ (B : ℝ) + 36 * (L : ℝ) := max_le hα' (by linarith)
  -- the columns read
  set Cols : Finset ℤ := Finset.Icc (B - 4 * (L : ℤ)) (B + 40 * (L : ℤ)) with hCols
  have hcol : ∀ i ∈ Cols, Region g n φ i I := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have hi1' : (B : ℝ) - 4 * (L : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have hi2' : (i : ℝ) ≤ (B : ℝ) + 40 * (L : ℝ) := by exact_mod_cast hi2
    refine region_of_ball φ i τ₀ (40 * (L : ℝ) + 130) I hφ0 hφ1 (hex i) (hex (i + 1)) ?_ ?_
    · have : |(i : ℝ) - τ₀| ≤ 40 * (L : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · rw [hI]
      intro z hz
      exact ⟨τ₀, ⟨hτ1, hτ3⟩, hz⟩
  have hae : ∀ i : ℤ, ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      i ∈ Cols → (crossingCost π L φ i (mergeWorld I x y) = crossingCost π L φ i x ∧
        columnWalk π L φ i (mergeWorld I x y) = columnWalk π L φ i x) := by
    intro i
    by_cases hi : i ∈ Cols
    · filter_upwards [column_ae_master F hPF π L φ i I hn hr hφ0 hφ1 (hex i) (hex (i + 1)) (hcol i
    hi) htrack
        hcomp] with x hx
      filter_upwards [hx] with y hy
      exact fun _ => hy
    · exact Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun y h => absurd h hi
  have hall : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel), ∀ i ∈ Cols,
      (crossingCost π L φ i (mergeWorld I x y) = crossingCost π L φ i x ∧
        columnWalk π L φ i (mergeWorld I x y) = columnWalk π L φ i x) := by
    filter_upwards [ae_all_iff.2 hae] with x hx
    filter_upwards [ae_all_iff.2 hx] with y hy i hi using hy i hi
  filter_upwards [hall] with x hx
  filter_upwards [hx] with y hy
  have hend : ∀ h₀ : ℤ, B ≤ h₀ → h₀ ≤ B + 36 * (L : ℤ) →
      endSum π L φ h₀ (mergeWorld I x y) = endSum π L φ h₀ x := by
    intro h₀ h1 h2
    refine endSum_congr π L φ h₀ x _ fun i hi1 hi2 => (hy i ?_).1
    simp only [hCols, Finset.mem_Icc]
    omega
  have hs0 := selected_congr π L φ m x (mergeWorld I x y) (hend _ le_rfl (by omega))
    (hend _ (by omega) (by omega))
  have hs1 := selected_congr π L φ (m + 1) x (mergeWorld I x y) (hend _ (by omega) (by omega))
    (hend _ (by omega) (by omega))
  have hsum : ∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x),
        crossingCost π L φ i (mergeWorld I x y) =
      ∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x), crossingCost π L φ i x
      := by
    refine Finset.sum_congr rfl fun i hi => (hy i ?_).1
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    have e1 := selectedEnd_mem π L φ m x
    have e2 := selectedEnd_mem π L φ (m + 1) x
    simp only [hCols, Finset.mem_Icc]
    omega
  have hwalk : primaryBlockWalk π L φ m (mergeWorld I x y) = primaryBlockWalk π L φ m x := by
    unfold primaryBlockWalk
    rw [hs0.2, hs1.2]
    refine chainWalk_congr _ _ fun i hi1 hi2 => (hy i ?_).2
    have e1 := selectedEnd_mem π L φ m x
    have e2 := selectedEnd_mem π L φ (m + 1) x
    simp only [hCols, Finset.mem_Icc]
    omega
  exact ⟨hs0.1, hs1.1, hs0.2, hs1.2, hsum, hwalk⟩

end AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux
