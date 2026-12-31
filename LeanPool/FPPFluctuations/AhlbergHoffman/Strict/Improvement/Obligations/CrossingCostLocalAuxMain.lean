/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAuxMeasure

/-!
# Helpers for `crossingCost_local`: the cost of the column in the grid world

Source: Part V, Sections 9.1 and 9.2. For a world `w` of the grid roads in which `G` and the walls
`W_i, W_{i+1}`
track their nominal lines, the cost `gCost` of the column `i` is unchanged by merging along the
strip
`I = {z | |ξ₁(z/n) - i| ≤ L}` with any other world `v`, once the two links `X_{i,k}` are
(`gCost_ae_ae`): the windows
`[i - 1, i + 3]` of `G` and `[-3, 3]` of the walls have tubes in `I`, the gauge windows of the walls
have radius `40`
about `ξ₁ = i, i + 1`, and the link squares of `link_locality` lie in `I` as soon as `L ≥ 1 + 2 R₀`.
The link
locality for the square is upgraded to the strip by `ae_ae_merge_of_subset`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The levels of the two rows on the walls lie in `[-2, 1]`. -/
theorem params_of_phase (π : RoadPair P g n) (φ : ℝ) (i : ℤ)
    (hex0 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((i : ℝ) • directionA g + φ • directionB g)) j = z)
    (hex1 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • (((i + 1 : ℤ) : ℝ) • directionA g + φ • directionB g))
      j = z)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) :
    Params π φ i (-2) 1 := by
  have hs := s_lt_quarter g
  have hs0 := s_pos' g
  refine ⟨wall_param φ i hex0, wall_param φ (i + 1) hex1, by linarith, by linarith, ?_, ?_⟩
  · intro upper
    rw [rowHeight_primaryRow]
    cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith
  · intro upper
    rw [rowHeight_primaryRow]
    push_cast
    cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith

/-- The cost of the column `i` in the grid world is almost surely unchanged by merging along the
strip.
-/
theorem gCost_ae_ae
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (φ : ℝ) (i : ℤ) (L : ℕ) (R₀ : ℝ)
    (hn : latticeConstant g ≤ (n : ℝ))
    (hex0 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((i : ℝ) • directionA g + φ • directionB g)) j = z)
    (hex1 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • (((i + 1 : ℤ) : ℝ) • directionA g + φ • directionB g))
      j = z)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hL41 : 41 ≤ L) (hLR : 1 + 2 * R₀ ≤ (L : ℝ))
    (htrack : ∀ c : RoadCopy (Bool × ℤ),
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ u : ℝ,
        ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u - (1 / (n : ℝ)) • toPlane c.shift -
          (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000)
    (hlink : ∀ k : ℤ,
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
        link π φ i k
          (mergeWorld
            {pt : Plane | |uyCoord g ((1 / (n : ℝ)) • pt) 0 - (i : ℝ) * (1 - (g.s : ℝ) ^ 2)| ≤ R₀ ∧
              |uyCoord g ((1 / (n : ℝ)) • pt) 1 - rowHeight g k| ≤ R₀} x y) = link π φ i k x)
    (hmeas : ∀ k : ℤ,
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      Measurable (link π φ i k)) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ v ∂(worldLaw P π.U (Bool × ℤ)),
      gCost π φ i (mergeWorld {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - (i : ℝ)| ≤
        (L : ℝ)} w v) =
        gCost π φ i w := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  set I : Set Plane := {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - (i : ℝ)| ≤ (L : ℝ)} with hI
  have hL41' : (41 : ℝ) ≤ L := by exact_mod_cast hL41
  have hl : ∀ k : ℤ, ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ v ∂(worldLaw P π.U (Bool × ℤ)),
      link π φ i k (mergeWorld I w v) = link π φ i k w := fun k =>
    ae_ae_merge_of_subset P F hPF π.U
      (linkSquare_subset_strip i i k (by simp) hLR) (link π φ i k) (hmeas k) (hlink k)
  -- tubes and gauge windows lie in the strip
  have hw0 : ∀ t : ℝ, |abCoord g (copyNominal g n (wall g n φ i) t) 0 - (i : ℝ)| = 0 := fun t => by
    rw [abCoord_copyNominal_wall φ i hex0 t]; simp
  have hw1 : ∀ t : ℝ, |abCoord g (copyNominal g n (wall g n φ (i + 1)) t) 0 - (i : ℝ)| = 1 :=
    fun t => by
    rw [abCoord_copyNominal_wall φ (i + 1) hex1 t]; simp
  have hIG : CopyWindowLocal.copyTube g n (longRoad g n) ((i : ℝ) - 1) ((i : ℝ) + 3) ⊆ I := by
    refine copyTube_subset_strip _ fun t ht => ?_
    rw [abCoord_copyNominal_long]
    have : |t - (i : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  have hI0 : CopyWindowLocal.copyTube g n (wall g n φ i) (-2 - 1) (1 + 1 + 1) ⊆ I := by
    refine copyTube_subset_strip _ fun t _ => ?_
    rw [hw0]; linarith
  have hI1 : CopyWindowLocal.copyTube g n (wall g n φ (i + 1)) (-2 - 1) (1 + 1 + 1) ⊆ I := by
    refine copyTube_subset_strip _ fun t _ => ?_
    rw [hw1]; linarith
  have hJ0 : ∀ k : ℤ, ⌊(-2 : ℝ)⌋ ≤ k → k ≤ ⌊(1 : ℝ)⌋ + 1 → gaugeWindow g n (wall g n φ i) k ⊆ I :=
    fun k _ _ => gaugeWindow_subset_strip _ k (by rw [hw0]; linarith)
  have hJ1 : ∀ k : ℤ, ⌊(-2 : ℝ)⌋ ≤ k → k ≤ ⌊(1 : ℝ)⌋ + 1 → gaugeWindow g n (wall g n φ (i + 1)) k ⊆
    I :=
    fun k _ _ => gaugeWindow_subset_strip _ k (by rw [hw1]; linarith)
  have hP := params_of_phase π φ i hex0 hex1 hφ0 hφ1
  filter_upwards [htrack (longRoad g n), htrack (wall g n φ i), htrack (wall g n φ (i + 1)),
    hl (primaryRow i false), hl (primaryRow i true)] with w hG hW0 hW1 hl0 hl1
  filter_upwards [hl0, hl1] with v hv0 hv1
  obtain ⟨κG, hκG⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (longRoad g n)
    (A := (i : ℝ) - 1) (B := (i : ℝ) + 3) (by linarith) I hIG w v hG
  obtain ⟨κ0, hκ0⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (wall g n φ i)
    (A := -2 - 1) (B := 1 + 1 + 1) (by norm_num) I hI0 w v hW0
  obtain ⟨κ1, hκ1⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (wall g n φ (i + 1))
    (A := -2 - 1) (B := 1 + 1 + 1) (by norm_num) I hI1 w v hW1
  exact gCost_shift ⟨hκG, hκ0, hκ1, hJ0, hJ1⟩ hP hv0 hv1

end AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux
