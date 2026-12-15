/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.GoodScale
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Shift

/-!
# The crossing event `E(s, n)`, the deficient-path event, and their translates

* `crossEvent m₀ b K s n`: `E(s, n)`, a lattice path from the column `x = 0` to the
  column `x = n` inside `D(s, n) = {-n ≤ x ≤ 2n, |r| ≤ 8s}` with cost below `m₀ n + K s`;
* `defEvent m₀ aL aR b A R ε L s`: the deficient-path event, a lattice path inside
  `{|x| ≤ A L, |r| ≤ R s}` with `H_+ < -εs` or `H_- < -εs`;
* `segCost_comp_edgeShift`, `measure_preimage_comp_edgeShift`: costs of translated paths and the
  translation invariance of the i.i.d. law;
* `measure_famI_le`, `measure_famII_le`: the type (i) and type (ii) block events
  are contained in translates of these two events.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge

/-! ### Translated paths -/

theorem grid_adj_add_iff {x y : ℤ × ℤ} (v : ℤ × ℤ) : grid.Adj (x + v) (y + v) ↔ grid.Adj x y :=
  (shiftIso v).map_adj_iff

theorem grid_adj_sub_iff {x y : ℤ × ℤ} (v : ℤ × ℤ) : grid.Adj (x - v) (y - v) ↔ grid.Adj x y := by
  rw [← grid_adj_add_iff v]
  simp

theorem comp_edgeShift_toEdge (ω : Config) (v : ℤ × ℤ) {x y : ℤ × ℤ} (h : grid.Adj x y) :
    (ω ∘ edgeShift v) (toEdge x y) = ω (toEdge (x + v) (y + v)) := by
  have h' : grid.Adj (x + v) (y + v) := (grid_adj_add_iff v).2 h
  simp only [Function.comp_apply]
  congr 1
  apply Subtype.ext
  rw [coe_edgeShift, coe_toEdge h, coe_toEdge h']
  simp

/-- The cost of a translated segment of a lattice path. -/
theorem segCost_comp_edgeShift (ω : Config) (v : ℤ × ℤ) (z : ℕ → ℤ × ℤ) {i l : ℕ}
    (hz : ∀ k < l, grid.Adj (z (i + k)) (z (i + k + 1))) :
    segCost (ω ∘ edgeShift v) (fun k => z (i + k) - v) 0 l = segCost ω z i (i + l) := by
  unfold segCost
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.sub_zero, zero_add, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have h' : grid.Adj (z (i + k) - v) (z (i + (k + 1)) - v) := (grid_adj_sub_iff v).2 (hz k hk)
  rw [comp_edgeShift_toEdge ω v h']
  simp only [sub_add_cancel]
  rfl

/-- Lattice translations preserve the i.i.d. law. -/
theorem measure_preimage_comp_edgeShift {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (v : ℤ × ℤ) (S : Set Config) :
    P ((fun ω : Config => ω ∘ edgeShift v) ⁻¹' S) = P S := by
  have := (measurePreserving_edgeShift v hP).measure_preimage_equiv S
  simpa [coe_compEquiv] using this

theorem rc_sub (b : ℝ) (y v : ℤ × ℤ) : rc b (y - v) = rc b y - rc b v := by
  simp only [rc, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

theorem linZ_sub_sub (m₀ a b : ℝ) (y y' v : ℤ × ℤ) :
    linZ m₀ a b (y' - v) - linZ m₀ a b (y - v) = linZ m₀ a b y' - linZ m₀ a b y := by
  simp only [linZ, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

/-! ### The two events -/

/-- The region `D(s, n) = {-n ≤ x ≤ 2n, |r| ≤ 8s}`. -/
def DRegion (b : ℝ) (s n : ℕ) : Set (ℤ × ℤ) :=
  {y | -(n : ℤ) ≤ y.1 ∧ y.1 ≤ 2 * n ∧ |rc b y| ≤ 8 * s}

/-- **The event `E(s, n)`**: a lattice path from the column `x = 0` to the column
`x = n` inside `D(s, n)` with cost below `m₀ n + K s`. -/
def crossEvent (m₀ b K : ℝ) (s n : ℕ) : Set Config :=
  {ω | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), IsLPath z l ∧ (z 0).1 = 0 ∧ (z l).1 = n ∧
    (∀ k ≤ l, z k ∈ DRegion b s n) ∧ segCost ω z 0 l < m₀ * n + K * s}

/-- **The deficient-path event**: a lattice path inside `{|x| ≤ A L, |r| ≤ R s}` with
`H_+ < -εs` or `H_- < -εs`, where `H_± = t(P) - f_±(ΔP)` and `f_± = linZ m₀ a_±`. -/
def defEvent (m₀ aL aR b A R ε : ℝ) (L s : ℕ) : Set Config :=
  {ω | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), IsLPath z l ∧
    (∀ k ≤ l, |((z k).1 : ℝ)| ≤ A * L ∧ |rc b (z k)| ≤ R * s) ∧
    (segCost ω z 0 l < linZ m₀ aR b (z l) - linZ m₀ aR b (z 0) - ε * s ∨
      segCost ω z 0 l < linZ m₀ aL b (z l) - linZ m₀ aL b (z 0) - ε * s)}

/-! ### The block events are translates -/

/-- A type (i) block event is contained in a translate of the Lemma 8 event with `A = R = 4`. -/
theorem pathEvent_famI_subset (m₀ aL aR b : ℝ) (L s : ℕ) (η : ℝ) (p : ℤ × ℤ) :
    pathEvent (famI m₀ aL aR b L s η p) ⊆
      (fun ω : Config => ω ∘ edgeShift (vpos b L s p)) ⁻¹' defEvent m₀ aL aR b 4 4 η L s := by
  rintro ω ⟨w, ⟨z, n, i, j, ⟨hz, hsimp, hij, hjn, hblock⟩, hw1, hw2⟩, hlt⟩
  set v := vpos b L s p with hv
  have hcost : ∑ e ∈ w.1, (ω e : ℝ) = segCost ω z i j := by
    rw [hw1]; exact sum_segEdges hz hsimp ω hjn
  rw [hcost] at hlt
  have hji : i + (j - i) = j := by omega
  have hc := segCost_comp_edgeShift ω v z (i := i) (l := j - i)
    (fun k hk => hz (i + k) (by omega))
  rw [hji] at hc
  refine ⟨fun k => z (i + k) - v, j - i, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · exact (grid_adj_sub_iff v).2 (hz (i + k) (by omega))
  · obtain ⟨h1, h2⟩ := hblock (i + k) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · have e1 : (((z (i + k) - v).1 : ℤ) : ℝ) = (((z (i + k)).1 - p.1 * L : ℤ) : ℝ) := by
        simp [hv, vpos]
      rw [e1]
      have : |(((z (i + k)).1 - p.1 * L : ℤ) : ℝ)| ≤ ((4 * L : ℤ) : ℝ) := by
        rw [← Int.cast_abs]; exact_mod_cast h1
      simpa using this
    · rw [rc_sub]; exact h2
  · change segCost (ω ∘ edgeShift v) (fun k => z (i + k) - v) 0 (j - i) < _ ∨
      segCost (ω ∘ edgeShift v) (fun k => z (i + k) - v) 0 (j - i) < _
    rw [hc]
    simp only [Nat.add_zero]
    rw [linZ_sub_sub, linZ_sub_sub, hji]
    rcases hw2 with h | h <;> rw [h] at hlt
    · exact Or.inl hlt
    · exact Or.inr hlt

/-- A type (ii) block event is contained in a translate of `E(s, L)`. -/
theorem pathEvent_famII_subset (m₀ b : ℝ) (L s : ℕ) (K : ℝ) (p : ℤ × ℤ) :
    pathEvent (famII m₀ b L s K p) ⊆
      (fun ω : Config => ω ∘ edgeShift (vpos b L s (p + (1, 0)))) ⁻¹' crossEvent m₀ b K s L := by
  rintro ω ⟨w, ⟨z, n, i, j, ⟨hz, hsimp, hij, hjn, hreg⟩, hzi, hzj, hw1, hw2⟩, hlt⟩
  set v := vpos b L s (p + (1, 0)) with hv
  have hv1 : v.1 = (p.1 + 1) * L := by simp [hv, vpos]
  have hcost : ∑ e ∈ w.1, (ω e : ℝ) = segCost ω z i j := by
    rw [hw1]; exact sum_segEdges hz hsimp ω hjn
  rw [hcost, hw2] at hlt
  have hji : i + (j - i) = j := by omega
  have hc := segCost_comp_edgeShift ω v z (i := i) (l := j - i)
    (fun k hk => hz (i + k) (by omega))
  rw [hji] at hc
  refine ⟨fun k => z (i + k) - v, j - i, fun k hk => ?_, ?_, ?_, fun k hk => ?_, ?_⟩
  · exact (grid_adj_sub_iff v).2 (hz (i + k) (by omega))
  · simp only [Nat.add_zero, Prod.fst_sub, hzi, hv1, sub_self]
  · simp only [hji, Prod.fst_sub, hzj, hv1]; ring
  · obtain ⟨-, h1, h2, h3⟩ := hreg (i + k) (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_sub]; linarith
    · simp only [Prod.fst_sub]; linarith
    · rw [rc_sub]; exact h3
  · change segCost (ω ∘ edgeShift v) (fun k => z (i + k) - v) 0 (j - i) < _
    rw [hc]; exact hlt

theorem measure_famI_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (m₀ aL aR b : ℝ) (L s : ℕ) (η : ℝ) (p : ℤ × ℤ) :
    P (pathEvent (famI m₀ aL aR b L s η p)) ≤ P (defEvent m₀ aL aR b 4 4 η L s) :=
  (measure_mono (pathEvent_famI_subset m₀ aL aR b L s η p)).trans_eq
    (measure_preimage_comp_edgeShift hP _ _)

theorem measure_famII_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (m₀ b : ℝ) (L s : ℕ) (K : ℝ) (p : ℤ × ℤ) :
    P (pathEvent (famII m₀ b L s K p)) ≤ P (crossEvent m₀ b K s L) :=
  (measure_mono (pathEvent_famII_subset m₀ b L s K p)).trans_eq
    (measure_preimage_comp_edgeShift hP _ _)

end AhlbergHoffman.R413
