/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints2
public import LeanPool.KPZDirectedLandscape.TASEP.Marginal.Events2
public import Mathlib.Topology.Basic
import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.Exhaustion
import LeanPool.KPZDirectedLandscape.TASEP.Law.Mass

/-! The BFPS signed mass equals one. The finite normalizers in BFPS (3.20)
are consequently nonzero for all sufficiently large upper endpoints. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem bfps_mass_one {N : ℕ} (t : ℝ≥0) (y : Config N) :
    (∑' A : ParticleArray N, if arrayInterlaces A then
      arrayTerminalWeight (bfpsTerminal t y) A else 0) = 1 := by
  let _ := law_isProbabilityMeasure t y
  calc
    _ = ∑' A : ParticleArray N, if arrayInterlaces A ∧
          (∃ x ∈ (Set.univ : Set (Config N)), arrayEdge A = x.val) then
          arrayTerminalWeight (bfpsTerminal t y) A else 0 := by
      apply tsum_congr
      intro A
      by_cases hA : arrayInterlaces A
      · have hx : ∃ x ∈ (Set.univ : Set (Config N)), arrayEdge A = x.val :=
          ⟨⟨arrayEdge A, strictAnti_arrayEdge A hA⟩, Set.mem_univ _, rfl⟩
        rw [ite_eq_left hA, ite_eq_left ⟨hA, hx⟩]
      · rw [ite_eq_right hA, ite_eq_right (fun h => hA h.1)]
    _ = (law t y).real Set.univ := bfps_edge_event t y Set.univ
    _ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]

open Classical in
theorem tendsto_bfps_normalizer {N : ℕ} (t : ℝ≥0) (y : Config N) (L : ℤ)
    (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) :
    Tendsto (fun U : ℤ => ∑ A ∈ rectangleArrays N L U with arrayInterlaces A,
      arrayTerminalWeight (bfpsTerminal t y) A) atTop (𝓝 1) := by
  simpa only [and_true, bfps_mass_one t y] using
    (tendsto_bfps_rectangle_sum t y L (fun _ => True) hL)

open Classical in
theorem eventually_bfps_normalizer_ne_zero {N : ℕ} (t : ℝ≥0) (y : Config N) (L : ℤ)
    (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) :
    ∀ᶠ U : ℤ in atTop, (∑ A ∈ rectangleArrays N L U with arrayInterlaces A,
      arrayTerminalWeight (bfpsTerminal t y) A) ≠ 0 := by
  exact (tendsto_bfps_normalizer t y L hL).eventually_mem
    (isClosed_singleton.isOpen_compl.mem_nhds (show (1 : ℝ) ∈ ({0} : Set ℝ)ᶜ from one_ne_zero))

end KPZDirectedLandscape.TASEP
