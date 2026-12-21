/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.TransferTail.Moment
public import Mathlib.Topology.Instances.Matrix
import LeanPool.KPZDirectedLandscape.TASEP.TransferTail.Moment2
import LeanPool.KPZDirectedLandscape.TASEP.TransferTail.Propagation
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Probability.ConditionalProbability

/-! Entrywise convergence through the finite-set summation filter, with the floor fixed. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem tendsto_rectangle_sites_atTop (L : ℤ) :
    Tendsto (fun U : ℤ => (Finset.Icc L U).subtype (fun z => L ≤ z)) atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro U V hUV
    apply Finset.subtype_mono
    intro z hz
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hz
    exact Finset.mem_Icc.mpr ⟨hl, hu.trans hUV⟩
  · intro z
    exact ⟨z.val, Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨z.property, le_rfl⟩)⟩

open Classical in
theorem tendsto_rebasedMoment {N : ℕ} (t : ℝ≥0) (y : Config N) (L : ℤ)
    (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) :
    Tendsto (fun U : ℤ => rebasedMoment L U (bfpsTerminal t y)) atTop
      (𝓝 (bfpsMomentLimit t y)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hi := i.isLt
  let n : Fin N := ⟨N - 1, by omega⟩
  let f (z : ℤ) := virtualPolynomial i n z * bfpsTerminal t y z j
  have hin : i ≤ n := show i.val ≤ n.val by dsimp [n]; omega
  have hf : HasSum f (∑' z, f z) := hasSum_bfps_moment_entry t y L i n hin j (hL j)
  let s : Set ℤ := Ici L
  have he : s.indicator f = f := by
    funext z
    by_cases hz : z ∈ s
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]
      have hlt : z < L := lt_of_not_ge hz
      dsimp only [f]
      rw [bfpsTerminal_vanishes_below_rectangle t y j (hL j) hlt, mul_zero]
  have hsub : HasSum (f ∘ Subtype.val : s → ℝ) (∑' z, f z) := by
    rw [hasSum_subtype_iff_indicator, he]
    exact hf
  change Tendsto (fun v : Finset s => ∑ z ∈ v, f z.val) atTop (𝓝 (∑' z, f z)) at hsub
  refine (hsub.comp (tendsto_rectangle_sites_atTop L)).congr (fun U => ?_)
  change (∑ z ∈ (Finset.Icc L U).subtype (fun z => L ≤ z), f z.val) =
    ∑ z ∈ Finset.Icc L U, f z
  rw [Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem]
  exact fun z hz => (Finset.mem_Icc.mp hz).1

end KPZDirectedLandscape.TASEP
