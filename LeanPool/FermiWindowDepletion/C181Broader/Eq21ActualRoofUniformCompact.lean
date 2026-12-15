/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualRoofDecompactification
import Mathlib.Tactic.Positivity

/-! # Eq21 Actual Roof Uniform Compact -/

public section
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Pointwise Topology

namespace C181Broader

/-- A single fixed projected base of positive Haar measure, a true
zero floor, nonnegative heights and a convergent volume budget suffice
for a single compact bound on the actual roofs. Finite initial roofs
remain in the same sequence and are included explicitly. -/
theorem eq21_actual_roof_common_compact_of_convergent_volume {d : ℕ}
    (F : Set (Fin d → ℝ)) (hF : IsCompact F) (hpF : 0 < volume.real F)
    (K : ℕ → NonemptyCompacts ((Fin d → ℝ) × ℝ))
    (hKc : ∀ n, Convex ℝ (K n : Set ((Fin d → ℝ) × ℝ)))
    (hproj : ∀ n, Prod.fst '' (K n : Set ((Fin d → ℝ) × ℝ)) = F)
    (hFloor : ∀ n, F ×ˢ ({0} : Set ℝ) ⊆ (K n : Set ((Fin d → ℝ) × ℝ)))
    (hpos : ∀ n (q : (Fin d → ℝ) × ℝ), q ∈ (K n : Set ((Fin d → ℝ) × ℝ)) → 0 ≤ q.2)
    (p : ℝ) (hp : Tendsto (fun n => volume.real (K n : Set ((Fin d → ℝ) × ℝ))) atTop (𝓝 p)) :
    ∃ D : Set ((Fin d → ℝ) × ℝ), IsCompact D ∧ ∀ n, (K n : Set ((Fin d → ℝ) × ℝ)) ⊆ D := by
  have hV : ∀ᶠ n in atTop, volume.real (K n : Set ((Fin d → ℝ) × ℝ)) < p + 1 :=
    hp.eventually (Iio_mem_nhds (lt_add_one p))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hV
  let U : ℝ := ((d : ℝ) + 1) * (p + 1) / volume.real F
  let D := F ×ˢ Icc (0 : ℝ) U ∪ ⋃ i : Fin N, (K (i : ℕ) : Set ((Fin d → ℝ) × ℝ))
  refine ⟨D, (hF.prod isCompact_Icc).union
    (isCompact_iUnion (fun i : Fin N => (K (i : ℕ)).isCompact)), ?_⟩
  intro n x hx
  by_cases hn : n < N
  · exact Or.inr (mem_iUnion_of_mem ⟨n, hn⟩ hx)
  · have hv := eq21_actual_roof_height_of_volume F hF hpF
        (K n : Set ((Fin d → ℝ) × ℝ)) (K n).isCompact (hKc n) (hFloor n) x hx
    have hu : x.2 ≤ U := hv.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hN n (Nat.le_of_not_gt hn)).le (by positivity)) hpF.le)
    have hxF : x.1 ∈ F := hproj n ▸ mem_image_of_mem Prod.fst hx
    exact Or.inl ⟨hxF, hpos n x hx, hu⟩

end C181Broader
