/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# A smooth partition subordinate to a finite open cover (`lem:cover#smooth-partition`)

For a compact `K ⊆ ℝⁿ` covered by finitely many open sets `U i`, there are smooth, nonnegative,
compactly supported functions `η i` with `tsupport (η i) ⊆ U i`, `∑ i, η i ≤ 1` everywhere and
`∑ i, η i = 1` on an open neighbourhood `V` of `K`.

The proof picks an open `V ⊇ K` with compact closure inside `⋃ i, U i`, and an open `B ⊇ closure V`
with compact closure. A smooth partition of unity on the closed set `closure V` subordinate to the
cover `U i ∩ B` (`SmoothPartitionOfUnity.exists_isSubordinate`) then has all the properties: its
functions are supported in `U i ∩ B`, hence compactly; they are nonnegative; their (finite) sum is
at most one everywhere and equal to one on `closure V ⊇ V`. The case of an empty cover needs no
separate treatment (then `V = ∅`).
-/

public section

open scoped ContDiff

namespace PLaplace.Paper

/-- `lem:cover#smooth-partition`: a smooth partition of unity near a compact
set, subordinate to a finite ambient open cover, with sum at most one everywhere. -/
theorem lem_cover.smooth_partition {n : ℕ} (K : Set (Fin n → ℝ)) (hK : IsCompact K) {N : ℕ}
    (U : Fin N → Set (Fin n → ℝ)) (hU : ∀ i, IsOpen (U i)) (hKU : K ⊆ ⋃ i, U i) :
    ∃ η : Fin N → (Fin n → ℝ) → ℝ,
      (∀ i, ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i) ∧ tsupport (η i) ⊆ U i ∧
        ∀ x, 0 ≤ η i x) ∧
      (∀ x, ∑ i, η i x ≤ 1) ∧
      ∃ V : Set (Fin n → ℝ), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, ∑ i, η i x = 1 := by
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ :=
    exists_open_between_and_isCompact_closure hK (isOpen_iUnion hU) hKU
  obtain ⟨B, hBo, hVB, -, hBc⟩ :=
    exists_open_between_and_isCompact_closure hVc isOpen_univ (Set.subset_univ _)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (Fin n → ℝ))
    isClosed_closure (fun i => U i ∩ B) (fun i => (hU i).inter hBo) (by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hVU hx)
      exact Set.mem_iUnion.2 ⟨i, hi, hVB hx⟩)
  refine ⟨fun i x => f i x, fun i => ⟨?_, ?_, ?_, f.nonneg i⟩, fun x => ?_, V, hVo, hKV,
    fun x hx => ?_⟩
  · exact (f i).contMDiff.contDiff
  · exact hBc.of_isClosed_subset (isClosed_tsupport _)
      ((hf i).trans (Set.inter_subset_right.trans subset_closure))
  · exact (hf i).trans Set.inter_subset_left
  · rw [← finsum_eq_sum_of_fintype]
    exact f.sum_le_one x
  · rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (subset_closure hx)

end PLaplace.Paper

end
