/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.Complete
public import LeanPool.KalaiD5.Rigidity.Skeleton
public import LeanPool.KalaiD5.Rigidity.Stress

/-!
# Coning a rigid framework

If a framework `B` on a finite set `Y` has `Row(B) = Eq(Y)` and `v ∉ aff Y`, then adding all bars
`{v, y}`, `y ∈ Y`, gives a framework with rowspace `Eq(Y ∪ {v})`. The proof counts dimensions: the
cone rows are independent modulo `Row(B)` (`linearIndependent_barRow_cone`), so the rowspace has
dimension `dim Eq(Y) + |Y|`, which is `dim Eq(Y ∪ {v})` by `finrank_eqLoads_add_choose`, and it is
contained in `Eq(Y ∪ {v})` by `rowspace_le_eqLoads`.

`rowspace_cone_eq_eqLoads` is the framework form, for an arbitrary real vector space and a finite
set `Y`; `rowspace_twoSkeleton_cone` is the polytope form, for the triangulated two-skeleton of a
polytope `Q` and `Y = V(Q)`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `v ∉ aff Y` and `Y` is finite and nonempty, adding `v` raises `dim W` by one. -/
private theorem finrank_vectorSpan_insert_of_notMem_affineSpan {Y : Set E} {v y₀ : E}
    (hY : Y.Finite) (hy₀ : y₀ ∈ Y) (hv : v ∉ affineSpan ℝ Y) :
    finrank ℝ (vectorSpan ℝ (insert v Y)) = finrank ℝ (vectorSpan ℝ Y) + 1 := by
  have hfd : FiniteDimensional ℝ (vectorSpan ℝ (insert v Y)) :=
    finite_vectorSpan_of_finite ℝ (hY.insert v)
  have hlt : vectorSpan ℝ Y < vectorSpan ℝ (insert v Y) := by
    refine lt_of_le_of_ne (vectorSpan_mono ℝ (Set.subset_insert v Y)) fun h => ?_
    have hmem : v -ᵥ y₀ ∈ vectorSpan ℝ (insert v Y) :=
      vsub_mem_vectorSpan ℝ (mem_insert _ _) (mem_insert_of_mem _ hy₀)
    rw [← h, ← direction_affineSpan] at hmem
    exact hv ((AffineSubspace.vsub_right_mem_direction_iff_mem
      (subset_affineSpan ℝ Y hy₀) v).1 hmem)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := finrank_vectorSpan_insert_le_set ℝ Y v
  omega

/-- Coning raises the dimension of `Eq` by `|Y|`, for `Y` finite and `v ∉ aff Y`. This and the
lemma above restate private lemmas of `KalaiD5/Rigidity/Complete.lean`; they can be merged once
those are made public. -/
private theorem finrank_eqLoads_insert_of_notMem_affineSpan {Y : Set E} {v : E} (hY : Y.Finite)
    (hv : v ∉ affineSpan ℝ Y) :
    finrank ℝ (eqLoads (insert v Y)) = finrank ℝ (eqLoads Y) + Y.ncard := by
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · rw [insert_empty_eq, eqLoads_singleton, eqLoads_empty]
    simp
  have hvY : v ∉ Y := fun h => hv (subset_affineSpan ℝ Y h)
  have h1 := finrank_eqLoads_add_choose hY
  have h2 := finrank_eqLoads_add_choose (hY.insert v)
  rw [finrank_vectorSpan_insert_of_notMem_affineSpan hY hy₀ hv,
    Set.ncard_insert_of_notMem hvY hY] at h2
  have h3 : ∀ k : ℕ, (k + 1 + 1).choose 2 = (k + 1) + (k + 1).choose 2 := fun k => by
    rw [Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right]
  rw [h3] at h2
  nlinarith [h1, h2]

/-- The framework form of the cone-rigidity lemma: if `Row(B) = Eq(Y)` for a framework `B` on a
finite set `Y`, and `v ∉ aff Y`, then `Row(B ∪ {{v, y} : y ∈ Y}) = Eq(Y ∪ {v})`. -/
theorem rowspace_cone_eq_eqLoads {Y : Set E} (hY : Y.Finite) {v : E} (hv : v ∉ affineSpan ℝ Y)
    {B : Set (Sym2 E)} (hB : ∀ e ∈ B, ∀ z ∈ e, z ∈ Y) (hrow : rowspace B = eqLoads Y) :
    rowspace (B ∪ {e | ∃ y ∈ Y, e = s(v, y)}) = eqLoads (insert v Y) := by
  classical
  have hsupp : ∀ e ∈ B ∪ {e | ∃ y ∈ Y, e = s(v, y)}, ∀ z ∈ e, z ∈ insert v Y := by
    rintro e (he | ⟨y, hy, rfl⟩) z hz
    · exact mem_insert_of_mem _ (hB e he z hz)
    · rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ hy
  refine le_antisymm (rowspace_le_eqLoads hsupp) ?_
  have hvY : v ∉ Y := fun h => hv (subset_affineSpan ℝ Y h)
  have : FiniteDimensional ℝ (eqLoads Y) := finiteDimensional_eqLoads hY
  have : FiniteDimensional ℝ (eqLoads (insert v Y)) := finiteDimensional_eqLoads (hY.insert v)
  have : Fintype Y := hY.fintype
  have : FiniteDimensional ℝ (rowspace B) := hrow ▸ inferInstance
  have hBY : ∀ e ∈ B, ∀ z ∈ e, z ∈ Y → ∀ z' ∈ e, z' ∈ Y :=
    fun e he _ _ _ z' hz' => hB e he z' hz'
  have hLI := linearIndependent_barRow_cone hv hBY
  let b := Module.Free.chooseBasis ℝ (rowspace B)
  have hLI' := LinearIndependent.sumElim_of_quotient b.linearIndependent
    (fun y : Y => barRow s((y : E), v)) hLI
  let T := Submodule.span ℝ (Set.range (Sum.elim (fun i => (b i : E →₀ E))
    (fun y : Y => barRow s((y : E), v))))
  have hTle : T ≤ rowspace (B ∪ {e | ∃ y ∈ Y, e = s(v, y)}) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i | y, rfl⟩
    · exact rowspace_mono Set.subset_union_left (b i).property
    · exact Submodule.subset_span ⟨s(v, (y : E)), Or.inr ⟨y, y.property, rfl⟩, by
        rw [Sum.elim_inr, Sym2.eq_swap]⟩
  have hTrank : finrank ℝ T = finrank ℝ (eqLoads (insert v Y)) := by
    rw [finrank_eqLoads_insert_of_notMem_affineSpan hY hv, ← hrow, finrank_span_eq_card hLI',
      Fintype.card_sum, Module.finrank_eq_card_chooseBasisIndex]
    congr 1
    exact (Nat.card_eq_fintype_card (α := Y)).symm.trans (Nat.card_coe_set_eq Y)
  have hTle' : T ≤ eqLoads (insert v Y) := hTle.trans (rowspace_le_eqLoads hsupp)
  have hTeq := Submodule.eq_of_le_of_finrank_le hTle' hTrank.ge
  rw [← hTeq]
  exact hTle

/-- The polytope form of the cone-rigidity lemma: if the triangulated two-skeleton `B_Q` of a
polytope `Q` has `Row(B_Q) = Eq(V(Q))` and `v ∉ aff Q`, then coning `B_Q` over `v` has rowspace
`Eq(V(Q) ∪ {v})`. -/
theorem rowspace_twoSkeleton_cone {Q : Set E} (hQ : PolytopeSet Q) (a : ApexChoice Q)
    (hrow : rowspace (twoSkeleton Q a) = eqLoads (Set.extremePoints ℝ Q)) {v : E}
    (hv : v ∉ affineSpan ℝ Q) :
    rowspace (twoSkeleton Q a ∪ {e | ∃ y ∈ Set.extremePoints ℝ Q, e = s(v, y)}) =
      eqLoads (insert v (Set.extremePoints ℝ Q)) := by
  refine rowspace_cone_eq_eqLoads hQ.extremePoints_finite ?_
    (fun e he z hz => mem_extremePoints_of_mem_twoSkeleton he hz) hrow
  rwa [← affineSpan_convexHull, hQ.convexHull_extremePoints]

end KalaiD5
