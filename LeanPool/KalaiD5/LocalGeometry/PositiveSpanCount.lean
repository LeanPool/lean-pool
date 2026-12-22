/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Positive spanning modulo a subspace

* `finrank_add_one_le_finrank_add_ncard_notMem`: if the vectors `γ i`, `i ∈ s`, positively span a
  finite-dimensional real vector space `V` and `U ≠ ⊤` is a subspace, then
  `finrank V + 1 ≤ finrank U + #{i ∈ s | γ i ∉ U}`.

The proof projects to `V ⧸ U`: the images of the `γ i` with `i ∈ s`, `γ i ∉ U` span, so there are at
least `finrank (V ⧸ U)` of them, and if there were exactly that many they would be a basis, which
contradicts the positive relation for `-γ i₀`.
-/

@[expose] public section

open Module

namespace KalaiD5

/-- **Positive span count.** If the family `γ i`, `i ∈ s`, positively spans `V` (every `x` is a
nonnegative combination supported in `s`) and `U ≠ ⊤` is a subspace, then
`finrank V + 1 ≤ finrank U + #{i ∈ s | γ i ∉ U}`. -/
theorem finrank_add_one_le_finrank_add_ncard_notMem {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {γ : ι → V} {s : Set ι}
    (hspan : ∀ x : V, ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≠ 0 → i ∈ s) ∧
      x = ∑ i, c i • γ i)
    {U : Submodule ℝ V} (hU : U ≠ ⊤) :
    finrank ℝ V + 1 ≤ finrank ℝ U + {i | i ∈ s ∧ γ i ∉ U}.ncard := by
  classical
  set t : Finset ι := Finset.univ.filter fun i ↦ i ∈ s ∧ γ i ∉ U with ht
  have htn : {i | i ∈ s ∧ γ i ∉ U}.ncard = t.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [ht]
  rw [htn]
  set π := U.mkQ
  have hdim := Submodule.finrank_quotient_add_finrank U
  have hpos : 0 < finrank ℝ (V ⧸ U) := by
    rw [Module.finrank_pos_iff, Submodule.Quotient.nontrivial_iff]; exact hU
  have hcomb : ∀ x : V, ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ π x = ∑ i ∈ t, c i • π (γ i) := by
    intro x
    obtain ⟨c, hc0, hcs, rfl⟩ := hspan x
    refine ⟨c, hc0, ?_⟩
    rw [map_sum]
    simp only [map_smul]
    rw [← Finset.sum_subset (Finset.subset_univ t)]
    intro i _ hit
    by_cases hci : c i = 0
    · simp [hci]
    · have his := hcs i hci
      have hU' : γ i ∈ U := by
        by_contra h; exact hit (by simp [ht, his, h])
      simp [π, (Submodule.Quotient.mk_eq_zero U).2 hU']
  have hspanQ : Submodule.span ℝ (Set.range fun i : t ↦ π (γ i)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y ↦ ?_
    obtain ⟨x, rfl⟩ := U.mkQ_surjective y
    obtain ⟨c, -, hx⟩ := hcomb x
    rw [hx, ← Finset.sum_coe_sort]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle : finrank ℝ (V ⧸ U) ≤ t.card := by
    have := finrank_range_le_card (R := ℝ) (b := fun i : t ↦ π (γ i))
    rw [Set.finrank, hspanQ, finrank_top] at this
    simpa using this
  by_contra hlt
  have heq : t.card = finrank ℝ (V ⧸ U) := by omega
  have hli : LinearIndependent ℝ fun i : t ↦ π (γ i) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspanQ.ge (by simp [heq])
  obtain ⟨i₀, hi₀⟩ : t.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨c, hc0, hc⟩ := hcomb (-γ i₀)
  have hrel : ∑ i : t, (c i + if (i : ι) = i₀ then 1 else 0) • π (γ i) = 0 := by
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_coe_sort t (fun i ↦ c i • π (γ i)), ← hc,
      Finset.sum_eq_single (⟨i₀, hi₀⟩ : t)
        (fun b _ hb ↦ ite_eq_right_iff.2 fun h ↦ absurd (Subtype.ext h) hb) (by simp)]
    simp [map_neg]
  have := Fintype.linearIndependent_iff.1 hli _ hrel ⟨i₀, hi₀⟩
  simp at this
  linarith [hc0 i₀]

end KalaiD5
