/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Tensor

/-! Interpolation on the nine vertices allows the three row vectors to be
prescribed independently. Each row has two private vertices, one for each
summand in the construction. -/

@[expose] public section

namespace Apex
open Finset Module

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H] {v : Fin 9 → Dual K H}

private theorem interpolate (hv : LinearIndependent K v) (b : Fin 9 → K) :
    ∃ g : H, ∀ j, v j g = b j := by
  have hu := hv.map' (LinearMap.ltoFun K H K K)
    (LinearMap.ker_eq_bot.mpr LinearMap.coe_injective)
  let L : H →ₗ[K] (Fin 9 → K) := LinearMap.pi v
  have hs : Submodule.span K (LinearMap.range L : Set (Fin 9 → K)) = ⊤ := by
    rw [LinearMap.coe_range]
    exact span_flip_eq_top_iff_linearIndependent.mpr hu
  rw [Submodule.span_eq] at hs
  obtain ⟨g, hg⟩ := LinearMap.range_eq_top.mp hs b
  exact ⟨g, congrFun hg⟩

private def first : Finset (Fin 9) := {3, 5, 7}

private theorem private_vertices (i t : Fin 3) (ht : t ≠ i) :
    (∃ j ∈ row t, j ∉ row i ∧ j ∈ first) ∧ (∃ j ∈ row t, j ∉ row i ∧ j ∉ first) := by
  revert i t
  decide +kernel

variable [Fintype H]

private theorem isolated (i : Fin 3) (g : H) (hg : ∀ j ∈ row i, v j g ≠ 0)
    (hz : ∀ t, t ≠ i → ∃ j ∈ row t, v j g = 0) :
    Pi.single i g ∈ LinearMap.range (restrictRows v) := by
  classical
  let w := ∏ j ∈ row i, v j g
  have hw : w ≠ 0 := prod_ne_zero_iff.mpr hg
  refine ⟨fun x => if x = g then w⁻¹ else 0, ?_⟩
  funext t
  change (∑ x, ((if x = g then w⁻¹ else 0) * ∏ j ∈ row t, v j x) • x) = _
  simp only [ite_mul, zero_mul, ite_smul, zero_smul, sum_ite_eq', mem_univ,
    ite_true, Pi.single_apply]
  by_cases ht : t = i
  · subst t
    rw [ite_eq_left rfl, inv_mul_cancel₀ hw, one_smul]
  · obtain ⟨j, hj, hvj⟩ := hz t ht
    rw [prod_eq_zero hj hvj, mul_zero, zero_smul, ite_eq_right ht]

variable [Fintype K]

private theorem single_mem (hv : LinearIndependent K v) (hq : 6 ≤ Fintype.card K)
    (i : Fin 3) (g : H) : Pi.single i g ∈ LinearMap.range (restrictRows v) := by
  classical
  let values := (row i).image fun j => v j g
  have hcard : (insert 0 values).card < (univ : Finset K).card := by
    have hv' : values.card ≤ 4 := card_image_le.trans_eq (row_card i)
    have hi := card_insert_le (0 : K) values
    rw [card_univ]
    omega
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hcard
  have ha₀ : a ≠ 0 := fun h => ha (mem_insert.mpr (Or.inl h))
  have ha' (j) (hj : j ∈ row i) : v j g ≠ a :=
    fun h => ha (mem_insert.mpr (Or.inr (mem_image.mpr ⟨j, hj, h⟩)))
  let b (j : Fin 9) := if j ∈ row i then a else if j ∈ first then 0 else v j g
  obtain ⟨u, hu⟩ := interpolate hv b
  have h₁ : Pi.single i u ∈ LinearMap.range (restrictRows v) := by
    refine isolated i u ?_ ?_
    · intro j hj
      rw [hu, show b j = a from ite_eq_left hj]
      exact ha₀
    · intro t ht
      obtain ⟨j, hj, hji, hj'⟩ := (private_vertices i t ht).1
      exact ⟨j, hj, by rw [hu]; simp [b, hji, hj']⟩
  have h₂ : Pi.single i (g - u) ∈ LinearMap.range (restrictRows v) := by
    refine isolated i (g - u) ?_ ?_
    · intro j hj
      rw [map_sub, hu, show b j = a from ite_eq_left hj]
      exact sub_ne_zero.mpr (ha' j hj)
    · intro t ht
      obtain ⟨j, hj, hji, hj'⟩ := (private_vertices i t ht).2
      exact ⟨j, hj, by rw [map_sub, hu]; simp [b, hji, hj']⟩
  simpa only [← Pi.single_add, sub_add_cancel] using
    (LinearMap.range (restrictRows v)).add_mem h₂ h₁

theorem restrict_surjective {K H : Type} [Field K] [Fintype K] [AddCommGroup H]
    [Module K H] [Fintype H] (v : Fin 9 → Dual K H) (hv : LinearIndependent K v)
    (hq : 6 ≤ Fintype.card K) : Function.Surjective (restrictRows v) := by
  intro f
  apply LinearMap.mem_range.mp
  have he : ∑ i, Pi.single i (f i) = f := by
    funext t
    exact (Finset.sum_apply t univ (fun i => Pi.single i (f i))).trans
      (Fintype.sum_pi_single t f)
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => single_mem hv hq i (f i)

end Apex
