/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Path
public import LeanPool.EffectiveBGT.Operator

/-! # Smooth in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable {V : Set G} {w : G → ℕ} {cap : ℕ}

open Classical in
/-- The cutoff weight averaged against the one-step kernel. -/
def smooth (L : Local G) (A : Finset G) [Fintype (Window L A)]
    (V : Set G) (w : G → ℕ) (cap : ℕ) : Window L A → ℝ :=
  L.kernel A *ᵥ fun y => weight L A V w cap y.val

variable (h : L.Covered K A)
include h

open Classical in
theorem smooth_mem [Fintype (Window L A)] (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v)
    (x : Window L A) : smooth L A V w cap x ∈ Set.Icc (0 : ℝ) 1 := by
  have hn := card_pos h
  unfold smooth mulVec dotProduct
  constructor
  · apply sum_nonneg
    intro i _
    exact mul_nonneg (by simp only [kernel, of_apply]; split <;> positivity)
      (weight_mem h pos hw i.val).1
  · calc
      _ ≤ ∑ y : Window L A, if L.Edge A x y then (A.card : ℝ)⁻¹ else 0 := by
        apply sum_le_sum
        intro i _
        simp only [kernel, of_apply]
        split
        · exact mul_le_of_le_one_right (by positivity) (weight_mem h pos hw i.val).2
        · simp
      _ ≤ (A.card : ℝ) * (A.card : ℝ)⁻¹ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (row_card x)) (by positivity)
      _ = _ := by field_simp

open Classical in
theorem smooth_support [Fintype (Window L A)] (pos : 0 < cap)
    (hw : ∀ v ∈ V, 0 < w v) (small : V ⊆ L.power A 4)
    (x : Window L A) (nz : smooth L A V w cap x ≠ 0) :
    x.val ∈ L.power A 8 := by
  by_contra bad
  apply nz
  unfold smooth mulVec dotProduct
  apply sum_eq_zero
  intro y _
  by_cases hy : weight L A V w cap y.val = 0
  · simp [hy]
  have p := weight_support h pos hw small y.val hy
  have none : ¬ L.Edge A x y := by
    intro e
    obtain ⟨a, ha, m⟩ := reverse_edge h (x := x) (y := y) e
    exact bad (joined h p (letter ha h) (by decide) m)
  simp [kernel, none]

open Classical in
theorem smooth_one [Fintype (Window L A)] (x : Window L A) (hx : x.val ∈ L.power A 2) :
    smooth L A V w cap x = 1 := by
  have hn := card_pos h
  have ex : ∀ a ∈ A, ∃ y : Window L A, L.mul x a y := by
    intro a ha
    obtain ⟨z, hz, q⟩ := join h hx (letter ha h) (by decide)
    exact ⟨⟨z, pad h hz (by decide) (by decide)⟩, q⟩
  have : Nonempty (Window L A) := ⟨x⟩
  choose! f hf using ex
  let S := univ.filter (fun y : Window L A => L.Edge A x y)
  have eq : A.image f = S := by
    ext y
    constructor
    · intro e
      obtain ⟨a, ha, rfl⟩ := mem_image.mp e
      exact mem_filter.mpr ⟨mem_univ _, a, ha, hf a ha⟩
    · intro e
      obtain ⟨a, ha, m⟩ := (mem_filter.mp e).2
      exact mem_image.mpr ⟨a, ha, Subtype.ext (L.unique (hf a ha) m)⟩
  have inj : Set.InjOn f A := by
    intro a ha b hb e
    have pa := hf a ha
    rw [e] at pa
    obtain ⟨t, _, q⟩ := join h (inverse_power h hx (by decide)) (f b).property (by decide)
    exact (L.assoc (L.leftInv _) pa (L.left a) q).trans
      (L.assoc (L.leftInv _) (hf b hb) (L.left b) q).symm
  have card : S.card = A.card := by rw [← eq, card_image_of_injOn inj]
  unfold smooth mulVec dotProduct
  calc
    _ = ∑ y : Window L A, if L.Edge A x y then (A.card : ℝ)⁻¹ else 0 := by
      apply sum_congr rfl
      intro y _
      simp only [kernel, of_apply]
      split
      · rename_i e
        obtain ⟨a, ha, m⟩ := e
        rw [weight_one h (joined h hx (letter ha h) (by decide) m), mul_one]
      · rw [zero_mul]
    _ = 1 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, card]
      field_simp

end BGT.Local.Paths

namespace BGT.Local.Paths
open Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable {V : Set G} {w : G → ℕ} {cap : ℕ}

open Classical in
/-- Specialize the spectral estimate to the distance cutoff smoothed
with the original averaging kernel. The threshold is H⁻². -/
theorem first_cut (hK : 1 ≤ K.base) (h : L.Covered K A)
    (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v) (small : V ⊆ L.power A 4) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have u := smooth L A V w cap
    have D := H K ^ 2
    (∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1) ∧
    ∃ t : ℝ, (D : ℝ)⁻¹ ≤ t ∧ t ≤ 2 * (D : ℝ)⁻¹ ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        OpSq ((1 - P) * shift σ * P) ((4 * (H K : ℝ) * (D : ℝ) ^ 3) ^ 2 *
          ((∑ i, (u i - u (σ i)) ^ 2) * (A.card : ℝ)⁻¹)) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  exact ⟨fun x hx => smooth_one h x hx,
    operator_leakage hK h _ (smooth_mem h pos hw)
      (fun x nz => pad h (smooth_support h pos hw small x nz) (by decide) (by decide))
      _ (pow_pos (H_pos K) _)⟩
end BGT.Local.Paths
