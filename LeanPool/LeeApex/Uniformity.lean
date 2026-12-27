/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Tensor
public import LeanPool.LeeApex.Geometry.Choices

/-! A surjective linear map sends a uniform draw to a uniform draw. -/

@[expose] public section

noncomputable section
open Finset Module Thresholds.Clean
namespace Apex

open scoped Classical in
theorem uniform_image {K V W : Type} [Semiring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Finite V] (A : V →ₗ[K] W)
    (hs : Function.Surjective A) (S : Set W) : prob (A ⁻¹' S) = prob S := by
  choose u hu using hs
  let e : V ≃ W × A.ker :=
    { toFun := fun v => (A v, ⟨v - u (A v), by simp [LinearMap.mem_ker, hu]⟩)
      invFun := fun z => z.2.val + u z.1
      left_inv := fun v => sub_add_cancel v _
      right_inv := by
        rintro ⟨w, x⟩
        have hx : A x.val = 0 := x.property
        apply Prod.ext
        · simp [hx, hu]
        · apply Subtype.ext
          simp [hx, hu] }
  have he : A ⁻¹' S = e ⁻¹' (S ×ˢ (Set.univ : Set A.ker)) := by
    ext; simp [e]
  rw [he, Thresholds.Geo.prob_equiv]
  unfold prob
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_prod, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

variable {n : ℕ} {K H : Type} [CommSemiring K] [AddCommMonoid H] [Module K H] [Fintype H]

open scoped Classical in
theorem insert_value (v : Fin n → Dual K H) (c : H → K) (f : Fin 9 ↪ Fin n)
    {a : Fin n} (ha : outside f a) (i : Fin 3) :
    colours (tensor v c) f a i = v a (restrictRows (v ∘ f) c i) := by
  have hne : a ∉ (row i).image f := by
    rintro h
    obtain ⟨j, _, he⟩ := mem_image.mp h
    exact ha j he
  change (∑ g, c g * ∏ x ∈ insert a ((row i).image f), v x g) =
    v a (∑ g, (c g * ∏ j ∈ row i, v (f j) g) • g)
  rw [map_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [prod_insert hne, prod_image f.injective.injOn, map_smul, smul_eq_mul]
  ac_rfl

end Apex
