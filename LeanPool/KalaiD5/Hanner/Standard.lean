/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Basic
public import LeanPool.KalaiD5.Hanner.Basic

/-!
# Hanner polytopes: agreement with the standard family

The intrinsic form `HannerIn` / `Hanner` (`KalaiD5.Hanner.Basic`) agrees with the
definition "invertible linear image of a standard Hanner polytope":

* `StdHanner.hannerIn`: every standard Hanner polytope `H ⊆ Fin n → ℝ` satisfies `HannerIn ⊤ H`;
* `HannerIn.exists_stdHanner`: every `HannerIn V A` is the image of a standard Hanner polytope
  under an injective linear map with range `V`;
* `hanner_iff_exists_stdHanner`: `Hanner P` iff `P = e '' H` for a linear equivalence
  `e : (Fin n → ℝ) ≃ₗ[ℝ] E` and a standard `H`;
* `hanner_iff_exists_stdHanner_five`: the same in `E5`, with `n = 5`.

The last statement is used to restate the equality target with the standard family
(`KalaiD5.kalai_d5_equality_std` in `KalaiD5.Targets`).
-/

@[expose] public section

open Set
open scoped Pointwise

namespace KalaiD5

section Standard

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- In `Fin 1 → ℝ`, the box `[-1, 1]` is the segment between `-1` and `1`. -/
theorem Icc_neg_one_one_eq_segment :
    Set.Icc (-1 : Fin 1 → ℝ) 1 = segment ℝ (-1 : Fin 1 → ℝ) 1 := by
  set g := LinearMap.toSpanSingleton ℝ (Fin 1 → ℝ) 1
  have hseg : g '' segment ℝ (-1 : ℝ) 1 = segment ℝ (-1 : Fin 1 → ℝ) 1 := by
    simpa [g] using image_segment ℝ g.toAffineMap (-1 : ℝ) 1
  rw [← hseg, segment_eq_Icc (by norm_num)]
  ext x
  simp only [g, Set.mem_Icc, Pi.le_def, Unique.forall_iff, Set.mem_image,
    LinearMap.toSpanSingleton_apply]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨x default, ⟨by simpa using h₁, by simpa using h₂⟩, ?_⟩
    funext i
    simp [Subsingleton.elim i default]
  · rintro ⟨t, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨by simpa using h₁, by simpa using h₂⟩

/-- `f.coprod g` sends the product `A × B` to the sum `f '' A + g '' B`. -/
theorem image_coprod_prod {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (f : F →ₗ[ℝ] E) (g : G →ₗ[ℝ] E) (A : Set F) (B : Set G) :
    f.coprod g '' (A ×ˢ B) = f '' A + g '' B := by
  rw [← Set.image2_add, Set.image2_image_left, Set.image2_image_right, ← Set.image_prod]
  rfl

/-- `f.coprod g` sends `(A × {0}) ∪ ({0} × B)` to `f '' A ∪ g '' B`. -/
theorem image_coprod_prod_zero_union {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (f : F →ₗ[ℝ] E) (g : G →ₗ[ℝ] E) (A : Set F) (B : Set G) :
    f.coprod g '' ((A ×ˢ {0}) ∪ ({0} ×ˢ B)) = f '' A ∪ g '' B := by
  rw [Set.image_union, Set.prod_singleton, Set.singleton_prod, Set.image_image, Set.image_image]
  simp

/-- A Hanner polytope in `F` embeds by `inl` as a Hanner polytope spanning `range inl`. -/
theorem hannerIn_range_inl {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G]
    [Module ℝ G] {A : Set F} (h : HannerIn ⊤ A) :
    HannerIn (LinearMap.range (LinearMap.inl ℝ F G)) (LinearMap.inl ℝ F G '' A) := by
  simpa [Submodule.map_top] using h.map (LinearMap.inl ℝ F G) LinearMap.inl_injective

/-- A Hanner polytope in `G` embeds by `inr` as a Hanner polytope spanning `range inr`. -/
theorem hannerIn_range_inr {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G]
    [Module ℝ G] {B : Set G} (h : HannerIn ⊤ B) :
    HannerIn (LinearMap.range (LinearMap.inr ℝ F G)) (LinearMap.inr ℝ F G '' B) := by
  simpa [Submodule.map_top] using h.map (LinearMap.inr ℝ F G) LinearMap.inr_injective

/-- Every standard Hanner polytope is a Hanner polytope in the intrinsic sense
(first half of the agreement below). -/
theorem StdHanner.hannerIn {n : ℕ} {H : Set (Fin n → ℝ)} (h : StdHanner n H) :
    HannerIn ⊤ H := by
  induction h with
  | point =>
    rw [show (⊤ : Submodule ℝ (Fin 0 → ℝ)) = ⊥ from Subsingleton.elim _ _]
    exact .zero
  | interval =>
    have hspan : (ℝ ∙ (1 : Fin 1 → ℝ)) = ⊤ := by
      refine eq_top_iff.mpr fun x _ => Submodule.mem_span_singleton.mpr ⟨x default, ?_⟩
      funext i
      simp [Subsingleton.elim i default]
    rw [Icc_neg_one_one_eq_segment, ← hspan]
    exact .interval one_ne_zero
  | @prod n m A B _ _ ihA ihB =>
    have hP := HannerIn.prod (hannerIn_range_inl ihA) (hannerIn_range_inr ihB)
      LinearMap.disjoint_inl_inr
    rw [LinearMap.sup_range_inl_inr, ← image_coprod_prod, LinearMap.coprod_inl_inr,
      LinearMap.id_coe, Set.image_id] at hP
    exact (hanner_image_linearEquiv_iff _).mpr hP
  | @freeSum n m A B _ _ ihA ihB =>
    have hP := HannerIn.freeSum (hannerIn_range_inl ihA) (hannerIn_range_inr ihB)
      LinearMap.disjoint_inl_inr
    rw [LinearMap.sup_range_inl_inr, ← image_coprod_prod_zero_union, LinearMap.coprod_inl_inr,
      LinearMap.id_coe, Set.image_id] at hP
    exact (hanner_image_linearEquiv_iff _).mpr hP

/-- Gluing two embeddings of standard spaces with disjoint ranges along `finAppendLinearEquiv`. -/
theorem injective_coprod_comp_finAppend {n m : ℕ} {f : (Fin n → ℝ) →ₗ[ℝ] E}
    {g : (Fin m → ℝ) →ₗ[ℝ] E} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : Disjoint (LinearMap.range f) (LinearMap.range g)) :
    Function.Injective (f.coprod g ∘ₗ (finAppendLinearEquiv n m).symm.toLinearMap) := by
  rw [LinearMap.coe_comp]
  refine Function.Injective.comp ?_ (finAppendLinearEquiv n m).symm.injective
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range f g hfg,
    LinearMap.ker_eq_bot.mpr hf, LinearMap.ker_eq_bot.mpr hg, Submodule.prod_bot]

/-- Precomposing with `(finAppendLinearEquiv n m).symm` undoes the gluing of a set. -/
theorem image_comp_finAppend_symm {n m : ℕ} (k : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] E)
    (S : Set ((Fin n → ℝ) × (Fin m → ℝ))) :
    (k ∘ₗ (finAppendLinearEquiv n m).symm.toLinearMap) '' (finAppendLinearEquiv n m '' S) =
      k '' S := by
  rw [Set.image_image]
  simp

/-- Every intrinsic Hanner polytope spanning `V` is the image of a standard Hanner polytope under
an injective linear map with range `V`. -/
theorem HannerIn.exists_stdHanner {V : Submodule ℝ E} {A : Set E} (h : HannerIn V A) :
    ∃ (n : ℕ) (H : Set (Fin n → ℝ)) (f : (Fin n → ℝ) →ₗ[ℝ] E),
      StdHanner n H ∧ Function.Injective f ∧ LinearMap.range f = V ∧ A = f '' H := by
  induction h with
  | zero =>
    refine ⟨0, {0}, 0, .point, fun x y _ => Subsingleton.elim x y, LinearMap.range_zero, ?_⟩
    simp
  | @interval v hv =>
    refine ⟨1, Set.Icc (-1) 1, LinearMap.toSpanSingleton ℝ E v ∘ₗ LinearMap.proj 0,
      .interval, ?_, ?_, ?_⟩
    · intro x y hxy
      have h0 : x 0 = y 0 := smul_left_injective ℝ hv hxy
      funext i
      rwa [Subsingleton.elim i 0]
    · rw [LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr fun t => ⟨fun _ => t, rfl⟩),
        ← LinearMap.span_singleton_eq_range]
    · rw [Icc_neg_one_one_eq_segment]
      simpa using (image_segment ℝ (LinearMap.toSpanSingleton ℝ E v ∘ₗ
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).toAffineMap (-1) 1).symm
  | @prod V W A B _ _ hVW ihA ihB =>
    obtain ⟨n, H₁, f, hH₁, hf, rfl, rfl⟩ := ihA
    obtain ⟨m, H₂, g, hH₂, hg, rfl, rfl⟩ := ihB
    refine ⟨n + m, _, _, hH₁.prod hH₂, injective_coprod_comp_finAppend hf hg hVW, ?_, ?_⟩
    · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), LinearMap.range_coprod]
    · rw [image_comp_finAppend_symm, image_coprod_prod]
  | @freeSum V W A B _ _ hVW ihA ihB =>
    obtain ⟨n, H₁, f, hH₁, hf, rfl, rfl⟩ := ihA
    obtain ⟨m, H₂, g, hH₂, hg, rfl, rfl⟩ := ihB
    refine ⟨n + m, _, _, hH₁.freeSum hH₂, injective_coprod_comp_finAppend hf hg hVW, ?_, ?_⟩
    · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), LinearMap.range_coprod]
    · rw [image_comp_finAppend_symm, LinearMap.image_convexHull, image_coprod_prod_zero_union]

/-- **Agreement with the standard definition**: `P` is a
Hanner polytope in the intrinsic sense iff it is an invertible linear image of a standard Hanner
polytope. -/
theorem hanner_iff_exists_stdHanner {P : Set E} :
    Hanner P ↔ ∃ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ] E) (H : Set (Fin n → ℝ)),
      StdHanner n H ∧ P = e '' H := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨n, H, f, hH, hf, hrange, rfl⟩ := HannerIn.exists_stdHanner h
    exact ⟨n, LinearEquiv.ofBijective f ⟨hf, LinearMap.range_eq_top.mp hrange⟩, H, hH, rfl⟩
  · rintro ⟨n, e, H, hH, rfl⟩
    exact (hanner_image_linearEquiv_iff e).mpr hH.hannerIn

/-- Agreement with the standard definition in `E5`: there the standard Hanner polytope is
five-dimensional. -/
theorem hanner_iff_exists_stdHanner_five {Q : Set E5} :
    Hanner Q ↔ ∃ (e : (Fin 5 → ℝ) ≃ₗ[ℝ] E5) (H : Set (Fin 5 → ℝ)),
      StdHanner 5 H ∧ Q = e '' H := by
  rw [hanner_iff_exists_stdHanner]
  refine ⟨?_, fun ⟨e, H, hH, hQ⟩ => ⟨5, e, H, hH, hQ⟩⟩
  rintro ⟨n, e, H, hH, hQ⟩
  obtain rfl : n = 5 := by
    simpa using e.finrank_eq
  exact ⟨e, H, hH, hQ⟩

end Standard

end KalaiD5
