/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import LeanPool.KalaiD5.Hanner.Basic
public import LeanPool.KalaiD5.LocalGeometry.PolarCubeSection

/-!
# Independent segments give Hanner polytopes; `2d` vertices give a cross-polytope

* `hannerIn_sum_segment`: for linearly independent `b : Fin k → E`, the Minkowski sum
  `∑ i, [-b i, b i]` is a Hanner polytope spanning `span (range b)` (for `k = 0` it is `{0}`);
  induction on `k` splitting off the last index, with the constructors `HannerIn.zero`,
  `HannerIn.interval` and `HannerIn.prod`.
* `hannerIn_convexHull_iUnion_segment`: for `k > 0`, the same for `conv ⋃ i, [-b i, b i]`, via
  `HannerIn.freeSum`.
* `CentralAt.hannerIn_of_ncard_extremePoints_eq`: a nonempty polytope centred at `0` with exactly
  `2 * dim` vertices is the cross-polytope on `d` antipodal representatives, hence Hanner.

No finite dimension of `E` is assumed. Everything here is general: no reference to the
dimension-five ambient space.
-/

@[expose] public section

open Set Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Splitting off the last vector: `span (range b) = span (range (b ∘ castSucc)) ⊔ ℝ ∙ b (last k)`.
-/
private theorem span_range_castSucc_sup {k : ℕ} (b : Fin (k + 1) → E) :
    Submodule.span ℝ (Set.range b) =
      Submodule.span ℝ (Set.range (b ∘ Fin.castSucc)) ⊔ ℝ ∙ b (Fin.last k) := by
  have : Set.range b = Set.range (b ∘ Fin.castSucc) ∪ {b (Fin.last k)} := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j, rfl⟩) i
    · rintro (⟨j, rfl⟩ | rfl)
      · exact ⟨j.castSucc, rfl⟩
      · exact ⟨Fin.last k, rfl⟩
  rw [this, Submodule.span_union]

/-- The two summands of `span_range_castSucc_sup` are disjoint for independent `b`. -/
private theorem disjoint_span_castSucc {k : ℕ} {b : Fin (k + 1) → E} (hb : LinearIndependent ℝ b) :
    Disjoint (Submodule.span ℝ (Set.range (b ∘ Fin.castSucc))) (ℝ ∙ b (Fin.last k)) := by
  have := hb.disjoint_span_image (s := Set.range Fin.castSucc) (t := {Fin.last k})
    (by
      rw [Set.disjoint_singleton_right]
      rintro ⟨j, hj⟩
      exact (Fin.castSucc_lt_last j).ne hj)
  rwa [Set.image_singleton, ← Set.range_comp] at this

/-- The Minkowski sum of the segments `[-b i, b i]` over a linearly
independent family `b` is a Hanner polytope spanning `span (range b)`. For `k = 0` it is `{0}`. -/
theorem hannerIn_sum_segment {k : ℕ} (b : Fin k → E) (hb : LinearIndependent ℝ b) :
    HannerIn (Submodule.span ℝ (Set.range b)) (∑ i, segment ℝ (-b i) (b i)) := by
  induction k with
  | zero =>
    have h : Submodule.span ℝ (Set.range b) = ⊥ := by simp
    rw [h, Finset.univ_eq_empty, Finset.sum_empty, ← Set.singleton_zero]
    exact HannerIn.zero
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, span_range_castSucc_sup]
    exact HannerIn.prod (ih (b ∘ Fin.castSucc) (hb.comp _ (Fin.castSucc_injective _)))
      (HannerIn.interval (hb.ne_zero _)) (disjoint_span_castSucc hb)

/-- For `k > 0`, the convex hull of the segments `[-b i, b i]` over a
linearly independent family `b` (the cross-polytope on `b`) is a Hanner polytope spanning
`span (range b)`. -/
theorem hannerIn_convexHull_iUnion_segment {k : ℕ} (b : Fin k → E) (hb : LinearIndependent ℝ b)
    (hk : 0 < k) :
    HannerIn (Submodule.span ℝ (Set.range b)) (convexHull ℝ (⋃ i, segment ℝ (-b i) (b i))) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction n with
  | zero =>
    have h : Submodule.span ℝ (Set.range b) = ℝ ∙ b 0 := by simp [Set.range_unique]
    have hu : ⋃ i, segment ℝ (-b i) (b i) = segment ℝ (-b 0) (b 0) := by
      ext x
      simp
    rw [h, hu, (convex_segment _ _).convexHull_eq]
    exact HannerIn.interval (hb.ne_zero _)
  | succ n ih =>
    have hunion : ⋃ i, segment ℝ (-b i) (b i) =
        (⋃ i : Fin (n + 1), segment ℝ (-b i.castSucc) (b i.castSucc)) ∪
          segment ℝ (-b (Fin.last (n + 1))) (b (Fin.last (n + 1))) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      rw [Fin.exists_fin_succ']
    rw [hunion, ← convexHull_convexHull_union_left, span_range_castSucc_sup]
    exact HannerIn.freeSum (ih (b ∘ Fin.castSucc) (hb.comp _ (Fin.castSucc_injective _)))
      (HannerIn.interval (hb.ne_zero _)) (disjoint_span_castSucc hb)

/-- A polytope with antipodal representatives `v` is the convex hull of the segments
`[-v i, v i]`. -/
private theorem convexHull_iUnion_segment_eq {A : Set E} {ι : Type*} {v : ι → E}
    (hA : PolytopeSet A) (h : IsAntipodalReps A v) :
    convexHull ℝ (⋃ i, segment ℝ (-v i) (v i)) = A := by
  have hconv : Convex ℝ A := by
    obtain ⟨S, rfl⟩ := hA
    exact convex_convexHull ℝ _
  refine subset_antisymm (convexHull_min (Set.iUnion_subset fun i => ?_) hconv) ?_
  · exact hconv.segment_subset (h.neg_mem i) (h.mem i)
  · rw [← hA.convexHull_extremePoints, h.extremePoints_eq]
    refine convexHull_mono (union_subset ?_ ?_)
    · rintro _ ⟨i, rfl⟩
      exact Set.mem_iUnion.2 ⟨i, right_mem_segment _ _ _⟩
    · rintro x ⟨i, hi⟩
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      rw [← neg_neg x, ← hi]
      exact left_mem_segment _ _ _

/-- A set containing `0` has `vectorSpan A = span A`. -/
private theorem vectorSpan_eq_span_of_zero_mem {A : Set E} (h0 : (0 : E) ∈ A) :
    vectorSpan ℝ A = Submodule.span ℝ A := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ h0]
  simp

/-- A nonempty polytope centred at `0` whose number of vertices is twice
its dimension `d = finrank (vectorSpan A)` is a Hanner polytope spanning `span A`: it is the
cross-polytope on `d` antipodal representatives. -/
theorem CentralAt.hannerIn_of_ncard_extremePoints_eq {A : Set E} (hA : PolytopeSet A)
    (hc : CentralAt 0 A) (hne : A.Nonempty)
    (hn : (extremePoints ℝ A).ncard = 2 * Module.finrank ℝ (vectorSpan ℝ A)) :
    HannerIn (Submodule.span ℝ A) A := by
  have hA0 : A ≠ {0} := by
    rintro rfl
    rw [vectorSpan_singleton ℝ (0 : E), finrank_bot, extremePoints_singleton] at hn
    simp at hn
  obtain ⟨S, hSfin, hS⟩ := hc.exists_isAntipodalReps hA hA0
  have hSf : Finite S := hSfin.to_subtype
  have hcard : (extremePoints ℝ A).ncard = 2 * Nat.card S := by
    have hr : Set.range ((↑) : S → E) = S := Subtype.range_coe
    have hf : (Set.range ((↑) : S → E)).Finite := by rw [hr]; exact hSfin
    rw [hS.extremePoints_eq, Set.ncard_union_eq hS.disjoint hf hf.neg,
      Set.ncard_neg, hr, ← Nat.card_coe_set_eq, two_mul]
  have hd : Nat.card S = Module.finrank ℝ (vectorSpan ℝ A) := by omega
  have h0 : (0 : E) ∈ A := hc.center_mem hA.convex hne
  let e : S ≃ Fin (Nat.card S) := Finite.equivFin S
  let b : Fin (Nat.card S) → E := fun i => (e.symm i : E)
  have hrange : Set.range b = S := by
    ext x
    refine ⟨?_, fun hx => ⟨e ⟨x, hx⟩, ?_⟩⟩
    swap
    · change ((e.symm (e ⟨x, hx⟩) : S) : E) = x
      rw [Equiv.symm_apply_apply]
    rintro ⟨i, rfl⟩
    exact (e.symm i).property
  have hspan : Submodule.span ℝ A = Submodule.span ℝ (Set.range b) := by
    refine le_antisymm ?_ (Submodule.span_mono ?_)
    · refine Submodule.span_le.2 ?_
      rw [hS.convexHull_eq hA]
      refine convexHull_min (union_subset ?_ ?_) (Submodule.span ℝ (Set.range b)).convex
      · rw [Subtype.range_coe]
        exact fun x hx => Submodule.subset_span (by rw [hrange]; exact hx)
      · rintro x ⟨s, hs⟩
        have : -x ∈ Set.range b := by rw [hrange]; simp [← hs]
        simpa using (Submodule.neg_mem _ (Submodule.subset_span this))
    · rw [hrange]
      exact fun x hx => hS.mem ⟨x, hx⟩
  have hli : LinearIndependent ℝ b := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    change Nat.card S = Module.finrank ℝ (Submodule.span ℝ (Set.range b))
    rw [← hspan, ← vectorSpan_eq_span_of_zero_mem h0]
    exact hd
  have hk : 0 < Nat.card S := by
    have := (Set.ncard_pos (PolytopeSet.extremePoints_finite hA)).2
      (PolytopeSet.extremePoints_nonempty hA hne)
    omega
  have h := hannerIn_convexHull_iUnion_segment b hli hk
  have hU : (⋃ i, segment ℝ (-b i) (b i)) = ⋃ s : S, segment ℝ (-(s : E)) s :=
    e.symm.surjective.iUnion_comp fun s : S => segment ℝ (-(s : E)) s
  rw [hU, convexHull_iUnion_segment_eq hA hS, ← hspan] at h
  exact h

end KalaiD5
