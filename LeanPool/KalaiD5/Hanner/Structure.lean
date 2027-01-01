/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.AffineTransport
public import LeanPool.KalaiD5.Geometry.Central
public import LeanPool.KalaiD5.Hanner.Basic

/-!
# Hanner polytopes are centred polytopes, full-dimensional in their span

Hanner polytopes are centrally symmetric full-dimensional polytopes. For `HannerIn V A` (the
intrinsic form of `KalaiD5.Hanner.Basic`), proved by induction on the derivation:

* `HannerIn.polytopeSet`, `HannerIn.subset`, `HannerIn.span_eq`, `HannerIn.affineSpan_eq`,
  `HannerIn.fullDim_preimage` (`FullDim` literally, for `A` pulled back to the type `↥V`),
  `HannerIn.centralAt` (`CentralAt 0 A`), `HannerIn.finite`;
* the zero-dimensional unit: `HannerIn.eq_singleton_zero` and `HannerIn.convexHull_zero_union`
  (the centre `0` lies in `A` by `CentralAt.center_mem`);
* the corollaries `Hanner.polytopeSet`, `Hanner.fullDim`, `Hanner.centralAt` and
  `hannerIn_span_iff`;
* the product with a transversal segment `HannerIn.add_segment_of_le_ker`;
* the centring lemmas `image_sub_eq_neg_vadd` and `centralAt_zero_image_sub_iff` for
  `P - c = (fun x => x - c) '' P`.

The recognition statements `exists_eq_segment` and `exists_pos_split` are not part of this file.
Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace KalaiD5

section Hanner

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Central symmetry about `0` says that `P` is closed under negation. -/
private theorem centralAt_zero_iff {P : Set E} : CentralAt 0 P ↔ ∀ x ∈ P, -x ∈ P := by
  simp [CentralAt, Equiv.pointReflection_apply]

/-! #### Polytope, containment and symmetry -/

/-- A Hanner polytope is a polytope. -/
theorem HannerIn.polytopeSet {V : Submodule ℝ E} {A : Set E} (h : HannerIn V A) :
    PolytopeSet A := by
  classical
  induction h with
  | zero => exact ⟨{0}, by simp⟩
  | interval hv =>
    rename_i v
    exact ⟨{-v, v}, by simp [convexHull_pair]⟩
  | prod _ _ _ ihA ihB =>
    obtain ⟨S, rfl⟩ := ihA
    obtain ⟨T, rfl⟩ := ihB
    exact ⟨S + T, by simp [convexHull_add]⟩
  | freeSum _ _ _ ihA ihB =>
    obtain ⟨S, rfl⟩ := ihA
    obtain ⟨T, rfl⟩ := ihB
    refine ⟨S ∪ T, ?_⟩
    rw [Finset.coe_union, convexHull_convexHull_union_left, convexHull_convexHull_union_right]

/-- A Hanner polytope spanning `V` lies in `V`. -/
theorem HannerIn.subset {V : Submodule ℝ E} {A : Set E} (h : HannerIn V A) : A ⊆ V := by
  induction h with
  | zero => simp
  | interval hv =>
    rename_i v
    exact (Submodule.convex _).segment_subset
      (Submodule.neg_mem _ (Submodule.mem_span_singleton_self v))
      (Submodule.mem_span_singleton_self v)
  | prod _ _ _ ihA ihB =>
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.add_mem_sup (ihA ha) (ihB hb)
  | freeSum _ _ _ ihA ihB =>
    refine convexHull_min (union_subset ?_ ?_) (Submodule.convex _)
    · exact ihA.trans (by simp)
    · exact ihB.trans (by simp)

/-- A Hanner polytope is centrally symmetric about `0`. -/
theorem HannerIn.centralAt {V : Submodule ℝ E} {A : Set E} (h : HannerIn V A) :
    CentralAt 0 A := by
  rw [centralAt_zero_iff]
  induction h with
  | zero => simp
  | interval hv =>
    rename_i v
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨b, a, hb, ha, by rw [add_comm, hab], by module⟩
  | prod _ _ _ ihA ihB =>
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, ihA a ha, -b, ihB b hb, (neg_add a b).symm⟩
  | freeSum _ _ _ ihA ihB =>
    rename_i V W A B _ _ _
    intro x hx
    have hneg : A ∪ B ⊆ -(A ∪ B) := by
      intro y hy
      rw [Set.mem_neg]
      rcases hy with hy | hy
      · exact Or.inl (ihA y hy)
      · exact Or.inr (ihB y hy)
    have hx' : x ∈ -convexHull ℝ (A ∪ B) := by
      rw [← convexHull_neg]
      exact convexHull_mono hneg hx
    exact Set.mem_neg.1 hx'

/-! #### Span, finiteness and the zero-dimensional unit -/

/-- A Hanner polytope is nonempty. -/
theorem HannerIn.nonempty {V : Submodule ℝ E} {A : Set E} (h : HannerIn V A) :
    A.Nonempty := by
  induction h with
  | zero => exact ⟨0, rfl⟩
  | interval hv =>
    rename_i v
    exact ⟨v, right_mem_segment ℝ _ _⟩
  | prod _ _ _ ihA ihB => exact ihA.add ihB
  | freeSum _ _ _ ihA ihB => exact (ihA.mono subset_union_left).mono (subset_convexHull ℝ _)

/-- The centre `0` of a Hanner polytope belongs to it (`CentralAt.center_mem`). -/
theorem HannerIn.zero_mem {V : Submodule ℝ E} {A : Set E} (h : HannerIn V A) : 0 ∈ A :=
  h.centralAt.center_mem h.polytopeSet.convex h.nonempty

/-- A Hanner polytope spans exactly the subspace it is attached to. -/
theorem HannerIn.span_eq {V : Submodule ℝ E} {A : Set E} (h : HannerIn V A) :
    Submodule.span ℝ A = V := by
  induction h with
  | zero => simp
  | interval hv =>
    rename_i v
    refine le_antisymm (Submodule.span_le.2 (HannerIn.interval hv).subset) ?_
    exact Submodule.span_mono (singleton_subset_iff.2 (right_mem_segment ℝ _ _)) |>.trans' (by simp)
  | prod hA hB _ ihA ihB =>
    refine le_antisymm (Submodule.span_le.2 (HannerIn.prod hA hB ‹_›).subset) (sup_le ?_ ?_)
    · rw [← ihA]
      exact Submodule.span_mono (subset_add_left _ hB.zero_mem)
    · rw [← ihB]
      exact Submodule.span_mono (subset_add_right _ hA.zero_mem)
  | freeSum _ _ _ ihA ihB =>
    rename_i V W A B _ _ _
    have hspan : Submodule.span ℝ (convexHull ℝ (A ∪ B)) = Submodule.span ℝ (A ∪ B) :=
      le_antisymm (Submodule.span_le.2 (convexHull_min Submodule.subset_span
        (Submodule.convex _))) (Submodule.span_mono (subset_convexHull ℝ _))
    rw [hspan, Submodule.span_union, ihA, ihB]

/-- The affine span of a Hanner polytope spanning `V` is `V`. -/
theorem HannerIn.affineSpan_eq {V : Submodule ℝ E} {A : Set E} (h : HannerIn V A) :
    affineSpan ℝ A = V.toAffineSubspace := by
  rw [affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ A h.zero_mem), h.span_eq]

/-- A Hanner polytope spanning `V` is full-dimensional in `V`: pulled back to the type `↥V` it has
full affine span. -/
theorem HannerIn.fullDim_preimage {V : Submodule ℝ E} {A : Set E} (h : HannerIn V A) :
    FullDim (((↑) : V → E) ⁻¹' A) := by
  have h0 : (0 : V) ∈ (((↑) : V → E) ⁻¹' A) := h.zero_mem
  rw [FullDim, affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ h0)]
  have himg : V.subtype '' (((↑) : V → E) ⁻¹' A) = A := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨⟨x, h.subset hx⟩, hx, rfl⟩⟩
  have hmap : (Submodule.span ℝ (((↑) : V → E) ⁻¹' A)).map V.subtype =
      (⊤ : Submodule ℝ V).map V.subtype := by
    rw [Submodule.map_span, himg, h.span_eq, Submodule.map_subtype_top]
  have := Submodule.map_injective_of_injective V.injective_subtype hmap
  rw [this]
  rfl

/-- The vector space spanned by a Hanner polytope is finite-dimensional. -/
theorem HannerIn.finite {V : Submodule ℝ E} {A : Set E} (h : HannerIn V A) :
    Module.Finite ℝ V := by
  induction h with
  | zero => infer_instance
  | interval hv => infer_instance
  | prod _ _ _ ihA ihB => infer_instance
  | freeSum _ _ _ ihA ihB => infer_instance

/-- The zero-dimensional Hanner polytope is the point `{0}`. -/
theorem HannerIn.eq_singleton_zero {A : Set E} (h : HannerIn ⊥ A) : A = {0} :=
  Subset.antisymm (fun x hx => by simpa using h.subset hx) (singleton_subset_iff.2 h.zero_mem)

/-- `{0}` is a unit for the free sum: adjoining the centre does not change a Hanner polytope. -/
theorem HannerIn.convexHull_zero_union {V : Submodule ℝ E} {A : Set E} (h : HannerIn V A) :
    convexHull ℝ ({0} ∪ A) = A := by
  rw [union_eq_self_of_subset_left (singleton_subset_iff.2 h.zero_mem)]
  exact h.polytopeSet.convex.convexHull_eq

/-! #### The full-dimensional case -/

/-- A full-dimensional Hanner polytope is a polytope. -/
theorem Hanner.polytopeSet {P : Set E} (h : Hanner P) : PolytopeSet P :=
  HannerIn.polytopeSet h

/-- A full-dimensional Hanner polytope has full affine span. -/
theorem Hanner.fullDim {P : Set E} (h : Hanner P) : FullDim P := by
  rw [FullDim, HannerIn.affineSpan_eq h]
  rfl

/-- A full-dimensional Hanner polytope is centrally symmetric about `0`. -/
theorem Hanner.centralAt {P : Set E} (h : Hanner P) : CentralAt 0 P :=
  HannerIn.centralAt h

/-- A set is a Hanner polytope for some subspace iff it is one for its own span. -/
theorem hannerIn_span_iff {A : Set E} :
    (∃ V : Submodule ℝ E, HannerIn V A) ↔ HannerIn (Submodule.span ℝ A) A := by
  refine ⟨fun ⟨V, h⟩ => ?_, fun h => ⟨_, h⟩⟩
  rwa [h.span_eq]

/-- **Product with a transversal segment**:
if `R` is a Hanner polytope spanning `V ≤ ker φ` and `φ u = 1`, then `R + [-u, u]` is a Hanner
polytope spanning `V ⊔ ℝ u`. Here `u ≠ 0`, and `s u ∈ V` forces `s = φ (s u) = 0`, so `V` and `ℝ u`
are disjoint. -/
theorem HannerIn.add_segment_of_le_ker {V : Submodule ℝ E} {R : Set E} {φ : Module.Dual ℝ E}
    {u : E} (hR : HannerIn V R) (hV : V ≤ LinearMap.ker φ) (hu : φ u = 1) :
    HannerIn (V ⊔ ℝ ∙ u) (R + segment ℝ (-u) u) := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  refine hR.prod (HannerIn.interval hu0) ?_
  rw [Submodule.disjoint_def]
  intro x hxV hxu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hxu
  have h0 : φ (a • u) = 0 := hV hxV
  rw [map_smul, hu, smul_eq_mul, mul_one] at h0
  rw [h0, zero_smul]

/-! #### The centred copy `P - c` -/

omit [Module ℝ E] in
/-- Translation by `-c`, written as an image and as a pointwise translate. -/
theorem image_sub_eq_neg_vadd (c : E) (P : Set E) : (fun x => x - c) '' P = -c +ᵥ P := by
  rw [← Set.image_vadd]
  simp only [vadd_eq_add, sub_eq_neg_add]

/-- `P - c` is centrally symmetric about `0` iff `P` is centrally symmetric about `c`. -/
theorem centralAt_zero_image_sub_iff {c : E} {P : Set E} :
    CentralAt 0 ((fun x => x - c) '' P) ↔ CentralAt c P := by
  rw [centralAt_zero_iff]
  simp only [CentralAt, AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add,
    Set.mem_image]
  constructor
  · intro h x hx
    obtain ⟨y, hy, hyx⟩ := h (x - c) ⟨x, hx, rfl⟩
    have hy' : y = c - x + c := by rw [sub_eq_iff_eq_add.1 hyx]; abel
    rwa [← hy']
  · rintro h _ ⟨x, hx, rfl⟩
    exact ⟨c - x + c, h x hx, by abel⟩

end Hanner

end KalaiD5
