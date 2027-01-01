/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CombType

/-!
# Faces of a geometric simplex

For an affine `n`-simplex `s` in a real vector space `E` (mathlib's `Affine.Simplex ℝ E n`):
* (a) `isFaceOf_closedInterior_face`: the closed interior of each face `s.face h` is a face of
  `s.closedInterior`; `polytopeSet_closedInterior`: `s.closedInterior` is a polytope.
* (b) `exists_orderIso_finset_closedInterior`: `G ↦ {j | s.points j ∈ G}` is an order isomorphism
  `Face s.closedInterior ≃o Finset (Fin (n + 1))` preserving rank (`rk G = |Φ G|`) and sending
  `fs` to `conv {s.points j | j ∈ fs}`, which is `(s.face h).closedInterior` for `fs ≠ ∅`.
* (c) `simplexModel_orderIso`: `Face (simplexModel n) ≃o (Fin (n + 1) → Bool)`, through
  `simplexModel_eq_closedInterior`; `combEquiv_closedInterior_simplexModel`: every
  `s.closedInterior` is combinatorially equivalent to `simplexModel n`.

The proof takes a direct route rather than an induction over pyramids. A
face of `conv {p_j}` is the hull of the vertices it contains (`IsFaceOf.eq_convexHull_inter`), so
`G ↦ {j | p_j ∈ G}` is injective with inverse `fs ↦ conv {p_j | j ∈ fs}`. That this hull is a face
is checked on barycentric weights: they are unique by affine independence
(`Affine.Simplex.affineCombination_mem_closedInterior_face_iff_nonneg`), so a point of the open
segment between two points of `s.closedInterior` with weight zero outside `fs` has both end
points of weight zero outside `fs`. The rank is `dim + 1 = |fs|` by affine independence of the
points of `s.face h`. Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Finset Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

section Faces

variable {n : ℕ} (s : Affine.Simplex ℝ E n)

/-- A point of the closed interior of a simplex is a nonnegative combination of the vertices with
total weight one. -/
private theorem exists_weights_of_mem_closedInterior {x : E} (hx : x ∈ s.closedInterior) :
    ∃ w : Fin (n + 1) → ℝ, ∑ i, w i = 1 ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i • s.points i = x := by
  obtain ⟨w, hw, hi, rfl⟩ := hx
  exact ⟨w, hw, fun i ↦ (hi i).1, (Finset.affineCombination_eq_linear_combination _ _ _ hw).symm⟩

/-- A nonnegative combination of the vertices with total weight one lies in the closed interior. -/
private theorem sum_smul_mem_closedInterior {w : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1)
    (hnn : ∀ i, 0 ≤ w i) : ∑ i, w i • s.points i ∈ s.closedInterior := by
  rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw,
    s.affineCombination_mem_closedInterior_iff hw]
  exact fun i ↦ ⟨hnn i, hw ▸ Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)⟩

/-- The closed interior of a face of a simplex is a face of the closed interior of the simplex. In
terms of barycentric weights, a point of the open segment between two points of `s.closedInterior`
whose weights vanish outside `fs` has end points whose weights vanish outside `fs`, since the
weights are nonnegative. -/
theorem isFaceOf_closedInterior_face {m : ℕ} {fs : Finset (Fin (n + 1))} (h : fs.card = m + 1) :
    IsFaceOf (s.face h).closedInterior s.closedInterior := by
  refine ⟨?_, ⟨s.closedInterior_face_subset_closedInterior h, ?_⟩⟩
  · rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  · rintro x₁ hx₁ x₂ hx₂ z hz ⟨a, b, ha, hb, hab, rfl⟩
    obtain ⟨w₁, hw₁, hn₁, rfl⟩ := exists_weights_of_mem_closedInterior s hx₁
    obtain ⟨w₂, hw₂, hn₂, rfl⟩ := exists_weights_of_mem_closedInterior s hx₂
    have hsum : ∑ i, (a * w₁ i + b * w₂ i) = 1 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁, hw₂]
      linarith
    have hz' : a • ∑ i, w₁ i • s.points i + b • ∑ i, w₂ i • s.points i =
        Finset.univ.affineCombination ℝ s.points (fun i ↦ a * w₁ i + b * w₂ i) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, add_smul]
    rw [hz', s.affineCombination_mem_closedInterior_face_iff_nonneg h hsum] at hz
    have hvan : ∀ i ∉ fs, w₁ i = 0 ∧ w₂ i = 0 := fun i hi ↦ by
      have h0 := hz.2 i hi
      have := mul_nonneg ha.le (hn₁ i)
      have := mul_nonneg hb.le (hn₂ i)
      constructor
      · nlinarith [hn₁ i, hn₂ i]
      · nlinarith [hn₁ i, hn₂ i]
    rw [← Finset.affineCombination_eq_linear_combination Finset.univ s.points w₁ hw₁,
      s.affineCombination_mem_closedInterior_face_iff_nonneg h hw₁]
    exact ⟨fun i _ ↦ hn₁ i, fun i hi ↦ (hvan i hi).1⟩

open scoped Classical in
/-- The closed interior of a simplex is the hull of the finite set of its vertices. -/
private theorem closedInterior_eq_convexHull_image :
    s.closedInterior = convexHull ℝ ((Finset.univ.image s.points : Finset E) : Set E) := by
  rw [Finset.coe_image, Finset.coe_univ, image_univ, Affine.Simplex.convexHull_eq_closedInterior]

/-- The closed interior of a simplex is a polytope. -/
theorem polytopeSet_closedInterior : PolytopeSet s.closedInterior := by
  classical
  exact ⟨_, closedInterior_eq_convexHull_image s⟩

/-- The hull of the vertices indexed by `fs`: the closed interior of the face `s.face h` when `fs`
is nonempty, and `∅` for `fs = ∅`. -/
private def hullOf (fs : Finset (Fin (n + 1))) : Set E :=
  convexHull ℝ (s.points '' (fs : Set (Fin (n + 1))))

private theorem hullOf_eq_face {m : ℕ} {fs : Finset (Fin (n + 1))} (h : fs.card = m + 1) :
    hullOf s fs = (s.face h).closedInterior := by
  rw [hullOf, ← Affine.Simplex.convexHull_eq_closedInterior, Affine.Simplex.range_face_points]

private theorem hullOf_empty : hullOf s (∅ : Finset (Fin (n + 1))) = ∅ := by
  simp [hullOf]

private theorem isFaceOf_hullOf (fs : Finset (Fin (n + 1))) :
    IsFaceOf (hullOf s fs) s.closedInterior := by
  rcases fs.eq_empty_or_nonempty with rfl | hne
  · rw [hullOf_empty]
    exact IsFaceOf.empty
  · have h : fs.card = (fs.card - 1) + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 hne)).symm
    rw [hullOf_eq_face s h]
    exact isFaceOf_closedInterior_face s h

private theorem mem_hullOf_iff (fs : Finset (Fin (n + 1))) (j : Fin (n + 1)) :
    s.points j ∈ hullOf s fs ↔ j ∈ fs := by
  rcases fs.eq_empty_or_nonempty with rfl | hne
  · simp [hullOf_empty]
  · have h : fs.card = (fs.card - 1) + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 hne)).symm
    rw [hullOf_eq_face s h, Affine.Simplex.point_mem_closedInterior_face_iff]

private theorem hullOf_mono {fs gs : Finset (Fin (n + 1))} (h : fs ⊆ gs) :
    hullOf s fs ⊆ hullOf s gs :=
  convexHull_mono (image_mono (Finset.coe_subset.2 h))

open scoped Classical in
/-- The set of vertices of a simplex lying in a subset `G`, as indices. -/
private noncomputable def vertSet (G : Set E) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j ↦ s.points j ∈ G

private theorem mem_vertSet {G : Set E} {j : Fin (n + 1)} : j ∈ vertSet s G ↔ s.points j ∈ G := by
  simp [vertSet]

/-- A face of the closed interior of a simplex is the hull of the vertices it contains. -/
private theorem eq_hullOf_vertSet (G : Face s.closedInterior) :
    (G : Set E) = hullOf s (vertSet s G) := by
  classical
  have hG : IsFaceOf (G : Set E)
      (convexHull ℝ ((Finset.univ.image s.points : Finset E) : Set E)) := by
    rw [← closedInterior_eq_convexHull_image s]
    exact G.isFaceOf
  refine hG.eq_convexHull_inter.trans ?_
  rw [hullOf]
  congr 1
  ext x
  simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_inter_iff, Set.mem_range,
    Set.mem_image, Finset.mem_coe, mem_vertSet]
  constructor
  · rintro ⟨⟨j, rfl⟩, hx⟩
    exact ⟨j, hx, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, rfl⟩, hj⟩

/-- The rank of the hull of a nonempty family of vertices of a simplex is the size of the family:
the points are affinely independent. -/
private theorem rank_eq_card {m : ℕ} {fs : Finset (Fin (n + 1))} (h : fs.card = m + 1)
    (F : Face s.closedInterior) (hF : (F : Set E) = (s.face h).closedInterior) :
    F.rank = fs.card := by
  have hne : (F : Set E).Nonempty := by
    rw [hF]
    exact (s.face h).nonempty_closedInterior
  rw [Face.rank_eq_finrank_vectorSpan_add_one F hne, h]
  have hspan : affineSpan ℝ (F : Set E) = affineSpan ℝ (Set.range (s.face h).points) := by
    refine le_antisymm (affineSpan_le.2 ?_) (affineSpan_mono ℝ ?_)
    · rw [hF]
      exact (s.face h).closedInterior_subset_affineSpan
    · rw [hF, ← Affine.Simplex.convexHull_eq_closedInterior]
      exact subset_convexHull ℝ _
  rw [← direction_affineSpan, hspan, direction_affineSpan]
  congr 1
  exact (s.face h).independent.finrank_vectorSpan (Fintype.card_fin _)

/-- The faces of a simplex: `G ↦ {j | s.points j ∈ G}` is an
order isomorphism `Face s.closedInterior ≃o Finset (Fin (n + 1))` with `rk G = |Φ G|`, and the face
for a nonempty `fs` is `(s.face h).closedInterior`. The inverse sends `fs` to the hull of the
vertices indexed by `fs`, so `∅` goes to the empty face. -/
theorem exists_orderIso_finset_closedInterior :
    ∃ e : Face s.closedInterior ≃o Finset (Fin (n + 1)),
      (∀ G, G.rank = (e G).card ∧ ∀ j, j ∈ e G ↔ s.points j ∈ (G : Set E)) ∧
        ∀ {fs : Finset (Fin (n + 1))} {m : ℕ} (h : fs.card = m + 1),
          ((e.symm fs : Face s.closedInterior) : Set E) = (s.face h).closedInterior := by
  let f : Face s.closedInterior → Finset (Fin (n + 1)) := fun G ↦ vertSet s (G : Set E)
  let g : Finset (Fin (n + 1)) → Face s.closedInterior := fun fs ↦
    ⟨hullOf s fs, isFaceOf_hullOf s fs⟩
  have hgf : ∀ G, g (f G) = G := fun G ↦ SetLike.coe_injective (eq_hullOf_vertSet s G).symm
  have hfg : ∀ fs, f (g fs) = fs := fun fs ↦ by
    ext j
    exact (mem_vertSet s).trans (mem_hullOf_iff s fs j)
  let e : Face s.closedInterior ≃o Finset (Fin (n + 1)) :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      map_rel_iff' := fun {G H} ↦ by
        refine ⟨fun hGH ↦ ?_, fun hGH j hj ↦ ?_⟩
        · have h1 : (G : Set E) ⊆ H := by
            rw [eq_hullOf_vertSet s G, eq_hullOf_vertSet s H]
            exact hullOf_mono s hGH
          exact h1
        · exact (mem_vertSet s).2 (hGH ((mem_vertSet s).1 hj)) }
  have hcoe : ∀ fs, ((e.symm fs : Face s.closedInterior) : Set E) = hullOf s fs := fun fs ↦ rfl
  refine ⟨e, fun G ↦ ⟨?_, fun j ↦ mem_vertSet s⟩, fun {fs m} h ↦ ?_⟩
  · rcases (G : Set E).eq_empty_or_nonempty with hG | hG
    · have h0 : e G = ∅ := by
        ext j
        simp [show e G = vertSet s (G : Set E) from rfl, mem_vertSet, hG]
      rw [h0, Finset.card_empty, Face.rank_eq_zero_iff]
      exact hG
    · have hne : (e G).Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty] at hn
        have : (G : Set E) = hullOf s (e G) := eq_hullOf_vertSet s G
        rw [hn, hullOf_empty] at this
        exact hG.ne_empty this
      have h : (e G).card = ((e G).card - 1) + 1 :=
        (Nat.sub_add_cancel (Finset.card_pos.2 hne)).symm
      exact rank_eq_card s h G ((eq_hullOf_vertSet s G).trans (hullOf_eq_face s h))
  · rw [hcoe, hullOf_eq_face s h]

/-- The face poset of an `n`-simplex is the poset of subsets of its `n + 1` vertices; used for
`simplexModel_orderIso`. -/
private def finsetOrderIsoPi (α : Type*) [Fintype α] [DecidableEq α] :
    Finset α ≃o (α → Bool) where
  toFun fs := fun i ↦ decide (i ∈ fs)
  invFun b := Finset.univ.filter fun i ↦ b i = true
  left_inv fs := by ext i; simp
  right_inv b := by ext i; simp
  map_rel_iff' := by
    intro fs gs
    simp only [Equiv.coe_fn_mk, Pi.le_def, Bool.le_iff_imp, decide_eq_true_eq]
    exact Iff.rfl

/-- The standard simplex `simplexModel n` is a polytope. -/
theorem polytopeSet_simplexModel (n : ℕ) : PolytopeSet (simplexModel n) := by
  obtain ⟨s, hs⟩ := simplexModel_eq_closedInterior n
  rw [hs]
  exact polytopeSet_closedInterior s

/-- The standard simplex has the face lattice of a Boolean algebra: `Face (simplexModel n)` is order
isomorphic to `Fin (n + 1) → Bool`, through
`simplexModel_eq_closedInterior`. -/
theorem simplexModel_orderIso (n : ℕ) :
    Nonempty (Face (simplexModel n) ≃o (Fin (n + 1) → Bool)) := by
  obtain ⟨s, hs⟩ := simplexModel_eq_closedInterior n
  obtain ⟨e, -⟩ := exists_orderIso_finset_closedInterior s
  rw [hs]
  exact ⟨e.trans (finsetOrderIsoPi (Fin (n + 1)))⟩

/-- Every polytope of the form `|s|` for an `n`-simplex `s` has the type of `simplexModel n`: both
face posets are `Finset (Fin (n + 1))`. -/
theorem combEquiv_closedInterior_simplexModel : CombEquiv s.closedInterior (simplexModel n) := by
  obtain ⟨s', hs'⟩ := simplexModel_eq_closedInterior n
  obtain ⟨e, -⟩ := exists_orderIso_finset_closedInterior s
  obtain ⟨e', -⟩ := exists_orderIso_finset_closedInterior s'
  rw [hs']
  exact ⟨e.trans e'.symm⟩

end Faces

end KalaiD5
