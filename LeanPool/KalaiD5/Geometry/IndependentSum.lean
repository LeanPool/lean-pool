/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Edge
public import LeanPool.KalaiD5.Geometry.SupportFunctionals

/-!
# Vertices and edges of sums and hulls in independent subspaces

For subspaces `V W` with `Disjoint V W`:
* `exists_dual_eqOn_of_disjoint`: functionals on `V` and on `W` have a common extension to `E`;
* `PolytopeSet.extremePoints_add_of_disjoint`, `IsEdge.add_right_of_disjoint`,
  `IsEdge.add_left_of_disjoint`: for polytopes `A ⊆ V`, `B ⊆ W`, the vertices of `A + B` are the
  sums of vertices, and an edge of one summand plus a vertex of the other is an edge of `A + B`;
* `isEdge_convexHull_union_of_disjoint`: for such polytopes containing `0`, two nonzero vertices
  `a` of `A` and `b` of `B` span an edge of `conv (A ∪ B)`.

Nothing here uses central symmetry, a dimension or finite dimensionality of `E`, and no Hanner file
is imported.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For subspaces `V`, `W` with `V ∩ W = 0`, functionals `φ`, `ψ`
on `E` have a common functional `χ` agreeing with `φ` on `V` and with `ψ` on `W`. The map
`V × W → E`, `(v, w) ↦ v + w`, is injective, so `(v, w) ↦ φ v + ψ w` is a functional on its range,
which extends to `E`. -/
theorem exists_dual_eqOn_of_disjoint {V W : Submodule ℝ E} (hVW : Disjoint V W)
    (φ ψ : Module.Dual ℝ E) :
    ∃ χ : Module.Dual ℝ E, Set.EqOn χ φ V ∧ Set.EqOn χ ψ W := by
  set f : (V × W) →ₗ[ℝ] E := V.subtype.coprod W.subtype with hf
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, w⟩ h
    have h' : (v : E) + w = 0 := by simpa [hf] using h
    have hv : (v : E) ∈ V ⊓ W := ⟨v.property, by
      have : (v : E) = -(w : E) := eq_neg_of_add_eq_zero_left h'
      rw [this]; exact W.neg_mem w.property⟩
    have hv0 : (v : E) = 0 := by simpa using (Submodule.disjoint_def.1 hVW) _ hv.1 hv.2
    have hw0 : (w : E) = 0 := by simpa [hv0] using h'
    exact Prod.ext (Subtype.ext hv0) (Subtype.ext hw0)
  let g : (V × W) →ₗ[ℝ] ℝ := (φ ∘ₗ V.subtype).coprod (ψ ∘ₗ W.subtype)
  let e := LinearEquiv.ofInjective f hinj
  obtain ⟨χ, hχ⟩ := LinearMap.exists_extend (g ∘ₗ (e.symm : LinearMap.range f →ₗ[ℝ] V × W))
  have key : ∀ p : V × W, χ (f p) = g p := fun p ↦ by
    have := LinearMap.congr_fun hχ (e p)
    simpa [e] using this
  refine ⟨χ, fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · have := key (⟨v, hv⟩, 0)
    simpa [f, g] using this
  · have := key (0, ⟨w, hw⟩)
    simpa [f, g] using this

/-! ### (b): vertices and edges of `A + B` -/

section Sum

variable {V W : Submodule ℝ E} {A B : Set E}

/-- A vertex `a` of a polytope `A` is the unique maximizer of some functional: `A^φ = {a}`. -/
private theorem exists_argmax_eq_singleton (hA : PolytopeSet A) {a : E}
    (ha : a ∈ Set.extremePoints ℝ A) :
    ∃ φ : Module.Dual ℝ E, {x ∈ A | ∀ y ∈ A, φ y ≤ φ x} = {a} := by
  obtain ⟨φ, hφ⟩ := IsFaceOf.exists_eq_argmax hA
    ⟨convex_singleton a, isExtreme_singleton.2 ha⟩ (singleton_nonempty a)
  exact ⟨φ, hφ.symm⟩

/-- If `χ` agrees with `φ` on a set containing `A`, the support faces of `A` agree. -/
private theorem argmax_congr {S : Set E} {φ χ : Module.Dual ℝ E} (hAS : A ⊆ S)
    (h : Set.EqOn χ φ S) :
    {x ∈ A | ∀ y ∈ A, χ y ≤ χ x} = {x ∈ A | ∀ y ∈ A, φ y ≤ φ x} := by
  ext x
  refine and_congr_right fun hx ↦ forall₂_congr fun y hy ↦ ?_
  rw [h (hAS hy), h (hAS hx)]

/-- For polytopes `A ⊆ V` and `B ⊆ W` in subspaces with
`V ∩ W = 0`, the vertices of `A + B` are the sums of vertices. -/
theorem PolytopeSet.extremePoints_add_of_disjoint (hVW : Disjoint V W) (hA : PolytopeSet A)
    (hB : PolytopeSet B) (hAV : A ⊆ V) (hBW : B ⊆ W) :
    Set.extremePoints ℝ (A + B) = Set.extremePoints ℝ A + Set.extremePoints ℝ B := by
  refine Subset.antisymm ?_ ?_
  · -- `A + B = conv (V(A) + V(B))`, and vertices of a hull lie in the generating set
    have h : A + B = convexHull ℝ (Set.extremePoints ℝ A + Set.extremePoints ℝ B) := by
      rw [convexHull_add, hA.convexHull_extremePoints, hB.convexHull_extremePoints]
    conv_lhs => rw [h]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨φ, hφ⟩ := exists_argmax_eq_singleton hA ha
    obtain ⟨ψ, hψ⟩ := exists_argmax_eq_singleton hB hb
    obtain ⟨χ, hχV, hχW⟩ := exists_dual_eqOn_of_disjoint hVW φ ψ
    have hface := isFaceOf_argmax (hA.add hB).convex χ
    rw [argmax_add, argmax_congr hAV hχV, hφ, argmax_congr hBW hχW, hψ,
      Set.singleton_add_singleton] at hface
    exact isExtreme_singleton.1 hface.isExtreme

/-- The segment `[a, a']` plus `{b}` is the segment `[a + b, a' + b]`. -/
private theorem segment_add_singleton (a a' b : E) :
    segment ℝ a a' + {b} = segment ℝ (a + b) (a' + b) := by
  rw [add_comm, Set.singleton_add, segment_translate_image, add_comm b a, add_comm b a']

/-- An edge `[a, a']` of `A` plus a vertex `b` of `B` is an
edge `[a + b, a' + b]` of `A + B`. -/
theorem IsEdge.add_right_of_disjoint (hVW : Disjoint V W) (hA : PolytopeSet A)
    (hB : PolytopeSet B) (hAV : A ⊆ V) (hBW : B ⊆ W) {a a' b : E} (he : IsEdge A a a')
    (hb : b ∈ Set.extremePoints ℝ B) : IsEdge (A + B) (a + b) (a' + b) := by
  obtain ⟨hne, hface⟩ := isEdge_iff_isFaceOf_segment.1 he
  obtain ⟨φ, hφ⟩ := IsFaceOf.exists_eq_argmax hA hface ⟨a, left_mem_segment ℝ a a'⟩
  obtain ⟨ψ, hψ⟩ := exists_argmax_eq_singleton hB hb
  obtain ⟨χ, hχV, hχW⟩ := exists_dual_eqOn_of_disjoint hVW φ ψ
  have hface' := isFaceOf_argmax (hA.add hB).convex χ
  rw [argmax_add, argmax_congr hAV hχV, ← hφ, argmax_congr hBW hχW, hψ,
    segment_add_singleton] at hface'
  exact isEdge_iff_isFaceOf_segment.2 ⟨fun h ↦ hne (add_right_cancel h), hface'⟩

/-- A vertex `a` of `A` plus an edge `[b, b']` of `B` is an
edge `[a + b, a + b']` of `A + B`. -/
theorem IsEdge.add_left_of_disjoint (hVW : Disjoint V W) (hA : PolytopeSet A)
    (hB : PolytopeSet B) (hAV : A ⊆ V) (hBW : B ⊆ W) {a b b' : E}
    (ha : a ∈ Set.extremePoints ℝ A) (he : IsEdge B b b') : IsEdge (A + B) (a + b) (a + b') := by
  have := IsEdge.add_right_of_disjoint hVW.symm hB hA hBW hAV he ha
  rwa [add_comm B A, add_comm b a, add_comm b' a] at this

/-! ### (c): cross edges of `conv (A ∪ B)` -/

/-- A nonzero vertex `a` of a polytope `A ∋ 0` is exposed by a normalized functional: `φ a = 1`,
`φ ≤ 1` on `A`, and `φ x = 1` only at `x = a` (first paragraph of the proof of (c)). -/
private theorem exists_dual_normalized (hA : PolytopeSet A) (hA0 : (0 : E) ∈ A) {a : E}
    (ha : a ∈ Set.extremePoints ℝ A) (ha0 : a ≠ 0) :
    ∃ φ : Module.Dual ℝ E, φ a = 1 ∧ ∀ x ∈ A, φ x ≤ 1 ∧ (φ x = 1 → x = a) := by
  obtain ⟨φ, hφ⟩ := exists_argmax_eq_singleton hA ha
  have hmem : a ∈ {x ∈ A | ∀ y ∈ A, φ y ≤ φ x} := by rw [hφ]; rfl
  have hle : ∀ y ∈ A, φ y ≤ φ a := hmem.2
  have hpos : 0 < φ a := by
    refine lt_of_le_of_ne (by simpa using hle 0 hA0) fun h0 ↦ ha0 ?_
    have : (0 : E) ∈ {x ∈ A | ∀ y ∈ A, φ y ≤ φ x} :=
      ⟨hA0, fun y hy ↦ by simpa [← h0] using hle y hy⟩
    rw [hφ] at this
    exact (mem_singleton_iff.1 this).symm
  refine ⟨(φ a)⁻¹ • φ, by simp [hpos.ne'], fun x hx ↦ ⟨?_, fun h1 ↦ ?_⟩⟩
  · simpa [inv_mul_le_iff₀ hpos] using hle x hx
  · have h : φ a = φ x := by
      simpa [inv_mul_eq_one₀ hpos.ne'] using h1
    have : x ∈ {x ∈ A | ∀ y ∈ A, φ y ≤ φ x} := ⟨hx, fun y hy ↦ h ▸ hle y hy⟩
    rw [hφ] at this
    exact mem_singleton_iff.1 this

/-- For polytopes `A ⊆ V` and `B ⊆ W` in subspaces with `V ∩ W = 0`
containing `0`, a nonzero vertex `a` of `A` and a nonzero vertex `b` of `B` span an edge `[a, b]` of
`conv (A ∪ B)`. -/
theorem isEdge_convexHull_union_of_disjoint (hVW : Disjoint V W) (hA : PolytopeSet A)
    (hB : PolytopeSet B) (hAV : A ⊆ V) (hBW : B ⊆ W) (hA0 : (0 : E) ∈ A) (hB0 : (0 : E) ∈ B)
    {a b : E} (ha : a ∈ Set.extremePoints ℝ A) (hb : b ∈ Set.extremePoints ℝ B) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) : IsEdge (convexHull ℝ (A ∪ B)) a b := by
  obtain ⟨φ, hφa, hφ⟩ := exists_dual_normalized hA hA0 ha ha0
  obtain ⟨ψ, hψb, hψ⟩ := exists_dual_normalized hB hB0 hb hb0
  obtain ⟨χ, hχV, hχW⟩ := exists_dual_eqOn_of_disjoint hVW φ ψ
  have haA : a ∈ A := extremePoints_subset ha
  have hbB : b ∈ B := extremePoints_subset hb
  have hχA : ∀ x ∈ A, χ x ≤ 1 ∧ (χ x = 1 → x = a) := fun x hx ↦ by
    rw [hχV (hAV hx)]; exact hφ x hx
  have hχB : ∀ x ∈ B, χ x ≤ 1 ∧ (χ x = 1 → x = b) := fun x hx ↦ by
    rw [hχW (hBW hx)]; exact hψ x hx
  have hχa : χ a = 1 := by rw [hχV (hAV haA)]; exact hφa
  have hχb : χ b = 1 := by rw [hχW (hBW hbB)]; exact hψb
  -- `C = conv (A ∪ B) = conv S` with `S = V(A) ∪ V(B)` finite
  set S : Set E := Set.extremePoints ℝ A ∪ Set.extremePoints ℝ B with hS
  have hSfin : S.Finite := hA.extremePoints_finite.union hB.extremePoints_finite
  have hC : convexHull ℝ (A ∪ B) = convexHull ℝ S := by
    calc convexHull ℝ (A ∪ B)
        = convexHull ℝ (convexHull ℝ (Set.extremePoints ℝ A) ∪
            convexHull ℝ (Set.extremePoints ℝ B)) := by
          rw [hA.convexHull_extremePoints, hB.convexHull_extremePoints]
      _ = convexHull ℝ S := by
          rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right]
  have hCpoly : PolytopeSet (convexHull ℝ (A ∪ B)) := ⟨hSfin.toFinset, by simp [hC]⟩
  have hbound : ∀ y ∈ convexHull ℝ (A ∪ B), χ y ≤ 1 := fun y hy ↦
    convexHull_min (s := A ∪ B) (fun x hx ↦ hx.elim (fun h ↦ (hχA x h).1) fun h ↦ (hχB x h).1)
      (convex_halfSpace_le χ.isLinear 1) hy
  have haC : a ∈ convexHull ℝ (A ∪ B) := subset_convexHull ℝ _ (Or.inl haA)
  have hbC : b ∈ convexHull ℝ (A ∪ B) := subset_convexHull ℝ _ (Or.inr hbB)
  have hface := isFaceOf_argmax hCpoly.convex χ
  have hM : {x ∈ convexHull ℝ (A ∪ B) | ∀ y ∈ convexHull ℝ (A ∪ B), χ y ≤ χ x} =
      segment ℝ a b := by
    refine Subset.antisymm ?_ ?_
    · rw [hCpoly.argmax_eq_convexHull, ← convexHull_pair]
      refine convexHull_mono fun v ⟨hvC, hv⟩ ↦ ?_
      have hvS : v ∈ S := by
        rw [hC] at hvC
        exact extremePoints_convexHull_subset hvC
      have h1 : 1 ≤ χ v := hχa ▸ hv a haC
      rcases hvS with hvA | hvB
      · exact Or.inl ((hχA v (extremePoints_subset hvA)).2 (le_antisymm (hχA v
          (extremePoints_subset hvA)).1 h1))
      · exact Or.inr ((hχB v (extremePoints_subset hvB)).2 (le_antisymm (hχB v
          (extremePoints_subset hvB)).1 h1))
    · refine hface.convex.segment_subset ⟨haC, fun y hy ↦ ?_⟩ ⟨hbC, fun y hy ↦ ?_⟩
      · rw [hχa]; exact hbound y hy
      · rw [hχb]; exact hbound y hy
  rw [hM] at hface
  refine isEdge_iff_isFaceOf_segment.2 ⟨fun hab ↦ ha0 ?_, hface⟩
  -- `a = b` lies in `V ∩ W = 0`
  have haW : a ∈ W := hab ▸ hBW hbB
  exact Submodule.disjoint_def.1 hVW a (hAV haA) haW

end Sum

end KalaiD5
