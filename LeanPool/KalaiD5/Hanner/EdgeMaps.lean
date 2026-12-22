/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CentralFaces
public import LeanPool.KalaiD5.Geometry.IndependentSum
public import LeanPool.KalaiD5.Geometry.VertexStar
public import LeanPool.KalaiD5.Hanner.Structure

/-!
# Even edge-parallel maps on a Hanner polytope are constant on its vertices

For a Hanner polytope `A` (`HannerIn V A`), a map `h : E → E` that is even on the vertices of `A`
and satisfies `h x - h y ∈ ℝ (x - y)` along every edge `[x, y]` of `A` takes one value on the
vertices of `A`: `HannerIn.apply_eq_apply_of_isEdge`.

The proof is `induction hA generalizing h`, following the four constructors:
* the point and the segment are immediate (`hneg`);
* a product `A + B` (`prod_step`): the vertices and edges are those of
  `Geometry/IndependentSum.lean` (`extremePoints_add_of_disjoint`, `IsEdge.add_right_of_disjoint`,
  `IsEdge.add_left_of_disjoint`); the double difference around a rectangle of edges lies in two
  independent subspaces (`double_difference_eq`), so it vanishes, and is propagated along edge
  paths (`diff_eq_of_vertices`, `PolytopeSet.reflTransGen_isEdge`); the shifted map
  `z ↦ h (z + b)` then satisfies the hypotheses on `A`, so the induction hypothesis applies;
* a free sum `conv (A ∪ B)`: a zero factor is stripped with `HannerIn.convexHull_zero_union`;
  otherwise the cross edges `[a, b]` and `[-a, b]` (`isEdge_convexHull_union_of_disjoint`) force
  `h a = h b` (`apply_eq_of_cross_edges`).

Nothing here uses finite dimensionality of `E` or a dimension.
-/

@[expose] public section

open Set Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

section Product

variable {V W : Submodule ℝ E} {A B : Set E}

/-- Two vectors in `ℝ (a - a') ⊆ V` and `ℝ (b - b') ⊆ W` that are equal vanish when
`V ∩ W = 0`. -/
private theorem smul_eq_zero_of_disjoint (hVW : Disjoint V W) {u v : E} (hu : u ∈ V) (hv : v ∈ W)
    (s t : ℝ) (h : s • u = t • v) : s • u = 0 := by
  have h1 : s • u ∈ V := V.smul_mem s hu
  have h2 : s • u ∈ W := h ▸ W.smul_mem t hv
  exact (Submodule.disjoint_def.1 hVW) _ h1 h2

/-- Step 1: for an edge `[a, a']` of `A` and an edge `[b, b']` of `B`, the double difference of
`h` over the four vertices `a + b`, `a' + b`, `a + b'`, `a' + b'` vanishes. -/
private theorem double_difference_eq (hVW : Disjoint V W) (hA : PolytopeSet A) (hB : PolytopeSet B)
    (hAV : A ⊆ V) (hBW : B ⊆ W) (h : E → E)
    (hedge : ∀ x y, IsEdge (A + B) x y → ∃ t : ℝ, h x - h y = t • (x - y)) {a a' b b' : E}
    (hae : IsEdge A a a') (hbe : IsEdge B b b') :
    h (a + b) - h (a' + b) = h (a + b') - h (a' + b') := by
  have hb : b ∈ Set.extremePoints ℝ B := hbe.symm.mem_extremePoints_right
  have hb' : b' ∈ Set.extremePoints ℝ B := hbe.mem_extremePoints_right
  have ha : a ∈ Set.extremePoints ℝ A := hae.symm.mem_extremePoints_right
  have ha' : a' ∈ Set.extremePoints ℝ A := hae.mem_extremePoints_right
  obtain ⟨t₁, h₁⟩ := hedge _ _ (IsEdge.add_right_of_disjoint hVW hA hB hAV hBW hae hb)
  obtain ⟨t₂, h₂⟩ := hedge _ _ (IsEdge.add_right_of_disjoint hVW hA hB hAV hBW hae hb')
  obtain ⟨s₁, g₁⟩ := hedge _ _ (IsEdge.add_left_of_disjoint hVW hA hB hAV hBW ha hbe)
  obtain ⟨s₂, g₂⟩ := hedge _ _ (IsEdge.add_left_of_disjoint hVW hA hB hAV hBW ha' hbe)
  have hu : a - a' ∈ V := V.sub_mem (hAV ha.1) (hAV ha'.1)
  have hv : b - b' ∈ W := W.sub_mem (hBW (extremePoints_subset hb)) (hBW (extremePoints_subset hb'))
  have e1 : (a + b) - (a' + b) = a - a' := by abel
  have e2 : (a + b') - (a' + b') = a - a' := by abel
  have e3 : (a + b) - (a + b') = b - b' := by abel
  have e4 : (a' + b) - (a' + b') = b - b' := by abel
  rw [e1] at h₁
  rw [e2] at h₂
  rw [e3] at g₁
  rw [e4] at g₂
  have key : (t₁ - t₂) • (a - a') = (s₁ - s₂) • (b - b') := by
    rw [sub_smul, sub_smul, ← h₁, ← h₂, ← g₁, ← g₂]
    abel
  have h0 := smul_eq_zero_of_disjoint hVW hu hv _ _ key
  calc h (a + b) - h (a' + b) = t₁ • (a - a') := h₁
    _ = t₂ • (a - a') + (t₁ - t₂) • (a - a') := by module
    _ = t₂ • (a - a') := by rw [h0, add_zero]
    _ = h (a + b') - h (a' + b') := h₂.symm

/-- Step 2, first half: for vertices `a₁, a₂` of `A`, the difference `h (a₁ + b) - h (a₂ + b)` does
not depend on the vertex `b` of `B`. -/
private theorem diff_eq_of_vertices (hVW : Disjoint V W) (hA : PolytopeSet A) (hB : PolytopeSet B)
    (hAV : A ⊆ V) (hBW : B ⊆ W) (h : E → E)
    (hedge : ∀ x y, IsEdge (A + B) x y → ∃ t : ℝ, h x - h y = t • (x - y)) {a₁ a₂ b b' : E}
    (ha₁ : a₁ ∈ Set.extremePoints ℝ A) (ha₂ : a₂ ∈ Set.extremePoints ℝ A)
    (hb : b ∈ Set.extremePoints ℝ B) (hb' : b' ∈ Set.extremePoints ℝ B) :
    h (a₁ + b) - h (a₂ + b) = h (a₁ + b') - h (a₂ + b') := by
  -- for one edge `[c, c']` of `A`, the difference is independent of the vertex of `B`
  have hone : ∀ c c', IsEdge A c c' → ∀ d ∈ Set.extremePoints ℝ B,
      h (c + b) - h (c' + b) = h (c + d) - h (c' + d) := by
    intro c c' hcc' d hd
    have hpath := hB.reflTransGen_isEdge hb hd
    clear hd
    induction hpath with
    | refl => rfl
    | tail _ hed ih => rw [ih, double_difference_eq hVW hA hB hAV hBW h hedge hcc' hed]
  have hpath := hA.reflTransGen_isEdge ha₁ ha₂
  clear ha₂
  induction hpath with
  | refl => simp
  | @tail c c' _ hed ih =>
    have := hone c c' hed b' hb'
    calc h (a₁ + b) - h (c' + b)
        = (h (a₁ + b) - h (c + b)) + (h (c + b) - h (c' + b)) := by abel
      _ = (h (a₁ + b') - h (c + b')) + (h (c + b') - h (c' + b')) := by rw [ih, this]
      _ = h (a₁ + b') - h (c' + b') := by abel

/-- Step 3 (product case): given the induction hypothesis for the summand `A`, the map `h` is
constant along `A`-translates: `h (a + b) = h (a' + b)` for vertices `a, a'` of `A` and `b` of `B`.
The shifted map `z ↦ h (z + b)` is even on `V(A)` by Step 2 and the evenness of `h` on `V(A + B)`.
-/
private theorem prod_step (hVW : Disjoint V W) (hA : PolytopeSet A) (hB : PolytopeSet B)
    (hAV : A ⊆ V) (hBW : B ⊆ W) (hAc : CentralAt 0 A) (hBc : CentralAt 0 B) (h : E → E)
    (hneg : ∀ x ∈ Set.extremePoints ℝ (A + B), h (-x) = h x)
    (hedge : ∀ x y, IsEdge (A + B) x y → ∃ t : ℝ, h x - h y = t • (x - y))
    (ihA : ∀ g : E → E, (∀ x ∈ Set.extremePoints ℝ A, g (-x) = g x) →
      (∀ x y, IsEdge A x y → ∃ t : ℝ, g x - g y = t • (x - y)) →
      ∀ x ∈ Set.extremePoints ℝ A, ∀ y ∈ Set.extremePoints ℝ A, g x = g y) :
    ∀ a ∈ Set.extremePoints ℝ A, ∀ a' ∈ Set.extremePoints ℝ A, ∀ b ∈ Set.extremePoints ℝ B,
      h (a + b) = h (a' + b) := by
  intro a ha a' ha' b hb
  refine ihA (fun z ↦ h (z + b)) (fun x hx ↦ ?_) (fun x y hxy ↦ ?_) a ha a' ha'
  · have hnx : -x ∈ Set.extremePoints ℝ A := by
      have := Set.neg_mem_neg.2 hx
      rwa [hAc.neg_extremePoints] at this
    have hnb : -b ∈ Set.extremePoints ℝ B := by
      have := Set.neg_mem_neg.2 hb
      rwa [hBc.neg_extremePoints] at this
    have hmem : ∀ {p q : E}, p ∈ Set.extremePoints ℝ A → q ∈ Set.extremePoints ℝ B →
        p + q ∈ Set.extremePoints ℝ (A + B) := fun hp hq ↦ by
      rw [PolytopeSet.extremePoints_add_of_disjoint hVW hA hB hAV hBW]
      exact Set.add_mem_add hp hq
    have hd := diff_eq_of_vertices hVW hA hB hAV hBW h hedge hnx hx hb hnb
    have e1 : h (-x + -b) = h (x + b) := by
      rw [← neg_add]; exact hneg _ (hmem hx hb)
    have e2 : h (x + -b) = h (-x + b) := by
      have := hneg _ (hmem hnx hb)
      rwa [neg_add, neg_neg] at this
    rw [e1, e2] at hd
    set d := h (-x + b) - h (x + b) with hdef
    have hd' : d = -d := hd.trans (neg_sub _ _).symm
    have h2 : (2 : ℝ) • d = 0 :=
      calc (2 : ℝ) • d = d + d := two_smul ℝ d
        _ = -d + d := by rw [← hd']
        _ = 0 := neg_add_cancel d
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  · obtain ⟨t, ht⟩ := hedge _ _ (IsEdge.add_right_of_disjoint hVW hA hB hAV hBW hxy hb)
    exact ⟨t, by simpa using ht⟩

/-- The key computation of the free-sum case: for nonzero vertices `a` of `A` and `b` of `B`, the
edges `[a, b]` and `[-a, b]` of `conv (A ∪ B)` and the evenness of `h` at `a` force
`h a = h b`. -/
private theorem apply_eq_of_cross_edges (hVW : Disjoint V W) (hA : PolytopeSet A)
    (hB : PolytopeSet B) (hAV : A ⊆ V) (hBW : B ⊆ W) (hA0 : (0 : E) ∈ A) (hB0 : (0 : E) ∈ B)
    (hAc : CentralAt 0 A) (hBc : CentralAt 0 B) (hA1 : A ≠ {0}) (hB1 : B ≠ {0}) (h : E → E)
    (hneg : ∀ x ∈ Set.extremePoints ℝ (convexHull ℝ (A ∪ B)), h (-x) = h x)
    (hedge : ∀ x y, IsEdge (convexHull ℝ (A ∪ B)) x y → ∃ t : ℝ, h x - h y = t • (x - y))
    {a b : E} (ha : a ∈ Set.extremePoints ℝ A) (hb : b ∈ Set.extremePoints ℝ B) : h a = h b := by
  have ha0 : a ≠ 0 := fun h0 ↦ hAc.zero_notMem_extremePoints hA1 (h0 ▸ ha)
  have hb0 : b ≠ 0 := fun h0 ↦ hBc.zero_notMem_extremePoints hB1 (h0 ▸ hb)
  have hna : -a ∈ Set.extremePoints ℝ A := by
    have := Set.neg_mem_neg.2 ha
    rwa [hAc.neg_extremePoints] at this
  have e1 := isEdge_convexHull_union_of_disjoint hVW hA hB hAV hBW hA0 hB0 ha hb ha0 hb0
  have e2 := isEdge_convexHull_union_of_disjoint hVW hA hB hAV hBW hA0 hB0 hna hb
    (neg_ne_zero.2 ha0) hb0
  have haC : a ∈ Set.extremePoints ℝ (convexHull ℝ (A ∪ B)) := e1.symm.mem_extremePoints_right
  obtain ⟨s, hs⟩ := hedge _ _ e1
  obtain ⟨s', hs'⟩ := hedge _ _ e2
  have hn : h (-a) = h a := hneg a haC
  rw [hn] at hs'
  have key : (s + s') • a = (s - s') • b := by
    have h3 : s • (a - b) = s' • (-a - b) := by rw [← hs, ← hs']
    have h4 : (s + s') • a - (s - s') • b = s • (a - b) - s' • (-a - b) := by module
    rw [h3, sub_self] at h4
    exact sub_eq_zero.1 h4
  have h0 := smul_eq_zero_of_disjoint hVW (hAV (extremePoints_subset ha))
    (hBW (extremePoints_subset hb)) _ _ key
  have hss : s + s' = 0 := (smul_eq_zero.1 h0).resolve_right ha0
  have hss' : s - s' = 0 := (smul_eq_zero.1 (key.symm.trans h0)).resolve_right hb0
  have hs0 : s = 0 := by linarith
  rw [hs0, zero_smul] at hs
  exact sub_eq_zero.1 hs

end Product

/-- Let `A` be a Hanner polytope, and let `h : E → E` be even on the vertices
of `A` and satisfy `h x - h y ∈ ℝ (x - y)` along every edge `[x, y]` of `A`. Then `h` takes one
value on the vertices of `A`. -/
theorem HannerIn.apply_eq_apply_of_isEdge {V : Submodule ℝ E} {A : Set E} (hA : HannerIn V A)
    (h : E → E) (hneg : ∀ x ∈ Set.extremePoints ℝ A, h (-x) = h x)
    (hedge : ∀ x y, IsEdge A x y → ∃ t : ℝ, h x - h y = t • (x - y)) {x y : E}
    (hx : x ∈ Set.extremePoints ℝ A) (hy : y ∈ Set.extremePoints ℝ A) : h x = h y := by
  induction hA generalizing h x y with
  | zero =>
    rw [extremePoints_singleton] at hx hy
    rw [hx, hy]
  | @interval v hv =>
    rw [extremePoints_segment] at hx hy
    have hv' : v ∈ Set.extremePoints ℝ (segment ℝ (-v) v) := by
      rw [extremePoints_segment]; simp
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact hneg _ hv'
    · exact (hneg _ hv').symm
    · rfl
  | @prod V W A B hA hB hVW ihA ihB =>
    rw [PolytopeSet.extremePoints_add_of_disjoint hVW hA.polytopeSet hB.polytopeSet hA.subset
      hB.subset] at hx hy
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    have hneg' : ∀ z ∈ Set.extremePoints ℝ (B + A), h (-z) = h z := by
      rw [add_comm B A]; exact hneg
    have hedge' : ∀ z w, IsEdge (B + A) z w → ∃ t : ℝ, h z - h w = t • (z - w) := by
      rw [add_comm B A]; exact hedge
    have h1 := prod_step hVW hA.polytopeSet hB.polytopeSet hA.subset hB.subset hA.centralAt
      hB.centralAt h hneg hedge (fun g hg1 hg2 p hp q hq ↦ ihA g hg1 hg2 hp hq)
    have h2 := prod_step hVW.symm hB.polytopeSet hA.polytopeSet hB.subset hA.subset hB.centralAt
      hA.centralAt h hneg' hedge' (fun g hg1 hg2 p hp q hq ↦ ihB g hg1 hg2 hp hq)
    calc h (a + b) = h (a' + b) := h1 a ha a' ha' b hb
      _ = h (b + a') := by rw [add_comm]
      _ = h (b' + a') := h2 b hb b' hb' a' ha'
      _ = h (a' + b') := by rw [add_comm]
  | @freeSum V W A B hA hB hVW ihA ihB =>
    by_cases hA1 : A = {0}
    · have e : convexHull ℝ (A ∪ B) = B := by rw [hA1]; exact hB.convexHull_zero_union
      rw [e] at hneg hedge hx hy
      exact ihB h hneg hedge hx hy
    by_cases hB1 : B = {0}
    · have e : convexHull ℝ (A ∪ B) = A := by
        rw [hB1, union_comm]; exact hA.convexHull_zero_union
      rw [e] at hneg hedge hx hy
      exact ihA h hneg hedge hx hy
    have hAp := hA.polytopeSet
    have hBp := hB.polytopeSet
    have hcross := fun {a b : E} (ha : a ∈ Set.extremePoints ℝ A)
        (hb : b ∈ Set.extremePoints ℝ B) ↦
      apply_eq_of_cross_edges hVW hAp hBp hA.subset hB.subset hA.zero_mem hB.zero_mem hA.centralAt
        hB.centralAt hA1 hB1 h hneg hedge ha hb
    have hsub : Set.extremePoints ℝ (convexHull ℝ (A ∪ B)) ⊆
        Set.extremePoints ℝ A ∪ Set.extremePoints ℝ B := by
      have e : convexHull ℝ (A ∪ B) =
          convexHull ℝ (Set.extremePoints ℝ A ∪ Set.extremePoints ℝ B) :=
        calc convexHull ℝ (A ∪ B)
            = convexHull ℝ (convexHull ℝ (Set.extremePoints ℝ A) ∪
                convexHull ℝ (Set.extremePoints ℝ B)) := by
              rw [hAp.convexHull_extremePoints, hBp.convexHull_extremePoints]
          _ = convexHull ℝ (Set.extremePoints ℝ A ∪ Set.extremePoints ℝ B) := by
              rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right]
      rw [e]
      exact extremePoints_convexHull_subset
    obtain ⟨a₀, ha₀⟩ := hAp.extremePoints_nonempty hA.nonempty
    obtain ⟨b₀, hb₀⟩ := hBp.extremePoints_nonempty hB.nonempty
    have hall : ∀ z ∈ Set.extremePoints ℝ A ∪ Set.extremePoints ℝ B, h z = h a₀ := by
      rintro z (hz | hz)
      · rw [hcross hz hb₀, hcross ha₀ hb₀]
      · exact (hcross ha₀ hz).symm
    rw [hall x (hsub hx), hall y (hsub hy)]

end KalaiD5
