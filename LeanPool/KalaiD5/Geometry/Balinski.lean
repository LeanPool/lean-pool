/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.VertexCut

/-!
# Balinski's theorem: the edge graph of a `d`-polytope is `d`-connected

Attribution: M. L. Balinski,
*Pacific J. Math.* 11 (1961) 431-434; the proof is the textbook one (Ziegler, *Lectures on
Polytopes*, Theorem 3.14), over `PolytopeSet.reflTransGen_isEdge_of_lt`.

If `S` is a finite set with fewer than `d = dim X` points, a functional `μ` vanishing on the
direction of the affine span of `S ∪ {v}` is constant on `S ∪ {v}` but not on `V(X)`. The vertices
strictly on either side of the hyperplane `{μ = μ v}` are edge-connected avoiding `S`
(`reflTransGen_isEdge_of_lt`), and every vertex on the hyperplane has a neighbour on a nonempty
side (`exists_isEdge_lt`). No finite-dimensionality of `E` is assumed.
-/

@[expose] public section

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- Assembly step of Balinski's theorem for one side of the cut. Let `μ` be constant `= t` on `S`,
let `v ∉ S` be a vertex with `μ v = t`, and let some vertex `a` have `t < μ a`. Then every vertex
`u ∉ S` with `t ≤ μ u` is joined to `v` by a path of edges of `X` avoiding `S`. -/
private theorem reflTransGen_isEdge_of_le_aux (hX : PolytopeSet X) (S : Finset E)
    (μ : Module.Dual ℝ E) (t : ℝ) (hS : ∀ s ∈ S, μ s = t) {v a u : E}
    (hv : v ∈ Set.extremePoints ℝ X) (hvS : v ∉ S) (hvt : μ v = t)
    (ha : a ∈ Set.extremePoints ℝ X) (hat : t < μ a) (hu : u ∈ Set.extremePoints ℝ X)
    (htu : t ≤ μ u) (huS : u ∉ S) :
    Relation.ReflTransGen (fun a b ↦ IsEdge X a b ∧ a ∉ S ∧ b ∉ S) v u := by
  have hmono : ∀ x y, (IsEdge X x y ∧ t < μ x ∧ t < μ y) → (IsEdge X x y ∧ x ∉ S ∧ y ∉ S) :=
    fun x y h ↦ ⟨h.1, fun hx ↦ (hS x hx ▸ h.2.1).false, fun hy ↦ (hS y hy ▸ h.2.2).false⟩
  have hnotS : ∀ x, t < μ x → x ∉ S := fun x hx hxS ↦ (hS x hxS ▸ hx).false
  obtain ⟨v', hvv', hv'lt⟩ := exists_isEdge_lt hX hv μ ha (hvt ▸ hat)
  rw [hvt] at hv'lt
  have hv'X := hvv'.mem_extremePoints_right
  refine Relation.ReflTransGen.head ⟨hvv', hvS, hnotS v' hv'lt⟩ ?_
  rcases htu.lt_or_eq with h | h
  · exact Relation.ReflTransGen.mono (fun x y h ↦ hmono x y h) _ _
      (reflTransGen_isEdge_of_lt hX μ t hv'X hu hv'lt h)
  · obtain ⟨u', huu', hu'lt⟩ := exists_isEdge_lt hX hu μ ha (h ▸ hat)
    rw [← h] at hu'lt
    have hu'X := huu'.mem_extremePoints_right
    exact (Relation.ReflTransGen.mono (fun x y h ↦ hmono x y h) _ _
      (reflTransGen_isEdge_of_lt hX μ t hv'X hu'X hv'lt hu'lt)).tail ⟨huu'.symm, hnotS u' hu'lt,
        huS⟩

/-- **Balinski's theorem** (Balinski 1961; Ziegler,
*Lectures on Polytopes*, Theorem 3.14): the edge graph of a `d`-polytope is `d`-connected. If `S` is
a finite set with fewer than `d = dim X` points, any two vertices of `X` outside `S` are joined by a
path along edges of `X` none of whose vertices lies in `S`. -/
theorem reflTransGen_isEdge_of_card_lt (hX : PolytopeSet X) (S : Finset E)
    (hS : S.card < Module.finrank ℝ (vectorSpan ℝ X)) {v w : E}
    (hv : v ∈ Set.extremePoints ℝ X) (hw : w ∈ Set.extremePoints ℝ X) (hvS : v ∉ S)
    (hwS : w ∉ S) :
    Relation.ReflTransGen (fun a b ↦ IsEdge X a b ∧ a ∉ S ∧ b ∉ S) v w := by
  classical
  -- (1) a functional `μ` vanishing on the direction `W` of `aff (S ∪ {v})`, nonzero on `X`
  set W : Submodule ℝ E := Submodule.span ℝ ((S.image (· - v) : Finset E) : Set E) with hW
  have hWrank : Module.finrank ℝ W < Module.finrank ℝ (vectorSpan ℝ X) :=
    (finrank_span_finset_le_card _).trans_lt ((Finset.card_image_le).trans_lt hS)
  have hnle : ¬ vectorSpan ℝ X ≤ W := fun h ↦ by
    have := Submodule.finrank_mono h
    omega
  obtain ⟨x, hxX, hxW⟩ := IsConcreteLE.not_le_iff_exists.1 hnle
  obtain ⟨μ, hμx, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxW inferInstance
  have hμW : ∀ y ∈ W, μ y = 0 := fun y hy ↦ by
    have h : μ y ∈ Submodule.map μ W := Submodule.mem_map_of_mem hy
    rw [hmap] at h
    exact (Submodule.mem_bot ℝ).1 h
  obtain ⟨t, hvt⟩ : ∃ t, μ v = t := ⟨_, rfl⟩
  have hSt : ∀ s ∈ S, μ s = t := fun s hs ↦ by
    have := hμW (s - v) (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs)))
    rwa [map_sub, sub_eq_zero, hvt] at this
  -- (2) `μ` is not constant on the vertices
  have hex : ∃ a ∈ Set.extremePoints ℝ X, μ a ≠ t := by
    by_contra hcon
    push Not at hcon
    have hsub : X ⊆ μ ⁻¹' {t} := by
      rw [← hX.convexHull_extremePoints]
      exact convexHull_min (fun a ha ↦ hcon a ha) ((convex_singleton t).linear_preimage μ)
    refine hμx ?_
    have hle : vectorSpan ℝ X ≤ LinearMap.ker μ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨p, hp, q, hq, rfl⟩
      have h1 : μ p = t := hsub hp
      have h2 : μ q = t := hsub hq
      simp [h1, h2]
    exact hle hxX
  -- (3), (4) every vertex outside `S` is joined to `v`
  have hneg : ∀ s ∈ S, (-μ) s = -t := fun s hs ↦ by simp [hSt s hs]
  have hall : ∀ u ∈ Set.extremePoints ℝ X, u ∉ S →
      Relation.ReflTransGen (fun a b ↦ IsEdge X a b ∧ a ∉ S ∧ b ∉ S) v u := by
    intro u hu huS
    obtain ⟨a, ha, hat⟩ := hex
    have hpos : ∀ b ∈ Set.extremePoints ℝ X, t < μ b → t ≤ μ u →
        Relation.ReflTransGen (fun a b ↦ IsEdge X a b ∧ a ∉ S ∧ b ∉ S) v u :=
      fun b hb hbt htu ↦ reflTransGen_isEdge_of_le_aux hX S μ t hSt hv hvS hvt hb hbt hu htu huS
    have hneg' : ∀ b ∈ Set.extremePoints ℝ X, μ b < t → μ u ≤ t →
        Relation.ReflTransGen (fun a b ↦ IsEdge X a b ∧ a ∉ S ∧ b ∉ S) v u :=
      fun b hb hbt htu ↦ reflTransGen_isEdge_of_le_aux hX S (-μ) (-t) hneg hv hvS
        (by simp [hvt]) hb (by simpa using hbt) hu (by simpa using htu) huS
    rcases lt_trichotomy (μ u) t with h | h | h
    · exact hneg' u hu h h.le
    · rcases lt_or_gt_of_ne hat with h' | h'
      · exact hneg' a ha h' h.le
      · exact hpos a ha h' h.ge
    · exact hpos u hu h h.le
  exact hall w hw hwS

end PolytopeSet

end KalaiD5
