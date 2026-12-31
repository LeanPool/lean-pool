/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalCharge
public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Geometry.VertexFigureFaces
public import LeanPool.KalaiD5.LocalGeometry.DifferenceBody
public import LeanPool.KalaiD5.LocalGeometry.FullDifference

/-!
# Strictly antipodal partners

Write `A^ℓ = {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x}`.

* (H1) `PolytopeSet.exists_isStrictlyAntipodal_of_mem_argmax`: if a vertex `u` of a polytope `F`
  maximizes a functional `φ` that is not constant on `F`, then `u` has a strictly antipodal
  partner `w` that minimizes `φ`. Expose `{u}` by `ψ` and let `K` be the `(-ψ)`-maximal face of
  the `φ`-minimal face. By `argmax_sub` the iterated support face of `F - F` is `{u} - K`. A vertex
  `u - w` of it is exposed by some `ℓ`, which gives `F^ℓ = {u}` and `F^(-ℓ) = {w}`.
* (H2) `PolytopeSet.two_mul_ncard_le_natCard_isStrictlyAntipodal`: a three-polytope with at most
  five facets has at least `2 f₀` ordered strictly antipodal pairs. Every vertex lies in at least
  three facets (the vertex figure is a polygon, so Euler's relation applies), a partner off a
  facet `G ∋ u` comes from (H1) with `G = F^φ`, and a second facet through `u` and the first
  partner gives a second partner.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

namespace PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### H1: a strictly antipodal partner among the minimizers of `φ` -/

/-- If a vertex `u` of a polytope `F` maximizes a functional `φ`
that is not constant on `F`, then `u` has a strictly antipodal partner `w` among the minimizers
of `φ`. The proof exposes a vertex of the face `{u} - K` of the difference body `F - F`; no
perturbation is needed. -/
theorem exists_isStrictlyAntipodal_of_mem_argmax {F : Set E} (hF : PolytopeSet F)
    {u : E} (hu : u ∈ extremePoints ℝ F) (φ : Module.Dual ℝ E) (hmax : ∀ y ∈ F, φ y ≤ φ u)
    (hlt : ∃ y ∈ F, φ y < φ u) :
    ∃ w ∈ F, (∀ y ∈ F, φ w ≤ φ y) ∧ IsStrictlyAntipodal F u w := by
  classical
  have huF : u ∈ F := extremePoints_subset hu
  obtain ⟨ψ, hψ⟩ := IsFaceOf.exists_eq_argmax hF
    (⟨convex_singleton u, isExtreme_singleton.2 hu⟩ : IsFaceOf {u} F) (singleton_nonempty u)
  have huψ : ∀ y ∈ F, ψ y ≤ ψ u := by
    have : u ∈ {x ∈ F | ∀ y ∈ F, ψ y ≤ ψ x} := hψ ▸ rfl
    exact this.2
  set A := {x ∈ F | ∀ y ∈ F, φ y ≤ φ x} with hAdef
  set B := {x ∈ F | ∀ y ∈ F, (-φ) y ≤ (-φ) x} with hBdef
  have hB : IsFaceOf B F := isFaceOf_argmax hF.convex (-φ)
  have hBpoly : PolytopeSet B := hB.polytopeSet hF
  have hBne : B.Nonempty := hF.argmax_nonempty ⟨u, huF⟩ (-φ)
  set K := {x ∈ B | ∀ y ∈ B, (-ψ) y ≤ (-ψ) x} with hKdef
  have hD : PolytopeSet (F - F) := hF.sub hF
  set D1 := {x ∈ F - F | ∀ y ∈ F - F, φ y ≤ φ x} with hD1def
  have hD1face : IsFaceOf D1 (F - F) := isFaceOf_argmax hD.convex φ
  set D2 := {x ∈ D1 | ∀ y ∈ D1, ψ y ≤ ψ x} with hD2def
  have hD2face : IsFaceOf D2 (F - F) := (isFaceOf_argmax hD1face.convex ψ).trans hD1face
  have hAψ : {x ∈ A | ∀ y ∈ A, ψ y ≤ ψ x} = {u} := by
    ext x
    constructor
    · rintro ⟨⟨hxF, -⟩, hx⟩
      have h1 := hx u ⟨huF, hmax⟩
      have : x ∈ {x ∈ F | ∀ y ∈ F, ψ y ≤ ψ x} := ⟨hxF, fun y hy ↦ (huψ y hy).trans h1⟩
      rw [← hψ] at this
      exact this
    · rintro rfl
      exact ⟨⟨huF, hmax⟩, fun y hy ↦ huψ y hy.1⟩
  have hD2 : D2 = {u} - K := by
    rw [hD2def, hD1def, argmax_sub φ, argmax_sub ψ, hAψ]
  have hBK : K.Nonempty := hBpoly.argmax_nonempty hBne (-ψ)
  obtain ⟨k, hk⟩ := hBK
  have hD2ne : D2.Nonempty := ⟨u - k, by rw [hD2]; exact ⟨u, rfl, k, hk, rfl⟩⟩
  obtain ⟨x, hx⟩ := (hD2face.polytopeSet hD).extremePoints_nonempty hD2ne
  have hxD : x ∈ extremePoints ℝ (F - F) := by
    rw [hD2face.extremePoints_eq] at hx
    exact hx.2
  have hxD2 : x ∈ D2 := extremePoints_subset hx
  rw [hD2] at hxD2
  obtain ⟨u', hu', w, hwK, hxw⟩ := hxD2
  rw [mem_singleton_iff] at hu'
  rw [hu'] at hxw
  simp only at hxw
  have hwB : w ∈ B := hwK.1
  have hwF : w ∈ F := hwB.1
  obtain ⟨ℓ, hℓ⟩ := IsFaceOf.exists_eq_argmax hD
    (⟨convex_singleton x, isExtreme_singleton.2 hxD⟩ : IsFaceOf {x} (F - F)) (singleton_nonempty x)
  have hxmax : ∀ d ∈ F - F, ℓ d ≤ ℓ x := by
    have : x ∈ {z ∈ F - F | ∀ y ∈ F - F, ℓ y ≤ ℓ z} := hℓ ▸ rfl
    exact this.2
  have hxuniq : ∀ d ∈ F - F, (∀ y ∈ F - F, ℓ y ≤ ℓ d) → d = x := by
    intro d hd hdmax
    have : d ∈ ({x} : Set E) := by rw [hℓ]; exact ⟨hd, hdmax⟩
    exact this
  have hℓu : ∀ y ∈ F, ℓ y ≤ ℓ u := by
    intro y hy
    have := hxmax (y - w) ⟨y, hy, w, hwF, rfl⟩
    rw [← hxw, map_sub, map_sub] at this
    linarith
  have hℓw : ∀ y ∈ F, ℓ w ≤ ℓ y := by
    intro y hy
    have := hxmax (u - y) ⟨u, huF, y, hy, rfl⟩
    rw [← hxw, map_sub, map_sub] at this
    linarith
  have hφw : ∀ y ∈ F, φ w ≤ φ y := fun y hy ↦ by
    have := hwB.2 y hy
    simp only [LinearMap.neg_apply] at this
    linarith
  refine ⟨w, hwF, hφw, ?_, ℓ, ?_, ?_⟩
  · rintro rfl
    obtain ⟨y0, hy0, hlt0⟩ := hlt
    linarith [hφw y0 hy0]
  · ext a
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · have hd := hxuniq (a - w) ⟨a, ha.1, w, hwF, rfl⟩ (fun d hd ↦ by
        obtain ⟨y1, hy1, y2, hy2, rfl⟩ := hd
        simp only [map_sub]
        linarith [ha.2 y1 hy1, hℓw y2 hy2])
      rw [← hxw] at hd
      exact sub_left_injective hd
    · rw [mem_singleton_iff] at ha
      subst ha
      exact ⟨huF, hℓu⟩
  · ext b
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · have hd := hxuniq (u - b) ⟨u, huF, b, hb.1, rfl⟩ (fun d hd ↦ by
        obtain ⟨y1, hy1, y2, hy2, rfl⟩ := hd
        simp only [map_sub]
        linarith [hℓu y1 hy1, hb.2 y2 hy2])
      rw [← hxw] at hd
      exact sub_right_injective hd
    · rw [mem_singleton_iff] at hb
      subst hb
      exact ⟨hwF, hℓw⟩

/-! ### H2: two partners per vertex when there are at most five facets -/

/-- A vertex of a three-polytope lies in at least three facets (its vertex figure is a polygon). -/
private theorem three_le_natCard_facets_mem {F : Set E} (hF : PolytopeSet F)
    (h3 : finrank ℝ (vectorSpan ℝ F) = 3) {u : E} (hu : u ∈ extremePoints ℝ F) :
    3 ≤ Nat.card {G : Face F // G.rank = 3 ∧ u ∈ (G : Set E)} := by
  obtain ⟨Y, hY, hdY, hcard⟩ := hF.exists_vertexFigure_card hu (d := 2) h3
  rw [hcard 2]
  have hYne : Y.Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h0 ↦ ?_
    rw [h0, vectorSpan_empty, finrank_bot] at hdY
    omega
  have hE := hY.sum_range_neg_one_pow_natCard_rank hYne hdY
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hE
  rw [PolytopeSet.natCard_rank_eq_zero, PolytopeSet.natCard_rank_eq_finrank_add_one hY hYne hdY,
    hY.natCard_rank_eq_one] at hE
  have hn := hY.finrank_vectorSpan_add_one_le_ncard hYne
  rw [hdY] at hn
  norm_num at hE
  omega

/-- Both members of a strictly antipodal pair are vertices. -/
private theorem isStrictlyAntipodal_mem_extremePoints {F : Set E} (hF : Convex ℝ F) {a b : E}
    (h : IsStrictlyAntipodal F a b) :
    a ∈ extremePoints ℝ F ∧ b ∈ extremePoints ℝ F := by
  obtain ⟨-, ℓ, ha, hb⟩ := h
  have hfa := isFaceOf_argmax hF ℓ
  have hfb := isFaceOf_argmax hF (-ℓ)
  have hb' : {x ∈ F | ∀ y ∈ F, (-ℓ) y ≤ (-ℓ) x} = {b} := by
    rw [← hb]; ext x; simp
  rw [ha] at hfa
  rw [hb'] at hfb
  exact ⟨isExtreme_singleton.1 hfa.isExtreme, isExtreme_singleton.1 hfb.isExtreme⟩

/-- Through any facet `G ∋ u` of a three-polytope, `u` has a strictly antipodal partner off `G`. -/
private theorem exists_partner_not_mem {F : Set E} (hF : PolytopeSet F)
    (h3 : finrank ℝ (vectorSpan ℝ F) = 3) {u : E} (hu : u ∈ extremePoints ℝ F)
    (G : Face F) (hG : G.rank = 3) (huG : u ∈ (G : Set E)) :
    ∃ w, w ∉ (G : Set E) ∧ IsStrictlyAntipodal F u w := by
  obtain ⟨φ, hφ⟩ := IsFaceOf.exists_eq_argmax hF G.isFaceOf ⟨u, huG⟩
  have hφ' : (G : Set E) = {x ∈ F | ∀ y ∈ F, φ y ≤ φ x} := hφ
  have huG' : u ∈ {x ∈ F | ∀ y ∈ F, φ y ≤ φ x} := hφ' ▸ huG
  have hGF : (G : Set E) ≠ F := by
    intro h
    have hne : (G : Set E).Nonempty := ⟨u, huG⟩
    have := Face.rank_eq_finrank_vectorSpan_add_one G hne
    rw [h, h3] at this
    omega
  obtain ⟨y, hyF, hyG⟩ : ∃ y ∈ F, y ∉ (G : Set E) := by
    by_contra hcon
    push Not at hcon
    exact hGF (Set.Subset.antisymm G.isFaceOf.isExtreme.subset hcon)
  have hylt : φ y < φ u := by
    rw [hφ'] at hyG
    simp only [mem_ofPred_eq, not_and, not_forall, not_le] at hyG
    obtain ⟨z, hz, hzy⟩ := hyG hyF
    exact hzy.trans_le (huG'.2 z hz)
  obtain ⟨w, hwF, hwmin, hw⟩ :=
    exists_isStrictlyAntipodal_of_mem_argmax hF hu φ huG'.2 ⟨y, hyF, hylt⟩
  refine ⟨w, fun hwG ↦ ?_, hw⟩
  rw [hφ'] at hwG
  have := hwG.2 u (extremePoints_subset hu)
  have := hwmin y hyF
  linarith

/-- In a three-polytope with at most five facets, every vertex has two distinct partners: a
partner `w₁` off some facet through `u`, then a facet through both `u` and `w₁` (each lies in
at least three of at most five facets) and a partner off that facet. -/
private theorem exists_two_partners {F : Set E} (hF : PolytopeSet F)
    (h3 : finrank ℝ (vectorSpan ℝ F) = 3) (h5 : Nat.card {G : Face F // G.rank = 3} ≤ 5)
    {u : E} (hu : u ∈ extremePoints ℝ F) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ IsStrictlyAntipodal F u w₁ ∧ IsStrictlyAntipodal F u w₂ := by
  classical
  have := hF.finite_face
  have := Fintype.ofFinite (Face F)
  have hu3 := three_le_natCard_facets_mem hF h3 hu
  obtain ⟨⟨G₁, hG₁, huG₁⟩⟩ : Nonempty {G : Face F // G.rank = 3 ∧ u ∈ (G : Set E)} :=
    (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨w₁, hw₁G, hw₁⟩ := exists_partner_not_mem hF h3 hu G₁ hG₁ huG₁
  have hw₁V := (isStrictlyAntipodal_mem_extremePoints hF.convex hw₁).2
  have hw3 := three_le_natCard_facets_mem hF h3 hw₁V
  set T := Finset.univ.filter (fun G : Face F ↦ G.rank = 3)
  set Su := Finset.univ.filter (fun G : Face F ↦ G.rank = 3 ∧ u ∈ (G : Set E))
  set Sw := Finset.univ.filter (fun G : Face F ↦ G.rank = 3 ∧ w₁ ∈ (G : Set E))
  have hT : T.card ≤ 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h5; exact h5
  have hSu : 3 ≤ Su.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hu3; exact hu3
  have hSw : 3 ≤ Sw.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hw3; exact hw3
  have hsub : Su ∪ Sw ⊆ T := by
    intro G hG
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T, Su, Sw] at hG ⊢
    rcases hG with h | h <;> exact h.1
  have hint : (Su ∩ Sw).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_union_add_card_inter Su Sw
    have := Finset.card_le_card hsub
    omega
  obtain ⟨G₂, hG₂⟩ := hint
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Su, Sw] at hG₂
  obtain ⟨w₂, hw₂G, hw₂⟩ := exists_partner_not_mem hF h3 hu G₂ hG₂.1.1 hG₂.1.2
  exact ⟨w₁, w₂, fun h ↦ hw₂G (h ▸ hG₂.2.2), hw₁, hw₂⟩

/-- A three-polytope with at most five facets has at least `2 f₀`
ordered strictly antipodal pairs. -/
theorem two_mul_ncard_le_natCard_isStrictlyAntipodal {F : Set E} (hF : PolytopeSet F)
    (h3 : finrank ℝ (vectorSpan ℝ F) = 3) (h5 : Nat.card {G : Face F // G.rank = 3} ≤ 5) :
    2 * (extremePoints ℝ F).ncard ≤ Nat.card {p : E × E // IsStrictlyAntipodal F p.1 p.2} := by
  classical
  have hV := hF.extremePoints_finite
  have : Finite (extremePoints ℝ F) := hV.to_subtype
  have hfinP : Finite {p : E × E // IsStrictlyAntipodal F p.1 p.2} := by
    refine Finite.of_injective (fun p : {p : E × E // IsStrictlyAntipodal F p.1 p.2} ↦
      ((⟨p.val.1, (isStrictlyAntipodal_mem_extremePoints hF.convex p.property).1⟩ : extremePoints ℝ
          F),
       (⟨p.val.2, (isStrictlyAntipodal_mem_extremePoints hF.convex p.property).2⟩ :
          extremePoints ℝ F))) ?_
    intro p q h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  choose w₁ w₂ hne h₁ h₂ using fun u : extremePoints ℝ F ↦ exists_two_partners hF h3 h5 u.property
  let f : extremePoints ℝ F × Bool → {p : E × E // IsStrictlyAntipodal F p.1 p.2} :=
    fun x ↦ if x.2 then ⟨(x.1.val, w₁ x.1), h₁ x.1⟩ else ⟨(x.1.val, w₂ x.1), h₂ x.1⟩
  have hf : Function.Injective f := by
    rintro ⟨u, b⟩ ⟨u', b'⟩ h
    have h1 : u = u' := by
      have := congrArg (fun p : {p : E × E // IsStrictlyAntipodal F p.1 p.2} ↦ p.val.1) h
      cases b <;> cases b' <;> exact Subtype.ext (by simpa [f] using this)
    subst h1
    have h2 := congrArg (fun p : {p : E × E // IsStrictlyAntipodal F p.1 p.2} ↦ p.val.2) h
    cases b <;> cases b'
    · rfl
    · exact (hne u (show w₁ u = w₂ u from h2.symm)).elim
    · exact (hne u (show w₁ u = w₂ u from h2)).elim
    · rfl
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at this
  linarith

end PolytopeSet

end KalaiD5
