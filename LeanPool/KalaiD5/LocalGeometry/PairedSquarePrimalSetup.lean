/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.MissingFacetsProportional
public import LeanPool.KalaiD5.LocalGeometry.PairedSquareLabels

/-!
# Strict pairs of the paired-square polytope: circuits and active labels

Setting: `H` is a polytope with core point `0` in a finite-dimensional real vector space `W`; its
vertices are labelled by `ev : Fin 7 ≃ extremePoints ℝ H` (`0, 1, 2, 3, X, Y, w` are `0, …, 6`)
and its facets by `e : Fin 8 ≃ {G : Face H // G.rank = finrank ℝ W}` (`Q₁, Q₂, Z₀, M_X, M_Y, M,
B, D` are `0, …, 7`), with incidences given by the table `pairedSquareFacet` (`hinc`). These are the
outputs of `PolytopeSet.exists_pairedSquare_labels`. We write `ν k = facetNormal H (e k)`,
`K = depBody ν` and `γ_k = depCoord ν k`. A label `k` is *active* if it vanishes on some facet of
`K`; this predicate is spelled out in the statements, in the hypothesis form of
`mem_depBody_of_active_nonneg`.

* `minimal_isPosCircuit_depCoord_iff_pairedSquareFacet` (Step 2): the minimal positive circuits of
  the `γ_k` are exactly the missing sets `Ω_u = {k | u ∉ pairedSquareFacet k}`
  (`minimal_isPosCircuit_depCoord_iff`, through the bijection `ev`).
* `exists_zeroSet_eq_singleton_of_pairedSquareFacet` (Step 2): for `dim W = 4`, every facet `L` of
  `K` has a singleton zero set `z(L)` (`exists_zeroSet_eq_singleton_of_facet`). Its hypotheses are
  `q = 8 ≥ d + 2` and three finite facts about the table, checked by `decide`: no missing set is a
  singleton (so every `γ_k ≠ 0`, `depCoord_eq_zero_iff`), the two-element missing sets
  `Ω_2 = {Z₀, B}`, `Ω_X = {Q₂, M_Y}`, `Ω_Y = {Q₁, M_X}` are pairwise disjoint, and the two unmatched
  labels `M`, `D` lie in a common missing set (`Ω_3 = {M, B, D}`).
* `exists_zeroSet_eq_singleton_of_active_pairedSquareFacet` (Step 2): an active label `k` is the
  exact zero set `{k}` of a point of `K`. The facet `L` on which `k` vanishes has `z(L) = {k}`, and
  it is nonempty since `dim K₀ = 8 - 4 - 1 = 3` (`finrank_depDir_add`), so
  `exists_mem_zeroSet_eq_of_face` applies.
* `exists_missing_subset_active_pairedSquareFacet` (Step 4): every active label lies in a missing
  set `Ω_u` all of whose labels are active. The active `γ_k` positively span `K₀*`
  (`exists_nonneg_sum_depCoord_active`); a minimal positive circuit of the active subfamily through
  `k` (`exists_minimal_isPosCircuit_mem`) is one of the whole family
  (`minimal_isPosCircuit_image_val`), hence a missing set.
-/

@[expose] public section

open Module Set

namespace KalaiD5

/-! ### Finite facts about the table -/

/-- The missing set `Ω_u` of the vertex label `u`: the facet labels `k` with
`u ∉ pairedSquareFacet k`. -/
private def missing (u : Fin 7) : Finset (Fin 8) :=
  Finset.univ.filter fun k ↦ u ∉ pairedSquareFacet k

/-- `Ω_u` as a set of labels. -/
private theorem coe_missing (u : Fin 7) :
    (missing u : Set (Fin 8)) = {k | u ∉ pairedSquareFacet k} := by
  ext k
  simp [missing]

/-- No missing set of the table is empty or a singleton. -/
private theorem two_le_card_missing : ∀ u, 2 ≤ (missing u).card := by decide

/-- The two-element missing sets of the table are pairwise disjoint. -/
private theorem disjoint_missing : ∀ u u', (missing u).card = 2 → (missing u').card = 2 →
    u ≠ u' → Disjoint (missing u) (missing u') := by decide

/-- Two distinct labels of the table, neither in a two-element missing set, lie in a common
missing set. -/
private theorem exists_mem_missing_of_unmatched : ∀ i j : Fin 8, i ≠ j →
    (∀ u, (missing u).card = 2 → i ∉ missing u) → (∀ u, (missing u).card = 2 → j ∉ missing u) →
    ∃ u, i ∈ missing u ∧ j ∈ missing u := by decide

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {H : Set W}

omit [FiniteDimensional ℝ W] in
/-- The missing set of a vertex `v = ev u` is the missing set of `u` in the table. -/
private theorem setOf_notMem_eq (ev : Fin 7 ≃ extremePoints ℝ H)
    (e : Fin 8 ≃ {G : Face H // G.rank = finrank ℝ W})
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face H) : Set W) ↔ u ∈ pairedSquareFacet k)
    {v : W} (hv : v ∈ extremePoints ℝ H) :
    {k | v ∉ ((e k : Face H) : Set W)} = (missing (ev.symm ⟨v, hv⟩) : Set (Fin 8)) := by
  rw [coe_missing]
  ext k
  simp only [mem_ofPred_eq, ← hinc, Equiv.apply_symm_apply]

/-- Part (a), Step 2 (the missing facets circuits lemma (c) for the table): the
minimal positive circuits of the coordinate normals `γ_k` are exactly the missing sets
`{k | u ∉ pairedSquareFacet k}` of the vertex labels `u`. -/
theorem minimal_isPosCircuit_depCoord_iff_pairedSquareFacet (hH : PolytopeSet H)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (ev : Fin 7 ≃ extremePoints ℝ H)
    (e : Fin 8 ≃ {G : Face H // G.rank = finrank ℝ W})
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face H) : Set W) ↔ u ∈ pairedSquareFacet k)
    (S : Set (Fin 8)) :
    Minimal (IsPosCircuit (depCoord fun i ↦ facetNormal H ((e i : Face H) : Set W))) S ↔
      ∃ u, S = {k | u ∉ pairedSquareFacet k} := by
  rw [minimal_isPosCircuit_depCoord_iff e hH h0 S]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨ev.symm ⟨v, hv⟩, (setOf_notMem_eq ev e hinc hv).trans (coe_missing _)⟩
  · rintro ⟨u, rfl⟩
    refine ⟨ev u, (ev u).property, ?_⟩
    ext k
    simp only [mem_ofPred_eq, hinc]

/-- The form of `minimal_isPosCircuit_depCoord_iff_pairedSquareFacet` used with the finite facts. -/
private theorem minimal_iff_missing (hH : PolytopeSet H)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (ev : Fin 7 ≃ extremePoints ℝ H)
    (e : Fin 8 ≃ {G : Face H // G.rank = finrank ℝ W})
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face H) : Set W) ↔ u ∈ pairedSquareFacet k)
    (S : Set (Fin 8)) :
    Minimal (IsPosCircuit (depCoord fun i ↦ facetNormal H ((e i : Face H) : Set W))) S ↔
      ∃ u, S = (missing u : Set (Fin 8)) := by
  simp only [minimal_isPosCircuit_depCoord_iff_pairedSquareFacet hH h0 ev e hinc, coe_missing]

/-- Part (a), Step 2 (the matching circuits lemma (c) for the table): if
`dim W = 4`, every facet `L` of the dependency body `K` has a singleton zero set `z(L)`. The
hypotheses of `exists_zeroSet_eq_singleton_of_facet` are `q = 8 ≥ d + 2` and three finite facts
about the table: no missing set is a singleton (so `γ_k ≠ 0`), the two-element missing sets are
pairwise disjoint, and two distinct unmatched labels share a missing set. -/
theorem exists_zeroSet_eq_singleton_of_pairedSquareFacet (hH : PolytopeSet H)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (ev : Fin 7 ≃ extremePoints ℝ H)
    (e : Fin 8 ≃ {G : Face H // G.rank = finrank ℝ W})
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face H) : Set W) ↔ u ∈ pairedSquareFacet k)
    (hd : finrank ℝ W = 4)
    (L : Face (depBody fun i ↦ facetNormal H ((e i : Face H) : Set W)))
    (hL : L.rank =
      finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal H ((e i : Face H) : Set W)))) :
    ∃ k, {j | ∀ z ∈ (L : Set (Fin 8 → ℝ)), z j = 0} = {k} := by
  classical
  have hmin := minimal_iff_missing hH h0 ev e hinc
  -- a missing set with the two labels `i ≠ k` is `{i, k}`
  have hpair : ∀ u i k, k ≠ i → ({i, k} : Set (Fin 8)) = (missing u : Set (Fin 8)) →
      (missing u).card = 2 ∧ i ∈ missing u ∧ k ∈ missing u := by
    intro u i k hki h
    have h' : missing u = {i, k} := by exact_mod_cast h.symm
    rw [h']
    exact ⟨Finset.card_pair hki.symm, by simp, by simp⟩
  refine exists_zeroSet_eq_singleton_of_facet e hH h0 ?_ ?_ ?_ ?_ L hL
  · simp [hd]
  · intro i hi
    obtain ⟨v, hv, hvi⟩ := (depCoord_eq_zero_iff e hH h0 i).1 hi
    rw [setOf_notMem_eq ev e hinc hv] at hvi
    have h := two_le_card_missing (ev.symm ⟨v, hv⟩)
    rw [Finset.coe_eq_singleton.1 hvi, Finset.card_singleton] at h
    omega
  · intro i k k' hk hk' hki hk'i
    obtain ⟨u, hu⟩ := (hmin _).1 hk
    obtain ⟨u', hu'⟩ := (hmin _).1 hk'
    obtain ⟨hu2, hiu, hku⟩ := hpair u i k hki hu
    obtain ⟨hu2', hiu', -⟩ := hpair u' i k' hk'i hu'
    obtain rfl : u = u' := by
      by_contra h
      exact Finset.disjoint_left.1 (disjoint_missing u u' hu2 hu2' h) hiu hiu'
    have : k ∈ ({i, k'} : Set (Fin 8)) := by
      rw [hu']
      exact hku
    simpa [hki] using this
  · intro i j hij hi hj
    have hun : ∀ i, (∀ k, ¬ Minimal (IsPosCircuit
        (depCoord fun i ↦ facetNormal H ((e i : Face H) : Set W))) {i, k}) →
        ∀ u, (missing u).card = 2 → i ∉ missing u := by
      intro i hi u hu hiu
      obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.1 hu
      rw [hab', Finset.mem_insert, Finset.mem_singleton] at hiu
      rcases hiu with rfl | rfl
      · exact hi b ((hmin _).2 ⟨u, by rw [hab']; simp⟩)
      · exact hi a ((hmin _).2 ⟨u, by rw [hab']; simp [Set.pair_comm]⟩)
    obtain ⟨u, hiu, hju⟩ := exists_mem_missing_of_unmatched i j hij (hun i hi) (hun j hj)
    exact ⟨_, (hmin _).2 ⟨u, rfl⟩, hiu, hju⟩

/-- Part (a), Step 2 (with the dependency body faces lemma (a)): if
`dim W = 4`, every active label `k` (one vanishing on some facet `L` of the dependency body `K`) is
the exact zero set `{k}` of a point of `K`. By `exists_zeroSet_eq_singleton_of_pairedSquareFacet`,
`z(L) = {k}`; `L` is nonempty since its rank `dim K₀ = 8 - 4 - 1` is positive, so
`exists_mem_zeroSet_eq_of_face` applies. -/
theorem exists_zeroSet_eq_singleton_of_active_pairedSquareFacet (hH : PolytopeSet H)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (ev : Fin 7 ≃ extremePoints ℝ H)
    (e : Fin 8 ≃ {G : Face H // G.rank = finrank ℝ W})
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face H) : Set W) ↔ u ∈ pairedSquareFacet k)
    (hd : finrank ℝ W = 4) (k : Fin 8)
    (hk : ∃ L : Face (depBody fun i ↦ facetNormal H ((e i : Face H) : Set W)),
      L.rank = finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal H ((e i : Face H) : Set W))) ∧
      ∀ y ∈ (L : Set (Fin 8 → ℝ)), y k = 0) :
    ∃ z ∈ depBody (fun i ↦ facetNormal H ((e i : Face H) : Set W)), {j | z j = 0} = {k} := by
  obtain ⟨L, hL, hLk⟩ := hk
  obtain ⟨k', hk'⟩ := exists_zeroSet_eq_singleton_of_pairedSquareFacet hH h0 ev e hinc hd L hL
  have hkk' : k ∈ ({k'} : Set (Fin 8)) := by
    rw [← hk']
    exact hLk
  rw [mem_singleton_iff.1 hkk']
  have hne : (L : Set (Fin 8 → ℝ)).Nonempty := by
    obtain ⟨q, hq, hpos⟩ := exists_pos_mem_depBody e hH h0
    have hdim := finrank_depDir_add e hH h0
    rw [vectorSpan_depBody hq hpos] at hL
    simp only [hd, Fintype.card_fin] at hdim
    rw [← ne_empty_iff_nonempty]
    intro hemp
    have := (Face.rank_eq_zero_iff L).2 hemp
    omega
  obtain ⟨z, hzL, hz⟩ := exists_mem_zeroSet_eq_of_face _ L hne
  exact ⟨z, L.isFaceOf.isExtreme.subset hzL, hz.trans hk'⟩

/-- Part (a), Step 4 (with the circuit rank lemma): every active label `k` lies
in the missing set of some vertex label `u` all of whose labels are active. The coordinate normals
of the active labels positively span `K₀*` (`exists_nonneg_sum_depCoord_active`), so `k` lies in a
minimal positive circuit of the active subfamily (`exists_minimal_isPosCircuit_mem`), which is a
minimal positive circuit of the whole family (`minimal_isPosCircuit_image_val`), hence a missing
set by Step 2. -/
theorem exists_missing_subset_active_pairedSquareFacet (hH : PolytopeSet H)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (ev : Fin 7 ≃ extremePoints ℝ H)
    (e : Fin 8 ≃ {G : Face H // G.rank = finrank ℝ W})
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face H) : Set W) ↔ u ∈ pairedSquareFacet k)
    (k : Fin 8)
    (hk : ∃ L : Face (depBody fun i ↦ facetNormal H ((e i : Face H) : Set W)),
      L.rank = finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal H ((e i : Face H) : Set W))) ∧
      ∀ y ∈ (L : Set (Fin 8 → ℝ)), y k = 0) :
    ∃ u, u ∉ pairedSquareFacet k ∧ ∀ j, u ∉ pairedSquareFacet j →
      ∃ L : Face (depBody fun i ↦ facetNormal H ((e i : Face H) : Set W)),
        L.rank =
          finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal H ((e i : Face H) : Set W))) ∧
        ∀ y ∈ (L : Set (Fin 8 → ℝ)), y j = 0 := by
  classical
  set ν : Fin 8 → Module.Dual ℝ W := fun i ↦ facetNormal H ((e i : Face H) : Set W) with hν
  set s : Set (Fin 8) := {j | ∃ L : Face (depBody ν),
    L.rank = finrank ℝ (vectorSpan ℝ (depBody ν)) ∧ ∀ y ∈ (L : Set (Fin 8 → ℝ)), y j = 0} with hs
  -- the coordinate normals of the active labels positively span `K₀*`
  have hspan : ∀ φ : Module.Dual ℝ (depDir ν), ∃ c : s → ℝ, (∀ i, 0 ≤ c i) ∧
      φ = ∑ i, c i • (fun i : s ↦ depCoord ν i) i := by
    intro φ
    obtain ⟨c, hc0, hcs, hφ⟩ := exists_nonneg_sum_depCoord_active e hH h0 φ
    refine ⟨fun i ↦ c i, fun i ↦ hc0 i, ?_⟩
    rw [hφ]
    exact Finset.sum_congr_set s _ _ (fun _ _ ↦ rfl) fun j hj ↦ by
      by_cases hcj : c j = 0
      · rw [hcj, zero_smul]
      · exact absurd (hcs j hcj) hj
  obtain ⟨S, hS, hkS⟩ := exists_minimal_isPosCircuit_mem hspan ⟨k, hk⟩
  obtain ⟨u, hu⟩ :=
    (minimal_isPosCircuit_depCoord_iff_pairedSquareFacet hH h0 ev e hinc _).1
      (minimal_isPosCircuit_image_val hS)
  refine ⟨u, ?_, fun j hj ↦ ?_⟩
  · have : k ∈ Subtype.val '' S := ⟨_, hkS, rfl⟩
    rw [hu] at this
    exact this
  · have : j ∈ Subtype.val '' S := by
      rw [hu]
      exact hj
    obtain ⟨⟨j', hj'⟩, -, rfl⟩ := this
    exact hj'

end PolytopeSet

end KalaiD5
