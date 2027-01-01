/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CombIncidence
public import LeanPool.KalaiD5.Geometry.Stacking.CombEquiv
public import LeanPool.KalaiD5.Geometry.Stacking.Counts
public import LeanPool.KalaiD5.Geometry.Stacking.Faces
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicCore
public import LeanPool.KalaiD5.Recognition.StackedPrism.Model

/-!
# Stacked prisms: invariance of the type, intrinsic coordinates and labels

"`X` has type `F_h`" is the pair of hypotheses `(hh : h ≤ 2)` and
`(hT : ∃ Y G w, IsStacking X Y G w ∧ CombEquiv Y M_h)`, with
`M_h = pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)`; no new definition of the type.

* `IsStacking.finrank_vectorSpan_of_stackedPrism` (a): a realization of `F_h` has dimension `4`.
* `CombEquiv.exists_isStacking_of_stackedPrism` (b): a polytope combinatorially equivalent to a
  realization of `F_h` is one (`CombEquiv.exists_isStacking`).
* `exists_core_of_stackedPrism` (c): in intrinsic coordinates (`T : vectorSpan ℝ X →ᵃ[ℝ] E`,
  `PolytopeSet.exists_injective_core_preimage`) the preimage is again a realization of `F_h`,
  with core point `0`.
* `stackedPrismInc`: the vertex–facet table of the stacked prism.
* `IsStacking.exists_stackedPrism_labels` (c), (d): the vertices `w, g_s, b_s` and the facets
  `T, R_t, S_t` of a realization, labelled bijectively, satisfy the table. The missing sets (d)
  are `{k | ¬ stackedPrismInc p u k}`.
* `combEquiv_of_stackedPrism` (e): any two realizations of `F_h` are combinatorially equivalent
  (`combEquiv_of_incidence`).

Proof of the labels. `G` is a facet of `Y` with four vertices, so its image in `Face M_h` is a
simplex facet, and `exists_pyrModel_prism_labels` (P1) labels the vertices and facets of `M_h` with
`G` as `Λ₀`; the labels are pulled back to `Y` (`Face.rank_orderIso_apply`,
`ncard_extremePoints_orderIso`), the rank-`1` faces of `Y` being the singletons of its vertices.
The vertices of `X` are those of `Y` and `w` (`IsStacking.extremePoints_eq`, `IsStacking.notMem`).
The ridges of the simplex `G = |s|` are the faces `H_t` omitting one vertex `g_t`
(`exists_orderIso_finset_closedInterior`). By `IsStacking.rank_eq_finrank_iff` the facets of
`X` are the facets `T, R_t ≠ G` of `Y` and the joins `S_t = conv (H_t ∪ {w})`; a vertex of `Y` lies
in `S_t` iff it lies in `H_t`, since `S_t ∩ Y = H_t` (`IsStacking.convexHull_insert_inter`).
Distinct facet labels give distinct facets because the columns of the table differ (checked by
`decide`).
-/

@[expose] public section

open Set Module Function

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### The type invariant of the stacked prism -/

/-- A polytope of type `M = pyr^h(Δ_p × Δ_1)` has dimension `p + 1 + h`. -/
private theorem finrank_vectorSpan_of_combEquiv {Y : Set E} {p h : ℕ} (hY : PolytopeSet Y)
    (hne : Y.Nonempty) (hM : CombEquiv Y (pyrModel h (simplexModel p ×ˢ simplexModel 1))) :
    finrank ℝ (vectorSpan ℝ Y) = p + 1 + h := by
  obtain ⟨e⟩ := hM
  rw [← finrank_vectorSpan_pyrModel_simplexModel_prod p 1 h]
  exact (finrank_vectorSpan_eq_of_orderIso (polytopeSet_pyrModel
    ((polytopeSet_simplexModel p).prod (polytopeSet_simplexModel 1)) h) hY hne e.symm).2.symm

/-- A realization of `F_h` (`X` obtained from a
polytope `Y` of type `M_h = pyr^h(Δ_{3-h} × Δ_1)` by stacking) has dimension `4`. -/
theorem IsStacking.finrank_vectorSpan_of_stackedPrism {X Y G : Set E} {w : E} {h : ℕ}
    (hh : h ≤ 2) (hs : IsStacking X Y G w)
    (hM : CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    finrank ℝ (vectorSpan ℝ X) = 4 := by
  rw [hs.finrank_vectorSpan_eq, finrank_vectorSpan_of_combEquiv hs.polytopeSet
    (hs.nonempty_facet.mono hs.facet_subset) hM]
  omega

/-- A polytope `X'` combinatorially equivalent to a
realization `X` of `F_h` is a realization of `F_h`. -/
theorem CombEquiv.exists_isStacking_of_stackedPrism {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {X' : Set E'} {X : Set E} {h : ℕ} (hX' : PolytopeSet X') (hX'X : CombEquiv X' X) (hh : h ≤ 2)
    (hT : ∃ (Y G : Set E) (w : E), IsStacking X Y G w ∧
      CombEquiv Y (KalaiD5.pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    ∃ (Y' G' : Set E') (w' : E'), IsStacking X' Y' G' w' ∧
      CombEquiv Y' (KalaiD5.pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)) := by
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  exact CombEquiv.exists_isStacking hX' hX'X hs hM
    (by rw [hs.finrank_vectorSpan_of_stackedPrism hh hM]; norm_num)

/-- Intrinsic coordinates: a realization `X` of `F_h`
in a finite-dimensional space is the image of the polytope `T ⁻¹' X` in `vectorSpan ℝ X` under an
injective affine map `T`; the preimage has core point `0`, `dim (vectorSpan ℝ X) = 4`, and the
preimage is again a realization of `F_h`. -/
theorem exists_core_of_stackedPrism {X : Set E} {h : ℕ} (hh : h ≤ 2)
    (hT : ∃ (Y G : Set E) (w : E), IsStacking X Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    ∃ T : vectorSpan ℝ X →ᵃ[ℝ] E, Function.Injective T ∧ T '' (T ⁻¹' X) = X ∧
      PolytopeSet (T ⁻¹' X) ∧ (∀ x, ∃ t : ℝ, 0 < t ∧ t • x ∈ T ⁻¹' X) ∧
      finrank ℝ (vectorSpan ℝ X) = 4 ∧
      ∃ (Y G : Set (vectorSpan ℝ X)) (w : vectorSpan ℝ X), IsStacking (T ⁻¹' X) Y G w ∧
        CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)) := by
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  obtain ⟨T, hTi, himage, hX', hcore⟩ :=
    hs.polytopeSet_self.exists_injective_core_preimage ⟨w, hs.mem_self⟩
  have hc : CombEquiv (T ⁻¹' X) X := by
    have := combEquiv_image_of_injective T hTi (T ⁻¹' X)
    rwa [himage] at this
  exact ⟨T, hTi, himage, hX', hcore, hs.finrank_vectorSpan_of_stackedPrism hh hM,
    CombEquiv.exists_isStacking_of_stackedPrism hX' hc hh ⟨Y, G, w, hs, hM⟩⟩

/-! ### The incidence table -/

/-- The vertex–facet incidence table of a stacked prism, with
`m = p + 1` vertices on each layer of the prism. Vertices: `none` is the stacked vertex `w`,
`some (Sum.inl s)` is `g_{s+1}` (the vertices of the stacked facet `G`) and `some (Sum.inr s)` is
`b_{s+1}`. Facets: `none` is `T`, `some (false, t)` is `R_{t+1}` and `some (true, t)` is
`S_{t+1}`. The vertex `w` lies in every `S_t` and in no `T, R_t`; `g_s` lies in `R_t` iff `s ≠ t`,
in `S_t` iff `s ≠ t`, and in `T` iff `s > m`; `b_s` lies in `T`, in `R_t` iff `s ≠ t`, and in no
`S_t`. -/
def stackedPrismInc (p : ℕ) : Option (Fin 4 ⊕ Fin (p + 1)) → Option (Bool × Fin 4) → Prop
  | none, none => False
  | none, some (false, _) => False
  | none, some (true, _) => True
  | some (.inl s), none => p < (s : ℕ)
  | some (.inl s), some (false, t) => s ≠ t
  | some (.inl s), some (true, t) => s ≠ t
  | some (.inr _), none => True
  | some (.inr s), some (false, t) => (s : ℕ) ≠ (t : ℕ)
  | some (.inr _), some (true, _) => False

/-- The incidence table `stackedPrismInc` is decidable, entry by entry. -/
instance instDecidableStackedPrismInc (p : ℕ) (u : Option (Fin 4 ⊕ Fin (p + 1)))
    (k : Option (Bool × Fin 4)) : Decidable (stackedPrismInc p u k) := by
  rcases u with _ | s | s <;> rcases k with _ | ⟨_ | _, t⟩ <;> unfold stackedPrismInc <;>
    infer_instance

/-- On the vertices of `Y` and the facets `T, R_t`, the table is the table `prismInc` of `M_h`. -/
private theorem stackedPrismInc_some_none (p : ℕ) (u : Fin 4 ⊕ Fin (p + 1)) :
    stackedPrismInc p (some u) none ↔ prismInc p u (some none) := by
  rcases u with s | s <;> exact Iff.rfl

/-- On the vertices of `Y` and the facets `T, R_t`, the table is the table `prismInc` of `M_h`. -/
private theorem stackedPrismInc_some_false (p : ℕ) (u : Fin 4 ⊕ Fin (p + 1)) (t : Fin 4) :
    stackedPrismInc p (some u) (some (false, t)) ↔ prismInc p u (some (some t)) := by
  rcases u with s | s <;> exact Iff.rfl

/-- The columns of the table are pairwise distinct, for `1 ≤ p ≤ 3`. -/
private theorem stackedPrismInc_column_injective {p : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3)
    {k k' : Option (Bool × Fin 4)} (h : ∀ u, stackedPrismInc p u k ↔ stackedPrismInc p u k') :
    k = k' := by
  revert k k'
  interval_cases p <;> decide

/-! ### The labels -/

/-- The labels of the stacked prism on `Y` itself: if `Y` has type `M_h` and `K` is a
face of rank `4` of `Y` with four vertices, then the vertices `g_s, b_s` and the facets `G = K`,
`T`, `R_t` of `Y` are labelled bijectively with the table `prismInc`. The labels of
`exists_pyrModel_prism_labels` (P1) at the image of `K` in `Face M_h` are pulled back to `Y`. -/
private theorem exists_prism_labels_of_combEquiv {Y : Set E} {p h : ℕ} (hp : 1 ≤ p)
    (hph : p + h = 3) (hY : PolytopeSet Y)
    (hM : CombEquiv Y (pyrModel h (simplexModel p ×ˢ simplexModel 1))) (K : Face Y)
    (hK : K.rank = 4) (hK4 : (extremePoints ℝ (K : Set E)).ncard = 4) :
    ∃ (ev : Fin 4 ⊕ Fin (p + 1) ≃ extremePoints ℝ Y)
      (ef : Option (Option (Fin 4)) ≃ {K' : Face Y // K'.rank = 4}),
      (ef none).val = K ∧ ∀ u k, (ev u : E) ∈ ((ef k).val : Set E) ↔ prismInc p u k := by
  obtain ⟨e⟩ := hM
  have hMp := polytopeSet_pyrModel
    ((polytopeSet_simplexModel p).prod (polytopeSet_simplexModel 1)) h
  obtain ⟨ev, ef, hG, hinc⟩ := exists_pyrModel_prism_labels hp hph (e K)
    (by rw [Face.rank_orderIso_apply hY hMp, hK]) (by rw [ncard_extremePoints_orderIso hY hMp, hK4])
  have hr : ∀ n L, L.rank = n ↔ (e.symm.toEquiv L).rank = n := fun n L ↦ by
    rw [OrderIso.coe_toEquiv, Face.rank_orderIso_apply hMp hY]
  refine ⟨(ev.trans (e.symm.toEquiv.subtypeEquiv (hr 1))).trans hY.extremePointsEquivRankOne.symm,
    ef.trans (e.symm.toEquiv.subtypeEquiv (hr 4)), ?_, fun u k ↦ ?_⟩
  · change e.symm (ef none).val = K
    rw [hG, e.symm_apply_apply]
  · rw [← Face.ofExtremePoint_le_iff (Subtype.prop _),
      ← PolytopeSet.extremePointsEquivRankOne_apply_coe hY, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    change e.symm (ev u).val ≤ e.symm (ef k).val ↔ _
    rw [e.symm.le_iff_le, hinc]

/-- The ridges of a simplex `|s|` of rank `4` with vertices `g_1, …, g_4`: for each `t` a face
`H t` of rank `3` containing exactly the `g_a` with `a ≠ t`, and every face of rank `3` is one of
them (`exists_orderIso_finset_closedInterior`). -/
private theorem exists_ridges {m : ℕ} (s : Affine.Simplex ℝ E m) {P : Set E} (K : Face P)
    (hK : (K : Set E) = s.closedInterior) (hrk : K.rank = 4) (g : Fin 4 → E) (hg : Injective g)
    (hgs : ∀ t, g t ∈ extremePoints ℝ s.closedInterior) :
    ∃ H : Fin 4 → Face s.closedInterior, (∀ t, (H t).rank = 3) ∧
      (∀ a t, g a ∈ (H t : Set E) ↔ a ≠ t) ∧
      ∀ R : Face s.closedInterior, R.rank = 3 → ∃ t, H t = R := by
  classical
  obtain ⟨e, he, -⟩ := exists_orderIso_finset_closedInterior s
  have hci : s.closedInterior = convexHull ℝ (range s.points) :=
    s.convexHull_eq_closedInterior.symm
  -- The greatest face has rank `m + 1`, so `m = 3`.
  obtain rfl : m = 3 := by
    let T : Face s.closedInterior :=
      ⟨s.closedInterior, IsFaceOf.self (polytopeSet_closedInterior s).convex⟩
    have h1 : e T = Finset.univ := Finset.eq_univ_of_forall fun j ↦ ((he T).2 j).2
      (show s.points j ∈ s.closedInterior from hci ▸ subset_convexHull ℝ _ (mem_range_self j))
    have h2 := (he T).1
    rw [h1, Finset.card_univ, Fintype.card_fin,
      Face.rank_eq_of_coe_eq (show (T : Set E) = K from hK.symm), hrk] at h2
    omega
  -- Each `g t` is a point `s.points (σ t)` of the simplex, and `σ` is a bijection.
  have hpts : ∀ t, ∃ j, s.points j = g t := fun t ↦ by
    have := hgs t
    rw [hci] at this
    obtain ⟨j, hj⟩ : g t ∈ range s.points := extremePoints_convexHull_subset this
    exact ⟨j, hj⟩
  choose σ hσ using hpts
  have hσi : Injective σ := fun a b hab ↦ hg (by rw [← hσ a, ← hσ b, hab])
  have hσs : Surjective σ := Finite.injective_iff_surjective.1 hσi
  refine ⟨fun t ↦ e.symm (Finset.univ.erase (σ t)), fun t ↦ ?_, fun a t ↦ ?_, fun R hR ↦ ?_⟩
  · rw [(he _).1, e.apply_symm_apply, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  · rw [← hσ a, ← (he _).2, e.apply_symm_apply, Finset.mem_erase]
    simp [hσi.ne_iff]
  · obtain ⟨j, hj⟩ : ∃ j, j ∉ e R := by
      by_contra hcon
      push Not at hcon
      have h3 := (he R).1
      rw [Finset.eq_univ_of_forall hcon, hR] at h3
      simp at h3
    obtain ⟨t, rfl⟩ := hσs j
    refine ⟨t, e.injective ?_⟩
    rw [e.apply_symm_apply]
    refine (Finset.eq_of_subset_of_card_le (fun i hi ↦ Finset.mem_erase.2
      ⟨fun hit ↦ hj (by rwa [← hit]), Finset.mem_univ _⟩) ?_).symm
    rw [← (he R).1, hR, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp

/-- The facets of a stacked prism as sets, from the facets `Kf (some none) = T`,
`Kf (some (some t)) = R_{t+1}` of `Y` and the joins `S t = S_{t+1}`. -/
private def stackedFacetSet (Kf : Option (Option (Fin 4)) → Set E) (S : Fin 4 → Set E) :
    Option (Bool × Fin 4) → Set E
  | none => Kf (some none)
  | some (false, t) => Kf (some (some t))
  | some (true, t) => S t

/-- **Labels of a stacking**: let `X` be obtained from `Y` by stacking `w` on `G`,
with `Y` of type `M_h = pyr^h(Δ_p × Δ_1)`, `1 ≤ p` and `p + h = 3`. Then `dim X = 4`, and the
vertices `w, g_1, …, g_4, b_1, …, b_{p+1}` and the facets `T, R_1, …, R_4, S_1, …, S_4` of `X` are
labelled bijectively, with `w` the stacked vertex and `g_1, …, g_4 ∈ G`, so that a vertex lies in a
facet iff the table `stackedPrismInc p` says so. The missing sets of (d) are
`{k | ¬ stackedPrismInc p u k}`. -/
theorem IsStacking.exists_stackedPrism_labels {X Y G : Set E} {w : E} {p h : ℕ} (hp : 1 ≤ p)
    (hph : p + h = 3) (hs : IsStacking X Y G w)
    (hM : CombEquiv Y (pyrModel h (simplexModel p ×ˢ simplexModel 1))) :
    finrank ℝ (vectorSpan ℝ X) = 4 ∧
      ∃ (ev : Option (Fin 4 ⊕ Fin (p + 1)) ≃ extremePoints ℝ X)
        (ef : Option (Bool × Fin 4) ≃ {K : Face X // K.rank = 4}),
        (ev none : E) = w ∧ (∀ s, (ev (some (Sum.inl s)) : E) ∈ G) ∧
        ∀ u k, (ev u : E) ∈ ((ef k).val : Set E) ↔ stackedPrismInc p u k := by
  have hY := hs.polytopeSet
  have hd : finrank ℝ (vectorSpan ℝ Y) = 4 := by
    rw [finrank_vectorSpan_of_combEquiv hY (hs.nonempty_facet.mono hs.facet_subset) hM]
    omega
  refine ⟨hs.finrank_vectorSpan_eq.trans hd, ?_⟩
  -- The labels of `Y`, with `G` labelled `none`.
  obtain ⟨KG, hKG, hKGr⟩ := hs.isFacet
  obtain ⟨evY, efY, hGY, hincY⟩ := exists_prism_labels_of_combEquiv hp hph hY hM KG
    (hKGr.trans hd) (by rw [hKG, hs.ncard_extremePoints_facet, hd])
  have hGmem : ∀ u, (evY u : E) ∈ G ↔ prismInc p u none := fun u ↦ by
    rw [← hincY u none, hGY, hKG]
  let g : Fin 4 → E := fun a ↦ (evY (Sum.inl a) : E)
  have hgG : ∀ a, g a ∈ G := fun a ↦ (hGmem (Sum.inl a)).2 trivial
  have hbG : ∀ b, (evY (Sum.inr b) : E) ∉ G := fun b hb ↦ (hGmem (Sum.inr b)).1 hb
  have hgi : Injective g := fun a b hab ↦ Sum.inl_injective (evY.injective (Subtype.ext hab))
  have hGY' : ((efY none).val : Set E) = G := by rw [hGY, hKG]
  -- The ridges `H t` of the simplex `G`, and the joins `S_{t+1} = conv (H t ∪ {w})`.
  obtain ⟨m, sG, rfl⟩ := hs.isSimplex
  obtain ⟨H, hH3, hHg, hHs⟩ := exists_ridges sG KG hKG (hKGr.trans hd) g hgi fun t ↦
    inter_extremePoints_subset_extremePoints_of_subset hs.facet_subset ⟨hgG t, (evY _).property⟩
  have hHG : ∀ t, (H t : Set E) ≠ sG.closedInterior := fun t hHt ↦
    (hHg t t).1 (by rw [hHt]; exact hgG t) rfl
  have hmemS : ∀ t, ∀ v ∈ Y, v ∈ convexHull ℝ (insert w (H t : Set E)) ↔ v ∈ (H t : Set E) :=
    fun t v hv ↦ ⟨fun hS ↦ (hs.convexHull_insert_inter (H t).isFaceOf).subset ⟨hS, hv⟩,
      fun hH ↦ subset_convexHull ℝ _ (mem_insert_of_mem w hH)⟩
  -- The vertices of `X`: `w` and those of `Y`.
  have hV := hs.extremePoints_eq (by omega)
  have hwY : ∀ u, (evY u : E) ≠ w :=
      fun u hu ↦ hs.notMem (hu ▸ extremePoints_subset (evY u).property)
  let fv : Option (Fin 4 ⊕ Fin (p + 1)) → extremePoints ℝ X := fun u ↦
    u.elim ⟨w, hs.mem_extremePoints⟩ fun u ↦ ⟨evY u, hV ▸ mem_insert_of_mem w (evY u).property⟩
  have hfv : Bijective fv := by
    refine ⟨?_, ?_⟩
    · rintro (_ | u) (_ | u') huu'
      · rfl
      · exact absurd (congrArg Subtype.val huu').symm (hwY u')
      · exact absurd (congrArg Subtype.val huu') (hwY u)
      · have h1 := congrArg Subtype.val huu'
        exact congrArg some (evY.injective (Subtype.ext h1))
    · rintro ⟨v, hv⟩
      rw [hV] at hv
      rcases hv with rfl | hv
      · exact ⟨none, rfl⟩
      · obtain ⟨u, hu⟩ := evY.surjective ⟨v, hv⟩
        have h1 : (evY u : E) = v := congrArg Subtype.val hu
        exact ⟨some u, Subtype.ext h1⟩
  -- The facets of `X`: `T`, `R_t` from `Y` and the joins `S_t`.
  let C := stackedFacetSet (fun k ↦ ((efY k).val : Set E))
    fun t ↦ convexHull ℝ (insert w (H t : Set E))
  have hYfacet : ∀ k : Option (Fin 4), ∃ F : {K : Face X // K.rank = 4},
      (F.val : Set E) = (efY (some k)).val := fun k ↦ by
    have hne : ((efY (some k)).val : Set E) ≠ sG.closedInterior := fun he ↦
      Option.some_ne_none k
        (efY.injective (Subtype.ext (SetLike.coe_injective (he.trans hGY'.symm))))
    let F : Face X := ⟨_, hs.isFaceOf_of_rank_eq _ ((efY (some k)).property.trans hd.symm) hne⟩
    have hF : F.rank = 4 := (Face.rank_eq_of_coe_eq (L := (efY (some k)).val) rfl).trans
        (efY _).property
    exact ⟨⟨F, hF⟩, rfl⟩
  have hSfacet : ∀ t, ∃ F : {K : Face X // K.rank = 4},
      (F.val : Set E) = convexHull ℝ (insert w (H t : Set E)) := fun t ↦ by
    let F : Face X := ⟨_, hs.isFaceOf_convexHull_insert (H t).isFaceOf (hHG t)⟩
    exact ⟨⟨F, ((hs.rank_eq_finrank_iff F).2 (Or.inr ⟨H t, by rw [hH3, hd], rfl⟩)).trans hd⟩, rfl⟩
  have hCf : ∀ k, ∃ F : {K : Face X // K.rank = 4}, (F.val : Set E) = C k := by
    rintro (_ | ⟨_ | _, t⟩)
    · exact hYfacet none
    · exact hYfacet (some t)
    · exact hSfacet t
  choose fF hfF using hCf
  -- The incidences.
  have hinc : ∀ u k, (fv u : E) ∈ C k ↔ stackedPrismInc p u k := by
    rintro (_ | u) (_ | ⟨_ | _, t⟩)
    · exact iff_of_false (fun hw ↦ hs.notMem ((efY _).val.isFaceOf.isExtreme.subset hw)) id
    · exact iff_of_false (fun hw ↦ hs.notMem ((efY _).val.isFaceOf.isExtreme.subset hw)) id
    · exact iff_of_true (subset_convexHull ℝ _ (mem_insert w _)) trivial
    · exact (hincY u (some none)).trans (stackedPrismInc_some_none p u).symm
    · exact (hincY u (some (some t))).trans (stackedPrismInc_some_false p u t).symm
    · change (evY u : E) ∈ convexHull ℝ (insert w (H t : Set E)) ↔ _
      rw [hmemS t _ (extremePoints_subset (evY u).property)]
      rcases u with a | b
      · exact hHg a t
      · exact iff_of_false (fun hb ↦ hbG b ((H t).isFaceOf.isExtreme.subset hb)) id
  have hfFb : Bijective fF := by
    refine ⟨fun k k' hkk' ↦ stackedPrismInc_column_injective hp (by omega) fun u ↦ ?_, fun F ↦ ?_⟩
    · rw [← hinc u k, ← hinc u k', ← hfF k, ← hfF k', hkk']
    rcases (hs.rank_eq_finrank_iff F.val).1 (F.property.trans hd.symm) with
      ⟨K, hK, hKG', hFK⟩ | ⟨R, hR, hFR⟩
    · obtain ⟨k, hk⟩ := efY.surjective ⟨K, hK.trans hd⟩
      have hkK : ((efY k).val : Set E) = F.val := by rw [hk, hFK]
      rcases k with _ | _ | t
      · exact absurd (hFK.symm.trans (hkK.symm.trans hGY')) hKG'
      · exact ⟨none, Subtype.ext (SetLike.coe_injective ((hfF none).trans hkK))⟩
      · exact ⟨some (false, t), Subtype.ext (SetLike.coe_injective ((hfF _).trans hkK))⟩
    · obtain ⟨t, rfl⟩ := hHs R (by omega)
      exact ⟨some (true, t), Subtype.ext (SetLike.coe_injective ((hfF _).trans hFR.symm))⟩
  refine ⟨Equiv.ofBijective fv hfv, Equiv.ofBijective fF hfFb, rfl, hgG, fun u k ↦ ?_⟩
  change (fv u : E) ∈ ((fF k).val : Set E) ↔ _
  rw [hfF k]
  exact hinc u k

/-- Two realizations `X`, `X'` of `F_h`, with the same `h`, are
combinatorially equivalent. Both are labelled by `IsStacking.exists_stackedPrism_labels` at
`p = 3 - h`, and the composite bijections of vertices and of facets preserve incidence, since both
labellings satisfy the table `stackedPrismInc`; `combEquiv_of_incidence` concludes. -/
theorem combEquiv_of_stackedPrism {E' : Type*} [AddCommGroup E'] [Module ℝ E'] {X : Set E}
    {X' : Set E'} {h : ℕ} (hh : h ≤ 2)
    (hT : ∃ (Y G : Set E) (w : E), IsStacking X Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)))
    (hT' : ∃ (Y G : Set E') (w : E'), IsStacking X' Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    CombEquiv X X' := by
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  obtain ⟨Y', G', w', hs', hM'⟩ := hT'
  obtain ⟨hd, ev, ef, -, -, hinc⟩ := hs.exists_stackedPrism_labels (by omega) (by omega) hM
  obtain ⟨hd', ev', ef', -, -, hinc'⟩ := hs'.exists_stackedPrism_labels (by omega) (by omega) hM'
  let ι : {K : Face X // K.rank = finrank ℝ (vectorSpan ℝ X)} ≃ {K : Face X // K.rank = 4} :=
    Equiv.subtypeEquivRight fun K ↦ by rw [hd]
  let ι' : {K : Face X' // K.rank = 4} ≃ {K : Face X' // K.rank = finrank ℝ (vectorSpan ℝ X')} :=
    Equiv.subtypeEquivRight fun K ↦ by rw [hd']
  refine combEquiv_of_incidence hs.polytopeSet_self hs'.polytopeSet_self (ev.symm.trans ev')
    (ι.trans (ef.symm.trans (ef'.trans ι'))) fun v K ↦ ?_
  obtain ⟨u, rfl⟩ := ev.surjective v
  obtain ⟨k, hk⟩ := ef.surjective (ι K)
  have hK : (K.val : Set E) = (ef k).val := by rw [hk]; rfl
  have hK' : ((ι.trans (ef.symm.trans (ef'.trans ι'))) K).val = (ef' k).val := by
    simp only [Equiv.trans_apply, ← hk, Equiv.symm_apply_apply]
    rfl
  rw [hK, hK', Equiv.trans_apply, Equiv.symm_apply_apply, hinc, hinc']

end KalaiD5
