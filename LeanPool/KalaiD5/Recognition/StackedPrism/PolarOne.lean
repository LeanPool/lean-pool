/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.MissingFacetsProportional
public import LeanPool.KalaiD5.LocalGeometry.StrictPairCount
public import LeanPool.KalaiD5.Recognition.StackedPrism.PolarLabels

/-!
# Strict pairs of the polar of a stacked prism: the matching case `h = 1`

Setting: `F ⊆ W` is a realization of `F_1` with core point `0`. By
`exists_polar_stackedPrism_labels` at `p = 2` (`m = 3`), the vertices of `F° ⊆ W*` are labelled by
`k : Option (Bool × Fin 4)`
(`none = T̂`, `some (false, t) = R̂_{t+1}`, `some (true, t) = Ŝ_{t+1}`),
its facets by `u : Option (Fin 4 ⊕ Fin 3)` (`none = w`, `some (inl s) = g_{s+1}`,
`some (inr s) = b_{s+1}`), and the vertex `k` lies in the facet `u` iff `stackedPrismInc 2 u k`.
So `q° = 8`, and the missing set of the vertex `k` is `Z°_k = {u | ¬ stackedPrismInc 2 u k}`:
`Z°_T = {w, g_1, g_2, g_3}`, `Z°_{R_t} = {w, g_t, b_t}` (`t ≤ 3`), `Z°_{R_4} = {w, g_4}` and
`Z°_{S_t} = {g_t, b_1, b_2, b_3}`. We write `γ°_u` for the coordinate normals and `K°` for the
dependency body of the facet normals of `F°`; a label is *active* if it vanishes on a facet of `K°`.

* Step 2 (`exists_zeroSet_eq_singleton_of_active`): the minimal positive circuits are the `Z°_k`
  (`minimal_isPosCircuit_depCoord_iff`); none is a singleton, so every `γ°_u ≠ 0`
  (`depCoord_eq_zero_iff`); the only two-element one is `Z°_{R_4}`, and two distinct unmatched
  labels share some `Z°_k`. These finite facts, checked by `decide`, are the hypotheses of
  `exists_zeroSet_eq_singleton_of_facet`, so every active label `u` is an exact zero set `{u}`.
* Step 3 (`exists_isActive_stackedPrismInc`, `exists_missing_subset_active`): some active label
  lies outside `Z°_{R_4}`, and every active label lies in some `Z°_k` consisting of active
  labels. So some `Z°_k`, `k ≠ R̂_4`, is active.
* Steps 4-5 (`twenty_eight_le_card_polarPairs`, `twenty_eight_le_natCard_of_labels`): the ordered
  pairs of distinct vertex labels whose missing sets are disjoint (`2 · 4`) or meet in one label
  of `Z°_k` (at least `2 · 10`, the weights of `Z°_T`, `Z°_{R_t}` and `Z°_{S_t}` being `10`, `11`
  and `10`) are at least `28`, by `decide`; they are strictly antipodal pairs through the labels
  (`card_le_natCard_isStrictlyAntipodal_of_labels`).

In Step 3: if every active label lay in `Z°_{R_4} = {w, g_4}`, the
active normals would span at most `span (γ°_w, γ°_{g_4})`, of dimension at most `2`, whereas
`dim K₀°* = 3`. The dimension bound `2 < 3` suffices and needs no circuit relation (in fact the
span is at most a line, as `γ°_{g_4}` is a negative multiple of `γ°_w`).
-/

@[expose] public section

open Module Set

namespace KalaiD5

/-! ### Finite facts about the transposed table -/

/-- No missing set `Z°_k = {u | ¬ stackedPrismInc 2 u k}` of a vertex label of `F°` is a
singleton. -/
private theorem polar_missing_ne_singleton :
    ∀ (k : Option (Bool × Fin 4)) (i : Option (Fin 4 ⊕ Fin (2 + 1))),
      ¬ ∀ j, (¬ stackedPrismInc 2 j k ↔ j = i) := by
  decide

private abbrev PolarVertexLabel := Option (Bool × Fin 4)
private abbrev PolarFacetLabel := Option (Fin 4 ⊕ Fin (2 + 1))

private def polarMissingPair (k : PolarVertexLabel) (i l : PolarFacetLabel) : Prop :=
  ∀ j, ¬ stackedPrismInc 2 j k ↔ j = i ∨ j = l

private instance (k : PolarVertexLabel) (i l : PolarFacetLabel) :
    Decidable (polarMissingPair k i l) := by
  unfold polarMissingPair
  infer_instance

private def otherPolarPairsAgree (i l : PolarFacetLabel) : Prop :=
  ∀ k' l', l' ≠ i → polarMissingPair k' i l' → l = l'

private instance (i l : PolarFacetLabel) : Decidable (otherPolarPairsAgree i l) := by
  unfold otherPolarPairsAgree
  infer_instance

/-- Two two-element missing sets sharing the label `i` are equal: the only one is
`Z°_{R_4} = {w, g_4}`. -/
private theorem polar_missing_pair_eq :
    ∀ k i l, l ≠ i → polarMissingPair k i l → otherPolarPairsAgree i l := by
  decide

private def polarUnmatched (i : PolarFacetLabel) : Prop :=
  ∀ l k, ¬ polarMissingPair k i l

private instance (i : PolarFacetLabel) : Decidable (polarUnmatched i) := by
  unfold polarUnmatched
  infer_instance

/-- Two distinct labels, neither in a two-element missing set, lie in a common missing set. -/
private theorem polar_exists_missing_of_unmatched :
    ∀ i j, i ≠ j → polarUnmatched i → polarUnmatched j →
      ∃ k, ¬ stackedPrismInc 2 i k ∧ ¬ stackedPrismInc 2 j k := by
  decide

/-- `Z°_{R_4} = {w, g_4}` has two labels. -/
private theorem card_missing_R4 :
    (Finset.univ.filter fun u : Option (Fin 4 ⊕ Fin (2 + 1)) ↦
      ¬ stackedPrismInc 2 u (some (false, 3))).card = 2 := by
  decide

/-- The ordered pairs of distinct vertex labels of `F°` whose missing sets are disjoint, or meet
in a single label lying in `Z°_k`. -/
private def polarPairs (k : Option (Bool × Fin 4)) :
    Finset (Option (Bool × Fin 4) × Option (Bool × Fin 4)) :=
  Finset.univ.filter fun q ↦ q.1 ≠ q.2 ∧
    ((∀ u, stackedPrismInc 2 u q.1 ∨ stackedPrismInc 2 u q.2) ∨
      ∃ u, ¬ stackedPrismInc 2 u k ∧
        ∀ j, (¬ stackedPrismInc 2 j q.1 ∧ ¬ stackedPrismInc 2 j q.2 ↔ j = u))

/-- The weights: for every vertex label `k ≠ R̂_4` there are at least `2 (4 + 10) = 28` such
ordered pairs. -/
private theorem twenty_eight_le_card_polarPairs :
    ∀ k, k ≠ some (false, 3) → 28 ≤ (polarPairs k).card := by
  decide

/-- A label `k` is *active* for `K` (the dependency body) if it vanishes on some facet of `K`. -/
private def IsActive {ι : Type*} (K : Set (ι → ℝ)) (k : ι) : Prop :=
  ∃ L : Face K, L.rank = finrank ℝ (vectorSpan ℝ K) ∧ ∀ y ∈ (L : Set (ι → ℝ)), y k = 0

namespace PolytopeSet

/-! ### Active labels of a general polytope -/

section General

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {Q : Set V}
  {ι : Type*} [Fintype ι] (e : ι ≃ {G : Face Q // G.rank = finrank ℝ V})

/-- Every active label `k` lies in the
missing set of some vertex `v` all of whose labels are active. The active coordinate normals
positively span `K₀*` (`exists_nonneg_sum_depCoord_active`), so `k` lies in a minimal positive
circuit of the active subfamily (`exists_minimal_isPosCircuit_mem`), which is one of the whole
family (`minimal_isPosCircuit_image_val`), hence a missing set
(`minimal_isPosCircuit_depCoord_iff`). -/
private theorem exists_missing_subset_active (hQ : PolytopeSet Q)
    (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ Q) (k : ι)
    (hk : IsActive (depBody fun i ↦ facetNormal Q ((e i : Face Q) : Set V)) k) :
    ∃ v ∈ extremePoints ℝ Q, v ∉ ((e k : Face Q) : Set V) ∧ ∀ j, v ∉ ((e j : Face Q) : Set V) →
      IsActive (depBody fun i ↦ facetNormal Q ((e i : Face Q) : Set V)) j := by
  classical
  set ν : ι → Module.Dual ℝ V := fun i ↦ facetNormal Q ((e i : Face Q) : Set V) with hν
  set s : Set ι := {j | IsActive (depBody ν) j} with hs
  have hspan : ∀ φ : Module.Dual ℝ (depDir ν), ∃ c : s → ℝ, (∀ i, 0 ≤ c i) ∧
      φ = ∑ i, c i • (fun i : s ↦ depCoord ν i) i := by
    intro φ
    obtain ⟨c, hc0, hcs, hφ⟩ := exists_nonneg_sum_depCoord_active e hQ h0 φ
    refine ⟨fun i ↦ c i, fun i ↦ hc0 i, ?_⟩
    rw [hφ]
    exact Finset.sum_congr_set s _ _ (fun _ _ ↦ rfl) fun j hj ↦ by
      by_cases hcj : c j = 0
      · rw [hcj, zero_smul]
      · exact absurd (hcs j hcj) hj
  obtain ⟨S, hS, hkS⟩ := exists_minimal_isPosCircuit_mem hspan ⟨k, hk⟩
  obtain ⟨v, hv, hvS⟩ :=
    (minimal_isPosCircuit_depCoord_iff e hQ h0 _).1 (minimal_isPosCircuit_image_val hS)
  refine ⟨v, hv, ?_, fun j hj ↦ ?_⟩
  · have : k ∈ Subtype.val '' S := ⟨_, hkS, rfl⟩
    rw [hvS] at this
    exact this
  · have : j ∈ Subtype.val '' S := by
      rw [hvS]
      exact hj
    obtain ⟨⟨j', hj'⟩, -, rfl⟩ := this
    exact hj'

end General

/-! ### The labelled polar -/

section Labels

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {Q : Set V}
  (ev : Option (Bool × Fin 4) ≃ extremePoints ℝ Q)
  (e : Option (Fin 4 ⊕ Fin (2 + 1)) ≃ {G : Face Q // G.rank = finrank ℝ V})

/-- The facet normals `ν u = facetNormal Q (e u)`. -/
local notation "ν" => fun i ↦ facetNormal Q ((e i : Face Q) : Set V)

omit [FiniteDimensional ℝ V] in
/-- The missing set of a vertex `v = ev k` of `Q` is the missing set `Z°_k` of `k` in the
table. -/
private theorem setOf_notMem_eq
    (hinc : ∀ k u, (ev k : V) ∈ ((e u : Face Q) : Set V) ↔ stackedPrismInc 2 u k)
    {v : V} (hv : v ∈ extremePoints ℝ Q) :
    {u | v ∉ ((e u : Face Q) : Set V)} = {u | ¬ stackedPrismInc 2 u (ev.symm ⟨v, hv⟩)} := by
  ext u
  simp only [mem_ofPred_eq, ← hinc, Equiv.apply_symm_apply]

/-- Step 2 for `F°`: the minimal positive circuits of the
`γ°_u` are the missing sets `Z°_k` of the vertex labels `k`. -/
private theorem minimal_isPosCircuit_iff (hQ : PolytopeSet Q)
    (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ Q)
    (hinc : ∀ k u, (ev k : V) ∈ ((e u : Face Q) : Set V) ↔ stackedPrismInc 2 u k)
    (S : Set (Option (Fin 4 ⊕ Fin (2 + 1)))) :
    Minimal (IsPosCircuit (depCoord ν)) S ↔ ∃ k, S = {u | ¬ stackedPrismInc 2 u k} := by
  rw [minimal_isPosCircuit_depCoord_iff e hQ h0 S]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨ev.symm ⟨v, hv⟩, setOf_notMem_eq ev e hinc hv⟩
  · rintro ⟨k, rfl⟩
    refine ⟨ev k, (ev k).property, ?_⟩
    ext u
    simp only [mem_ofPred_eq, hinc]

/-- Step 2 for `F°`: if
`dim V = 4`, every active label `u` is the exact zero set `{u}` of a point of `K°`. The
hypotheses of `exists_zeroSet_eq_singleton_of_facet` are `q° = 8 ≥ 4 + 2` and the finite facts
above (every `γ°_u ≠ 0` by `depCoord_eq_zero_iff`); so the facet `L` on which `u` vanishes has
`z(L) = {u}`, and `L` is nonempty as its rank is `dim K₀° = 8 - 4 - 1 > 0`. -/
private theorem exists_zeroSet_eq_singleton_of_active (hQ : PolytopeSet Q)
    (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ Q)
    (hinc : ∀ k u, (ev k : V) ∈ ((e u : Face Q) : Set V) ↔ stackedPrismInc 2 u k)
    (hd : finrank ℝ V = 4) (u : Option (Fin 4 ⊕ Fin (2 + 1))) (hu : IsActive (depBody ν) u) :
    ∃ z ∈ depBody ν, {j | z j = 0} = {u} := by
  have hmin := minimal_isPosCircuit_iff ev e hQ h0 hinc
  -- a two-element set `{i, l}` is the missing set of `k`, in the form of the finite facts
  have hpair : ∀ k i l, ({i, l} : Set (Option (Fin 4 ⊕ Fin (2 + 1)))) =
      {j | ¬ stackedPrismInc 2 j k} ↔ ∀ j, ¬ stackedPrismInc 2 j k ↔ j = i ∨ j = l :=
    fun k i l ↦ by
      simp only [Set.ext_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
      exact forall_congr' fun _ ↦ Iff.comm
  have hγ : ∀ i, depCoord ν i ≠ 0 := by
    intro i hi
    obtain ⟨v, hv, hvi⟩ := (depCoord_eq_zero_iff e hQ h0 i).1 hi
    rw [setOf_notMem_eq ev e hinc hv, Set.ext_iff] at hvi
    exact polar_missing_ne_singleton _ i fun j ↦ hvi j
  have hm : ∀ i l l', Minimal (IsPosCircuit (depCoord ν)) {i, l} →
      Minimal (IsPosCircuit (depCoord ν)) {i, l'} → l ≠ i → l' ≠ i → l = l' := by
    intro i l l' hl hl' hli hl'i
    obtain ⟨k, hk⟩ := (hmin _).1 hl
    obtain ⟨k', hk'⟩ := (hmin _).1 hl'
    exact polar_missing_pair_eq k i l hli ((hpair k i l).1 hk) k' l' hl'i ((hpair k' i l').1 hk')
  have hun : ∀ i j, i ≠ j → (∀ l, ¬ Minimal (IsPosCircuit (depCoord ν)) {i, l}) →
      (∀ l, ¬ Minimal (IsPosCircuit (depCoord ν)) {j, l}) →
      ∃ S, Minimal (IsPosCircuit (depCoord ν)) S ∧ i ∈ S ∧ j ∈ S := by
    intro i j hij hi hj
    obtain ⟨k, hik, hjk⟩ := polar_exists_missing_of_unmatched i j hij
      (fun l k h ↦ hi l ((hmin _).2 ⟨k, (hpair k i l).2 h⟩))
      (fun l k h ↦ hj l ((hmin _).2 ⟨k, (hpair k j l).2 h⟩))
    exact ⟨_, (hmin _).2 ⟨k, rfl⟩, hik, hjk⟩
  obtain ⟨L, hL, hLu⟩ := hu
  obtain ⟨i, hi⟩ :=
    exists_zeroSet_eq_singleton_of_facet e hQ h0 (by simp [hd]) hγ hm hun L hL
  have hui : u ∈ ({i} : Set (Option (Fin 4 ⊕ Fin (2 + 1)))) := by
    rw [← hi]
    exact hLu
  rw [mem_singleton_iff.1 hui]
  have hne : (L : Set (Option (Fin 4 ⊕ Fin (2 + 1)) → ℝ)).Nonempty := by
    obtain ⟨q, hq, hpos⟩ := exists_pos_mem_depBody e hQ h0
    have hdim := finrank_depDir_add e hQ h0
    rw [vectorSpan_depBody hq hpos] at hL
    simp only [hd, Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at hdim
    rw [← ne_empty_iff_nonempty]
    intro hemp
    have := (Face.rank_eq_zero_iff L).2 hemp
    omega
  obtain ⟨z, hzL, hz⟩ := exists_mem_zeroSet_eq_of_face _ L hne
  exact ⟨z, L.isFaceOf.isExtreme.subset hzL, hz.trans hi⟩

/-- Step 3: some active label lies outside `Z°_{R_4} = {w, g_4}`. Otherwise the active normals,
which positively span `K₀°*` (`exists_nonneg_sum_depCoord_active`), lie in the span of
`γ°_w, γ°_{g_4}`, of dimension at most `2`; but `dim K₀° = 8 - 4 - 1 = 3`
(`finrank_depDir_add`). -/
private theorem exists_isActive_stackedPrismInc (hQ : PolytopeSet Q)
    (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ Q) (hd : finrank ℝ V = 4) :
    ∃ u, IsActive (depBody ν) u ∧ stackedPrismInc 2 u (some (false, 3)) := by
  classical
  by_contra hall
  set Z := Finset.univ.filter fun u : Option (Fin 4 ⊕ Fin (2 + 1)) ↦
    ¬ stackedPrismInc 2 u (some (false, 3)) with hZ
  have htop : Submodule.span ℝ ((Z.image (depCoord ν) : Finset _) :
      Set (Module.Dual ℝ (depDir ν))) = ⊤ := by
    refine eq_top_iff.2 fun φ _ ↦ ?_
    obtain ⟨c, -, hc, hφ⟩ := exists_nonneg_sum_depCoord_active e hQ h0 φ
    rw [hφ]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hci : c i = 0
    · rw [hci, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.coe_image]
      exact ⟨i, by simpa [hZ] using fun h ↦ hall ⟨i, hc i hci, h⟩, rfl⟩
  have hle := finrank_span_finset_le_card (R := ℝ) (Z.image (depCoord ν))
  rw [Set.finrank, htop, finrank_top, Subspace.dual_finrank_eq] at hle
  have hcard := (Finset.card_image_le (s := Z) (f := depCoord ν)).trans_eq card_missing_R4
  have hdim := finrank_depDir_add e hQ h0
  simp only [hd, Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at hdim
  omega

/-- The case `h = 1` of the polar bound, for a labelled polytope `Q` (in the application
`Q = F°`): if `dim V = 4` and the vertices and facets of `Q` are labelled by the transposed table
`stackedPrismInc 2`, then `Q` has at least `28` ordered strictly antipodal pairs. Some missing set
`Z°_k`, `k ≠ R̂_4`, consists of active labels (Step 3); the pairs of `polarPairs k` are strictly
antipodal (`card_le_natCard_isStrictlyAntipodal_of_labels`), their missing sets meeting in `∅`
(`exists_pos_mem_depBody`) or in an active singleton (Step 2), and there are at least `28` of
them (Step 4). -/
private theorem twenty_eight_le_natCard_of_labels (hQ : PolytopeSet Q)
    (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ Q)
    (hinc : ∀ k u, (ev k : V) ∈ ((e u : Face Q) : Set V) ↔ stackedPrismInc 2 u k)
    (hd : finrank ℝ V = 4) : 28 ≤ Nat.card {q : V × V // IsStrictlyAntipodal Q q.1 q.2} := by
  classical
  obtain ⟨u, hu, huR⟩ := exists_isActive_stackedPrismInc e hQ h0 hd
  obtain ⟨v, hv, hvu, hvact⟩ := exists_missing_subset_active e hQ h0 u hu
  have hZ : ∀ j, v ∉ ((e j : Face Q) : Set V) ↔ ¬ stackedPrismInc 2 j (ev.symm ⟨v, hv⟩) :=
    fun j ↦ Set.ext_iff.1 (setOf_notMem_eq ev e hinc hv) j
  have hkR : ev.symm ⟨v, hv⟩ ≠ some (false, 3) := fun h ↦ (hZ u).1 hvu (h ▸ huR)
  have hmiss : ∀ k, {i | (ev k : V) ∉ ((e i : Face Q) : Set V)} =
      {i | ¬ stackedPrismInc 2 i k} := fun k ↦ Set.ext fun i ↦ (hinc k i).not
  refine (twenty_eight_le_card_polarPairs _ hkR).trans
    (card_le_natCard_isStrictlyAntipodal_of_labels hQ h0 ev e _ fun q hq ↦ ?_)
  simp only [polarPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  refine ⟨hq.1, ?_⟩
  rw [hmiss, hmiss]
  rcases hq.2 with hq | ⟨j, hj, hjq⟩
  · obtain ⟨z, hz, hpos⟩ := exists_pos_mem_depBody e hQ h0
    refine ⟨z, hz, Set.ext fun i ↦ ?_⟩
    simp only [mem_ofPred_eq, mem_inter_iff]
    exact iff_of_false (hpos i).ne' fun h ↦ (hq i).elim h.1 h.2
  · obtain ⟨z, hz, hz0⟩ :=
      exists_zeroSet_eq_singleton_of_active ev e hQ h0 hinc hd j (hvact j ((hZ j).2 hj))
    refine ⟨z, hz, ?_⟩
    rw [hz0]
    ext i
    exact (hjq i).symm

end Labels

/-- Let `F` be a realization of `F_1` with core
point `0` (obtained by stacking on a polytope of type `pyr(Δ_2 × Δ_1)`). Then the polar `F°` has
at least `28` ordered strictly antipodal pairs, that is `a(F°) ≥ 14`. The labels of `F°` are
those of `exists_polar_stackedPrism_labels` at `p = 2`; `F°` is a polytope with core point `0`
(`polytopeSet_polar`, `core_polar`) in the four-dimensional space `W*`. -/
theorem twenty_eight_le_natCard_isStrictlyAntipodal_polar_of_stackedPrism_one {W : Type*}
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W} (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hT : ∃ (Y G : Set W) (w : W), IsStacking F Y G w ∧
      CombEquiv Y (pyrModel 1 (simplexModel (3 - 1) ×ˢ simplexModel 1))) :
    28 ≤ Nat.card
      {p : Module.Dual ℝ W × Module.Dual ℝ W // IsStrictlyAntipodal (polar F) p.1 p.2} := by
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  obtain ⟨hdF, -⟩ := hs.exists_stackedPrism_labels (p := 2) (h := 1) (by omega) (by omega) hM
  obtain ⟨ev, ef, hinc⟩ :=
    hF.exists_polar_stackedPrism_labels h0 (p := 2) (h := 1) (by omega) (by omega) hs hM
  have hd : finrank ℝ (Module.Dual ℝ W) = 4 := by
    rw [Subspace.dual_finrank_eq, ← finrank_top ℝ W, ← vectorSpan_eq_top_of_core h0]
    exact hdF
  let e : Option (Fin 4 ⊕ Fin (2 + 1)) ≃
      {K : Face (polar F) // K.rank = finrank ℝ (Module.Dual ℝ W)} :=
    ef.trans (Equiv.subtypeEquivRight fun K ↦ by rw [hd])
  exact twenty_eight_le_natCard_of_labels ev e (hF.polytopeSet_polar h0) hF.core_polar hinc hd

end PolytopeSet

end KalaiD5
