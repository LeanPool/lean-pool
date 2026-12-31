/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Geometry.PolarPolytope
public import LeanPool.KalaiD5.Geometry.CombIncidence
public import LeanPool.KalaiD5.Recognition.StackedPrism.Labels

/-!
# Labels of the polar of a stacked prism, and self-duality at `h = 0`

* `PolytopeSet.exists_polar_stackedPrism_labels` (a): for a realization `F` of `F_h` with core
  point `0`, `G ↦ G^◇` sends the facets of `F` bijectively to the rank-`1` faces of `F°`, that is
  to the vertices `Ĝ` of `F°`, and the vertices `u` of `F` (rank `1`) to the facets `{u}^◇` of
  `F°` (`polarFaceEquiv`, `rank_add_rank_polarFaceEquiv`, `Face.rank_eq_one_iff`); and
  `Ĝ ∈ {u}^◇ ↔ u ∈ G` because `polarFaceEquiv` reverses the order. Composed with the labels of
  `IsStacking.exists_stackedPrism_labels`, the vertices of `F°` are labelled by the facets
  `T, R_t, S_t` and the facets of `F°` by the vertices `w, g_s, b_s` of `F`, so that the vertex
  labelled `k` lies in the facet labelled `u` iff `stackedPrismInc p u k`. Parts (b), (c) are
  finite computations on `stackedPrismInc`, done where they are used.
* `PolytopeSet.combEquiv_polar_of_stackedPrism_zero`: at `(p, h) = (3, 0)` the table is self-dual
  under the explicit bijection `σ` (`w ↔ T`, `g_s ↔ R_s`, `b_s ↔ S_s`), checked by `decide`;
  `combEquiv_of_incidence` gives `F° ≅ F` combinatorially.
-/

@[expose] public section

open Set Module

namespace KalaiD5

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- Let `F` be a realization of `F_h` with core point
`0`, obtained from `Y` of type `M_h = pyr^h(Δ_p × Δ_1)` by stacking `w` on `G`, with `1 ≤ p` and
`p + h = 3`. The facets `G` of `F` go to the vertices `Ĝ` of `F°` (`G^◇ = {Ĝ}`) and the vertices
`u` of `F` to the facets `{u}^◇` of `F°`. Labelling the vertices of `F°` by the facets
`T, R_t, S_t` of `F` and its facets by the vertices `w, g_s, b_s` of `F` (as in
`IsStacking.exists_stackedPrism_labels`), the vertex `Ĝ` lies in the facet `{u}^◇` iff
`stackedPrismInc p u k`, that is iff `u ∈ G`. -/
theorem exists_polar_stackedPrism_labels {F Y G : Set W} {w : W} (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p h : ℕ} (hp : 1 ≤ p) (hph : p + h = 3)
    (hs : IsStacking F Y G w) (hM : CombEquiv Y (pyrModel h (simplexModel p ×ˢ simplexModel 1))) :
    ∃ (ev : Option (Bool × Fin 4) ≃ extremePoints ℝ (polar F))
      (ef : Option (Fin 4 ⊕ Fin (p + 1)) ≃ {K : Face (polar F) // K.rank = 4}),
      ∀ k u, (ev k : Module.Dual ℝ W) ∈ ((ef u).val : Set (Module.Dual ℝ W)) ↔
        stackedPrismInc p u k := by
  obtain ⟨hd, ev₀, ef₀, -, -, hinc₀⟩ := hs.exists_stackedPrism_labels hp hph hM
  have h4 : finrank ℝ W = 4 := by
    rw [← finrank_top ℝ W, ← vectorSpan_eq_top_of_core h0]
    exact hd
  have hQ := hF.polytopeSet_polar h0
  -- a vertex lies in a face iff its rank-`1` face lies below it
  set vF := hF.extremePointsEquivRankOne
  set vQ := hQ.extremePointsEquivRankOne
  have hvF : ∀ (v : extremePoints ℝ F) (K : Face F), (v : W) ∈ (K : Set W) ↔ (vF v).val ≤ K :=
    fun v K ↦ (Face.ofExtremePoint_le_iff v.property K).symm
  have hvQ : ∀ (v : extremePoints ℝ (polar F)) (K : Face (polar F)),
      (v : Module.Dual ℝ W) ∈ (K : Set (Module.Dual ℝ W)) ↔ (vQ v).val ≤ K :=
    fun v K ↦ (Face.ofExtremePoint_le_iff v.property K).symm
  set Φ := polarFaceEquiv hF h0 with hΦ
  -- rank duality: `rk G + rk G^◇ = 5`
  have hrank : ∀ G : Face F, G.rank + (OrderDual.ofDual (Φ G)).rank = 5 := fun G ↦ by
    have : G.rank + (OrderDual.ofDual (Φ G)).rank = finrank ℝ W + 1 :=
      rank_add_rank_polarFaceEquiv hF h0 G
    omega
  let D : Face F ≃ Face (polar F) := Φ.toEquiv.trans OrderDual.ofDual
  have hD : ∀ G G' : Face F, D G ≤ D G' ↔ G' ≤ G := fun G G' ↦ Φ.le_iff_le
  let Dfac : {K : Face F // K.rank = 4} ≃ {K : Face (polar F) // K.rank = 1} :=
    D.subtypeEquiv fun G ↦ by have := hrank G; change _ ↔ (OrderDual.ofDual (Φ G)).rank = 1; omega
  let Dvert : {K : Face F // K.rank = 1} ≃ {K : Face (polar F) // K.rank = 4} :=
    D.subtypeEquiv fun G ↦ by have := hrank G; change _ ↔ (OrderDual.ofDual (Φ G)).rank = 4; omega
  refine ⟨ef₀.trans (Dfac.trans vQ.symm),
    (ev₀.trans vF).trans Dvert, fun k u ↦ ?_⟩
  rw [← hinc₀, hvF, hvQ]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (hD _ _).trans Iff.rfl

/-- The polar of a realization `F` of `F_0` with core point `0`
is combinatorially equivalent to `F`. At `(p, h) = (3, 0)` the table `stackedPrismInc 3` is
self-dual under `σ` (`w ↔ T`, `g_s ↔ R_s`, `b_s ↔ S_s`):
`stackedPrismInc 3 u k ↔ stackedPrismInc 3 (σ k) (σ⁻¹ u)`, checked by `decide`; the labels of
`F°` (`exists_polar_stackedPrism_labels`) and of `F` (`IsStacking.exists_stackedPrism_labels`)
then give incidence-preserving bijections, and `combEquiv_of_incidence` concludes. -/
theorem combEquiv_polar_of_stackedPrism_zero {F : Set W} (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hT : ∃ (Y G : Set W) (w : W), IsStacking F Y G w ∧
      CombEquiv Y (pyrModel 0 (simplexModel 3 ×ˢ simplexModel 1))) :
    CombEquiv (polar F) F := by
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  obtain ⟨hd, ev₀, ef₀, -, -, hinc₀⟩ := hs.exists_stackedPrism_labels (p := 3) (h := 0)
    (by omega) (by omega) hM
  obtain ⟨ev₁, ef₁, hinc₁⟩ := hF.exists_polar_stackedPrism_labels h0 (p := 3) (h := 0)
    (by omega) (by omega) hs hM
  have hQ := hF.polytopeSet_polar h0
  have hdQ : finrank ℝ (vectorSpan ℝ (polar F)) = 4 := by
    rw [vectorSpan_eq_top_of_core hF.core_polar, finrank_top, Subspace.dual_finrank_eq,
      ← finrank_top ℝ W, ← vectorSpan_eq_top_of_core h0]
    exact hd
  -- the explicit self-duality `σ`
  let σ : Option (Bool × Fin 4) ≃ Option (Fin 4 ⊕ Fin (3 + 1)) :=
    { toFun := fun k ↦ match k with
        | none => none
        | some (false, t) => some (Sum.inl t)
        | some (true, t) => some (Sum.inr t)
      invFun := fun u ↦ match u with
        | none => none
        | some (Sum.inl t) => some (false, t)
        | some (Sum.inr t) => some (true, t)
      left_inv := by decide
      right_inv := by decide }
  have hσ : ∀ u k, stackedPrismInc 3 u k ↔ stackedPrismInc 3 (σ k) (σ.symm u) := by decide
  let ι : {K : Face (polar F) // K.rank = finrank ℝ (vectorSpan ℝ (polar F))} ≃
      {K : Face (polar F) // K.rank = 4} := Equiv.subtypeEquivRight fun K ↦ by rw [hdQ]
  let ι' : {K : Face F // K.rank = 4} ≃
      {K : Face F // K.rank = finrank ℝ (vectorSpan ℝ F)} :=
    Equiv.subtypeEquivRight fun K ↦ by rw [hd]
  refine combEquiv_of_incidence hQ hs.polytopeSet_self (ev₁.symm.trans (σ.trans ev₀))
    (ι.trans (ef₁.symm.trans (σ.symm.trans (ef₀.trans ι')))) fun v K ↦ ?_
  obtain ⟨k, rfl⟩ := ev₁.surjective v
  obtain ⟨u, hu⟩ := ef₁.surjective (ι K)
  have hK : (K.val : Set (Module.Dual ℝ W)) = (ef₁ u).val := by rw [hu]; rfl
  have hK' : ((ι.trans (ef₁.symm.trans (σ.symm.trans (ef₀.trans ι')))) K).val =
      (ef₀ (σ.symm u)).val := by
    simp only [Equiv.trans_apply, ← hu, Equiv.symm_apply_apply]
    rfl
  rw [hK, hK', Equiv.trans_apply, Equiv.symm_apply_apply, hinc₁]
  exact (hσ u k).trans (hinc₀ (σ k) (σ.symm u)).symm

end PolytopeSet

end KalaiD5
