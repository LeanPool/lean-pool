/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkCovarianceAuxGrid
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkLocalAuxBasic

/-!
# Helpers for `blockWalk_covariance`: the minimizing crossing under translation

Source: Part V, (8.2) and Sections 4.3 and 9.4.

If the walls of a grid world `w` correspond to those of `Tg w` (`Good`), the simple admissible
crossings of the link at
`(j + kb, k + 8000 kb)` in `w` are the translates by `z` of those at `(j, k)` in `Tg w`, with the
same occurrence indices,
the same costs and the same keys (`walkCode` reads relative steps). The first minimizer
(`firstMin_transfer`) is
therefore carried by the translation (`minimizer_translate`).

Also the elementary facts on translated lattice walks (`AnyWalk.translate`): the support, and the
equality of two
`AnyWalk`s from their endpoints and supports.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux

open AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
open AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Translated walks -/

theorem translate_support (z : ℤ × ℤ) (w : AnyWalk) :
    (AnyWalk.translate z w).2.2.support = w.2.2.support.map (· + z) :=
  Bridge.support_walkEquivOfIso (Bridge.shiftIso z) w.2.2

/-- An `AnyWalk` is the translate of another one if the endpoints and the supports correspond. -/
theorem anyWalk_eq_translate {a b a' b' : ℤ × ℤ} (z : ℤ × ℤ) (γ : grid.Walk a b) (γ' : grid.Walk a'
  b')
    (ha : a = a' + z) (hb : b = b' + z) (h : γ.support = γ'.support.map (· + z)) :
    (⟨a, b, γ⟩ : AnyWalk) = AnyWalk.translate z ⟨a', b', γ'⟩ := by
  refine anyWalk_ext γ (AnyWalk.translate z ⟨a', b', γ'⟩).2.2 ha hb ?_
  rw [translate_support]
  exact h

/-! ### Crossing triples -/

variable {π : RoadPair P g n} {φ : ℝ} {z : ℤ × ℤ} {kb kG : ℤ} {w : World π.U (Bool × ℤ)}

theorem Good.vertex_wall (hg : Good π φ z kb kG w) (j a : ℤ) :
    (copyWalk π (gridRoad g n φ (true, j + kb)) w).val.1 a =
      (copyWalk π (gridRoad g n φ (true, j)) (Tg π z kb w)).val.1 a + z := by
  simpa using (hg.walls j).walk.1 a

theorem Good.vertex_wall_succ (hg : Good π φ z kb kG w) (j a : ℤ) :
    (copyWalk π (gridRoad g n φ (true, j + kb + 1)) w).val.1 a =
      (copyWalk π (gridRoad g n φ (true, j + 1)) (Tg π z kb w)).val.1 a + z := by
  rw [show j + kb + 1 = j + 1 + kb by ring]
  exact hg.vertex_wall (j + 1) a

/-- The relation between a crossing triple of `w` and one of `Tg w`: the same occurrence indices,
the walk translated.
-/
def TRel (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (z : ℤ × ℤ) (kb : ℤ) (w : World π.U (Bool × ℤ))
    (t : CrossingTriple π φ (j + kb) w) (t' : CrossingTriple π φ j (Tg π z kb w)) : Prop :=
  t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ t.2.2.support = t'.2.2.support.map (· + z)

/-- A translated triple: the walk of the triple of `Tg w`, translated by `z`. -/
noncomputable def shiftTriple (hg : Good π φ z kb kG w) (j : ℤ) (t' : CrossingTriple π φ j (Tg π z
  kb w)) :
    CrossingTriple π φ (j + kb) w :=
  ⟨t'.1, t'.2.1, shiftWalk z (hg.vertex_wall j t'.1).symm (hg.vertex_wall_succ j t'.2.1).symm
    t'.2.2⟩

theorem shiftTriple_rel (hg : Good π φ z kb kG w) (j : ℤ) (t' : CrossingTriple π φ j (Tg π z kb w))
  :
    TRel π φ j z kb w (shiftTriple hg j t') t' :=
  ⟨rfl, rfl, support_shiftWalk z _ _ t'.2.2⟩

/-- The translate of a triple of `w` by `-z` is a triple of `Tg w`. -/
noncomputable def unshiftTriple (hg : Good π φ z kb kG w) (j : ℤ) (t : CrossingTriple π φ (j + kb)
  w) :
    CrossingTriple π φ j (Tg π z kb w) :=
  ⟨t.1, t.2.1, shiftWalk (-z)
    (by rw [Bridge.shiftIso_apply, hg.vertex_wall]; abel)
    (by rw [Bridge.shiftIso_apply, hg.vertex_wall_succ]; abel)
    t.2.2⟩

theorem unshiftTriple_rel (hg : Good π φ z kb kG w) (j : ℤ) (t : CrossingTriple π φ (j + kb) w) :
    TRel π φ j z kb w t (unshiftTriple hg j t) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold unshiftTriple
  dsimp only
  rw [support_shiftWalk]
  simp [List.map_map, Function.comp_def]

/-- The walk of a related triple is the translate. -/
theorem TRel.walk_eq (hg : Good π φ z kb kG w) {j : ℤ} {t : CrossingTriple π φ (j + kb) w}
    {t' : CrossingTriple π φ j (Tg π z kb w)} (h : TRel π φ j z kb w t t') :
    (⟨_, _, t.2.2⟩ : AnyWalk) = AnyWalk.translate z ⟨_, _, t'.2.2⟩ := by
  obtain ⟨a, a', γ⟩ := t
  obtain ⟨b, b', γ'⟩ := t'
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2
  exact anyWalk_eq_translate z γ γ' (hg.vertex_wall j a) (hg.vertex_wall_succ j a') h3

/-- A related triple has the walk `shiftWalk` of the other. -/
theorem TRel.eq_shiftTriple (hg : Good π φ z kb kG w) {j : ℤ} {t : CrossingTriple π φ (j + kb) w}
    {t' : CrossingTriple π φ j (Tg π z kb w)} (h : TRel π φ j z kb w t t') :
    t = shiftTriple hg j t' := by
  obtain ⟨a, a', γ⟩ := t
  obtain ⟨b, b', γ'⟩ := t'
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2
  simp only [shiftTriple, Sigma.mk.injEq, heq_eq_eq, true_and]
  exact SimpleGraph.Walk.ext_support (h3.trans (support_shiftWalk z _ _ γ').symm)

theorem TRel.isPath_iff {j : ℤ} {t : CrossingTriple π φ (j + kb) w} {t' : CrossingTriple π φ j (Tg
  π z kb w)}
    (h : TRel π φ j z kb w t t') : t.2.2.IsPath ↔ t'.2.2.IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.isPath_def, h.2.2]
  exact List.nodup_map_iff (add_left_injective z)

theorem TRel.admissible_iff (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z
  kb kG w)
    {j k : ℤ} {t : CrossingTriple π φ (j + kb) w} {t' : CrossingTriple π φ j (Tg π z kb w)}
    (h : TRel π φ j z kb w t t') :
    IsAdmissibleCrossing g n φ (j + kb) (k + 8000 * kb) t.2.2 ↔ IsAdmissibleCrossing g n φ j k
      t'.2.2 := by
  have hs := scaled_toPlane hz
  obtain ⟨hu0, hu1⟩ := uyCoord_smul_A g (kb : ℝ)
  have he := h.eq_shiftTriple hg
  obtain ⟨a, a', γ⟩ := t
  obtain ⟨b, b', γ'⟩ := t'
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2
  have hγ : γ = shiftWalk z (hg.vertex_wall j a).symm (hg.vertex_wall_succ j a').symm γ' :=
    SimpleGraph.Walk.ext_support (h3.trans (support_shiftWalk z _ _ γ').symm)
  simp only []
  rw [hγ]
  refine isAdmissibleCrossing_shiftWalk g n φ φ (j + kb) j (k + 8000 * kb) k z _ _ γ' ?_ ?_
  · rw [hs, hu0]; push_cast; ring
  · rw [hs, hu1, rowHeight_shift]; ring

theorem TRel.linkCost_eq (hg : Good π φ z kb kG w) {j k : ℤ} {t : CrossingTriple π φ (j + kb) w}
    {t' : CrossingTriple π φ j (Tg π z kb w)} (h : TRel π φ j z kb w t t') :
    linkCost π φ (j + kb) (k + 8000 * kb) w t.1 t.2.1 t.2.2 = linkCost π φ j k (Tg π z kb w) t'.1
      t'.2.1 t'.2.2 := by
  have he := h.eq_shiftTriple hg
  have hg1 : ∀ u : ℝ, gaugeAt π (gridRoad g n φ (true, j + kb + 1)) w u =
      gaugeAt π (gridRoad g n φ (true, j + 1)) (Tg π z kb w) u := fun u => gaugeAt_corr_zero
        (hg.wall_succ j) u
  have hg0 : ∀ u : ℝ, gaugeAt π (gridRoad g n φ (true, j + kb)) w u =
      gaugeAt π (gridRoad g n φ (true, j)) (Tg π z kb w) u := fun u => gaugeAt_corr_zero (hg.walls
        j) u
  have hc1 : ∀ u v : ℝ, correctedCost π (gridRoad g n φ (true, j + kb + 1)) w u v =
      correctedCost π (gridRoad g n φ (true, j + 1)) (Tg π z kb w) u v :=
    fun u v => correctedCost_corr_zero (hg.wall_succ j) u v
  have hc0 : ∀ u v : ℝ, correctedCost π (gridRoad g n φ (true, j + kb)) w u v =
      correctedCost π (gridRoad g n φ (true, j)) (Tg π z kb w) u v :=
    fun u v => correctedCost_corr_zero (hg.walls j) u v
  rw [he]
  unfold shiftTriple linkCost
  dsimp only
  have e1 : walkExcess f.h n w.1 (shiftWalk z (hg.vertex_wall j t'.1).symm (hg.vertex_wall_succ j
    t'.2.1).symm t'.2.2) =
      walkExcess f.h n (Tg π z kb w).1 t'.2.2 :=
    (walkExcess_shiftWalk f.h n w.1 z (hg.vertex_wall j t'.1).symm (hg.vertex_wall_succ j
      t'.2.1).symm t'.2.2).trans
      (congrArg (fun ω => walkExcess f.h n ω t'.2.2) (hg.walls j).weights.symm)
  have e2 : correctedCost π (gridRoad g n φ (true, j + kb)) w (wallCenter π φ (j + kb) (k + 8000 *
    kb) w)
      (t'.1 : ℝ) = correctedCost π (gridRoad g n φ (true, j)) (Tg π z kb w) (wallCenter π φ j k (Tg
        π z kb w))
      (t'.1 : ℝ) := by
    rw [hc0, wallCenter_translate hg]
  have e3 := hg1 (t'.2.1 : ℝ)
  have e4 := hg0 (t'.1 : ℝ)
  have e5 : correctedCost π (gridRoad g n φ (true, j + kb + 1)) w (t'.2.1 : ℝ)
      (wallCenter π φ (j + kb + 1) (k + 8000 * kb) w) =
      correctedCost π (gridRoad g n φ (true, j + 1)) (Tg π z kb w) (t'.2.1 : ℝ)
        (wallCenter π φ (j + 1) k (Tg π z kb w)) := by
    rw [hc1, wallCenter_translate_succ hg]
  linarith

theorem walkCode_translate {a b a' b' : ℤ × ℤ} (z : ℤ × ℤ) (γ : grid.Walk a b) (γ' : grid.Walk a'
  b')
    (ha : a = a' + z) (h : γ.support = γ'.support.map (· + z)) : walkCode γ = walkCode γ' := by
  unfold walkCode relativeSupport
  rw [h, List.map_map, ha]
  congr 2
  funext x
  simp only [Function.comp_apply]
  abel

theorem TRel.key_eq (hg : Good π φ z kb kG w) {j k : ℤ} {t : CrossingTriple π φ (j + kb) w}
    {t' : CrossingTriple π φ j (Tg π z kb w)} (h : TRel π φ j z kb w t t') :
    tripleKey π φ (j + kb) (k + 8000 * kb) w t = tripleKey π φ j k (Tg π z kb w) t' := by
  obtain ⟨a, a', γ⟩ := t
  obtain ⟨b, b', γ'⟩ := t'
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2
  unfold tripleKey
  dsimp only
  rw [wallCenter_translate hg, wallCenter_translate_succ hg,
    walkCode_translate z γ γ' (hg.vertex_wall j a) h3]

open AhlbergHoffman.Strict.Improvement.CrossingMinimizerSpecAux in
/-- The first minimizing crossing of the link at `(j + kb, k + 8000 kb)` in `w` is the translate of
that at `(j, k)` in
`Tg w` (or both are missing). -/
theorem minimizer_translate (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z
kb kG w)
    (j k : ℤ) :
    (crossingMinimizer π φ (j + kb) (k + 8000 * kb) w = none ∧
        crossingMinimizer π φ j k (Tg π z kb w) = none) ∨
      ∃ (t : CrossingTriple π φ (j + kb) w) (t' : CrossingTriple π φ j (Tg π z kb w)),
        crossingMinimizer π φ (j + kb) (k + 8000 * kb) w = some t ∧
        crossingMinimizer π φ j k (Tg π z kb w) = some t' ∧
        t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧
          (⟨_, _, t.2.2⟩ : AnyWalk) = AnyWalk.translate z ⟨_, _, t'.2.2⟩ := by
  rw [crossingMinimizer_eq_firstMin, crossingMinimizer_eq_firstMin]
  have key := firstMin_transfer
    (S := crossingSet π φ (j + kb) (k + 8000 * kb) w) (S' := crossingSet π φ j k (Tg π z kb w))
    (c := tripleCost π φ (j + kb) (k + 8000 * kb) w) (c' := tripleCost π φ j k (Tg π z kb w))
    (k := tripleKey π φ (j + kb) (k + 8000 * kb) w) (k' := tripleKey π φ j k (Tg π z kb w))
    (TRel π φ j z kb w)
    (fun t ht => ⟨unshiftTriple hg j t,
      ⟨(unshiftTriple_rel hg j t).isPath_iff.1 ht.1, ((unshiftTriple_rel hg j t).admissible_iff hz
      hg).1 ht.2⟩,
      unshiftTriple_rel hg j t⟩)
    (fun t' ht' => ⟨shiftTriple hg j t',
      ⟨(shiftTriple_rel hg j t').isPath_iff.2 ht'.1, ((shiftTriple_rel hg j t').admissible_iff hz
      hg).2 ht'.2⟩,
      shiftTriple_rel hg j t'⟩)
    (fun t t' h => (h.linkCost_eq hg).symm) (fun t t' h => (h.key_eq hg).symm)
    (fun u _ v _ h => tripleKey_injective π φ j k (Tg π z kb w) h)
  rcases key with h | ⟨t, t', h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, t', h1, h2, h3.1, h3.2.1, h3.walk_eq hg⟩

end AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux
