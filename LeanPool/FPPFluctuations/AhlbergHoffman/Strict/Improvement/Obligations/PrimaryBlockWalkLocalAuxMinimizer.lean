/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkLocalAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLocalityAux

/-!
# Helpers for `primaryBlockWalk_local`: the minimizing crossing of a merged world

Source: Part V, Sections 4.3, 9.2 and 9.5 ("the minimizing crossing, a function of the finitely many
simple words in the band").

Let `c = mergeWorld R x y` and suppose that the records of the two walls `W_j, W_{j+1}` over windows
of levels containing the
band of the row `k` agree up to the shifts `κ₀, κ₁`, that the gauge windows of these levels and the
edges of the admissible
crossings lie in `R`. Then every simple admissible crossing of `x` between the occurrences `a, a'`
is a simple admissible
crossing of `c` between the occurrences `a + κ₀, a' + κ₁` with the same walk, the same cost and the
same key
(`fwd_triple`), and the same holds backward (the agreement is symmetric). Therefore the first
minimizing crossing of `c` is
that of `x`, reindexed (`minimizer_merge`).
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
  AhlbergHoffman.Strict.Improvement.WindowQuantitiesLocal
open AhlbergHoffman.Strict.Improvement.LinkLocalityAux

namespace AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The relation between a crossing triple of `x` and one of `c`: the occurrence indices are shifted
by `κ₀, κ₁`, the
walk, the cost and the key are the same. -/
def TripRel (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (κ0 κ1 : ℤ) (x c : World π.U (Bool × ℤ))
    (t : CrossingTriple π φ j x) (t' : CrossingTriple π φ j c) : Prop :=
  t'.1 = t.1 + κ0 ∧ t'.2.1 = t.2.1 + κ1 ∧ (⟨_, _, t'.2.2⟩ : AnyWalk) = ⟨_, _, t.2.2⟩ ∧
    tripleCost π φ j k c t' = tripleCost π φ j k x t ∧ tripleKey π φ j k c t' = tripleKey π φ j k x
    t

/-- The relation is symmetric, with the opposite shifts. -/
theorem TripRel.symm {π : RoadPair P g n} {φ : ℝ} {j k : ℤ} {κ0 κ1 : ℤ} {x c : World π.U (Bool × ℤ)}
    {t : CrossingTriple π φ j x} {t' : CrossingTriple π φ j c} (h : TripRel π φ j k κ0 κ1 x c t t')
    :
    TripRel π φ j k (-κ0) (-κ1) c x t' t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by omega, by omega, h3.symm, h4.symm, h5.symm⟩

/-- Every simple admissible crossing of `x` is carried to one of the merge `c = mergeWorld R x y`.
-/
theorem fwd_triple (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (R : Set Plane) (x y c : World π.U (Bool ×
ℤ))
    (hc : c = mergeWorld R x y) {lo0 hi0 lo1 hi1 : ℝ} {κ0 κ1 : ℤ}
    (hκ0 : WindowAgree (copyWalk π (gridRoad g n φ (true, j)) x) (copyWalk π (gridRoad g n φ (true,
    j)) c)
      x.1 c.1 (lo0 - 1) (hi0 + 1 + 1) κ0)
    (hκ1 : WindowAgree (copyWalk π (gridRoad g n φ (true, j + 1)) x) (copyWalk π (gridRoad g n φ
    (true, j + 1)) c)
      x.1 c.1 (lo1 - 1) (hi1 + 1 + 1) κ1)
    (hR0 : ∀ i : ℤ, ⌊lo0⌋ ≤ i → i ≤ ⌊hi0⌋ + 1 → gaugeWindow g n (gridRoad g n φ (true, j)) i ⊆ R)
    (hR1 : ∀ i : ℤ, ⌊lo1⌋ ≤ i → i ≤ ⌊hi1⌋ + 1 → gaugeWindow g n (gridRoad g n φ (true, j + 1)) i ⊆
    R)
    (hb0 : ∀ a : ℤ, |uyCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (gridRoad g n φ (true, j))
    x).val.1 a)) 1 -
        rowHeight g k| ≤ bandWidth g →
      lo0 ≤ (copyWalk π (gridRoad g n φ (true, j)) x).val.2 a ∧
        (copyWalk π (gridRoad g n φ (true, j)) x).val.2 a ≤ hi0)
    (hb1 : ∀ a : ℤ, |uyCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (gridRoad g n φ (true, j + 1))
    x).val.1 a)) 1 -
        rowHeight g k| ≤ bandWidth g →
      lo1 ≤ (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.2 a ∧
        (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.2 a ≤ hi1)
    (hc0 : lo0 ≤ rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ ∧ rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ ≤
    hi0)
    (hc1 : lo1 ≤ rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ∧
      rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ≤ hi1)
    (hedge : ∀ {a b : ℤ × ℤ} (γ : grid.Walk a b), IsAdmissibleCrossing g n φ j k γ →
      ∀ d ∈ γ.darts, edgeMidpoint (⟨d.edge, d.edge_mem⟩ : Edge) ∈ R)
    (t : CrossingTriple π φ j x) (ht : t ∈ CrossingMinimizerSpecAux.crossingSet π φ j k x) :
    ∃ t' : CrossingTriple π φ j c, t' ∈ CrossingMinimizerSpecAux.crossingSet π φ j k c ∧
      TripRel π φ j k κ0 κ1 x c t t' := by
  subst hc
  obtain ⟨a, a', γ⟩ := t
  obtain ⟨hpath, hγ⟩ := ht
  obtain ⟨hl0, hh0⟩ := hb0 a (hγ.1 _ γ.start_mem_support).1
  obtain ⟨hl1, hh1⟩ := hb1 a' (hγ.1 _ γ.end_mem_support).1
  have hv0 := vertex_merge hκ0 hl0 hh0
  have hv1 := vertex_merge hκ1 hl1 hh1
  have hγ' : IsAdmissibleCrossing g n φ j k (γ.copy hv0.symm hv1.symm) :=
    (isAdmissibleCrossing_copy g n φ j k γ hv0.symm hv1.symm).2 hγ
  refine ⟨⟨a + κ0, a' + κ1, γ.copy hv0.symm hv1.symm⟩,
    ⟨(SimpleGraph.Walk.isPath_copy γ hv0.symm hv1.symm).2 hpath, hγ'⟩, rfl, rfl, ?_, ?_, ?_⟩
  · exact (anyWalk_copy γ hv0.symm hv1.symm).symm
  · have hcen0 : wallCenter π φ j k (mergeWorld R x y) = wallCenter π φ j k x + κ0 :=
      hκ0.cutParameter_eq ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
    have hcen1 : wallCenter π φ (j + 1) k (mergeWorld R x y) = wallCenter π φ (j + 1) k x + κ1 :=
      hκ1.cutParameter_eq ⟨by linarith [hc1.1], by linarith [hc1.2]⟩
    have hclk0 : (copyWalk π (gridRoad g n φ (true, j)) x).val.2 (wallCenter π φ j k x) =
        rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ := clock_cutParameter _ _
    have hclk1 : (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.2 (wallCenter π φ (j + 1) k x) =
        rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ := clock_cutParameter _ _
    have e1 : correctedCost π (gridRoad g n φ (true, j)) (mergeWorld R x y)
        (wallCenter π φ j k (mergeWorld R x y)) ((a + κ0 : ℤ) : ℝ) =
        correctedCost π (gridRoad g n φ (true, j)) x (wallCenter π φ j k x) (a : ℝ) := by
      rw [hcen0, Int.cast_add]
      exact correctedCost_merge π _ hR0 x y hκ0 (by rw [hclk0]; exact hc0.1) (by rw [hclk0]; exact
      hc0.2)
        hl0 hh0
    have e2 : correctedCost π (gridRoad g n φ (true, j + 1)) (mergeWorld R x y) ((a' + κ1 : ℤ) : ℝ)
        (wallCenter π φ (j + 1) k (mergeWorld R x y)) =
        correctedCost π (gridRoad g n φ (true, j + 1)) x (a' : ℝ) (wallCenter π φ (j + 1) k x) := by
      rw [hcen1, Int.cast_add]
      exact correctedCost_merge π _ hR1 x y hκ1 hl1 hh1 (by rw [hclk1]; exact hc1.1)
        (by rw [hclk1]; exact hc1.2)
    have e3 : gaugeAt π (gridRoad g n φ (true, j + 1)) (mergeWorld R x y) ((a' + κ1 : ℤ) : ℝ) =
        gaugeAt π (gridRoad g n φ (true, j + 1)) x (a' : ℝ) := by
      rw [Int.cast_add]; exact gaugeAt_eq π _ hR1 x y hκ1 hl1 hh1
    have e4 : gaugeAt π (gridRoad g n φ (true, j)) (mergeWorld R x y) ((a + κ0 : ℤ) : ℝ) =
        gaugeAt π (gridRoad g n φ (true, j)) x (a : ℝ) := by
      rw [Int.cast_add]; exact gaugeAt_eq π _ hR0 x y hκ0 hl0 hh0
    have e5 : walkExcess f.h n (mergeWorld R x y).1 (γ.copy hv0.symm hv1.symm) =
        walkExcess f.h n x.1 γ := by
      rw [walkExcess_copy, walkExcess_merge f.h n R x y γ (hedge γ hγ)]
    unfold tripleCost linkCost
    simp only
    rw [e1, e2, e3, e4, e5]
  · have hcen0 : wallCenter π φ j k (mergeWorld R x y) = wallCenter π φ j k x + κ0 :=
      hκ0.cutParameter_eq ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
    have hcen1 : wallCenter π φ (j + 1) k (mergeWorld R x y) = wallCenter π φ (j + 1) k x + κ1 :=
      hκ1.cutParameter_eq ⟨by linarith [hc1.1], by linarith [hc1.2]⟩
    unfold tripleKey
    simp only
    rw [hcen0, hcen1, Int.floor_add_intCast, Int.floor_add_intCast, walkCode_copy,
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- The first minimizing crossing of the merge `c = mergeWorld R x y` is that of `x`, reindexed (or
both are missing).
-/
theorem minimizer_merge (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (R : Set Plane) (x y c : World π.U
(Bool × ℤ))
    (hc : c = mergeWorld R x y) {lo0 hi0 lo1 hi1 : ℝ} {κ0 κ1 : ℤ}
    (hκ0 : WindowAgree (copyWalk π (gridRoad g n φ (true, j)) x) (copyWalk π (gridRoad g n φ (true,
    j)) c)
      x.1 c.1 (lo0 - 1) (hi0 + 1 + 1) κ0)
    (hκ1 : WindowAgree (copyWalk π (gridRoad g n φ (true, j + 1)) x) (copyWalk π (gridRoad g n φ
    (true, j + 1)) c)
      x.1 c.1 (lo1 - 1) (hi1 + 1 + 1) κ1)
    (hR0 : ∀ i : ℤ, ⌊lo0⌋ ≤ i → i ≤ ⌊hi0⌋ + 1 → gaugeWindow g n (gridRoad g n φ (true, j)) i ⊆ R)
    (hR1 : ∀ i : ℤ, ⌊lo1⌋ ≤ i → i ≤ ⌊hi1⌋ + 1 → gaugeWindow g n (gridRoad g n φ (true, j + 1)) i ⊆
    R)
    (hb0 : ∀ a : ℤ, |uyCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (gridRoad g n φ (true, j))
    x).val.1 a)) 1 -
        rowHeight g k| ≤ bandWidth g →
      lo0 ≤ (copyWalk π (gridRoad g n φ (true, j)) x).val.2 a ∧
        (copyWalk π (gridRoad g n φ (true, j)) x).val.2 a ≤ hi0)
    (hb1 : ∀ a : ℤ, |uyCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (gridRoad g n φ (true, j + 1))
    x).val.1 a)) 1 -
        rowHeight g k| ≤ bandWidth g →
      lo1 ≤ (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.2 a ∧
        (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.2 a ≤ hi1)
    (hb0' : ∀ a : ℤ, |uyCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (gridRoad g n φ (true, j))
    c).val.1 a)) 1 -
        rowHeight g k| ≤ bandWidth g →
      lo0 ≤ (copyWalk π (gridRoad g n φ (true, j)) c).val.2 a ∧
        (copyWalk π (gridRoad g n φ (true, j)) c).val.2 a ≤ hi0)
    (hb1' : ∀ a : ℤ, |uyCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (gridRoad g n φ (true, j + 1))
    c).val.1 a)) 1 -
        rowHeight g k| ≤ bandWidth g →
      lo1 ≤ (copyWalk π (gridRoad g n φ (true, j + 1)) c).val.2 a ∧
        (copyWalk π (gridRoad g n φ (true, j + 1)) c).val.2 a ≤ hi1)
    (hc0 : lo0 ≤ rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ ∧ rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ ≤
    hi0)
    (hc1 : lo1 ≤ rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ∧
      rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ≤ hi1)
    (hedge : ∀ {a b : ℤ × ℤ} (γ : grid.Walk a b), IsAdmissibleCrossing g n φ j k γ →
      ∀ d ∈ γ.darts, edgeMidpoint (⟨d.edge, d.edge_mem⟩ : Edge) ∈ R) :
    (crossingMinimizer π φ j k x = none ∧ crossingMinimizer π φ j k c = none) ∨
      ∃ (t : CrossingTriple π φ j x) (t' : CrossingTriple π φ j c),
        crossingMinimizer π φ j k x = some t ∧ crossingMinimizer π φ j k c = some t' ∧
        t'.1 = t.1 + κ0 ∧ t'.2.1 = t.2.1 + κ1 ∧ (⟨_, _, t'.2.2⟩ : AnyWalk) = ⟨_, _, t.2.2⟩ := by
  have hback : x = mergeWorld R c x := by rw [hc, mergeWorld_mergeWorld_self]
  rw [crossingMinimizer_eq_firstMin, crossingMinimizer_eq_firstMin]
  have key := firstMin_transfer
    (S := CrossingMinimizerSpecAux.crossingSet π φ j k x) (S' :=
    CrossingMinimizerSpecAux.crossingSet π φ j k c)
    (c := tripleCost π φ j k x) (c' := tripleCost π φ j k c) (k := tripleKey π φ j k x)
    (k' := tripleKey π φ j k c) (TripRel π φ j k κ0 κ1 x c)
    (fun t ht => fwd_triple π φ j k R x y c hc hκ0 hκ1 hR0 hR1 hb0 hb1 hc0 hc1 hedge t ht)
    (fun t' ht' => by
      obtain ⟨t, ht, hrel⟩ :=
        fwd_triple π φ j k R c x x hback hκ0.symm hκ1.symm hR0 hR1 hb0' hb1' hc0 hc1 hedge t' ht'
      exact ⟨t, ht, by simpa using hrel.symm⟩)
    (fun _ _ h => h.2.2.2.1) (fun _ _ h => h.2.2.2.2)
    (fun u _ v _ h => tripleKey_injective π φ j k c h)
  rcases key with h | ⟨t, t', h1, h2, h3, h4, h5, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, t', h1, h2, h3, h4, h5⟩

end AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux
