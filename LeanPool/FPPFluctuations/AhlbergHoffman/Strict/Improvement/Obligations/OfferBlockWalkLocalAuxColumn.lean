/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkLocalAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkLocalAuxMinimizer
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLocalityAuxMain

/-!
# Helpers for `offerBlockWalk_local`: the links and the minimizing crossings of the alternative's
columns

Source: Part V, (8.2) and Sections 4.3, 9.3 and 9.5.

The columns of the alternative are the columns `i`, `t + 1 ≤ i ≤ u' - 2`, at the rows `y_i =
f_t(i)`, whose levels on the
walls are not in the fixed window `[-3, 2]` of the primary half but in a window `[lo, hi]` of size
`O(L)`. The statements here are
those of `PrimaryBlockWalkLocalAux.link_merge_eq` and `minimizer_merge` for an arbitrary window: if
the records of the two walls of
the column agree on windows `[lo - 1, hi + 2]` (up to shifts `κ0, κ1`), the gauge windows and the
square of the link lie in
the merge region, and the levels of the row center on both walls are in `[lo + 1, hi - 1]`, then the
link of the merged world is
that of the world (`link_eq'`), and its first minimizing crossing is that of the world, reindexed
(`column_minimizer`); the
occurrences of the crossing have their clocks in `[lo, hi]` (`minimizer_clocks`).
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
  AhlbergHoffman.Strict.Improvement.WindowQuantitiesLocal
open AhlbergHoffman.Strict.Improvement.LinkLocalityAux
open AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

section Column

variable (π : RoadPair P g n) (φ : ℝ) (w v : World π.U (Bool × ℤ))

/-- A vertex occurrence of a tracked wall in the band of the row has its level in `[lo, hi]`, when
the level of the row
center is in `[lo + 1, hi - 1]`. -/
theorem band_window' (hr : roundErr g n ≤ 1 / 2) (j k : ℤ) (z : World π.U (Bool × ℤ))
    (hz : Tracks π (wall g n φ j) z) {lo hi : ℝ} (hl : lo + 1 ≤ wallLevel g φ j k ∧ wallLevel g φ j
    k ≤ hi - 1) :
    ∀ a : ℤ, |uyCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (wall g n φ j) z).val.1 a)) 1 -
    rowHeight g k| ≤
        bandWidth g →
      lo ≤ (copyWalk π (wall g n φ j) z).val.2 a ∧ (copyWalk π (wall g n φ j) z).val.2 a ≤ hi := by
  intro a ha
  have := band_level g n φ j k hr _ hz a ha
  constructor <;> linarith [this.1, this.2, hl.1, hl.2]

/-- The link of the merged world is the link of the world (both worlds track the two walls). -/
theorem link_eq' (hr : roundErr g n ≤ 1 / 2) (j k : ℤ) (R : Set Plane) {lo hi : ℝ} {κ0 κ1 : ℤ}
    (hκ0 : WindowAgree (copyWalk π (wall g n φ j) w) (copyWalk π (wall g n φ j) (mergeWorld R w v))
    w.1
      (mergeWorld R w v).1 (lo - 1) (hi + 1 + 1) κ0)
    (hκ1 : WindowAgree (copyWalk π (wall g n φ (j + 1)) w) (copyWalk π (wall g n φ (j + 1))
    (mergeWorld R w v))
      w.1 (mergeWorld R w v).1 (lo - 1) (hi + 1 + 1) κ1)
    (hg0 : ∀ i : ℤ, ⌊lo⌋ ≤ i → i ≤ ⌊hi⌋ + 1 → gaugeWindow g n (wall g n φ j) i ⊆ R)
    (hg1 : ∀ i : ℤ, ⌊lo⌋ ≤ i → i ≤ ⌊hi⌋ + 1 → gaugeWindow g n (wall g n φ (j + 1)) i ⊆ R)
    (hsq : square g n 100 j k ⊆ R)
    (h0 : Tracks π (wall g n φ j) w) (h1 : Tracks π (wall g n φ (j + 1)) w)
    (h0' : Tracks π (wall g n φ j) (mergeWorld R w v)) (h1' : Tracks π (wall g n φ (j + 1))
    (mergeWorld R w v))
    (hl0 : lo + 1 ≤ wallLevel g φ j k ∧ wallLevel g φ j k ≤ hi - 1)
    (hl1 : lo + 1 ≤ wallLevel g φ (j + 1) k ∧ wallLevel g φ (j + 1) k ≤ hi - 1) :
    link π φ j k (mergeWorld R w v) = link π φ j k w := by
  have hc0 : lo ≤ rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ ∧ rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ
  ≤ hi := by
    have := hl0; unfold wallLevel at this; constructor <;> linarith [this.1, this.2]
  have hc1 : lo ≤ rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ∧
      rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ≤ hi := by
    have := hl1; unfold wallLevel at this; constructor <;> linarith [this.1, this.2]
  have hedge : ∀ {a b : ℤ × ℤ} (γ : grid.Walk a b), IsAdmissibleCrossing g n φ j k γ →
      ∀ d ∈ γ.darts, edgeMidpoint (⟨d.edge, d.edge_mem⟩ : Edge) ∈ R :=
    fun γ hγ d hd => hsq (edgeMidpoint_mem_square g n φ j k γ hγ d hd)
  refine le_antisymm ?_ ?_
  · exact link_merge_le π φ j k R w v hκ0 hκ1 hg0 hg1 (band_window' π φ hr j k w h0 hl0)
      (band_window' π φ hr (j + 1) k w h1 hl1) hc0 hc1 hedge
  · have hback : mergeWorld R (mergeWorld R w v) w = w := mergeWorld_mergeWorld_self R w v
    have hκ0' : WindowAgree (copyWalk π (wall g n φ j) (mergeWorld R w v))
        (copyWalk π (wall g n φ j) (mergeWorld R (mergeWorld R w v) w)) (mergeWorld R w v).1
        (mergeWorld R (mergeWorld R w v) w).1 (lo - 1) (hi + 1 + 1) (-κ0) := by
      rw [hback]; exact hκ0.symm
    have hκ1' : WindowAgree (copyWalk π (wall g n φ (j + 1)) (mergeWorld R w v))
        (copyWalk π (wall g n φ (j + 1)) (mergeWorld R (mergeWorld R w v) w)) (mergeWorld R w v).1
        (mergeWorld R (mergeWorld R w v) w).1 (lo - 1) (hi + 1 + 1) (-κ1) := by
      rw [hback]; exact hκ1.symm
    have := link_merge_le π φ j k R (mergeWorld R w v) w hκ0' hκ1' hg0 hg1
      (band_window' π φ hr j k _ h0' hl0) (band_window' π φ hr (j + 1) k _ h1' hl1) hc0 hc1 hedge
    rwa [hback] at this

/-- The first minimizing crossing of the column of the merged world is that of the world, reindexed.
-/
theorem column_minimizer (hr : roundErr g n ≤ 1 / 2) (j k : ℤ) (R : Set Plane) {lo hi : ℝ} {κ0 κ1 :
ℤ}
    (hκ0 : WindowAgree (copyWalk π (wall g n φ j) w) (copyWalk π (wall g n φ j) (mergeWorld R w v))
    w.1
      (mergeWorld R w v).1 (lo - 1) (hi + 1 + 1) κ0)
    (hκ1 : WindowAgree (copyWalk π (wall g n φ (j + 1)) w) (copyWalk π (wall g n φ (j + 1))
    (mergeWorld R w v))
      w.1 (mergeWorld R w v).1 (lo - 1) (hi + 1 + 1) κ1)
    (hg0 : ∀ i : ℤ, ⌊lo⌋ ≤ i → i ≤ ⌊hi⌋ + 1 → gaugeWindow g n (wall g n φ j) i ⊆ R)
    (hg1 : ∀ i : ℤ, ⌊lo⌋ ≤ i → i ≤ ⌊hi⌋ + 1 → gaugeWindow g n (wall g n φ (j + 1)) i ⊆ R)
    (hsq : square g n 100 j k ⊆ R)
    (h0 : Tracks π (wall g n φ j) w) (h1 : Tracks π (wall g n φ (j + 1)) w)
    (h0' : Tracks π (wall g n φ j) (mergeWorld R w v)) (h1' : Tracks π (wall g n φ (j + 1))
    (mergeWorld R w v))
    (hl0 : lo + 1 ≤ wallLevel g φ j k ∧ wallLevel g φ j k ≤ hi - 1)
    (hl1 : lo + 1 ≤ wallLevel g φ (j + 1) k ∧ wallLevel g φ (j + 1) k ≤ hi - 1) :
    (crossingMinimizer π φ j k w = none ∧ crossingMinimizer π φ j k (mergeWorld R w v) = none) ∨
      ∃ (t : CrossingTriple π φ j w) (t' : CrossingTriple π φ j (mergeWorld R w v)),
        crossingMinimizer π φ j k w = some t ∧ crossingMinimizer π φ j k (mergeWorld R w v) = some
        t' ∧
        t'.1 = t.1 + κ0 ∧ t'.2.1 = t.2.1 + κ1 ∧ (⟨_, _, t'.2.2⟩ : AnyWalk) = ⟨_, _, t.2.2⟩ := by
  have hc0 : lo ≤ rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ ∧ rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ
  ≤ hi := by
    have := hl0; unfold wallLevel at this; constructor <;> linarith [this.1, this.2]
  have hc1 : lo ≤ rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ∧
      rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ≤ hi := by
    have := hl1; unfold wallLevel at this; constructor <;> linarith [this.1, this.2]
  exact minimizer_merge π φ j k R w v _ rfl hκ0 hκ1 hg0 hg1 (band_window' π φ hr j k w h0 hl0)
    (band_window' π φ hr (j + 1) k w h1 hl1) (band_window' π φ hr j k _ h0' hl0)
    (band_window' π φ hr (j + 1) k _ h1' hl1) hc0 hc1
    (fun γ hγ d hd => hsq (edgeMidpoint_mem_square g n φ j k γ hγ d hd))

/-- The occurrences of the first minimizing crossing have their clocks in `[lo, hi]`. -/
theorem minimizer_clocks (hr : roundErr g n ≤ 1 / 2) (j k : ℤ) (z : World π.U (Bool × ℤ)) {lo hi :
ℝ}
    (h0 : Tracks π (wall g n φ j) z) (h1 : Tracks π (wall g n φ (j + 1)) z)
    (hl0 : lo + 1 ≤ wallLevel g φ j k ∧ wallLevel g φ j k ≤ hi - 1)
    (hl1 : lo + 1 ≤ wallLevel g φ (j + 1) k ∧ wallLevel g φ (j + 1) k ≤ hi - 1)
    {t : CrossingTriple π φ j z} (ht : crossingMinimizer π φ j k z = some t) :
    (lo ≤ (copyWalk π (wall g n φ j) z).val.2 t.1 ∧ (copyWalk π (wall g n φ j) z).val.2 t.1 ≤ hi) ∧
      (lo ≤ (copyWalk π (wall g n φ (j + 1)) z).val.2 t.2.1 ∧ (copyWalk π (wall g n φ (j +
          1)) z).val.2
      t.2.1 ≤ hi) := by
  have hmem : t ∈ CrossingMinimizerSpecAux.crossingSet π φ j k z := by
    have := crossingMinimizer_eq_firstMin π φ j k z
    rw [ht] at this
    exact (firstMin_spec this.symm).1
  obtain ⟨hpath, hγ⟩ := hmem
  exact ⟨band_window' π φ hr j k z h0 hl0 t.1 (hγ.1 _ t.2.2.start_mem_support).1,
    band_window' π φ hr (j + 1) k z h1 hl1 t.2.1 (hγ.1 _ t.2.2.end_mem_support).1⟩

end Column

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux
