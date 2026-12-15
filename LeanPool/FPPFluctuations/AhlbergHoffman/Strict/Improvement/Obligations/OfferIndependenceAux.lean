/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawCoordinatesAux

/-!
# Helpers for `offerIndependence`: the coordinate sets read by `U` and by the `Z_i`

Source: Part V, Section 9.3 and (9.8). The coordinates of a world are `Edge ⊕ (BlockLabel × (U.Index
⊕ Edge))`.

* `colSites π L I`: the coordinates the column cost `Z_i` can read inside the region `I` (the strip
of the column): the
  physical weights of the primary band (`retainedEdges .primary`) located in `I`, and every input of
  a primary label
  (`(primary, none)` the fresh weights, `(primary, some ℓ)` the grid labels) located in `I`. Since
  `crossingCost` reads the
  master world only through `completionWorld π L .primary` (`crossingCost_eq_gCost`), mixing along
  `colSites π L I` and merging
  along `I` give the same primary completion (`completionWorld_primary_mix`).
* `offerSites π L m c J`: the coordinates read by `U`: the retained physical weights of the
completion `offer m c`, every
  input of a label of an alternative completion, and the primary-label inputs located in the end
  windows `J`.
  A world that mixes along this set satisfies the hypotheses of `offerCost_local`
  (`offer_mix_conds`).
* For the indices `i` at distance more than `R = 4 L` from both ends the two sets are disjoint
  (`disjoint_offerSites_colSites`): the end windows miss the strip of the column, and the retained
  strip of the
  alternative (`|y - f_t(ξ₁)| ≤ s`) misses the primary band `|ξ₂| ≤ 3 s / 5` over the column.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Improvement.OfferIndependenceAux

open WorldLawCoordinatesAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The longitudinal strip `|ξ₁(z / n) - i| ≤ L` about the column `i`. -/
def strip (g : RoadGeometry f) (n : ℕ+) (L : ℕ) (i : ℤ) : Set Plane :=
  {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - (i : ℝ)| ≤ (L : ℝ)}

/-- The two end windows `|ξ₁(z / n) - t| ≤ L` or `|ξ₁(z / n) - u'| ≤ L`. -/
def endWindows (g : RoadGeometry f) (n : ℕ+) (L : ℕ) (m : ℤ) (c : Fin 4) : Set Plane :=
  {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - ((pairEnds L m c).1 : ℝ)| ≤ (L : ℝ) ∨
    |abCoord g ((1 / (n : ℝ)) • z) 0 - ((pairEnds L m c).2 : ℝ)| ≤ (L : ℝ)}

/-- The coordinates that the column cost can read inside the region `I`. -/
def colSites (π : RoadPair P g n) (L : ℕ) (I : Set Plane) :
    Set (Edge ⊕ (BlockLabel × (π.U.Index ⊕ Edge))) :=
  {c | Sum.elim (fun e : Edge => e ∈ retainedEdges g n L .primary ∧ edgeMidpoint e ∈ I)
    (fun q : BlockLabel × (π.U.Index ⊕ Edge) =>
      q.1.1 = Completion.primary ∧ Sum.elim π.U.location edgeMidpoint q.2 ∈ I) c}

/-- The coordinates that the alternative cost reads. -/
def offerSites (π : RoadPair P g n) (L : ℕ) (m : ℤ) (c : Fin 4) (J : Set Plane) :
    Set (Edge ⊕ (BlockLabel × (π.U.Index ⊕ Edge))) :=
  {s | Sum.elim (fun e : Edge => e ∈ retainedEdges g n L (.offer m c))
    (fun q : BlockLabel × (π.U.Index ⊕ Edge) =>
      q.1.1 ≠ Completion.primary ∨ Sum.elim π.U.location edgeMidpoint q.2 ∈ J) s}

/-! ### The column cost only reads the primary completion -/

/-- Mixing along `colSites π L I` and merging along `I` give the same primary completion. -/
theorem completionWorld_primary_mix (π : RoadPair P g n) (L : ℕ) (I : Set Plane)
    (x y : World π.U BlockLabel) :
    completionWorld π L .primary (mixWorld (colSites π L I) x y) =
      completionWorld π L .primary (mergeWorld I x y) := by
  classical
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun j => ?_) (funext fun e
    => ?_))
  · by_cases he : e ∈ retainedEdges g n L .primary <;> by_cases hm : edgeMidpoint e ∈ I <;>
      simp [completionWorld, mixConfig, mixWorld, mergeWorld, colSites, he, hm]
  · by_cases hm : π.U.location j ∈ I <;>
      simp [completionWorld, completionLabel, mixWorld, mergeWorld, colSites, hm]
  · by_cases hm : edgeMidpoint e ∈ I <;>
      simp [completionWorld, completionLabel, mixWorld, mergeWorld, colSites, hm]

/-- The column cost of a mix along `colSites π L I` is that of the merge along `I`. -/
theorem crossingCost_mix (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (i : ℤ) (I : Set Plane)
    (x y : World π.U BlockLabel) :
    crossingCost π L φ i (mixWorld (colSites π L I) x y) = crossingCost π L φ i (mergeWorld I x y)
      := by
  rw [CrossingCostLocalAux.crossingCost_eq_gCost, CrossingCostLocalAux.crossingCost_eq_gCost,
    completionWorld_primary_mix]

/-! ### The mixed world satisfies the hypotheses of the locality of `U` -/

/-- A world mixing along `offerSites π L m c J` satisfies the seven hypotheses of `offerCost_local`.
-/
theorem offer_mix_conds (π : RoadPair P g n) (L : ℕ) (m : ℤ) (c : Fin 4) (J : Set Plane)
    (x y : World π.U BlockLabel) :
    (∀ e : Edge, e ∈ retainedEdges g n L (.offer m c) →
      (mixWorld (offerSites π L m c J) x y).1 e = x.1 e) ∧
    (∀ e : Edge, e ∉ retainedEdges g n L (.offer m c) →
      (mixWorld (offerSites π L m c J) x y).1 e = y.1 e) ∧
    (∀ ℓ : BlockLabel, ℓ.1 ≠ Completion.primary → (mixWorld (offerSites π L m c J) x y).2 ℓ =
      x.2 ℓ) ∧
    (∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ i : π.U.Index,
      π.U.location i ∈ J → ((mixWorld (offerSites π L m c J) x y).2 ℓ).1 i = (x.2 ℓ).1 i) ∧
    (∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ i : π.U.Index,
      π.U.location i ∉ J → ((mixWorld (offerSites π L m c J) x y).2 ℓ).1 i = (y.2 ℓ).1 i) ∧
    (∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ e : Edge,
      edgeMidpoint e ∈ J → ((mixWorld (offerSites π L m c J) x y).2 ℓ).2 e = (x.2 ℓ).2 e) ∧
    (∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ e : Edge,
      edgeMidpoint e ∉ J → ((mixWorld (offerSites π L m c J) x y).2 ℓ).2 e = (y.2 ℓ).2 e) := by
  classical
  refine ⟨fun e he => ?_, fun e he => ?_, fun ℓ hℓ => ?_, fun ℓ hℓ i hi => ?_, fun ℓ hℓ i hi => ?_,
    fun ℓ hℓ e he => ?_, fun ℓ hℓ e he => ?_⟩
  · simp [mixWorld, offerSites, he]
  · simp [mixWorld, offerSites, he]
  · refine Prod.ext (funext fun j => ?_) (funext fun e => ?_) <;> simp [mixWorld, offerSites, hℓ]
  · simp [mixWorld, offerSites, hi]
  · simp [mixWorld, offerSites, hi, hℓ]
  · simp [mixWorld, offerSites, he]
  · simp [mixWorld, offerSites, he, hℓ]

/-! ### Disjointness of the two read sets -/

/-- The real inequalities behind the disjointness: a point of the strip of the column `i`, at
distance more than
`4 L` from both ends, in the primary band, is in no end window and off the retained strip of the
  alternative. -/
theorem not_retained_of_far {s L t u i ξ₁ ξ₂ : ℝ} (hs : 0 < s) (hL : 10 ≤ L) (hti : t + 4 * L < i)
    (hiu : i < u - 4 * L) (hb : |ξ₂| ≤ 3 * s / 5) (hi : |ξ₁ - i| ≤ L) :
    ¬ (|ξ₁ - t| ≤ L ∨ |ξ₁ - u| ≤ L ∨
      |ξ₂ + s * ξ₁ - s * ((t + 1) + (ξ₁ - (t + 1) + 1) / 4)| ≤ s) := by
  rw [abs_le] at hb hi
  rintro (h | h | h)
  · rw [abs_le] at h
    linarith [h.2, hi.1]
  · rw [abs_le] at h
    linarith [h.1, hi.2]
  · rw [abs_le] at h
    have h30 : 0 ≤ s * (ξ₁ - t - 30) := mul_nonneg hs.le (by linarith [hi.1])
    nlinarith [h.2, hb.1, h30]

/-- A point of an end window is not in the strip of a column far from both ends. -/
theorem not_endWindow_of_far {L t u i ξ₁ : ℝ} (hL : 0 ≤ L) (hti : t + 4 * L < i) (hiu : i < u - 4 *
L)
    (hi : |ξ₁ - i| ≤ L) : ¬ (|ξ₁ - t| ≤ L ∨ |ξ₁ - u| ≤ L) := by
  rw [abs_le] at hi
  rintro (h | h)
  · rw [abs_le] at h
    linarith [h.2, hi.1]
  · rw [abs_le] at h
    linarith [h.1, hi.2]

/-- For a column `i` at distance more than `R = 4 L` from both ends the coordinates read by `U` and
by `Z_i` are
disjoint. -/
theorem disjoint_offerSites_colSites (π : RoadPair P g n) {L : ℕ} (hL : 10 ≤ L) (m : ℤ) (c : Fin 4)
{i : ℤ}
    (hi : i ∈ Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L)) :
    Disjoint (offerSites π L m c (endWindows g n L m c)) (colSites π L (strip g n L i)) := by
  rw [Finset.mem_Ioo] at hi
  have hti : ((pairEnds L m c).1 : ℝ) + 4 * (L : ℝ) < (i : ℝ) := by
    have : (pairEnds L m c).1 + 4 * (L : ℤ) < i := by simpa [blockR] using hi.1
    exact_mod_cast this
  have hiu : (i : ℝ) < ((pairEnds L m c).2 : ℝ) - 4 * (L : ℝ) := by
    have : i < (pairEnds L m c).2 - 4 * (L : ℤ) := by simpa [blockR] using hi.2
    exact_mod_cast this
  have hL' : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hs := CrossingCostLocalAux.s_pos' g
  rw [Set.disjoint_left]
  rintro (e | ⟨ℓ, k⟩) h1 h2
  · simp only [offerSites, colSites, Set.mem_ofPred_eq, Sum.elim_inl, strip, retainedEdges] at h1 h2
    obtain ⟨hb, hs'⟩ := h2
    refine absurd ?_ (not_retained_of_far hs hL' hti hiu hb hs')
    simpa [uyCoord, offerRow] using h1
  · simp only [offerSites, colSites, Set.mem_ofPred_eq, Sum.elim_inr, strip, endWindows] at h1 h2
    obtain ⟨hℓ, hk⟩ := h2
    rcases h1 with h1 | h1
    · exact h1 hℓ
    · exact not_endWindow_of_far (by linarith) hti hiu hk h1

end AhlbergHoffman.Strict.Improvement.OfferIndependenceAux
