/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLocalityAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLocalAux

/-!
# Helpers for `link_locality`: the link of a merged world, by transport along the window shifts

Source: Part V, Section 8.1. Let `w = mergeWorld R x y`. Suppose that for each of the two walls the
copy walks of `x` and
`w` agree on a window of levels up to a shift `κ` of the occurrence coordinate (`WindowAgree`, from
`copyWalk_windowAgree`), that the gauge windows of the levels of the window lie in `R`, that every
vertex occurrence of
`x` in the band has its level in the window, and that the edges of every admissible crossing have
their midpoints in
`R`. Then every admissible crossing of `x` between occurrences `a, a'` is an admissible crossing of
`w` between the
occurrences `a + κ₀, a' + κ₁`, with the same cost (`link_merge_le`), so the link of `w` is at most
the link of `x`.

* `windowAgree_merge`: the window agreement of a copy along any region containing its tube.
* `vertex_merge`, `correctedCost_merge`: transport of the vertex occurrences and of the corrected
costs.
* `walkExcess_copy`, `walkExcess_merge`, `isAdmissibleCrossing_copy`: transport of a finite crossing
along equal
  endpoints and along equal weights on its edges.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
  AhlbergHoffman.Strict.Improvement.WindowQuantitiesLocal

namespace AhlbergHoffman.Strict.Improvement.LinkLocalityAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ} {g :
  RoadGeometry f}
  {n : ℕ+}

/-- Merging along `I` a world already merged along `I` with `x` over `y`, using `x` outside, gives
`x`.
-/
theorem mergeWorld_mergeWorld_self {U : PrivateField} {Λ : Type} (I : Set Plane) (x y : World U Λ) :
    mergeWorld I (mergeWorld I x y) x = x := by
  classical
  unfold mergeWorld
  refine Prod.ext ?_ ?_
  · funext e
    by_cases he : edgeMidpoint e ∈ I <;> simp [he]
  · funext ℓ
    refine Prod.ext ?_ ?_
    · funext i
      by_cases hi : U.location i ∈ I <;> simp [hi]
    · funext e
      by_cases he : edgeMidpoint e ∈ I <;> simp [he]

/-- The window agreement of a tracked copy and its merge along any region containing its tube over
the levels
`[lo - 1, hi + 2]`. -/
theorem windowAgree_merge (hn : latticeConstant g ≤ n) (π : RoadPair P g n) {Λ : Type} (c : RoadCopy
Λ)
    {lo hi : ℝ} (hlh : lo ≤ hi) {R : Set Plane} (hT : copyTube g n c (lo - 1) (hi + 1 + 1) ⊆ R)
    (x y : World π.U Λ)
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u -
      (1 / (n : ℝ)) • toPlane c.shift - (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) /
      1000) :
    ∃ κ : ℤ, WindowAgree (copyWalk π c x) (copyWalk π c (mergeWorld R x y)) x.1 (mergeWorld R x y).1
      (lo - 1) (hi + 1 + 1) κ := by
  obtain ⟨κ, hκ⟩ := copyWalk_windowAgree hn π c (A := lo - 1) (B := hi + 1 + 1) (by linarith) x
    (mergeWorld R x y) htrack
  rw [mergeWorld_mergeWorld_of_subset hT] at hκ
  exact ⟨κ, hκ⟩

/-- A vertex occurrence of the window is carried by the shift `κ` onto a vertex occurrence of the
merged walk.
-/
theorem vertex_merge {Λ : Type} {π : RoadPair P g n} {c : RoadCopy Λ} {R : Set Plane} {x y : World
π.U Λ}
    {lo hi : ℝ} {κ : ℤ}
    (hκ : WindowAgree (copyWalk π c x) (copyWalk π c (mergeWorld R x y)) x.1 (mergeWorld R x y).1
      (lo - 1) (hi + 1 + 1) κ)
    {a : ℤ} (hlo : lo ≤ (copyWalk π c x).val.2 a) (hhi : (copyWalk π c x).val.2 a ≤ hi) :
    (copyWalk π c (mergeWorld R x y)).val.1 (a + κ) = (copyWalk π c x).val.1 a := by
  obtain ⟨h1, h2⟩ := occurrence_mem_window (copyWalk π c x) hlo hhi
  refine hκ.vertex a (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
  · exact (Int.floor_mono h1).trans_eq (Int.floor_intCast a)
  · exact Int.cast_le.mp (h2.le.trans (Int.le_ceil _))

/-- The corrected signed cost between two occurrences of the window is carried by the shift `κ` onto
the merged
world. -/
theorem correctedCost_merge {Λ : Type} (π : RoadPair P g n) (c : RoadCopy Λ) {lo hi : ℝ} {R : Set
Plane}
    (hR : ∀ i : ℤ, ⌊lo⌋ ≤ i → i ≤ ⌊hi⌋ + 1 → gaugeWindow g n c i ⊆ R) (x y : World π.U Λ) {κ : ℤ}
    (hκ : WindowAgree (copyWalk π c x) (copyWalk π c (mergeWorld R x y)) x.1 (mergeWorld R x y).1
      (lo - 1) (hi + 1 + 1) κ)
    {u u' : ℝ} (hlo : lo ≤ (copyWalk π c x).val.2 u) (hhi : (copyWalk π c x).val.2 u ≤ hi)
    (hlo' : lo ≤ (copyWalk π c x).val.2 u') (hhi' : (copyWalk π c x).val.2 u' ≤ hi) :
    correctedCost π c (mergeWorld R x y) (u + κ) (u' + κ) = correctedCost π c x u u' := by
  obtain ⟨h1, h2⟩ := occurrence_mem_window (copyWalk π c x) hlo hhi
  obtain ⟨h1', h2'⟩ := occurrence_mem_window (copyWalk π c x) hlo' hhi'
  unfold correctedCost
  rw [windowAgree_signedExcess_eq hκ f.h n h1 h2 h1' h2', gaugeAt_eq π c hR x y hκ hlo' hhi',
    gaugeAt_eq π c hR x y hκ hlo hhi]

/-- Copying a walk along equal endpoints does not change its excess. -/
theorem walkExcess_copy (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {a b a' b' : ℤ × ℤ} (γ : grid.Walk
a b)
    (ha : a = a') (hb : b = b') : walkExcess h n ω (γ.copy ha hb) = walkExcess h n ω γ := by
  subst ha hb
  rfl

/-- Copying a walk along equal endpoints keeps admissibility as a crossing. -/
theorem isAdmissibleCrossing_copy (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (j k : ℤ) {a b a' b' : ℤ ×
ℤ}
    (γ : grid.Walk a b) (ha : a = a') (hb : b = b') :
    IsAdmissibleCrossing g n φ j k (γ.copy ha hb) ↔ IsAdmissibleCrossing g n φ j k γ := by
  subst ha hb
  exact Iff.rfl

/-- The excess of a walk whose edges have their midpoints in `R` is the same in `x` and in
`mergeWorld R x y`.
-/
theorem walkExcess_merge {U : PrivateField} {Λ : Type} (h : Plane →L[ℝ] ℝ) (n : ℕ+) (R : Set Plane)
    (x y : World U Λ) {a b : ℤ × ℤ} (γ : grid.Walk a b)
    (hγ : ∀ d ∈ γ.darts, edgeMidpoint (⟨d.edge, d.edge_mem⟩ : Edge) ∈ R) :
    walkExcess h n (mergeWorld R x y).1 γ = walkExcess h n x.1 γ := by
  unfold walkExcess walkCost
  congr 3
  apply List.map_congr_left
  intro d hd
  simp [mergeWorld, hγ d hd]

/-- The link of the world merged along `R` is at most the link of the world, when the data of the
two walls agree on
windows containing the band (see the module docstring). -/
theorem link_merge_le (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (R : Set Plane) (x y : World π.U (Bool
× ℤ))
    {lo0 hi0 lo1 hi1 : ℝ} {κ0 κ1 : ℤ}
    (hκ0 : WindowAgree (copyWalk π (gridRoad g n φ (true, j)) x)
      (copyWalk π (gridRoad g n φ (true, j)) (mergeWorld R x y)) x.1 (mergeWorld R x y).1
      (lo0 - 1) (hi0 + 1 + 1) κ0)
    (hκ1 : WindowAgree (copyWalk π (gridRoad g n φ (true, j + 1)) x)
      (copyWalk π (gridRoad g n φ (true, j + 1)) (mergeWorld R x y)) x.1 (mergeWorld R x y).1
      (lo1 - 1) (hi1 + 1 + 1) κ1)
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
      ∀ d ∈ γ.darts, edgeMidpoint (⟨d.edge, d.edge_mem⟩ : Edge) ∈ R) :
    link π φ j k (mergeWorld R x y) ≤ link π φ j k x := by
  refine le_iInf fun a => le_iInf fun a' => le_iInf fun γ => le_iInf fun hγ => ?_
  obtain ⟨hl0, hh0⟩ := hb0 a (hγ.1 _ γ.start_mem_support).1
  obtain ⟨hl1, hh1⟩ := hb1 a' (hγ.1 _ γ.end_mem_support).1
  have hv0 := vertex_merge hκ0 hl0 hh0
  have hv1 := vertex_merge hκ1 hl1 hh1
  have hγ' : IsAdmissibleCrossing g n φ j k (γ.copy hv0.symm hv1.symm) :=
    (isAdmissibleCrossing_copy g n φ j k γ hv0.symm hv1.symm).2 hγ
  refine (link_le_linkCost π φ j k (mergeWorld R x y) (a + κ0) (a' + κ1) _ hγ').trans ?_
  refine le_of_eq (congrArg (fun r : ℝ => (r : EReal)) ?_)
  have hcen0 : wallCenter π φ j k (mergeWorld R x y) = wallCenter π φ j k x + κ0 :=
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
  unfold linkCost
  rw [e1, e2, e3, e4, e5]

end AhlbergHoffman.Strict.Improvement.LinkLocalityAux
