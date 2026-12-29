/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkIndependentColumnsAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving

/-!
# Helpers for `link_independent_columns`: the link of column `j` is local in the strip of `j`

Let `R = columnRegion g n j`, `x' = mergeWorld R x y` and suppose that the two walls `W_j`,
`W_{j+1}` track their nominal
lines in `x`. The tube of each wall over a window of levels around the row, its gauge windows and
the midpoints of
the edges of every admissible crossing lie in `R`.

* `WallAgree`: what the shift `κ` of `WindowAgree` transports for one wall (vertices, first cuts,
gauges and signed
  excesses of the occurrences of a window of levels).
* `link_merge_le`: every admissible crossing at `x` between occurrences of the window is carried to
an admissible
  crossing at `x'` of equal cost, so `link x' ≤ link x` (`link_le_of_agree`).
* `link_mergeWorld_eq`: almost surely in `(x, y)` the two links agree. The reverse inequality is the
same statement for
  `(x', x)`, using `mergeWorld R x' x = x` and that `x'` has the world law
  (`mergeWorld_measurePreserving`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.LinkIndependentColumnsAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- Merging the world `x` with `y` along `R` and then with `x` along `R` gives back `x`. -/
theorem mergeWorld_mergeWorld_self {U : PrivateField} (R : Set Plane) (x y : World U Λ) :
    mergeWorld R (mergeWorld R x y) x = x := by
  classical
  unfold mergeWorld
  refine Prod.ext ?_ ?_
  · funext e
    by_cases he : edgeMidpoint e ∈ R <;> simp [he]
  · funext ℓ
    refine Prod.ext ?_ ?_
    · funext i
      by_cases hi : U.location i ∈ R <;> simp [hi]
    · funext e
      by_cases he : edgeMidpoint e ∈ R <;> simp [he]

/-- The walk of the copy `c` tracks its nominal line in the world `x`. -/
def Tracks (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) : Prop :=
  ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u - (1 / (n : ℝ)) • toPlane c.shift
    -
    (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000

/-- What the occurrence shift `κ` of a window agreement transports for one wall: its vertices, first
cuts, gauges and
signed excesses on the occurrences of the window of levels `[lo, hi]`. -/
structure WallAgree (π : RoadPair P g n) (c : RoadCopy Λ) (x x' : World π.U Λ) (lo hi : ℝ) (κ : ℤ) :
Prop where
  cut : ∀ t : ℝ, lo ≤ t → t ≤ hi → copyCut π c x' t = copyCut π c x t + κ
  vertex : ∀ a : ℤ, lo ≤ (copyWalk π c x).val.2 a → (copyWalk π c x).val.2 a ≤ hi →
    (copyWalk π c x').val.1 (a + κ) = (copyWalk π c x).val.1 a
  gauge : ∀ u : ℝ, lo ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi →
    gaugeAt π c x' (u + κ) = gaugeAt π c x u
  excess : ∀ u u' : ℝ, lo ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi →
    lo ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi →
    signedExcess f.h n x'.1 (copyWalk π c x') (u + κ) (u' + κ) =
      signedExcess f.h n x.1 (copyWalk π c x) u u'

theorem wallAgree_of_windowAgree (π : RoadPair P g n) (c : RoadCopy Λ) {lo hi : ℝ} {R : Set Plane}
    (hR : ∀ i : ℤ, ⌊lo⌋ ≤ i → i ≤ ⌊hi⌋ + 1 → gaugeWindow g n c i ⊆ R) (x y : World π.U Λ) {κ : ℤ}
    (hκ : WindowAgree (copyWalk π c x) (copyWalk π c (mergeWorld R x y)) x.1 (mergeWorld R x y).1
      (lo - 1) (hi + 1 + 1) κ) :
    WallAgree π c x (mergeWorld R x y) lo hi κ where
  cut t h1 h2 := hκ.cutParameter_eq ⟨by linarith, by linarith⟩
  vertex a h1 h2 := by
    obtain ⟨hu1, hu2⟩ :=
      WindowQuantitiesLocal.occurrence_mem_window (copyWalk π c x) (u := (a : ℝ)) h1 h2
    refine hκ.vertex a (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
    · simpa using Int.floor_mono hu1
    · have : (a : ℝ) ≤ ⌈lastParameter (copyWalk π c x) (hi + 1 + 1)⌉ := hu2.le.trans (Int.le_ceil _)
      exact_mod_cast this
  gauge u h1 h2 := WindowQuantitiesLocal.gaugeAt_eq π c hR x y hκ h1 h2
  excess u u' h1 h2 h1' h2' := by
    obtain ⟨hu1, hu2⟩ := WindowQuantitiesLocal.occurrence_mem_window (copyWalk π c x) h1 h2
    obtain ⟨hu1', hu2'⟩ := WindowQuantitiesLocal.occurrence_mem_window (copyWalk π c x) h1' h2'
    exact WindowQuantitiesLocal.windowAgree_signedExcess_eq hκ f.h n hu1 hu2 hu1' hu2'

/-- Window agreement of a tracking copy with its merge along a region containing the tube of the
window.
-/
theorem exists_wallAgree (hn : latticeConstant g ≤ n) (π : RoadPair P g n) (c : RoadCopy Λ) {lo hi :
ℝ}
    (hlh : lo ≤ hi) {R : Set Plane} (hT : copyTube g n c (lo - 1) (hi + 1 + 1) ⊆ R)
    (hR : ∀ i : ℤ, ⌊lo⌋ ≤ i → i ≤ ⌊hi⌋ + 1 → gaugeWindow g n c i ⊆ R) (x y : World π.U Λ)
    (htrack : Tracks π c x) :
    ∃ κ : ℤ, WallAgree π c x (mergeWorld R x y) lo hi κ := by
  obtain ⟨κ, hκ⟩ := copyWalk_windowAgree hn π c (A := lo - 1) (B := hi + 1 + 1) (by linarith) x
    (mergeWorld R x y) htrack
  rw [WindowQuantitiesLocal.mergeWorld_mergeWorld_of_subset hT] at hκ
  exact ⟨κ, wallAgree_of_windowAgree π c hR x y hκ⟩

/-- The vertex lies in the band of row `k` between the walls `j` and `j + 1`. -/
def InBand (g : RoadGeometry f) (n : ℕ+) (j k : ℤ) (v : ℤ × ℤ) : Prop :=
  |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - rowHeight g k| ≤ bandWidth g ∧
    (j : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤ uyCoord g ((1 / (n : ℝ)) • toPlane v) 0 ∧
    uyCoord g ((1 / (n : ℝ)) • toPlane v) 0 ≤ ((j : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance g

theorem inBand_of_admissible {φ : ℝ} {j k : ℤ} {a b : ℤ × ℤ} {γ : grid.Walk a b}
    (h : IsAdmissibleCrossing g n φ j k γ) {v : ℤ × ℤ} (hv : v ∈ γ.support) : InBand g n j k v :=
  h.1 v hv

theorem isAdmissibleCrossing_copy {φ : ℝ} {j k : ℤ} {u v u' v' : ℤ × ℤ} (hu : u = u') (hv : v = v')
    (γ : grid.Walk u v) :
    IsAdmissibleCrossing g n φ j k (γ.copy hu hv) ↔ IsAdmissibleCrossing g n φ j k γ := by
  subst hu hv
  simp

theorem walkExcess_copy (h : Plane →L[ℝ] ℝ) (ω : Config) {u v u' v' : ℤ × ℤ} (hu : u = u') (hv : v =
v')
    (γ : grid.Walk u v) : walkExcess h n ω (γ.copy hu hv) = walkExcess h n ω γ := by
  subst hu hv
  simp

theorem walkExcess_congr (h : Plane →L[ℝ] ℝ) (ω ω' : Config) {u v : ℤ × ℤ} (γ : grid.Walk u v)
    (hω : ∀ d ∈ γ.darts, ω' ⟨d.edge, d.edge_mem⟩ = ω ⟨d.edge, d.edge_mem⟩) :
    walkExcess h n ω' γ = walkExcess h n ω γ := by
  unfold walkExcess walkCost
  rw [List.map_congr_left hω]

theorem le_link_iff (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ)) (y : EReal) :
    y ≤ link π φ j k x ↔ ∀ (a a' : ℤ)
      (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 a)
        ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a')),
      IsAdmissibleCrossing g n φ j k γ → y ≤ (linkCost π φ j k x a a' γ : EReal) := by
  simp only [link, le_iInf_iff]

/-- The link of the world `x'` is at most that of `x`, given the agreement of the two walls on the
windows of levels
around the row and the agreement of the physical weights in the strip of the column. -/
theorem link_le_of_agree (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x x' : World π.U (Bool × ℤ))
    {lo₀ hi₀ lo₁ hi₁ : ℝ} {κ₀ κ₁ : ℤ}
    (h₀ : WallAgree π (gridRoad g n φ (true, j)) x x' lo₀ hi₀ κ₀)
    (h₁ : WallAgree π (gridRoad g n φ (true, j + 1)) x x' lo₁ hi₁ κ₁)
    (ht₀ : lo₀ ≤ rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ ∧ rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ ≤
    hi₀)
    (ht₁ : lo₁ ≤ rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ∧
      rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ≤ hi₁)
    (hlev₀ : ∀ a : ℤ, InBand g n j k ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 a) →
      lo₀ ≤ (copyWalk π (gridRoad g n φ (true, j)) x).val.2 a ∧
        (copyWalk π (gridRoad g n φ (true, j)) x).val.2 a ≤ hi₀)
    (hlev₁ : ∀ a : ℤ, InBand g n j k ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a) →
      lo₁ ≤ (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.2 a ∧
        (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.2 a ≤ hi₁)
    (hw : ∀ e : Edge, edgeMidpoint e ∈ columnRegion g n j → x'.1 e = x.1 e) :
    link π φ j k x' ≤ link π φ j k x := by
  rw [le_link_iff]
  intro a a' γ hγ
  have hb0 : InBand g n j k ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 a) :=
    inBand_of_admissible hγ γ.start_mem_support
  have hb1 : InBand g n j k ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a') :=
    inBand_of_admissible hγ γ.end_mem_support
  obtain ⟨la0, la1⟩ := hlev₀ a hb0
  obtain ⟨lb0, lb1⟩ := hlev₁ a' hb1
  have hv0 := h₀.vertex a la0 la1
  have hv1 := h₁.vertex a' lb0 lb1
  have hγ' : IsAdmissibleCrossing g n φ j k (γ.copy hv0.symm hv1.symm) :=
    (isAdmissibleCrossing_copy hv0.symm hv1.symm γ).mpr hγ
  refine (link_le_linkCost π φ j k x' (a + κ₀) (a' + κ₁) (γ.copy hv0.symm hv1.symm) hγ').trans ?_
  refine le_of_eq ?_
  congr 1
  have e0 : wallCenter π φ j k x' = wallCenter π φ j k x + κ₀ := h₀.cut _ ht₀.1 ht₀.2
  have e1 : wallCenter π φ (j + 1) k x' = wallCenter π φ (j + 1) k x + κ₁ := h₁.cut _ ht₁.1 ht₁.2
  have c0 : lo₀ ≤ (copyWalk π (gridRoad g n φ (true, j)) x).val.2 (wallCenter π φ j k x) ∧
      (copyWalk π (gridRoad g n φ (true, j)) x).val.2 (wallCenter π φ j k x) ≤ hi₀ := by
    unfold wallCenter copyCut
    rw [clock_cutParameter]
    exact ht₀
  have c1 : lo₁ ≤ (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.2 (wallCenter π φ (j + 1) k x) ∧
      (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.2 (wallCenter π φ (j + 1) k x) ≤ hi₁ := by
    unfold wallCenter copyCut
    rw [clock_cutParameter]
    simpa using ht₁
  have hweights : ∀ d ∈ γ.darts, x'.1 ⟨d.edge, d.edge_mem⟩ = x.1 ⟨d.edge, d.edge_mem⟩ := by
    intro d hd
    apply hw
    have hf := inBand_of_admissible hγ (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts γ hd)
    have hs := inBand_of_admissible hγ (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts γ hd)
    exact edgeMidpoint_mem_columnRegion g n j (a := d.fst) (b := d.snd) rfl hf.2 hs.2
  have hwe : walkExcess f.h n x'.1 γ = walkExcess f.h n x.1 γ :=
    walkExcess_congr f.h x.1 x'.1 γ hweights
  unfold linkCost correctedCost
  rw [e0, e1, walkExcess_copy f.h x'.1 hv0.symm hv1.symm γ, hwe]
  simp only [Int.cast_add]
  rw [h₀.excess _ _ c0.1 c0.2 la0 la1, h₀.gauge _ la0 la1, h₀.gauge _ c0.1 c0.2,
    h₁.excess _ _ lb0 lb1 c1.1 c1.2, h₁.gauge _ lb0 lb1, h₁.gauge _ c1.1 c1.2]

end AhlbergHoffman.Strict.Improvement.LinkIndependentColumnsAux
