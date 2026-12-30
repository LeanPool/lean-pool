/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkNegPartMeanAuxBasic

/-!
# Helpers for `link_negPart_mean`: the pointwise bound of the negative part of the link

Source: Part V, Section 8.1. Let `x` be a world in which the two walls `W₀, W₁` of the link of
column `0` at row `k` and
phase zero track their nominal lines, and suppose the accounting inequality (`accounting`) holds in
`x` for the cell
`cell g k` and the two walls, with right side `B`. Then `X⁻ = (-link)₊ ≤ β B`: the center cost of
every admissible crossing
is exactly the cost `L_{j,k}` (`linkCost`), the vertices of the crossing lie in the cell square
(`band_cell`), and the
nominal levels of the endpoint vertices are within `1` of the levels of the row centers
(`band_level`), so the accounting
inequality applies to every crossing.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.LinkNegPartMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The walk of a copy tracks its nominal line in the world `x`. -/
def Tracks (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) (x : World π.U Λ) : Prop :=
  ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u - (1 / (n : ℝ)) • toPlane c.shift
    -
    (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000

/-- The accounting inequality of `accounting`, for the walls `W₀ = gridRoad g n 0 (true, 0)` and
`W₁ = gridRoad g n 0 (true, 0 + 1)`, the cell `cell g k` and the square of size `3K`,
  with right side `B`. -/
def Accounted (π : RoadPair P g n) (k : ℤ) (K : ℕ) (B : ℝ) (x : World π.U (Bool × ℤ)) : Prop :=
  ∀ (a a' : ℤ) (x₀ y₀ : ℝ)
    (γ : grid.Walk ((copyWalk π (gridRoad g n 0 (true, 0)) x).val.1 a)
      ((copyWalk π (gridRoad g n 0 (true, 0 + 1)) x).val.1 a')),
    (∀ v ∈ γ.support, ∀ i : Fin 2,
      |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord (cell g k) i| ≤ 3 * (K : ℝ)) →
    |(copyWalk π (gridRoad g n 0 (true, 0)) x).val.2 x₀ -
      (copyWalk π (gridRoad g n 0 (true, 0)) x).val.2 a| ≤ 3 →
    |(copyWalk π (gridRoad g n 0 (true, 0 + 1)) x).val.2 y₀ -
      (copyWalk π (gridRoad g n 0 (true, 0 + 1)) x).val.2 a'| ≤ 3 →
    max (-((correctedCost π (gridRoad g n 0 (true, 0)) x x₀ (a : ℝ) + walkExcess f.h n x.1 γ +
        gaugeAt π (gridRoad g n 0 (true, 0)) x (a : ℝ) -
        gaugeAt π (gridRoad g n 0 (true, 0 + 1)) x (a' : ℝ) +
        correctedCost π (gridRoad g n 0 (true, 0 + 1)) x (a' : ℝ) y₀) / π.value)) 0 ≤ B

/-- The negative part of the link is at most `β B` in a world in which the walls track and the
accounting inequality
holds with right side `B`. -/
theorem negPart_link_le (π : RoadPair P g n) (k : ℤ) (x : World π.U (Bool × ℤ)) (K : ℕ) (hK : 1 ≤ K)
    (hr : LinkLocalityAux.roundErr g n ≤ 1 / 2)
    (hx0 : Tracks π (gridRoad g n 0 (true, 0)) x) (hx1 : Tracks π (gridRoad g n 0 (true, 0 + 1)) x)
    (hβ : 0 < π.value) (B : ℝ) (hacc : Accounted π k K B x) :
    (-(link π 0 0 k x)).toENNReal ≤ ENNReal.ofReal (π.value * B) := by
  have hcost : ∀ (a a' : ℤ) (γ : grid.Walk ((copyWalk π (gridRoad g n 0 (true, 0)) x).val.1 a)
      ((copyWalk π (gridRoad g n 0 (true, 0 + 1)) x).val.1 a')),
      IsAdmissibleCrossing g n 0 0 k γ → -(π.value * B) ≤ linkCost π 0 0 k x a a' γ := by
    intro a a' γ hγ
    have hs := hγ.1 _ γ.start_mem_support
    have he := hγ.1 _ γ.end_mem_support
    obtain ⟨hl0, hl0'⟩ := LinkLocalityAux.band_level g n 0 0 k hr
      (copyWalk π (gridRoad g n 0 (true, 0)) x) hx0 a hs.1
    obtain ⟨hl1, hl1'⟩ := LinkLocalityAux.band_level g n 0 (0 + 1) k hr
      (copyWalk π (gridRoad g n 0 (true, 0 + 1)) x) hx1 a' he.1
    have hc0 : (copyWalk π (gridRoad g n 0 (true, 0)) x).val.2 (wallCenter π 0 0 k x) =
        LinkLocalityAux.wallLevel g 0 0 k := Roads.clock_cutParameter _ _
    have hc1 : (copyWalk π (gridRoad g n 0 (true, 0 + 1)) x).val.2 (wallCenter π 0 (0 + 1) k x) =
        LinkLocalityAux.wallLevel g 0 (0 + 1) k := Roads.clock_cutParameter _ _
    have h := hacc a a' (wallCenter π 0 0 k x) (wallCenter π 0 (0 + 1) k x) γ
      (band_cell g n 0 k γ hγ K hK)
      (by rw [hc0, abs_le]; constructor <;> linarith)
      (by rw [hc1, abs_le]; constructor <;> linarith)
    have h1 := (le_max_left _ _).trans h
    have h2 : -(correctedCost π (gridRoad g n 0 (true, 0)) x (wallCenter π 0 0 k x) (a : ℝ) +
        walkExcess f.h n x.1 γ + gaugeAt π (gridRoad g n 0 (true, 0)) x (a : ℝ) -
        gaugeAt π (gridRoad g n 0 (true, 0 + 1)) x (a' : ℝ) +
        correctedCost π (gridRoad g n 0 (true, 0 + 1)) x (a' : ℝ) (wallCenter π 0 (0 + 1) k x)) ≤
        B * π.value := by
      have := mul_le_mul_of_nonneg_right h1 hβ.le
      rwa [neg_mul, div_mul_cancel₀ _ hβ.ne'] at this
    unfold linkCost
    linarith
  have hlink : ((-(π.value * B) : ℝ) : EReal) ≤ link π 0 0 k x := by
    unfold link
    exact le_iInf fun a => le_iInf fun a' => le_iInf fun γ => le_iInf fun hγ =>
      EReal.coe_le_coe_iff.2 (hcost a a' γ hγ)
  have hneg : -(link π 0 0 k x) ≤ ((π.value * B : ℝ) : EReal) := by
    rw [EReal.neg_le, ← EReal.coe_neg]
    exact hlink
  calc (-(link π 0 0 k x)).toENNReal ≤ ((π.value * B : ℝ) : EReal).toENNReal :=
        EReal.toENNReal_le_toENNReal hneg
    _ = ENNReal.ofReal (π.value * B) := EReal.real_coe_toENNReal _

end AhlbergHoffman.Strict.Improvement.LinkNegPartMeanAux
