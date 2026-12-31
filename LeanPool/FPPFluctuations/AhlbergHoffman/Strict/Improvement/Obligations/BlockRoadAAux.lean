/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRoadAAuxBasic

/-!
# Helpers for `blockRoadA`: the realization relation

Source: Part V, Section 9.5. The shared description of the output rule at one world `x`
(`BlockRuleExists`),
and the deterministic step from it to the displayed relation of `blockRoadA`: if the localized walks
are the unlocalized
ones, every block walk exists with a good clock and consecutive walks join (the three almost sure
facts, taken at `x`), the
connectors are empty, and the rule is the concatenation of the block walks with the clocks
`walkClock / D`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockRoadAAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The shared description of the output rule at the world `x` (the hypothesis `hRw` of the pieces
`blockRule_*`, for the
parametrized walk `R = Rw x`). -/
def Desc (π : RoadPair P g n) (L : ℕ) (a : ℕ) (D : ℕ+) (tube : ℤ → Set Plane)
    (y₀ : World π.U BlockLabel) (conn : ∀ a b : ℤ × ℤ, grid.Walk a b) (blk : ℤ → AnyWalk)
    (R : ParametrizedWalk) (x : World π.U BlockLabel) : Prop :=
  ∃ (k : ℤ) (idx : ℤ → ℤ) (W : ℤ → AnyWalk) (T : ℤ → ℤ) (θ : ℤ → ℝ → ℝ) (good : ℤ → AnyWalk → Prop),
    idx 0 = 0 ∧
    (∀ m : ℤ, T m = selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀)) ∧
    (∀ (m : ℤ) (w : AnyWalk), good m w ↔
      (1 ≤ w.length ∧
        ContinuousOn (walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) (Icc (0 : ℝ) (w.length : ℝ)) ∧
        StrictMonoOn (walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) (Icc (0 : ℝ) (w.length : ℝ)) ∧
        walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w 0 = (T m : ℝ) ∧
        walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w (w.length : ℝ) = (T (m + 1) : ℝ))) ∧
    (∀ (m : ℤ) (w : AnyWalk),
      blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) = some w → good m w →
        W m = w ∧ θ m = walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) ∧
    (∀ m : ℤ, (¬ ∃ w : AnyWalk, blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀)
    = some w ∧
        good m w) →
      W m = blk m ∧ ∀ y : ℝ, θ m y =
        (T m : ℝ) + ((T (m + 1) : ℝ) - (T m : ℝ)) * (y / ((blk m).length : ℝ))) ∧
    (∀ m : ℤ, idx (m + 1) = idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + ((W
    m).length : ℤ)) ∧
    (∀ (m : ℤ) (i : ℕ), i ≤ (conn (W (m - 1)).finish (W m).start).length →
      R.val.1 (idx m + (i : ℤ) + k) = (conn (W (m - 1)).finish (W m).start).getVert i) ∧
    (∀ (m : ℤ) (i : ℕ), i ≤ (W m).length →
      R.val.1 (idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + (i : ℤ) + k) = (W
      m).2.2.getVert i) ∧
    (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((conn (W (m - 1)).finish (W m).start).length : ℝ) →
      R.val.2 (((idx m + k : ℤ) : ℝ) + y) = (T m : ℝ) / (D : ℝ)) ∧
    (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((W m).length : ℝ) →
      R.val.2 (((idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + k : ℤ) : ℝ) + y) =
          θ m y
      / (D : ℝ))

/-- The realization relation: at a world where the localized walks are the unlocalized ones (`hy`),
all block walks exist,
join and have a good clock (`hc`, `ht`), a rule `R` of the shared description is the concatenation
  of the block walks of the
world, with the clocks `walkClock / D`. -/
theorem realization (π : RoadPair P g n) (L : ℕ) (a : ℕ) (D : ℕ+) (tube : ℤ → Set Plane)
    (y₀ : World π.U BlockLabel) (conn : ∀ a b : ℤ × ℤ, grid.Walk a b)
    (hconn : ∀ a : ℤ × ℤ, (conn a a).length = 0) (blk : ℤ → AnyWalk)
    (R : ParametrizedWalk) (x : World π.U BlockLabel) (hD : Desc π L a D tube y₀ conn blk R x)
    (hy : ∀ m : ℤ,
      selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) =
          selectedEnd π L ((a : ℝ) * rowSpacing g) m x ∧
        selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) (mergeWorld (tube m) x y₀) =
          selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x ∧
        blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) =
          blockWalk π L ((a : ℝ) * rowSpacing g) m x)
    (hc : ∀ m : ℤ, ∃ w : AnyWalk, blockWalk π L ((a : ℝ) * rowSpacing g) m x = some w ∧ 1 ≤ w.length
    ∧
      (∀ gm wm : ℤ, primaryNode π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) * rowSpacing
      g) m x) x =
          some (gm, wm) →
        w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm) ∧
      (∀ gm wm : ℤ, primaryNode π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) * rowSpacing
      g) (m + 1) x) x =
          some (gm, wm) →
        w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm))
    (ht : ∀ (m : ℤ) (w : AnyWalk), blockWalk π L ((a : ℝ) * rowSpacing g) m x = some w →
      ContinuousOn (walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ)
        (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) w) (Icc (0 : ℝ) (w.length : ℝ)) ∧
      StrictMonoOn (walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ)
        (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) w) (Icc (0 : ℝ) (w.length : ℝ)) ∧
      walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ)
        (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) w 0 =
          (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ) ∧
      walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ)
        (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) w (w.length : ℝ) =
          (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ)) :
    ∃ (k : ℤ) (idx : ℤ → ℤ), idx 0 = 0 ∧
      ∀ m : ℤ, ∃ w : AnyWalk, blockWalk π L ((a : ℝ) * rowSpacing g) m x = some w ∧
        idx (m + 1) = idx m + (w.length : ℤ) ∧
        (∀ i : ℕ, i ≤ w.length → R.val.1 (idx m + (i : ℤ) + k) = w.2.2.getVert i) ∧
        ∀ y : ℝ, 0 ≤ y → y ≤ (w.length : ℝ) →
          R.val.2 (((idx m + k : ℤ) : ℝ) + y) =
            walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ)
              (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) w y / (D : ℝ) := by
  obtain ⟨k, idx, W, T, θ, good, hidx0, hT, hgood, hW1, -, hidx, -, hvW, -, htW⟩ := hD
  have hTx : ∀ m, T m = selectedEnd π L ((a : ℝ) * rowSpacing g) m x := fun m => (hT m).trans (hy
  m).1
  have hWm : ∀ m, blockWalk π L ((a : ℝ) * rowSpacing g) m x = some (W m) ∧ 1 ≤ (W m).length ∧
      θ m = walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ)
        (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) (W m) := by
    intro m
    obtain ⟨w, hw, hlen, -, -⟩ := hc m
    obtain ⟨hcont, hmono, h0, h1⟩ := ht m w hw
    have hwl : blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) = some w := by
      rw [(hy m).2.2]
      exact hw
    have hg : good m w := by
      rw [hgood, hTx m, hTx (m + 1)]
      exact ⟨hlen, hcont, hmono, h0, h1⟩
    obtain ⟨hW, hθ⟩ := hW1 m w hwl hg
    rw [hTx m, hTx (m + 1)] at hθ
    rw [hW]
    exact ⟨hw, hlen, hθ⟩
  have hjoin : ∀ m, (W (m - 1)).finish = (W m).start := by
    intro m
    obtain ⟨⟨gm, wm⟩, ha⟩ := (blockWalk_nodes (hWm m).1).1
    obtain ⟨w₁, hw₁, -, -, hfin⟩ := hc (m - 1)
    obtain ⟨w₂, hw₂, -, hst, -⟩ := hc m
    have e₁ : w₁ = W (m - 1) := Option.some.inj (hw₁.symm.trans (hWm (m - 1)).1)
    have e₂ : w₂ = W m := Option.some.inj (hw₂.symm.trans (hWm m).1)
    rw [← e₁, ← e₂, hfin gm wm (by rw [sub_add_cancel]; exact ha), hst gm wm ha]
  have hlen0 : ∀ m, (conn (W (m - 1)).finish (W m).start).length = 0 := by
    intro m
    rw [hjoin m]
    exact hconn _
  refine ⟨k, idx, hidx0, fun m => ⟨W m, (hWm m).1, ?_, ?_, ?_⟩⟩
  · rw [hidx m, hlen0 m]
    simp
  · intro i hi
    have := hvW m i hi
    rw [hlen0 m] at this
    simpa using this
  · intro y hy0 hy1
    have := htW m y hy0 hy1
    rw [hlen0 m] at this
    simpa [(hWm m).2.2] using this

end AhlbergHoffman.Strict.Improvement.BlockRoadAAux
