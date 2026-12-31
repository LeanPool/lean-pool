/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRulePeriodCostAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRulePeriodCostAuxClock
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkIntegrableAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkIntegrableAuxNodes
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChainAuxGeom
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Measurable

/-!
# Every rule of the shared description has integrable period costs (helpers for
`blockRule_periodCost`)

Source: Part V, Section 9.5. Almost surely every localized block walk exists, has a good nominal
clock (its end abscissae are within
`9 s / 1000` of the selected levels, by the tracking of `G` and the position of the primary nodes)
and consecutive block walks join
(`blockWalk_chain`). Then the rule of the shared description is the concatenation of the block
walks, with empty connectors, and the
period cost of the level `i` is at most the sum of the raw costs of the block walks of the
deterministic range of blocks
`blockLo ≤ m < blockHi` (`roadPeriodCost_le_blocks`), each integrable by `blockWalk_integrable`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockRulePeriodCostAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The abscissa of the vertex of `G` at a primary node is within `9 s / 1000` of the level of the
node.
-/
theorem ends_bound (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (x : World π.U BlockLabel)
    (htr : BlockWalkIntegrableAux.CopyTracks π (longRoad g n) (completionWorld π L .primary x)) {j
      gj wj : ℤ}
    (h : primaryNode π L φ j x = some (gj, wj)) :
    |abCoord g ((1 / (n : ℝ)) • toPlane
      ((copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gj)) 0 - j| ≤
      9 * ((g.s : ℝ) / 1000) := by
  have hG := BlockWalkChainAux.longOK_of_tracking π (completionWorld π L .primary x) htr
  have a := (hG (gj : ℝ)).1
  rw [BlockWalkIntegrableAux.walkPoint_intCast] at a
  have b := (BlockWalkIntegrableAux.node_clocks π L φ j x h).1
  unfold BlockWalkChainAux.tol at a
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- Consecutive selected ends are at least `12 L` apart. -/
theorem selectedEnd_gap (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U BlockLabel) :
    12 * (L : ℝ) ≤ (selectedEnd π L φ (m + 1) x : ℝ) - (selectedEnd π L φ m x : ℝ) := by
  have hL' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rcases selectedEnd_mem π L φ m x with h | h <;> rcases selectedEnd_mem π L φ (m + 1) x with h' |
    h' <;>
    · rw [h, h']
      simp only [blockLength, blockShift]
      push_cast
      nlinarith only [hL']

/-- Almost surely every block walk exists, has a good clock between the selected ends, and starts
where the preceding block
walk finishes. -/
theorem ae_good_join (π : RoadPair P g n) (L : ℕ) (hL : 0 < L) (φ : ℝ) (hs : (g.s : ℝ) < 1 / 10)
    (hchain : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ m : ℤ, ∃ w : AnyWalk, blockWalk π L φ m x = some
    w ∧
      1 ≤ w.length ∧
      (∀ gm wm : ℤ, primaryNode π L φ (selectedEnd π L φ m x) x = some (gm, wm) →
        w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm) ∧
      (∀ gm wm : ℤ, primaryNode π L φ (selectedEnd π L φ (m + 1) x) x = some (gm, wm) →
        w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm))
    (htrack : ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      BlockWalkIntegrableAux.CopyTracks π (longRoad g n) (completionWorld π L .primary x)) :
    ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ m : ℤ, ∃ w : AnyWalk, blockWalk π L φ m x = some w ∧
      ClockGood g n (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x) w ∧
      ∀ w' : AnyWalk, blockWalk π L φ (m - 1) x = some w' → w'.finish = w.start := by
  filter_upwards [hchain, htrack] with x hc ht
  intro m
  obtain ⟨w, hw, hlen, hst, hfi⟩ := hc m
  obtain ⟨⟨g₀, w₀, h₀⟩, ⟨g₁, w₁, h₁⟩⟩ := BlockWalkIntegrableAux.blockWalk_nodes π L φ m x hw
  refine ⟨w, hw, ?_, ?_⟩
  · have e0 := ends_bound π L φ x ht h₀
    have e1 := ends_bound π L φ x ht h₁
    rw [← hst g₀ w₀ h₀] at e0
    rw [← hfi g₁ w₁ h₁] at e1
    have hgap := selectedEnd_gap π L φ m x
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hs0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
    refine clockGood_of_ends g n _ _ w (9 * ((g.s : ℝ) / 1000)) hlen ?_ ?_ e0 e1
    · linarith only [hgap, hL1, hs]
    · linarith only [hgap, hL1, hs, hs0]
  · intro w' hw'
    obtain ⟨w'', hw'', -, -, hfi'⟩ := hc (m - 1)
    have hww : w' = w'' := Option.some.inj (hw'.symm.trans hw'')
    subst hww
    rw [hfi' g₀ w₀ (by rw [sub_add_cancel]; exact h₀), hst g₀ w₀ h₀]

/-- The period cost of the level `i` is measurable. -/
theorem measurable_roadPeriodCost {Ω : Type*} [MeasurableSpace Ω] {env : Ω → Config}
    {R : Ω → ParametrizedWalk} (he : Measurable env) (hR : Measurable (fun x => (R x).val))
        (i : ℤ) :
    Measurable (fun x => roadPeriodCost (env x) (R x) i) := by
  have h0 := copyMeasurable_forward (0 : Plane →L[ℝ] ℝ) 1 (w := env) he hR
    (a := fun x => cutParameter (R x) i) (b := fun x => cutParameter (R x) ((i : ℝ) + 1))
    (Roads.measurable_cutParameter hR _) (Roads.measurable_cutParameter hR _)
  convert h0 using 1
  funext x
  simp [forwardExcess, roadPeriodCost, fractionalOccurrenceCost, Roads.occurrenceOverlap]

/-- Every rule of the shared description has an integrable period cost, given the almost sure good
clocks and joins of the block
walks, the integrability of their raw costs and the measurability of the rule. -/
theorem integrable_period (π : RoadPair P g n) (L : ℕ) (hL : 0 < L) (φ : ℝ) (D : ℕ+)
    (hgood : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ m : ℤ, ∃ w : AnyWalk, blockWalk π L φ m x = some w
    ∧
      ClockGood g n (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x) w ∧
      ∀ w' : AnyWalk, blockWalk π L φ (m - 1) x = some w' → w'.finish = w.start)
    (hint : ∀ m : ℤ, Integrable (fun x : World π.U BlockLabel =>
      (blockWalk π L φ m x).elim (0 : ℝ) (fun w => (walkCost x.1 w.2.2 : ℝ))) (worldLaw P π.U
      BlockLabel)) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∀ (_Lb : ℝ) (tube : ℤ → Set Plane)
      (y₀ : World π.U BlockLabel)
      (conn : ∀ a b : ℤ × ℤ, grid.Walk a b) (_hconn : ∀ a : ℤ × ℤ, (conn a a).length = 0)
      (blk : ℤ → AnyWalk)
      (Rw : World π.U BlockLabel → ParametrizedWalk)
      (_hRw : ∀ x : World π.U BlockLabel,
        ∃ (k : ℤ) (idx : ℤ → ℤ) (W : ℤ → AnyWalk) (T : ℤ → ℤ) (θ : ℤ → ℝ → ℝ) (good : ℤ → AnyWalk →
        Prop),
          idx 0 = 0 ∧
          (∀ m : ℤ, T m = selectedEnd π L φ m (mergeWorld (tube m) x y₀)) ∧
          (∀ (m : ℤ) (w : AnyWalk), good m w ↔
            (1 ≤ w.length ∧
              ContinuousOn (walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) (Icc (0 : ℝ) (w.length : ℝ))
              ∧
              StrictMonoOn (walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) (Icc (0 : ℝ) (w.length : ℝ))
              ∧
              walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w 0 = (T m : ℝ) ∧ walkClock g n (T m : ℝ) (T
              (m + 1) : ℝ) w (w.length : ℝ) = (T (m + 1) : ℝ))) ∧
          (∀ (m : ℤ) (w : AnyWalk),
            blockWalk π L φ m (mergeWorld (tube m) x y₀) = some w → good m w →
              W m = w ∧ θ m = walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) ∧
          (∀ m : ℤ, (¬ ∃ w : AnyWalk, blockWalk π L φ m (mergeWorld (tube m) x y₀) = some w ∧ good m
          w) →
            W m = blk m ∧ ∀ y : ℝ, θ m y =
              (T m : ℝ) + ((T (m + 1) : ℝ) - (T m : ℝ)) * (y / ((blk m).length : ℝ))) ∧
          (∀ m : ℤ, idx (m + 1) = idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + ((W
          m).length : ℤ)) ∧
          (∀ (m : ℤ) (i : ℕ), i ≤ (conn (W (m - 1)).finish (W m).start).length →
            (Rw x).val.1 (idx m + (i : ℤ) + k) = (conn (W (m - 1)).finish (W m).start).getVert i) ∧
          (∀ (m : ℤ) (i : ℕ), i ≤ (W m).length →
            (Rw x).val.1 (idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + (i : ℤ) +
                k) =
            (W m).2.2.getVert i) ∧
          (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((conn (W (m - 1)).finish (W m).start).length : ℝ) →
            (Rw x).val.2 (((idx m + k : ℤ) : ℝ) + y) = (T m : ℝ) / (D : ℝ)) ∧
          (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((W m).length : ℝ) →
            (Rw x).val.2 (((idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) +
                k : ℤ) : ℝ) +
            y) = θ m y / (D : ℝ)))
      (_hy₀ : ∀ m : ℤ, ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
        selectedEnd π L φ m (mergeWorld (tube m) x y₀) = selectedEnd π L φ m x ∧
        selectedEnd π L φ (m + 1) (mergeWorld (tube m) x y₀) = selectedEnd π L φ (m + 1) x ∧
        blockWalk π L φ m (mergeWorld (tube m) x y₀) = blockWalk π L φ m x)
      (_hmeas : Measurable (fun x : World π.U BlockLabel => (Rw x).val)) (i : ℤ),
      Integrable (fun x : World π.U BlockLabel => roadPeriodCost x.1 (Rw x) i) (worldLaw P π.U
      BlockLabel) := by
  intro Lb tube y₀ conn hconn blk Rw hRw hy₀ hmeas i
  let := worldMeasurableSpace π.U BlockLabel
  let := π.U.sampleMeasurable
  have hy := ae_all_iff.2 hy₀
  have hDpos : 0 < (D : ℕ) := D.pos
  let costm : ℤ → World π.U BlockLabel → ℝ := fun m x =>
    (blockWalk π L φ m x).elim (0 : ℝ) (fun w => (walkCost x.1 w.2.2 : ℝ))
  have hdom : Integrable (fun x : World π.U BlockLabel =>
      ∑ m ∈ Finset.Ico (blockLo L D i) (blockHi L D i), costm m x) (worldLaw P π.U BlockLabel) :=
    integrable_finsetSum _ fun m _ => hint m
  have hmeasP : Measurable (fun x : World π.U BlockLabel => roadPeriodCost x.1 (Rw x) i) :=
    measurable_roadPeriodCost measurable_fst hmeas i
  refine hdom.mono' hmeasP.aestronglyMeasurable ?_
  filter_upwards [hy, hgood] with x hyx hgx
  rw [Real.norm_eq_abs, abs_of_nonneg (roadPeriodCost_nonneg _ _ _)]
  obtain ⟨k, idx, W, T, θ, good, -, hT, hgoodiff, hW1, -, hidx, -, hv2, hc1, -⟩ := hRw x
  have hTeq : ∀ m, T m = selectedEnd π L φ m x := fun m => (hT m).trans (hyx m).1
  have hWm : ∀ m, ∃ w, blockWalk π L φ m x = some w ∧ W m = w := by
    intro m
    obtain ⟨w, hw, hcg, -⟩ := hgx m
    have hloc : blockWalk π L φ m (mergeWorld (tube m) x y₀) = some w := (hyx m).2.2.trans hw
    have hg : good m w := (hgoodiff m w).2 (by rw [hTeq m, hTeq (m + 1)]; exact hcg)
    exact ⟨w, hw, (hW1 m w hloc hg).1⟩
  have hlc : ∀ m, (conn (W (m - 1)).finish (W m).start).length = 0 := by
    intro m
    obtain ⟨w, hw, hWw⟩ := hWm m
    obtain ⟨w', hw', hWw'⟩ := hWm (m - 1)
    obtain ⟨w₂, hw₂, -, hjoin⟩ := hgx m
    have hww : w₂ = w := Option.some.inj (hw₂.symm.trans hw)
    subst hww
    have hfin : (W (m - 1)).finish = (W m).start := by rw [hWw, hWw']; exact hjoin w' hw'
    have key : ∀ a b : ℤ × ℤ, a = b → (conn a b).length = 0 := by
      rintro a _ rfl
      exact hconn a
    exact key _ _ hfin
  have hbound := roadPeriodCost_le_blocks x.1 (Rw x) i L D hL hDpos k idx W T
    (fun m => by rw [hTeq m]; exact selectedEnd_mem π L φ m x)
    (fun m => by simpa using hc1 m 0 le_rfl (Nat.cast_nonneg _))
    (fun m => by rw [hidx m, hlc m]; simp)
    (fun m i hi => by
      have h := hv2 m i hi
      rw [hlc m] at h
      have e : idx m + k + (i : ℤ) = idx m + ((0 : ℕ) : ℤ) + (i : ℤ) + k := by push_cast; ring
      rw [e]
      exact h)
  refine hbound.trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  obtain ⟨w, hw, hWw⟩ := hWm m
  rw [hWw]
  simp only [costm, hw, Option.elim]

end AhlbergHoffman.Strict.Improvement.BlockRulePeriodCostAux
