/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkIntegrable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRulePeriodCostAux

/-!
# The output rule has integrable period costs

Source: Part V, Section 9.5 ("These portions lie in a bounded number of integrable complete periods
at fixed `n`. Thus selected raw costs and raw prefixes are integrable."). Piece of `blockRoadA`: the
field `finite_period_mean` of an admissible road. For
`L ≥ L₀`, `n` large and divisible, every pair, phase `a σ` and EVERY rule `Rw` of the shared
description with a good reference world: for every integer `i` the period cost `roadPeriodCost x.1
(Rw x) i` (the physical weights `x.1`) is integrable in the master world.
Proof: by `hy₀`, `blockWalk_tracking`, `blockWalk_chain`, a.s. the rule is the concatenation of the
block walks; the period between the first cuts at the levels `D i` and `D (i + 1)` (new levels `i,
i+1`) is contained in the concatenated walks of the at most `D/b + 2` blocks meeting the
levels, so its cost (nonnegative weights) is at most the sum of their raw costs `∑ ω(e)` in the
physical weights (`blockWalk_chain` (3): traveled bonds are physical), each integrable by
`blockWalk_integrable`; measurability of the period cost: `blockRule_measurable`.
Uniform over the initial direction neighborhoods (Part V, Section 9.2).

Shared description of the output rule (`hRw`, common to all the pieces `blockRule_*`, including the
existence piece `blockRule_exists`; the same technique as for the pieces `concatRule_*`: every piece
takes ANY rule satisfying
the description, plus one existence statement). The rule is a function `Rw` of the master world `x`
(the output road is `q ↦ Rw (Ψ q)` for an encoding `Ψ`, `blockEncoding`). Fix a block tube radius
`Lb`, the tubes
`tube m` of the blocks (the tube of radius `Lb` about the nominal range `[m b, (m + 1) b + a₁]` of
the block `m`, in old scaled units), a reference world `y₀`, a family `conn a b` of lattice walks
from `a` to `b` with `conn a a` empty, and
default block walks `blk m` of positive length (the grid is connected; these only serve the null
event where a block walk is missing or has no admissible clock). For the world `x` the LOCALIZED
block walk of the block `m` is
`blockWalk π L φ m (mergeWorld (tube m) x y₀)` (exactly a function of the inputs in `tube m`), `T m`
is its selected end `selectedEnd π L φ m (mergeWorld (tube m) x y₀)`, `good m w` says that `w` has
positive length and that its clock
`walkClock g n (T m) (T (m+1)) w` is continuous, strictly increasing and runs from `T m` to `T
(m+1)`; the used block `W m` is the localized block walk if it exists and is good, else `blk m`,
with the clock `θ m` (the `walkClock`, resp. the
linear clock from `T m` to `T (m+1)` for a default block). Consecutive blocks are joined by the
connector `conn (W (m-1)).finish (W m).start` (empty when they match), traversed at the constant
nominal level `T m`. The rule visits the
vertices of the connector and then of `W m` at the occurrence labels `idx m + i + k`, with `idx 0 =
0`, `idx (m + 1) = idx m + len (connector) + len (W m)` and the normalization `k`, and its nominal
clock is the clock of the pieces divided by `D`
(scale `D n`). These conditions determine the rule uniquely (the normalization of a
`ParametrizedWalk` fixes `k`), so a piece quantified over every `Rw` satisfying them is not vacuous
(`blockRule_exists`). On the full-measure event where the
localized walks equal the unlocalized ones (`hy₀`, `blockWalk_reference`), all block walks exist
with a good clock (`blockWalk_tracking`) and consecutive walks join (`blockWalk_chain`), this is the
concatenation of the block walks of the paper (Part V, Section 9.5).
By construction the rule is exactly local (the default and the connectors are functions of the
neighboring localized blocks).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Every rule of the shared description has integrable period costs (Part V, Section 9.5). -/
theorem blockRule_periodCost
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ D : ℕ+,
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          letI := worldMeasurableSpace π.U BlockLabel
          ∀ (Lb : ℝ) (tube : ℤ → Set Plane)
              (_htube : ∀ m : ℤ, tube m = {z : Plane | ∃ τ ∈ Icc (((m * blockLength L : ℤ) : ℝ))
                  ((((m + 1) * blockLength L + blockShift L : ℤ) : ℝ)),
                  ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ Lb})
              (y₀ : World π.U BlockLabel)
              (conn : ∀ a b : ℤ × ℤ, grid.Walk a b) (_hconn : ∀ a : ℤ × ℤ, (conn a a).length = 0)
              (blk : ℤ → AnyWalk) (_hblk : ∀ m : ℤ, 1 ≤ (blk m).length)
              (Rw : World π.U BlockLabel → ParametrizedWalk)
              (_hRw : ∀ x : World π.U BlockLabel,
                ∃ (k : ℤ) (idx : ℤ → ℤ) (W : ℤ → AnyWalk) (T : ℤ → ℤ) (θ : ℤ → ℝ → ℝ) (good : ℤ →
                  AnyWalk → Prop),
                  idx 0 = 0 ∧
                  (∀ m : ℤ, T m = selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x
                    y₀)) ∧
                  (∀ (m : ℤ) (w : AnyWalk), good m w ↔
                    (1 ≤ w.length ∧
                      ContinuousOn (walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) (Icc (0 : ℝ)
                        (w.length : ℝ)) ∧
                      StrictMonoOn (walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) (Icc (0 : ℝ)
                        (w.length : ℝ)) ∧
                      walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w 0 = (T m : ℝ) ∧ walkClock g n (T m
                        : ℝ) (T (m + 1) : ℝ) w (w.length : ℝ) = (T (m + 1) : ℝ))) ∧
                  (∀ (m : ℤ) (w : AnyWalk),
                    blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) = some w →
                      good m w →
                      W m = w ∧ θ m = walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) ∧
                  (∀ m : ℤ, (¬ ∃ w : AnyWalk, blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld
                    (tube m) x y₀) = some w ∧ good m w) →
                    W m = blk m ∧ ∀ y : ℝ, θ m y =
                      (T m : ℝ) + ((T (m + 1) : ℝ) - (T m : ℝ)) * (y / ((blk m).length : ℝ))) ∧
                  (∀ m : ℤ, idx (m + 1) = idx m + ((conn (W (m - 1)).finish (W m).start).length :
                    ℤ) + ((W m).length : ℤ)) ∧
                  (∀ (m : ℤ) (i : ℕ), i ≤ (conn (W (m - 1)).finish (W m).start).length →
                    (Rw x).val.1 (idx m + (i : ℤ) + k) = (conn (W (m - 1)).finish (W
                      m).start).getVert i) ∧
                  (∀ (m : ℤ) (i : ℕ), i ≤ (W m).length →
                    (Rw x).val.1 (idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + (i :
                      ℤ) + k) = (W m).2.2.getVert i) ∧
                  (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((conn (W (m - 1)).finish (W m).start).length :
                    ℝ) →
                    (Rw x).val.2 (((idx m + k : ℤ) : ℝ) + y) = (T m : ℝ) / (D : ℝ)) ∧
                  (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((W m).length : ℝ) →
                    (Rw x).val.2 (((idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + k :
                      ℤ) : ℝ) + y) = θ m y / (D : ℝ)))
              (_hy₀ : ∀ m : ℤ, ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
                selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) =
                  selectedEnd π L ((a : ℝ) * rowSpacing g) m x ∧
                selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) (mergeWorld (tube m) x y₀) =
                  selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x ∧
                blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) = blockWalk π L
                  ((a : ℝ) * rowSpacing g) m x),
              ∀ i : ℤ, Integrable (fun x : World π.U BlockLabel => roadPeriodCost x.1 (Rw x) i)
                (worldLaw P π.U BlockLabel) := by
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hchain⟩ := blockWalk_chain P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₂, hL₂, hint⟩ := blockWalk_integrable P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₃, hδ₃, L₃, hL₃, hmeas⟩ := blockRule_measurable P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), max L₁ (max L₂ L₃),
    hL₁.trans (le_max_left _ _), ?_⟩
  intro L hL q_s hq hs D g hg hnear
  have hL₁' : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL₂' : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL₃' : L₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  obtain ⟨N₁, q₁, h1⟩ := hchain L hL₁' q_s hq hs g hg (hnear.mono (min_le_left _ _))
  obtain ⟨N₂, q₂, h2⟩ := hint L hL₂' q_s hq hs g hg
    (hnear.mono ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨N₃, q₃, h3⟩ := hmeas L hL₃' q_s hq hs D g hg
    (hnear.mono ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨max N₁ (max N₂ N₃), q₁ * q₂ * q₃, ?_⟩
  intro n hn hd π a ha
  have hd' : (q₁ : ℕ) * (q₂ : ℕ) * (q₃ : ℕ) ∣ (n : ℕ) := hd
  have hd₁ : (q₁ : ℕ) ∣ (n : ℕ) := ((dvd_mul_right (q₁ : ℕ) (q₂ : ℕ)).mul_right (q₃ : ℕ)).trans hd'
  have hd₂ : (q₂ : ℕ) ∣ (n : ℕ) := ((dvd_mul_left (q₂ : ℕ) (q₁ : ℕ)).mul_right (q₃ : ℕ)).trans hd'
  have hd₃ : (q₃ : ℕ) ∣ (n : ℕ) := (dvd_mul_left (q₃ : ℕ) ((q₁ : ℕ) * (q₂ : ℕ))).trans hd'
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₃ : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have e1 := h1 n hn₁ hd₁ π a ha
  have e2 := h2 n hn₂ hd₂ π a ha
  have e3 := h3 n hn₃ hd₃ π a ha
  let := worldMeasurableSpace π.U BlockLabel
  intro Lb tube htube y₀ conn hconn blk hblk Rw hRw hy₀ i
  have hL0 : 0 < L := by omega
  have hs' : (g.s : ℝ) < 1 / 10 := by rw [hg]; exact hs
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hmp := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary
  have htr : ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      BlockWalkIntegrableAux.CopyTracks π (longRoad g n) (completionWorld π L .primary x) :=
    hmp.quasiMeasurePreserving.ae (copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π
      (longRoad g n))
  have hgood := BlockRulePeriodCostAux.ae_good_join π L hL0 ((a : ℝ) * rowSpacing g) hs'
    (e1.mono fun x hx => hx.1) htr
  exact BlockRulePeriodCostAux.integrable_period π L hL0 ((a : ℝ) * rowSpacing g) D hgood e2
    Lb tube y₀ conn hconn blk Rw hRw hy₀ (e3 Lb tube htube y₀ conn hconn blk hblk Rw hRw) i

end AhlbergHoffman.Strict.Improvement
