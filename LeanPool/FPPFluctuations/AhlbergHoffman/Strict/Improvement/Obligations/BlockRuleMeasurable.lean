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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleMeasurableAux

/-!
# The output rule is measurable

Source: Part V, Definition 3.2 (the field `measurable_rule` of an admissible road), Part V, Section
3.2 (the Borel coding of parametrized walks), Part V, Section 4.3. Piece of `blockRoadA`. For `L ≥
L₀`, every `D`, `n` large and divisible, every pair, phase `a σ` and EVERY rule `Rw`
satisfying the shared description: `x ↦ (Rw x).1` (vertex sequence and nominal clock) is a
measurable map on the master world.
Proof: the localized block walk `blockWalk m (mergeWorld (tube m) x y₀)` and the selected ends are
measurable in `x` (`x ↦ mergeWorld (tube m) x y₀` is measurable, `blockWalk_measurable`, discrete
targets); the data `good`, `W`, `θ`, the connectors,
`idx`, `T` are functions of countably valued measurable maps; by `measurable_pi_iff` the vertex at
one label is read from finitely many blocks (each block has length at least `1`), and the clock map
is determined, piece by piece, by the formula of the
description; measurability into `C(ℝ, ℝ)` with the Borel `σ`-algebra: a map is measurable iff its
evaluations at rational points are (continuity), each of which is a function of finitely many of the
above.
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

/-- Every rule of the shared description is measurable (Part V, Sections 3.2 and 4.3). -/
theorem blockRule_measurable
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
                      ℤ) : ℝ) + y) = θ m y / (D : ℝ))),
              Measurable (fun x : World π.U BlockLabel => (Rw x).val) := by
  obtain ⟨δ₀, hδ₀, L₀, hL₀, hbw⟩ := blockWalk_measurable P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ₀, hδ₀, L₀, hL₀, fun L hL q_s h1 h2 D g hg hnear => ?_⟩
  obtain ⟨N, q, hNq⟩ := hbw L hL q_s h1 h2 g hg hnear
  refine ⟨N, q, fun n hn hq π a ha => ?_⟩
  have hm := hNq n hn hq π a ha
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ : MeasurableSpace (Option AnyWalk) := ⊤
  intro Lb tube _htube y₀ conn _hconn blk hblk Rw hRw
  have hm' : ∀ m : ℤ, Measurable (selectedEnd π L ((a : ℝ) * rowSpacing g) m) ∧
      Measurable (blockWalk π L ((a : ℝ) * rowSpacing g) m) := hm
  have hmg : ∀ m : ℤ, Measurable (fun x : World π.U BlockLabel => mergeWorld (tube m) x y₀) :=
    fun m =>
    (copyMeasurable_merge π.U (tube m)).comp (measurable_id.prodMk measurable_const)
  exact BlockRuleMeasurableAux.measurable_rule_of_data (D : ℝ) conn blk hblk
    (fun t u w => 1 ≤ w.length ∧
      ContinuousOn (walkClock g n (t : ℝ) (u : ℝ) w) (Icc (0 : ℝ) (w.length : ℝ)) ∧
      StrictMonoOn (walkClock g n (t : ℝ) (u : ℝ) w) (Icc (0 : ℝ) (w.length : ℝ)) ∧
      walkClock g n (t : ℝ) (u : ℝ) w 0 = (t : ℝ) ∧ walkClock g n (t : ℝ) (u : ℝ) w (w.length : ℝ)
        = (u : ℝ))
    (fun _ _ _ h => h.1) (fun t u w => walkClock g n (t : ℝ) (u : ℝ) w)
    (fun m x => selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀))
    (fun m => (hm' m).1.comp (hmg m))
    (fun m x => blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀))
    (fun m => (hm' m).2.comp (hmg m)) Rw hRw

end AhlbergHoffman.Strict.Improvement
