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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleTrackingAux

/-!
# The output rule tracks the nominal line within `s/1000`

Source: Part V, Section 9.5 ("Physical position is `ξ₁ A + ξ₂ B`, so tracking error is at most `C_tr
s` in the prescribed norm") and Part V, Section 9.5 ("Divide spatial and nominal coordinates by `D`
to obtain the required tracking radius `s/1000`"). Piece of `blockRoadA`: the field `tracking` of an
admissible road. For `L ≥ L₀` there are `C_tr, s₁` (after `L`, before `q_s`) such that for `s < s₁`,
every `D` with `C_tr/D ≤ 1/1000`, `n` large and divisible, every pair, phase `a σ`, EVERY rule `Rw`
of the shared
description with a reference world `y₀` that is good (`hy₀`, `blockWalk_reference`): almost surely
in `x`, at every occurrence coordinate `u`, `‖frame((1/(D n)) walkPoint (Rw x) u - (Rw x).1.2 u ·
A)‖ ≤ s/1000` (the radius `r` of `AdmissibleRoad`).
Proof: by `hy₀`, `blockWalk_tracking` and `blockWalk_chain`, almost surely every localized block
walk exists, is good (clock continuous, strictly increasing, from `T m` to `T (m+1)`) and
consecutive walks join, so connectors are empty and the rule is
the concatenation of the block walks; at an occurrence coordinate in the piece `m` the scaled
position and nominal level are `1/D` times the old ones, and `blockWalk_tracking` bounds the old
error by `C_tr s ≤ D s/1000`. Constants `C_tr`, `s₁` are those of `blockWalk_tracking`.
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.5).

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

/-- Every rule of the shared description tracks the nominal line within `s/1000` (Part V, Section
9.5).
-/
theorem blockRule_tracking
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ C_tr s₁ : ℝ, 0 ≤ C_tr ∧ 0 < s₁ ∧
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < s₁ →
      ∀ D : ℕ+, C_tr / (D : ℝ) ≤ 1 / 1000 →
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
              ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ u : ℝ,
                ‖g.frame ((1 / ((D * n : ℕ+) : ℝ)) • walkPoint (Rw x) u -
                    (Rw x).val.2 u • directionA
                  g)‖ ≤
                  (g.s : ℝ) / 1000 := by
  obtain ⟨δt, hδt, Lt, hLt, htr⟩ := blockWalk_tracking P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δc, hδc, Lc, hLc, hch⟩ := blockWalk_chain P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δt δc, lt_min hδt hδc, max Lt Lc, hLt.trans (le_max_left _ _), ?_⟩
  intro L hL
  obtain ⟨C, s₁, hC, hs₁, htr'⟩ := htr L ((le_max_left _ _).trans hL)
  refine ⟨C, min s₁ (1 / 10), hC, lt_min hs₁ (by norm_num), ?_⟩
  intro q_s hq hs D hD g hgs hnear
  have hs₁' : 8000 / (q_s : ℝ) < s₁ := hs.trans_le (min_le_left _ _)
  have hs10 : 8000 / (q_s : ℝ) < 1 / 10 := hs.trans_le (min_le_right _ _)
  obtain ⟨Nt, qt, ht⟩ := htr' q_s hq hs₁' g hgs (hnear.mono (min_le_left _ _))
  obtain ⟨Nc, qc, hc⟩ := hch L ((le_max_right _ _).trans hL) q_s hq hs10 g hgs
    (hnear.mono (min_le_right _ _))
  obtain ⟨Nn, qn, hn⟩ := primaryNode_spec P F hPF p hp hMoment hAtom μ hμ f g q_s hq hgs
  refine ⟨max Nt (max Nc Nn), qt * (qc * qn), ?_⟩
  intro n hnN hqn π a ha
  have hnt : Nt ≤ n := (le_max_left _ _).trans hnN
  have hnc : Nc ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hnN
  have hnn : Nn ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hnN
  have hqn' : (qt : ℕ) * ((qc : ℕ) * (qn : ℕ)) ∣ (n : ℕ) := hqn
  have hqt : (qt : ℕ) ∣ (n : ℕ) := dvd_of_mul_right_dvd hqn'
  have hqcn : (qc : ℕ) * (qn : ℕ) ∣ (n : ℕ) := dvd_of_mul_left_dvd hqn'
  have hqc : (qc : ℕ) ∣ (n : ℕ) := dvd_of_mul_right_dvd hqcn
  have hqnn : (qn : ℕ) ∣ (n : ℕ) := dvd_of_mul_left_dvd hqcn
  let := worldMeasurableSpace π.U BlockLabel
  intro Lb tube htube y₀ conn hconn blk hblk Rw hRw hy₀
  filter_upwards [ht n hnt hqt π a ha, hc n hnc hqc π a ha, hn n hnn hqnn π L a ha,
    ae_all_iff.2 hy₀] with x hxt hxc hxn hxy
  intro u
  obtain ⟨k, idx, W, T, θ, good, -, hT, hgood, hWgood, -, hidx, -, hvW, -, hcW⟩ := hRw x
  have hTx : ∀ m : ℤ, (T m : ℝ) = (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ) := fun m => by
    rw [hT m, (hxy m).1]
  have hex : ∀ m : ℤ, ∃ w : AnyWalk, 1 ≤ w.length ∧ W m = w ∧
      θ m = walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ)
        (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) w ∧
      (∀ y ∈ Icc (0 : ℝ) (w.length : ℝ),
        ‖g.frame ((1 / (n : ℝ)) • w.pos y - θ m y • directionA g)‖ ≤ C * (g.s : ℝ)) ∧
      (∀ gm wm : ℤ, primaryNode π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) * rowSpacing
        g) m x) x =
          some (gm, wm) →
        w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm) ∧
      (∀ gm wm : ℤ, primaryNode π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) * rowSpacing
        g) (m + 1) x) x =
          some (gm, wm) →
        w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm) := by
    intro m
    obtain ⟨w, hw, hwlen, hst, hfin⟩ := hxc.1 m
    obtain ⟨hcont, hmono, h0, h1, htrk⟩ := hxt m w hw
    have hgw : good m w := by
      refine (hgood m w).2 ⟨hwlen, ?_, ?_, ?_, ?_⟩
      · rw [hTx m, hTx (m + 1)]; exact hcont
      · rw [hTx m, hTx (m + 1)]; exact hmono
      · rw [hTx m, hTx (m + 1)]; exact h0
      · rw [hTx m, hTx (m + 1)]; exact h1
    obtain ⟨hWm, hθm⟩ := hWgood m w ((hxy m).2.2.trans hw) hgw
    rw [hTx m, hTx (m + 1)] at hθm
    exact ⟨w, hwlen, hWm, hθm, fun y hy => by rw [hθm]; exact htrk y hy, hst, hfin⟩
  choose w hwlen hWw hθw htrk hstart hfinish using hex
  have hjoin : ∀ m : ℤ, (W (m - 1)).finish = (W m).start := by
    intro m
    obtain ⟨gj, wj, -, -, hnode, -⟩ := hxn.1 (selectedEnd π L ((a : ℝ) * rowSpacing g) m x)
    rw [hWw (m - 1), hWw m, hfinish (m - 1) gj wj (by rwa [sub_add_cancel]), hstart m gj wj hnode]
  have hclen : ∀ m : ℤ, (conn (W (m - 1)).finish (W m).start).length = 0 := by
    intro m
    have : ∀ a b : ℤ × ℤ, a = b → (conn a b).length = 0 := by
      rintro a b rfl
      exact hconn a
    exact this _ _ (hjoin m)
  have hlen : ∀ m : ℤ, 1 ≤ (W m).length := fun m => by rw [hWw m]; exact hwlen m
  have hidx' : ∀ m : ℤ, idx (m + 1) = idx m + ((W m).length : ℤ) := fun m => by
    rw [hidx m, hclen m]; simp
  have hvert : ∀ (m : ℤ) (i : ℕ), i ≤ (W m).length →
      (Rw x).val.1 (idx m + (i : ℤ) + k) = (W m).2.2.getVert i := fun m i hi => by
    have h := hvW m i hi
    rwa [hclen m, Nat.cast_zero, add_zero] at h
  have hclock : ∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((W m).length : ℝ) →
      (Rw x).val.2 (((idx m + k : ℤ) : ℝ) + y) = θ m y / (D : ℝ) := fun m y h0 h1 => by
    have h := hcW m y h0 h1
    rwa [hclen m, Nat.cast_zero, add_zero] at h
  have htrack : ∀ (m : ℤ), ∀ y ∈ Icc (0 : ℝ) ((W m).length : ℝ),
      ‖g.frame ((1 / (n : ℝ)) • (W m).pos y - θ m y • directionA g)‖ ≤ C * (g.s : ℝ) := fun m => by
    rw [hWw m]; exact htrk m
  refine (BlockRuleTrackingAux.tracking_of_blocks g n D (Rw x) k idx W θ (C * (g.s : ℝ))
    hlen hidx' hvert hclock htrack u).trans ?_
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast D.pos
  have hs0 : 0 ≤ (g.s : ℝ) := by exact_mod_cast g.s_pos.le
  have hC' : C ≤ 1 / 1000 * (D : ℝ) := (div_le_iff₀ hDpos).1 hD
  rw [div_le_iff₀ hDpos]
  nlinarith [mul_le_mul_of_nonneg_right hC' hs0]

end AhlbergHoffman.Strict.Improvement
