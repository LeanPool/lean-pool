/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleExistsAux

/-!
# The output rule exists

Source: Part V, Section 9.5 ("Adjacent parametrizations join at a shared vertex occurrence. Compact
parameter intervals meet finitely many finite walks."). Piece of `blockRoadA`; deterministic, no
measurability, no law.
For every scale `n`, pair `π`, `L > 0`, phase `a`, `D`, and all the data of the description (radius,
tubes, reference world, connectors, default blocks) there is a function `Rw` from the master world
to `ParametrizedWalk` satisfying the
shared description below.
Proof: for each `x` the pieces `P_m = conn (W (m-1)).finish (W m).start ++ W m` (walks from `(W
(m-1)).finish` to `(W m).finish`, of length at least `1`) and their clocks (constant `T m / D` on
the connector, then `θ m / D`, continuous, nondecreasing,
from `T m / D` to `T (m+1) / D` with `T (m+1) - T m ≥ b - a₁ = 12 L > 0` because `selectedEnd` is `m
b` or `m b + a₁`, `selectedEnd_mem`; `W m` is good or the default with the linear clock) satisfy the
hypotheses of `concatenatedWalk_exists`: continuity, monotonicity, joining, positive increase and
the limits `T m → ±∞`; choose the resulting walk for each `x`.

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

/-- The output rule of the shared description exists (Part V, Section 9.5). -/
theorem blockRule_exists
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) (L : ℕ) (hL : 0 < L) (a :
      ℕ) (D : ℕ+) :
    ∀ (Lb : ℝ) (tube : ℤ → Set Plane)
      (_htube : ∀ m : ℤ, tube m = {z : Plane | ∃ τ ∈ Icc (((m * blockLength L : ℤ) : ℝ))
          ((((m + 1) * blockLength L + blockShift L : ℤ) : ℝ)),
          ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ Lb})
      (y₀ : World π.U BlockLabel)
      (conn : ∀ a b : ℤ × ℤ, grid.Walk a b) (_hconn : ∀ a : ℤ × ℤ, (conn a a).length = 0)
      (blk : ℤ → AnyWalk) (_hblk : ∀ m : ℤ, 1 ≤ (blk m).length),
      ∃ Rw : World π.U BlockLabel → ParametrizedWalk,
        ∀ x : World π.U BlockLabel,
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
                      ℤ) : ℝ) + y) = θ m y / (D : ℝ)) := by
  classical
  have _ := hPF
  have _ := hp
  have _ := hMoment
  have _ := hAtom
  have _ := hμ
  intros Lb tube htube y₀ conn hconn blk hblk
  have _ := htube
  have _ := hconn
  have hblk_pos := hblk
  let description (x : World π.U BlockLabel) (R : ParametrizedWalk) : Prop :=
    ∃ (k : ℤ) (idx : ℤ → ℤ) (W : ℤ → AnyWalk) (T : ℤ → ℤ) (θ : ℤ → ℝ → ℝ) (good : ℤ → AnyWalk →
      Prop),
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
                    R.val.1 (idx m + (i : ℤ) + k) = (conn (W (m - 1)).finish (W m).start).getVert i)
                        ∧
                  (∀ (m : ℤ) (i : ℕ), i ≤ (W m).length →
                    R.val.1 (idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + (i : ℤ) +
                      k) = (W m).2.2.getVert i) ∧
                  (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((conn (W (m - 1)).finish (W m).start).length :
                    ℝ) →
                    R.val.2 (((idx m + k : ℤ) : ℝ) + y) = (T m : ℝ) / (D : ℝ)) ∧
                  (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((W m).length : ℝ) →
                    R.val.2 (((idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + k : ℤ) :
                      ℝ) + y) = θ m y / (D : ℝ))
  change ∃ Rw : World π.U BlockLabel → ParametrizedWalk, ∀ x, description x (Rw x)
  apply Classical.axiomOfChoice
  intro x
  dsimp only [description]
  let T : ℤ → ℤ := fun m => selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀)
  let good : ℤ → AnyWalk → Prop := fun m w =>
    1 ≤ w.length ∧
      ContinuousOn (walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) (Icc (0 : ℝ) (w.length : ℝ)) ∧
      StrictMonoOn (walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) (Icc (0 : ℝ) (w.length : ℝ)) ∧
      walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w 0 = (T m : ℝ) ∧
      walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w (w.length : ℝ) = (T (m + 1) : ℝ)
  let B m := blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀)
  let E m := ∃ w : AnyWalk, B m = some w ∧ good m w
  let W m := if h : E m then h.choose else blk m
  let θ m := if h : E m then walkClock g n (T m : ℝ) (T (m + 1) : ℝ) h.choose
    else fun y : ℝ => (T m : ℝ) + ((T (m + 1) : ℝ) - (T m : ℝ)) * (y / ((blk m).length : ℝ))
  have hchosen m w (hw : B m = some w) (hg : good m w) :
      W m = w ∧ θ m = walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w := by
    have he : E m := ⟨w, hw, hg⟩
    have hw' : he.choose = w := Option.some.inj (he.choose_spec.1.symm.trans hw)
    simp only [W, θ, dite_eq_left he, hw']
    exact ⟨True.intro, True.intro⟩
  have hdefault m (he : ¬ E m) : W m = blk m ∧ ∀ y : ℝ, θ m y =
      (T m : ℝ) + ((T (m + 1) : ℝ) - (T m : ℝ)) * (y / ((blk m).length : ℝ)) := by
    simp only [W, θ, dite_eq_right he, and_self, implies_true]
  have hbounds m : m * blockLength L ≤ T m ∧ T m ≤ m * blockLength L + blockShift L := by
    have hs := selectedEnd_mem π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀)
    change T m = _ ∨ T m = _ at hs
    have : 0 ≤ blockShift L := by unfold blockShift; positivity
    omega
  have hinc m : T m < T (m + 1) := by
    have h1 := (hbounds m).2
    have h2 := (hbounds (m + 1)).1
    have hL' : (0 : ℤ) < L := by exact_mod_cast hL
    dsimp [blockLength, blockShift] at h1 h2
    nlinarith only [h1, h2, hL']
  have hprops m : 1 ≤ (W m).length ∧
      ContinuousOn (θ m) (Icc (0 : ℝ) ((W m).length : ℝ)) ∧
      MonotoneOn (θ m) (Icc (0 : ℝ) ((W m).length : ℝ)) ∧
      θ m 0 = (T m : ℝ) ∧ θ m ((W m).length : ℝ) = (T (m + 1) : ℝ) := by
    by_cases he : E m
    · have hg := he.choose_spec.2
      change good m he.choose at hg
      rcases hg with ⟨hl, hc, hm, hz, ht⟩
      simp only [W, θ, dite_eq_left he]
      exact ⟨hl, hc, hm.monotoneOn, hz, ht⟩
    · have hb : (0 : ℝ) < (blk m).length := by exact_mod_cast hblk_pos m
      have hi : (T m : ℝ) < (T (m + 1) : ℝ) := by exact_mod_cast hinc m
      simp only [W, θ, dite_eq_right he]
      refine ⟨hblk_pos m, ?_, ?_, ?_, ?_⟩
      · exact (continuous_const.add (continuous_const.mul (continuous_id.div_const _))).continuousOn
      · intro u _ v _ huv
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right huv hb.le) (sub_nonneg.mpr hi.le))
      · simp only [zero_div, mul_zero, add_zero]
      · rw [div_self (ne_of_gt hb), mul_one, add_sub_cancel]
  have hD : (0 : ℝ) < D := by exact_mod_cast D.pos
  have hb : (0 : ℝ) < (blockLength L : ℝ) := by
    have : (0 : ℤ) < blockLength L := by unfold blockLength; positivity
    exact_mod_cast this
  have htop : Tendsto (fun m : ℤ => (T m : ℝ) / (D : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun m => div_le_div_of_nonneg_right ?_ hD.le)
      ((tendsto_intCast_atTop_atTop (R := ℝ)).atTop_mul_const hb |>.atTop_div_const hD)
    exact_mod_cast (hbounds m).1
  have hbot : Tendsto (fun m : ℤ => (T m : ℝ) / (D : ℝ)) atBot atBot := by
    apply tendsto_atBot_mono (fun m => div_le_div_of_nonneg_right ?_ hD.le)
      ((tendsto_atBot_add_const_right atBot (blockShift L : ℝ)
        ((tendsto_intCast_atBot_iff.2 tendsto_id : Tendsto (fun m : ℤ => (m : ℝ)) atBot
          atBot).atBot_mul_const hb)).atBot_div_const hD)
    exact_mod_cast (hbounds m).2
  obtain ⟨p₀, k, idx, hi0, hi, hvC, hvW, htC, htW⟩ :=
    BlockRuleExistsAux.concatenate W T θ conn D (fun m => (hprops m).1)
      (fun m => (hprops m).2.1) (fun m => (hprops m).2.2.1)
      (fun m => (hprops m).2.2.2.1) (fun m => (hprops m).2.2.2.2) hinc htop hbot
  exact ⟨p₀, k, idx, W, T, θ, good, hi0, fun _ => rfl, fun _ _ => Iff.rfl,
    hchosen, hdefault, hi, hvC, hvW, htC, htW⟩

end AhlbergHoffman.Strict.Improvement
