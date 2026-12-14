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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkLocalAuxBlock

/-!
# Locality of the selected ends and primary chain

Source: Part V, Section 9.2 ("The cost `Z_i`, the minimizing crossing and its two endpoint labels
read only inputs with `|ξ₁ - i| ≤ L`. The path, traveled weights and own gauges of `G` within two
nominal units of `i`
use inputs in this same window. Include the inspection at a transverse intersection within one
nominal unit of `i`. Such an `L` follows from the road locality radius, the fixed conditioning
squares in
(4.2), interpolation and the crossing band"), Part V, Section 9.5 ("Hence one radius `L_b` about
that point covers all inputs read"). Part of `blockWalk_local`: the PRIMARY half.
For `L ≥ L₀` there is `L_b` (indexed by `b`, uniform before `s`) such that, for a phase `a σ`, `n`
large and divisible, every nominal window `[α, β']` meeting the possible range `[m b, (m+1) b + a₁]`
of the block `m`,
and `I` the tube `{z | ∃ τ ∈ [α, β'], ‖frame(z/n - τ A)‖ ≤ L_b}`: almost surely in `x` and in the
replacement `y`, the world `x' = mergeWorld I x y` has the same selection bits, selected ends `t_m,
t_{m+1}`, the same sum of the
primary costs `∑_{i ∈ [t_m, t_{m+1})} Z_i` and the same primary chain `primaryBlockWalk π L φ m` as
`x`.
Proof: `Z_i` reads only inputs with `|ξ₁ - i| ≤ L` (`L₀` large) and the primary band, so `K_{h₀}`
reads `|ξ₁ - h₀| ≤ 5 L`; the selected ends are functions of two such sums; the column walks are
determined by the nodes,
the minimizing crossing (`crossingMinimizer`, a function of the finitely many simple words in the
band) and the portions of `G` and the walls, all local (`AdmissibleRoad.locality`, `markedGauge` is
a product integral over its window).
The tube contains the nominal segment `[m b - 5 L, (m+1) b + a₁ + 5 L] A` thickened by the radius,
which is why `L_b` absorbs `2 b + a₁`.
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.5). Uses:
`crossingCost_local` (selection bits, selected ends and primary cost sum: `Z_i` is local to its
strip), `crossingMinimizer_spec`, `copyWindow_local` (copy records), `windowQuantities_local` (gauge
locality), `link_locality` (link locality, radius uniform in `s`), `link_measurable`
(measurability), `markedGauge_independent_of_length` and `markedGauge_translate`,
`prepare_tracking`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The selected ends, the primary cost sum and the primary chain read only the inputs in a tube of
radius `L_b` about the window (Part V, Sections 9.2 and 9.5).
-/
theorem primaryBlockWalk_local
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ L_b : ℝ, 0 ≤ L_b ∧
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          ∀ (α β' : ℝ) (m : ℤ), α ≤ β' → α ≤ (((m + 1) * blockLength L + blockShift L : ℤ) : ℝ) →
            ((m * blockLength L : ℤ) : ℝ) ≤ β' →
            ∀ I : Set Plane,
              I = {z : Plane | ∃ τ ∈ Icc α β', ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤
                L_b} →
              letI := worldMeasurableSpace π.U BlockLabel
              ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
                ∀ x' : World π.U BlockLabel, x' = mergeWorld I x y →
                  selectedBit π L ((a : ℝ) * rowSpacing g) m x' = selectedBit π L ((a : ℝ) *
                    rowSpacing g) m x ∧
                  selectedBit π L ((a : ℝ) * rowSpacing g) (m + 1) x' = selectedBit π L ((a : ℝ) *
                    rowSpacing g) (m + 1) x ∧
                  selectedEnd π L ((a : ℝ) * rowSpacing g) m x' = selectedEnd π L ((a : ℝ) *
                    rowSpacing g) m x ∧
                  selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x' = selectedEnd π L ((a : ℝ) *
                    rowSpacing g) (m + 1) x ∧
                  ∑ i ∈ Finset.Ico (selectedEnd π L ((a : ℝ) * rowSpacing g) m x) (selectedEnd π L
                    ((a : ℝ) * rowSpacing g) (m + 1) x),
                      crossingCost π L ((a : ℝ) * rowSpacing g) i x' =
                    ∑ i ∈ Finset.Ico (selectedEnd π L ((a : ℝ) * rowSpacing g) m x) (selectedEnd π
                      L ((a : ℝ) * rowSpacing g) (m + 1) x),
                      crossingCost π L ((a : ℝ) * rowSpacing g) i x ∧
                  primaryBlockWalk π L ((a : ℝ) * rowSpacing g) m x' = primaryBlockWalk π L ((a :
                    ℝ) * rowSpacing g) m x := by
  refine ⟨1, one_pos, 10, le_rfl, fun L _ => ⟨40 * (L : ℝ) + 130, by positivity, ?_⟩⟩
  intro q_s hq1 _ g hg _
  have hq0 : q_s ≠ 0 := by
    rintro rfl
    simp at hq1
  obtain ⟨q₂, hq₂⟩ := PrimaryNodeSpecAux.exists_scale g hq0 hg
  obtain ⟨N₀, hN₀⟩ := PrimaryBlockWalkLocalAux.exists_scale_bound g
  refine ⟨N₀, q₂, ?_⟩
  intro n hn hqn π a ha α β' m hαβ hα hβ I hI
  obtain ⟨hK, hr⟩ := hN₀ n hn
  have hσ : rowSpacing g = 1 / (q_s : ℝ) := PrimaryNodeSpecAux.rowSpacing_eq hq0 hg
  have hqpos : (0 : ℝ) < q_s := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hφ0 : 0 ≤ (a : ℝ) * rowSpacing g := by rw [hσ]; positivity
  have hφ1 : (a : ℝ) * rowSpacing g < 1 := by
    rw [hσ, mul_one_div, div_lt_one hqpos]
    exact_mod_cast ha
  have htrack : ∀ c : RoadCopy (Bool × ℤ),
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), LinkLocalityAux.Tracks π c x :=
    fun c => copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c
  have hcomp := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary
  have key := PrimaryBlockWalkLocalAux.block_ae F hPF π L ((a : ℝ) * rowSpacing g) m hK hr hφ0 hφ1
    (fun j i => hq₂ n hqn j a i) α β' hαβ hα hβ I hI htrack hcomp
  let := worldMeasurableSpace π.U BlockLabel
  filter_upwards [key] with x hx
  filter_upwards [hx] with y hy
  intro x' hx'
  subst hx'
  exact hy

end AhlbergHoffman.Strict.Improvement
