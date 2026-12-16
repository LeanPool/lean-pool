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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAuxMain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLocality
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAuxBasic

/-!
# Locality of the column cost `Z_i` (Part V, Section 9.2)

Source: Part V, Section 9.2 ("Fix an integer `L ≥ 10` large enough for the following longitudinal
input bounds, measured in `ξ₁ = u/d`. The cost `Z_i`, the minimizing crossing and its two endpoint
labels read only inputs with `|ξ₁ - i| ≤ L`.
The path, traveled weights and own gauges of `G` within two nominal units of `i` use inputs in this
same window. Include the inspection at a transverse intersection within one nominal unit of `i`.
Such an `L` follows from the road locality radius,
the fixed conditioning squares in Part V, (4.2), interpolation and the crossing band. It can be
fixed throughout the initial direction neighborhoods, before `s` and the cutoffs. A gauge's
deterministic mean requires no random input."),
Part V, Section 9.2 (the sums `K_{h₀}`). For `L ≥ L₀` (`L₀` before `q_s`, uniform in `s`), `n` large
and divisible, a phase `a σ`, a column `i` and `I = {z | |ξ₁(z/n) - i| ≤ L}` (the vertical strip
about the column, all `ξ₂`): for almost every
`x` and almost every `y` of the master world, `Z_i (mergeWorld I x y) = Z_i x`, i.e. `Z_i =
crossingCost π L φ i` depends only on the inputs located in `I` (the physical weights, the fresh
weights `(primary, none)` and the private copies and arrays
of the labels `(primary, some ℓ)` at their locations; `Z_i` reads no input of a completion `offer m
c`).
Read-set (Core objects): the prepared walls `W_i, W_{i+1}` and `G` in the primary completion and
their records near the column (`AdmissibleRoad.locality`, radius `10` about nominal windows of
bounded length, `copyWindow_local`); the nodes `c_i, c_{i+1}`
(`crossingVertex`, `primaryNode_spec`: first matching occurrences within `6r` of the crossing
parameters, determined by the records); the links `X_{i,k}` of the two rows (`link_locality`: the
band `|y - kσ| ≤ s/50`, abscissa `[i - s/(20d), i + 1 + s/(20d)]`, wall records and gauges);
the minimizing crossings (finitely many simple words in the band, `crossingMinimizer_spec`, whose
costs are `linkCost`); the gauges at the occurrences of the nodes and at the row centers
(`markedGauge`: the centered product integral over the window `U_x` of radius `40`, `gaugeLocal`,
`windowQuantities_local`), the slopes and the forward excess of `G`
between the nodes (`copyWindow_local`); each of these is within `O(1)` of the column in `(A,B)`
units, `L₀` being chosen larger than the sum of the radii (`L ≥ 40 + 10 + 21 + 3 + padding`,
independent of `s` because the radii are in `(A,B)` units and the band widths are `O(s) ≤ O(1)`).
The a.s. clause: the records and the strips are local only almost surely (tracking holds almost
surely).
Uniform over the initial direction neighborhoods (Part V, Section 9.2). Consumers: `endTail`
(`K_{h₀}` is a function of the windows `|ξ₁ - i| ≤ L`, `|i - h₀| ≤ R`), `offerIndependence`,
`blockWalk_local` pieces (`primaryBlockWalk_local`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The column cost `Z_i` depends only on the inputs located in the strip `|ξ₁ - i| ≤ L` (Part V,
Section 9.2).
-/
theorem crossingCost_local
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          ∀ (i : ℤ) (I : Set Plane), I = {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - (i : ℝ)| ≤
            (L : ℝ)} →
            letI := worldMeasurableSpace π.U BlockLabel
            ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
              crossingCost π L ((a : ℝ) * rowSpacing g) i (mergeWorld I x y) = crossingCost π L ((a
                : ℝ) * rowSpacing g) i x := by
  obtain ⟨δ₀, hδ₀, R₀, hR₀, hlink⟩ := link_locality P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ₀, hδ₀, 41 + ⌈2 * R₀⌉₊, by omega, ?_⟩
  intro L hL q_s hq1 _ g hg hnear
  have hq0 : q_s ≠ 0 := by
    rintro rfl
    simp at hq1
  obtain ⟨N₁, q₁, h₁⟩ := hlink q_s hq1 g hg hnear
  obtain ⟨q₂, hq₂⟩ := PrimaryNodeSpecAux.exists_scale g hq0 hg
  refine ⟨max N₁ ⟨⌈latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩, q₁ * q₂, ?_⟩
  intro n hn hqn π a ha i I hI
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : (⌈latticeConstant g⌉₊ + 1 : ℕ) ≤ (n : ℕ) := (le_max_right _ _).trans hn
  have hlat : latticeConstant g ≤ (n : ℝ) := by
    have h1 : ((⌈latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have h2 := Nat.le_ceil (latticeConstant g)
    push_cast at h1
    linarith
  have hqn' : (q₁ : ℕ) * (q₂ : ℕ) ∣ (n : ℕ) := by simpa [PNat.mul_coe] using hqn
  have hqn1 : (q₁ : ℕ) ∣ (n : ℕ) := (dvd_mul_right _ _).trans hqn'
  have hqn2 : (q₂ : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hqn'
  have hσ : rowSpacing g = 1 / (q_s : ℝ) := PrimaryNodeSpecAux.rowSpacing_eq hq0 hg
  have hqpos : (0 : ℝ) < q_s := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hφ0 : 0 ≤ (a : ℝ) * rowSpacing g := by rw [hσ]; positivity
  have hφ1 : (a : ℝ) * rowSpacing g < 1 := by
    rw [hσ, mul_one_div, div_lt_one hqpos]
    exact_mod_cast ha
  have hL41 : 41 ≤ L := by omega
  have hLR : 1 + 2 * R₀ ≤ (L : ℝ) := by
    have h1 : (2 * R₀) ≤ (⌈2 * R₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (41 + ⌈2 * R₀⌉₊ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hgrid := CrossingCostLocalAux.gCost_ae_ae F hPF π ((a : ℝ) * rowSpacing g) i L R₀ hlat
    (hq₂ n hqn2 i a) (hq₂ n hqn2 (i + 1) a) hφ0 hφ1 hL41 hLR
    (fun c => copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c)
    (fun k => h₁ n hn1 hqn1 π a ha i k)
    (fun k => link_measurable P F hPF p hp hMoment hAtom μ hμ f g n π _ i k)
  subst hI
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hmp := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary
  have h2 := CrossingCostLocalAux.ae_ae_comp hmp.quasiMeasurePreserving
    (Φ := fun w v => CrossingCostLocalAux.gCost π ((a : ℝ) * rowSpacing g) i
      (mergeWorld {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - (i : ℝ)| ≤ (L : ℝ)} w v) =
        CrossingCostLocalAux.gCost π ((a : ℝ) * rowSpacing g) i w) hgrid
  filter_upwards [h2] with x hx
  filter_upwards [hx] with y hy
  rw [CrossingCostLocalAux.crossingCost_eq_gCost, CrossingCostLocalAux.crossingCost_eq_gCost,
    CrossingCostLocalAux.completionWorld_mergeWorld]
  exact hy

end AhlbergHoffman.Strict.Improvement
