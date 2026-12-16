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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessLocalAux

/-!
# Locality of the selected wall and of the cut excess

Source: Part V, (7.5) and Section 7.3. "On each face take a wall minimizing (7.5), using the
smallest index at a
tie, and let `E_b` be the largest of the four minima. It uses inputs within `4K + r_obs + H_m + r₀ +
12` of `b`." (Part V, Section 7.3),
with the cut control `V_{b,W}` a function of the wall bounds `U_{z,W}`, `|z - b|_∞ ≤ 4K`
(conditional means over the
observation regions `𝓕_z`, Part V, (7.3) and (7.5)), of the gauge `ψ_W` and of the signed raw travel
`R_W` on the occurrence window of
the candidate wall at height `≤ H_m + 6` from `b` (the `m` candidates lie at transverse distance `≤
4m < H_m` from `b`,
Part V, Section 7.3), the gauge reading only the window `U_x = x + [-40,40]²` about its cut and the
road records only inputs within
the tube of radius ten (Part V, (4.2) and Definition 3.2; both are `≤ r₀` by the choice of `r₀`,
Part V, Section 7).
Locality as invariance under `mergeWorld`: `Box = observationRegion g n (4K + r_obs + H + r₀ + 12)
b` is the union of the cells
with lower corners within `4K + r_obs + H + r₀ + 12` of `b`. The worlds `x` and `mergeWorld Box x y`
agree on every input located
in `Box`, so the cut control of every candidate wall, the selected index and wall, and the cut
excess take the same value in
both, for almost every `x` and `y` (almost surely, because the physical weights paid by a road
occurrence are
inputs of the strip only almost surely: tracking, `prepare_tracking`). The conclusion is for all
candidate indices `1 ≤ j ≤ m`, so the
selected wall (smallest index at a tie) is covered.
Proof outline (≈ 300 lines): the conditional means `wallBound` over `observationRegion z ⊆ Box` and
the centered conditional mean
of the marked gauge over `gaugeWindow ⊆ Box` depend on the world only through the inputs located in
their region (algebra of
`mergeWorld`, `markedGauge_independent_of_length`: the gauge does not depend on the forward length);
the road record on the occurrence window, its cuts and
the forward excess between occurrences are functions of tube inputs (`AdmissibleRoad.locality`,
`prepare_tracking` for
the physical weights); the suprema over the window are over the same set of values in both worlds
(the integer labelling
of the occurrences is normalized far away, but every quantity is invariant under relabelling).
Uniform over the initial direction neighborhoods (Part V, Section 7): `δ₀` and `r₀₀` precede the
geometry; the locality radius is
`4K + r_obs + H + r₀ + 12`, a function of the parameters fixed before the directions.
Used by `accessJ_iid`. Companion: `cutExcess_stationary` (translation covariance).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The cut controls, the selected walls and the cut excess at `b` depend only on the inputs located
within
`4K + r_obs + H + r₀ + 12` of `b` (Part V, Section 7.3). Uniform over the initial direction
  neighborhoods (Part V, Section 7). -/
theorem cutExcess_local
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ ap : AccessParams, 4 < ap.m → ap.H
    = 4 * (ap.m + 2) →
      20 * (ap.H + r₀ + 10) < ap.K → ap.rObs = 4 * ap.K + 2 * r₀ + 10 → Even ap.S →
      100 * (ap.rObs + r₀) < ap.S →
      ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ b : ℤ × ℤ,
        letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
        ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
          (∀ face : Face, ∀ j ∈ candidateIndices ap.m,
            candidateControl π ap b face
                (mergeWorld (observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b) x y) j =
              candidateControl π ap b face x j) ∧
          (∀ face : Face,
            selectedWall π ap b face
                (mergeWorld (observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b) x y) =
              selectedWall π ap b face x) ∧
          cutExcess π ap b
              (mergeWorld (observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b) x y) =
            cutExcess π ap b x := by
  refine ⟨1, by norm_num, fun _s => ⟨1, fun r₀ _hr₀ ap hm hH hK _hrObs _hEven _hS g _hgs _hNear =>
  ?_⟩⟩
  refine ⟨1, ⟨⌈2 * latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩, fun n _hdiv hn π b => ?_⟩
  have hn' : 2 * latticeConstant g ≤ (n : ℝ) := by
    have h1 : ((⌈2 * latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 := Nat.le_ceil (2 * latticeConstant g)
    push_cast at h1
    linarith
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have htrack := fun ℓ : Bool × ℤ =>
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 ℓ)
  have hall := (ae_all_iff.mpr htrack)
  filter_upwards [hall] with x hx
  exact Filter.Eventually.of_forall fun y => by
    have hc : ∀ face : Face, ∀ j ∈ candidateIndices ap.m,
        candidateControl π ap b face
          (mergeWorld (observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b) x y) j =
          candidateControl π ap b face x j := by
      intro face j hj
      have hj' : j ≤ ap.m := by
        have := (Finset.mem_Icc.mp hj).2
        change j ≤ max ap.m 1 at this
        omega
      exact CutExcessLocalAux.candidate_eq hn' π ap r₀ hH hK b face j hj' x y (hx _)
    exact ⟨hc, CutExcessLocalAux.selection_eq π ap b x _ hc⟩

end AhlbergHoffman.Strict.Improvement
