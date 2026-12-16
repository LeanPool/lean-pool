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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CenteredCondL1
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectPathwise
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorMeans
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SameRoadIncrementFarAux

/-!
# Centered projection of a same-road potential increment far from a region

Source: Part V, (4.5) ("The comparison costs a bounded number of expected period defects, so this
exterior trip gives
`‖𝓒_I(P(Y') - P(X'))‖₁ ≤ Cβ`"), with Part V, (3.7) (`E D(γ[i, i+1]) = E Q_n(γ[i, i+1])`) and Part V,
Section 3.2 (`D ≥ 0`, covering periods). For a copy
`c`, an integer `i`, `j` periods and a region `R` disjoint from the radius-`11` tube of its nominal
segment over `[i - 1, i + j + 1]`,
the potential increment `P(c at i + j) - P(c at i)` between the marked cuts has `‖𝓒_R(·)‖₁ ≤ 2 j β`.
Proof:
the increment is `Q(i, i + j) - D(i, i + j)` (the defect `D = occurrenceDefect`); `Q = copyForward π
c · i j` is local to the tube
(`copyWindow_local` with `lo = i`, `hi = i + j`), hence independent of `R` and `𝓒_R Q = 0`; `D ≥ 0`
almost surely
(`coveringDefect_pathwise`) with `E D ≤ j (β - 1)` (`coveringDefect_mean`); both parts are
integrable
(`anchorMeans`, and `D ≥ 0` with finite mean); apply `centeredCond_L1`. `n ≥ N(g)` as in
`copyWindow_local`.
Used by `exteriorProjection`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Far from the region, a same-road potential increment of `j` periods has centered projection of
size `2 j β` (Part V, (4.5) and Section 3.2).
-/
theorem sameRoad_increment_far
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type} (c : RoadCopy Λ) (i : ℤ) (j : ℕ)
      (R : Set Plane),
      Disjoint {y : Plane | ∃ t ∈ Icc ((i : ℝ) - 1) ((i : ℝ) + j + 1), ‖g.frame ((1 / (n : ℝ)) • y
        - copyNominal g n c t)‖ ≤ 11} R →
      letI := worldMeasurableSpace π.U Λ
      ∫⁻ x, ENNReal.ofReal |centeredCond P R
          (fun w => (occurrencePotential f.h n w.1 (copyWalk π c w) (copyCut π c w ((i : ℝ) +
            j))).toReal -
            (occurrencePotential f.h n w.1 (copyWalk π c w) (copyCut π c w i)).toReal) x|
          ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (2 * (j : ℝ) * π.value) := by
  obtain ⟨N, hN⟩ := copyWindow_local P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨N, fun n hn π Λ c i j R hdisj => ?_⟩
  let _ := worldMeasurableSpace π.U Λ
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- the three variables: `Q = Φ + D`
  let Φ : World π.U Λ → ℝ := fun w =>
    (occurrencePotential f.h n w.1 (copyWalk π c w) (copyCut π c w ((i : ℝ) + j))).toReal -
      (occurrencePotential f.h n w.1 (copyWalk π c w) (copyCut π c w i)).toReal
  let D : World π.U Λ → ℝ := fun w =>
    occurrenceDefect f.h n w.1 (copyWalk π c w) (copyCut π c w i) (copyCut π c w ((i : ℝ) + j))
  have hQeq : (fun w : World π.U Λ => copyForward π c w i j) = fun w => Φ w + D w := by
    funext w
    simp only [Φ, D, copyForward, occurrenceDefect]
    ring
  -- `Q` is local to the tube of the nominal segment
  have hloc : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ᵐ y ∂(worldLaw P π.U Λ),
      copyForward π c (mergeWorld {y : Plane | ∃ t ∈ Icc ((i : ℝ) - 1) ((i : ℝ) + j + 1),
        ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n c t)‖ ≤ 11} x y) i j = copyForward π c x i j
          := by
    filter_upwards [hN n hn π c (i : ℝ) ((i : ℝ) + j)] with x hx
    filter_upwards [hx] with y hy
    exact hy.1 i j le_rfl le_rfl
  have hzero := SameRoadIncrementFarAux.centeredCond_eq_zero_of_local P F hPF π.U R _
    hdisj.symm.inter_eq (fun w => copyForward π c w i j) hloc
  rw [hQeq] at hzero
  -- `Φ` is integrable by the anchor means
  have hΦ : Integrable Φ (worldLaw P π.U Λ) := by
    have h1 := (anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π c i).1
    have h2 := (anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π c (i + j)).1
    simp only [Int.cast_add, Int.cast_natCast] at h2
    exact h2.sub h1
  -- `D` is measurable, almost surely nonnegative, and has mean at most `j (β - 1)`
  have hDmeas : Measurable D := by
    have hR := copyMeasurable_walk π c
    have hcut (s : ℝ) : Measurable (fun w : World π.U Λ => copyCut π c w s) :=
      Roads.measurable_cutParameter hR s
    exact ((copyMeasurable_forward f.h n measurable_fst hR (hcut i) (hcut ((i : ℝ) + j))).sub
      (copyMeasurable_occurrencePotential f.h n measurable_fst hR (hcut ((i : ℝ) + j)))).add
        (copyMeasurable_occurrencePotential f.h n measurable_fst hR (hcut i))
  have hcutle (w : World π.U Λ) : copyCut π c w (i : ℝ) ≤ copyCut π c w ((i : ℝ) + j) :=
    SameRoadIncrementFarAux.copyCut_mono π c w (by linarith)
  have hDnn : ∀ᵐ w ∂(worldLaw P π.U Λ), 0 ≤ D w := by
    have hpath := coveringDefect_pathwise P F hPF p hp hMoment hAtom μ hμ f n
    filter_upwards [(SameRoadIncrementFarAux.measurePreserving_world_fst P π.U
      Λ).quasiMeasurePreserving.ae
      hpath] with w hw
    exact (hw (copyWalk π c w) i (i + j) _ _ le_rfl (hcutle w) (by push_cast; exact le_rfl)).1
  have hDle : ∫⁻ w, ENNReal.ofReal (D w) ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal ((j : ℝ) * (π.value -
    1)) := by
    have hmean := coveringDefect_mean P F hPF p hp hMoment hAtom μ hμ f g n π c i (i + j) (by omega)
    have hcast : (((i + (j : ℤ) - i : ℤ)) : ℝ) = j := by push_cast; ring
    rw [hcast] at hmean
    refine le_trans (lintegral_mono fun w => ?_) hmean
    exact le_iSup_of_le (copyCut π c w i) (le_iSup_of_le (copyCut π c w ((i : ℝ) + j))
      (le_iSup_of_le ⟨le_rfl, hcutle w, by push_cast; exact le_rfl⟩ le_rfl))
  have hD : Integrable D (worldLaw P π.U Λ) :=
    ⟨hDmeas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hDnn).2 (lt_of_le_of_lt hDle ENNReal.ofReal_lt_top)⟩
  -- additivity of the centered projection gives `𝓒_R Φ = - 𝓒_R D`
  have hadd := SameRoadIncrementFarAux.centeredCond_add_ae P F hPF π.U R Φ D hΦ hD
  have habs : ∀ᵐ x ∂(worldLaw P π.U Λ), |centeredCond P R Φ x| = |centeredCond P R D x| := by
    filter_upwards [hzero, hadd] with x h0 h1
    rw [h1] at h0
    have : centeredCond P R Φ x = - centeredCond P R D x := by linarith
    rw [this, abs_neg]
  calc ∫⁻ x, ENNReal.ofReal |centeredCond P R Φ x| ∂(worldLaw P π.U Λ)
      = ∫⁻ x, ENNReal.ofReal |centeredCond P R D x| ∂(worldLaw P π.U Λ) :=
        lintegral_congr_ae (by filter_upwards [habs] with x hx; rw [hx])
    _ ≤ 2 * ∫⁻ x, ENNReal.ofReal |D x| ∂(worldLaw P π.U Λ) :=
        centeredCond_L1 P F hPF π.U R D hDmeas
    _ = 2 * ∫⁻ x, ENNReal.ofReal (D x) ∂(worldLaw P π.U Λ) := by
        congr 1
        exact lintegral_congr_ae (by filter_upwards [hDnn] with x hx; rw [abs_of_nonneg hx])
    _ ≤ 2 * ENNReal.ofReal ((j : ℝ) * (π.value - 1)) := by gcongr
    _ = ENNReal.ofReal (2 * ((j : ℝ) * (π.value - 1))) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp
    _ ≤ ENNReal.ofReal (2 * (j : ℝ) * π.value) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)

end AhlbergHoffman.Strict.Improvement
