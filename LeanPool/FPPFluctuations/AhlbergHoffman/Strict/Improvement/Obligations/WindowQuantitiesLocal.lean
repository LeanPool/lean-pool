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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLocalAux

/-!
# The gauges and excesses of a copy on a window are local

Source: Part V, Section 4.3 ("It is local because the road windows and their gauges are local"), and
Part V, (4.2) and Section 4.2 (the gauge window
`U_x`). For a copy `c`, a window of nominal levels `[lo, hi]` and a region `R` containing the
radius-`11` tube of the nominal
segment over `[lo - 1, hi + 2]` and the gauge windows `U_x` of the marked cuts `i ∈ [⌊lo⌋, ⌊hi⌋ +
1]`, almost surely in `(x, y)`
resampling the inputs outside `R` leaves unchanged: the level, the walk point and the interpolated
gauge `gaugeAt` at each occurrence
whose level lies in `[lo, hi]`, and the signed excess between two such occurrences. Occurrences are
indexed index-free by their offset
`v` from the first cut `copyCut π c w ⌊lo⌋` (the absolute occurrence indices of the merged world
need not agree). Proof: `copyWindow_local` (with window `[lo, hi + 1]`) gives the forward excesses
and the triples; the marked gauge
`ψ_i = m - 𝓒_{U_x} Q_X(0, 100)` is exactly `R`-local when `U_x ⊆ R` (`mergeWorld R (mergeWorld R x
y) y' = mergeWorld R x y'` on
`U_x`), hence so are `periodSlope` and `gaugeAt`. Used by `costBounds` and `gaugeTail`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Levels, gauges and signed excesses on a window of nominal levels depend only on the inputs in a
region (Part V, Section 4.3 and (4.2)).
-/
theorem windowQuantities_local
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type} (c : RoadCopy Λ) (lo hi : ℝ) (R
      : Set Plane),
      {y : Plane | ∃ t ∈ Icc (lo - 1) (hi + 2), ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n c t)‖
        ≤ 11} ⊆ R →
      (∀ i : ℤ, ⌊lo⌋ ≤ i → i ≤ ⌊hi⌋ + 1 → gaugeWindow g n c i ⊆ R) →
      letI := worldMeasurableSpace π.U Λ
      let lvl : World π.U Λ → ℝ → ℝ := fun w v => (copyWalk π c w).val.2 (copyCut π c w (⌊lo⌋ : ℝ) +
        v)
      ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ᵐ y ∂(worldLaw P π.U Λ),
        (∀ v : ℝ, lo ≤ lvl x v → lvl x v ≤ hi →
          lvl (mergeWorld R x y) v = lvl x v ∧
          walkPoint (copyWalk π c (mergeWorld R x y)) (copyCut π c (mergeWorld R x y) (⌊lo⌋ : ℝ) +
            v) =
            walkPoint (copyWalk π c x) (copyCut π c x (⌊lo⌋ : ℝ) + v) ∧
          gaugeAt π c (mergeWorld R x y) (copyCut π c (mergeWorld R x y) (⌊lo⌋ : ℝ) + v) =
            gaugeAt π c x (copyCut π c x (⌊lo⌋ : ℝ) + v)) ∧
        (∀ v v' : ℝ, lo ≤ lvl x v → lvl x v ≤ hi → lo ≤ lvl x v' → lvl x v' ≤ hi →
          signedExcess f.h n (mergeWorld R x y).1 (copyWalk π c (mergeWorld R x y))
              (copyCut π c (mergeWorld R x y) (⌊lo⌋ : ℝ) + v) (copyCut π c (mergeWorld R x y) (⌊lo⌋
                : ℝ) + v') =
            signedExcess f.h n x.1 (copyWalk π c x) (copyCut π c x (⌊lo⌋ : ℝ) + v)
              (copyCut π c x (⌊lo⌋ : ℝ) + v')) := by
  refine ⟨⟨⌈latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩, fun n hn π Λ c lo hi R hR1 hR2 => ?_⟩
  have hK : latticeConstant g ≤ (n : ℝ) := by
    have h0 : ⌈latticeConstant g⌉₊ + 1 ≤ (n : ℕ) := hn
    have h1 : ((⌈latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h0
    have h2 := Nat.le_ceil (latticeConstant g)
    push_cast at h1
    linarith
  intro lvl
  filter_upwards [copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c] with x hx
  refine Filter.Eventually.of_forall fun y => ?_
  by_cases hlh : lo ≤ hi
  · have hT : CopyWindowLocal.copyTube g n c (lo - 1) (hi + 1 + 1) ⊆ R := by
      rw [show hi + 1 + 1 = hi + 2 by ring]
      exact hR1
    obtain ⟨κ, hκ⟩ := CopyWindowLocal.copyWalk_windowAgree hK π c (A := lo - 1) (B := hi + 1 + 1)
      (by linarith) x (mergeWorld R x y) hx
    rw [WindowQuantitiesLocal.mergeWorld_mergeWorld_of_subset hT] at hκ
    have hfl1 := Int.sub_one_lt_floor lo
    have hfl2 := Int.floor_le lo
    have hcut : copyCut π c (mergeWorld R x y) (⌊lo⌋ : ℝ) = copyCut π c x (⌊lo⌋ : ℝ) + κ :=
      hκ.cutParameter_eq ⟨by linarith, by linarith⟩
    have hshift : ∀ v : ℝ, copyCut π c (mergeWorld R x y) (⌊lo⌋ : ℝ) + v =
        (copyCut π c x (⌊lo⌋ : ℝ) + v) + κ := fun v => by rw [hcut]; ring
    have hmem : ∀ v : ℝ, lo ≤ lvl x v → lvl x v ≤ hi →
        cutParameter (copyWalk π c x) (lo - 1) ≤ copyCut π c x (⌊lo⌋ : ℝ) + v ∧
          copyCut π c x (⌊lo⌋ : ℝ) + v < AhlbergHoffman.Strict.R415.P1.lastParameter (copyWalk π c
            x) (hi + 1 + 1) :=
      fun v h1 h2 => WindowQuantitiesLocal.occurrence_mem_window (copyWalk π c x) h1 h2
    refine ⟨fun v hv1 hv2 => ?_, fun v v' hv1 hv2 hv1' hv2' => ?_⟩
    · obtain ⟨hu1, hu2⟩ := hmem v hv1 hv2
      refine ⟨?_, ?_, ?_⟩
      · change (copyWalk π c (mergeWorld R x y)).val.2
            (copyCut π c (mergeWorld R x y) (⌊lo⌋ : ℝ) + v) =
          (copyWalk π c x).val.2 (copyCut π c x (⌊lo⌋ : ℝ) + v)
        rw [hshift v]
        exact hκ.clock _ ⟨hu1, hu2.le⟩
      · rw [hshift v]
        exact hκ.walkPoint_eq hu1 hu2
      · rw [hshift v]
        exact WindowQuantitiesLocal.gaugeAt_eq π c hR2 x y hκ hv1 hv2
    · obtain ⟨hu1, hu2⟩ := hmem v hv1 hv2
      obtain ⟨hu1', hu2'⟩ := hmem v' hv1' hv2'
      rw [hshift v, hshift v']
      exact WindowQuantitiesLocal.windowAgree_signedExcess_eq hκ f.h n hu1 hu2 hu1' hu2'
  · exact ⟨fun v hv1 hv2 => absurd (hv1.trans hv2) hlh,
      fun v v' hv1 hv2 _ _ => absurd (hv1.trans hv2) hlh⟩

end AhlbergHoffman.Strict.Improvement
