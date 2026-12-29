/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetLawReconstruction
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Airy sheet difference coupling -/

@[expose] public section

open MeasureTheory Filter
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL

/-- The chronological rows at source level `k + 1`, from DOV `D:airy-sheet` (ii). -/
def airySheetDescendingRows (k : ℕ) (L : LineEnsemble) : RowProfiles k :=
  fun j => L (k - j.val)

/-- The finite-level difference in DOV `D:airy-sheet` (ii), on ordered intervals. -/
noncomputable def airySheetLevelDifference (k : ℕ) (x y z : ℝ)
    (_hpositive : 0 < x)
    (hy : -Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * x)) ≤ y)
    (hz : -Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * x)) ≤ z)
    (L : LineEnsemble) : ℝ :=
  lastPassage (airySheetDescendingRows k L)
      ⟨(-Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * x)), z), hz⟩ -
    lastPassage (airySheetDescendingRows k L)
      ⟨(-Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * x)), y), hy⟩

/-- The level difference is measurable in the line ensemble, by
`measurable_lastPassage_profiles` (DOV `D:airy-sheet` (ii)). -/
theorem measurable_airySheetLevelDifference (k : ℕ) (x y z : ℝ)
    (hpositive : 0 < x)
    (hy : -Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * x)) ≤ y)
    (hz : -Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * x)) ≤ z) :
    Measurable (airySheetLevelDifference k x y z hpositive hy hz) := by
  -- Each descending row is a measurable coordinate of the ensemble.
  have hr : Measurable (airySheetDescendingRows k) := by
    exact Measurable.of_eval fun j => measurable_pi_apply (k - j.val)
  -- Apply the measurable finite last-passage readout at both endpoints.
  exact ((measurable_lastPassage_profiles _).comp hr).sub
    ((measurable_lastPassage_profiles _).comp hr)

/-- The starting time is eventually to the left of both endpoints in DOV
`D:airy-sheet` (ii). -/
theorem airySheet_eventually_ordered (x y z : ℝ) (hx : 0 < x) :
    ∀ᶠ k : ℕ in atTop,
      -Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * x)) ≤ y ∧
      -Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * x)) ≤ z := by
  -- The positive linear rescaling of the level tends to infinity.
  have hn : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ) / (2 * x))) atTop atTop := by
    have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1)).atTop_mul_const (inv_pos.mpr (by positivity : 0 < 2 * x))
    simpa only [div_eq_mul_inv, Function.comp_apply] using h
  -- The square root diverges, so its negative is below either fixed endpoint.
  have hs := Real.tendsto_sqrt_atTop.comp hn
  filter_upwards [hs.eventually_ge_atTop (-y), hs.eventually_ge_atTop (-z)] with k hy hz
  simp only [Function.comp_apply] at hy hz
  constructor <;> linarith

/-- A deterministic level after which the two DOV `D:airy-sheet` (ii) intervals are ordered. -/
noncomputable def airySheetLevelOffset (x y z : ℝ) (hx : 0 < x) : ℕ :=
  Classical.choose (Filter.eventually_atTop.1 (airySheet_eventually_ordered x y z hx))

/-- The offset makes both intervals in DOV `D:airy-sheet` (ii) valid at every later level. -/
theorem airySheetLevelOffset_valid (x y z : ℝ) (hx : 0 < x) (n : ℕ) :
    -Real.sqrt (((airySheetLevelOffset x y z hx + n + 1 : ℕ) : ℝ) / (2 * x)) ≤ y ∧
    -Real.sqrt (((airySheetLevelOffset x y z hx + n + 1 : ℕ) : ℝ) / (2 * x)) ≤ z := by
  -- Apply the eventual bound at the offset plus the common rank.
  exact (Classical.choose_spec (Filter.eventually_atTop.1
    (airySheet_eventually_ordered x y z hx))) _ (Nat.le_add_right _ _)

/-- The ordered finite-level readout at a deterministic offset and rank in DOV
`D:airy-sheet` (ii). -/
noncomputable def airySheetOffsetDifference (x y z : ℝ) (hx : 0 < x) (n : ℕ)
    (L : LineEnsemble) : ℝ :=
  airySheetLevelDifference (airySheetLevelOffset x y z hx + n) x y z
    hx
    (airySheetLevelOffset_valid x y z hx n).1 (airySheetLevelOffset_valid x y z hx n).2 L

/-- The offset readout is measurable by `measurable_airySheetLevelDifference`
(DOV `D:airy-sheet` (ii)). -/
theorem measurable_airySheetOffsetDifference (x y z : ℝ) (hx : 0 < x) (n : ℕ) :
    Measurable (airySheetOffsetDifference x y z hx n) := by
  -- The deterministic offset preserves the finite-level measurability result.
  exact measurable_airySheetLevelDifference _ _ _ _ hx _ _

/-- Two couplings satisfying DOV `D:airy-sheet` (ii) and sharing their line-ensemble
law have the same rational sheet-difference array law, as used in `P:uniq-sheet`. -/
theorem airySheet_difference_law_of_couplings
    (μ ν : ProbabilityMeasure (LineEnsemble × C(ℝ × ℝ, ℝ)))
    (hline : (μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.fst =
      (ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.fst)
    (hμ : ∀ p : {x : ℚ // 0 < x} × ℚ × ℚ,
      ∀ᵐ w ∂(μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))),
        ∀ᶠ n : ℕ in atTop,
          airySheetOffsetDifference p.1 p.2.1 p.2.2 (by exact_mod_cast p.1.property) n w.1 =
            w.2 (p.1, p.2.2) - w.2 (p.1, p.2.1))
    (hν : ∀ p : {x : ℚ // 0 < x} × ℚ × ℚ,
      ∀ᵐ w ∂(ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))),
        ∀ᶠ n : ℕ in atTop,
          airySheetOffsetDifference p.1 p.2.1 p.2.2 (by exact_mod_cast p.1.property) n w.1 =
            w.2 (p.1, p.2.2) - w.2 (p.1, p.2.1)) :
    (μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map
      (fun w (p : {x : ℚ // 0 < x} × ℚ × ℚ) =>
        w.2 (p.1, p.2.1) - w.2 (p.1, p.2.2)) =
    (ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map
      (fun w (p : {x : ℚ // 0 < x} × ℚ × ℚ) =>
        w.2 (p.1, p.2.1) - w.2 (p.1, p.2.2)) := by
  classical
  let D := {x : ℚ // 0 < x} × ℚ × ℚ
  let A : LineEnsemble × C(ℝ × ℝ, ℝ) → D → ℝ := fun w p =>
    w.2 (p.1, p.2.1) - w.2 (p.1, p.2.2)
  let R (I : Finset D) (n : ℕ) (L : LineEnsemble) : I → ℝ := fun p =>
    -airySheetOffsetDifference p.val.1 p.val.2.1 p.val.2.2
      (by exact_mod_cast p.val.1.property) n L
  have hA : Measurable A := by
    apply Measurable.of_eval
    intro p
    exact ((ContinuousMap.measurable_eval _).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval _).comp measurable_snd)
  have hR (I : Finset D) (n : ℕ) : Measurable (R I n) := by
    apply Measurable.of_eval
    intro p
    exact (measurable_airySheetOffsetDifference _ _ _ _ _).neg
  -- The shared ensemble law gives equal finite approximating laws at every rank.
  have hfinite (I : Finset D) :
      (μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map (fun w => I.restrict (A w)) =
      (ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map (fun w => I.restrict (A w)) := by
    let F : LineEnsemble × C(ℝ × ℝ, ℝ) → I → ℝ := fun w => I.restrict (A w)
    have hF : Measurable F := (Finset.measurable_restrict I).comp hA
    have heq (n : ℕ) : μ.map (R I n ∘ Prod.fst) = ν.map (R I n ∘ Prod.fst) := by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map (R I n ∘ Prod.fst) (μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))) = Measure.map
        (R I n ∘ Prod.fst) (ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ)))
      rw [← Measure.map_map (hR I n) measurable_fst,
        ← Measure.map_map (hR I n) measurable_fst, hline]
    -- Eventual equality in each coordinate gives simultaneous finite-vector convergence.
    have hlim (ρ : ProbabilityMeasure (LineEnsemble × C(ℝ × ℝ, ℝ)))
        (hρ : ∀ p : D, ∀ᵐ w ∂(ρ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))), ∀ᶠ n : ℕ in atTop,
          airySheetOffsetDifference p.1 p.2.1 p.2.2 (by exact_mod_cast p.1.property) n w.1 =
            w.2 (p.1, p.2.2) - w.2 (p.1, p.2.1)) :
        ∀ᵐ w ∂(ρ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))), Tendsto (fun n => (R I n ∘ Prod.fst) w)
          atTop (𝓝 (F w)) := by
      have ha : ∀ᵐ w ∂(ρ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))), ∀ p : I, ∀ᶠ n : ℕ in atTop,
          airySheetOffsetDifference p.val.1 p.val.2.1 p.val.2.2
            (by exact_mod_cast p.val.1.property) n w.1 =
            w.2 (p.val.1, p.val.2.2) - w.2 (p.val.1, p.val.2.1) :=
        ae_all_iff.mpr fun p => hρ p.val
      filter_upwards [ha] with w hw
      -- Intersect the finitely many coordinate tails to get one common tail.
      have hvector : ∀ᶠ n : ℕ in atTop, (R I n ∘ Prod.fst) (w) = F w := by
        filter_upwards [Filter.eventually_all.mpr fun p : I => hw p] with n hn
        funext p
        simp only [Function.comp_apply, R, F, Finset.restrict_def, A, hn, neg_sub]
      exact tendsto_const_nhds.congr' (hvector.mono fun _ h => h.symm)
    -- Equal laws of approximants have equal limits.
    have h := map_eq_of_ae_tendsto_of_map_eq μ ν (fun n => R I n ∘ Prod.fst)
      (fun n => R I n ∘ Prod.fst) F F
      (fun n => (hR I n).comp measurable_fst) (fun n => (hR I n).comp measurable_fst)
      hF hF heq (hlim μ hμ) (hlim ν hν)
    exact congrArg (fun q : ProbabilityMeasure (I → ℝ) => (q : Measure (I → ℝ))) h
  -- Projective uniqueness lifts all finite laws to the countable array.
  have hp := ProbabilityTheory.isProjectiveLimit_map (X := fun p w => A w p) hA.aemeasurable
    (P := (μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))))
  have hq := ProbabilityTheory.isProjectiveLimit_map (X := fun p w => A w p) hA.aemeasurable
    (P := (ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))))
  simp_rw [hfinite] at hp
  exact hp.unique hq

end PathLaws.DL
