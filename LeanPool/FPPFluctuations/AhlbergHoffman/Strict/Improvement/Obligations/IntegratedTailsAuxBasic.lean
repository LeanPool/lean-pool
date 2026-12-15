/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Helpers for `integrated_tails`: layer cake and measurability

Pointwise layer cake `u 1{u>T} = T 1{u>T} + ∫_T^∞ 1{u>t} dt` in `[0, ∞]`, the measurability of the
list maxima `ω ↦ ⨆ l, ∑ z ∈ l, 1{t < U z ω}` jointly in `(ω, t)`, and the passage from independent
fields to the independent level events `{t < U z}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.IntegratedTailsAux

universe v

/-- The travel of a list of sites started from the origin. -/
def travel (l : List (ℤ × ℤ)) : ℤ :=
  (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum

/-- The level indicator `1{t < U z ω}` as an extended nonnegative number. -/
noncomputable def lev {Ω : Type v} (U : ℤ × ℤ → Ω → ℝ≥0) (t : ℝ) (z : ℤ × ℤ) (ω : Ω) : ℝ≥0∞ :=
  if t < (U z ω : ℝ) then 1 else 0

/-- The list maximum of the level indicators at the level `t`. -/
noncomputable def levelMax {Ω : Type v} (U : ℤ × ℤ → Ω → ℝ≥0) (R : ℕ) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (l : List (ℤ × ℤ)) (_ : travel l ≤ (R : ℤ)), ∑ z ∈ l.toFinset, lev U t z ω

/-- The truncated value `U z ω 1{U z ω > T}` as an extended nonnegative number. -/
noncomputable def trunc {Ω : Type v} (U : ℤ × ℤ → Ω → ℝ≥0) (T : ℝ) (z : ℤ × ℤ) (ω : Ω) : ℝ≥0∞ :=
  if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0

/-- The `t`-integral of the level indicator over `(T, ∞)` is `(u - T)⁺`. -/
theorem lintegral_ite_lt_Ioi (T : ℝ) (u : ℝ≥0) :
    ∫⁻ t in Ioi T, (if t < (u : ℝ) then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal ((u : ℝ) - T) := by
  have h : (fun t : ℝ => if t < (u : ℝ) then (1 : ℝ≥0∞) else 0) = (Iio (u : ℝ)).indicator 1 := by
    ext t
    simp [Set.indicator_apply]
  rw [h, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioi, Real.volume_Ioo]

/-- The layer cake formula for one value. -/
theorem trunc_eq {Ω : Type v} (U : ℤ × ℤ → Ω → ℝ≥0) {T : ℝ} (hT : 0 ≤ T) (z : ℤ × ℤ) (ω : Ω) :
    trunc U T z ω = ENNReal.ofReal T * lev U T z ω +
      ∫⁻ t in Ioi T, lev U t z ω := by
  unfold trunc lev
  rw [lintegral_ite_lt_Ioi]
  by_cases h : T < (U z ω : ℝ)
  · simp only [h, ↓reduceIte]
    rw [mul_one, ← ENNReal.ofReal_add hT (by linarith), add_sub_cancel, ENNReal.ofReal_coe_nnreal]
  · simp only [h, ↓reduceIte]
    rw [mul_zero, zero_add, ENNReal.ofReal_of_nonpos (by linarith)]

/-- Measurability of the pair `(ω, t) ↦ 1{t < U z ω}`. -/
theorem measurable_lev {Ω : Type v} [MeasurableSpace Ω] (U : ℤ × ℤ → Ω → ℝ≥0)
    (hU : ∀ z, Measurable (U z)) (z : ℤ × ℤ) :
    Measurable (fun p : Ω × ℝ => lev U p.2 z p.1) := by
  unfold lev
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt measurable_snd
    ((measurable_coe_nnreal_real.comp (hU z)).comp measurable_fst)

/-- Measurability of `t ↦ 1{t < U z ω}`. -/
theorem measurable_lev_level {Ω : Type v} [MeasurableSpace Ω] (U : ℤ × ℤ → Ω → ℝ≥0)
    (hU : ∀ z, Measurable (U z)) (z : ℤ × ℤ) (ω : Ω) :
    Measurable (fun t : ℝ => lev U t z ω) :=
  (measurable_lev U hU z).comp (measurable_prodMk_left (x := ω))

/-- Measurability of the pair `(ω, t) ↦ levelMax U R t ω`. -/
theorem measurable_levelMax {Ω : Type v} [MeasurableSpace Ω] (U : ℤ × ℤ → Ω → ℝ≥0)
    (hU : ∀ z, Measurable (U z)) (R : ℕ) :
    Measurable (fun p : Ω × ℝ => levelMax U R p.2 p.1) := by
  unfold levelMax
  refine Measurable.iSup fun l => ?_
  refine Measurable.iSup_Prop _ ?_
  exact Finset.measurable_sum _ fun z _ => measurable_lev U hU z

/-- Measurability of `ω ↦ levelMax U R t ω`. -/
theorem measurable_levelMax_omega {Ω : Type v} [MeasurableSpace Ω] (U : ℤ × ℤ → Ω → ℝ≥0)
    (hU : ∀ z, Measurable (U z)) (R : ℕ) (t : ℝ) :
    Measurable (fun ω : Ω => levelMax U R t ω) := by
  have h := (measurable_levelMax U hU R).comp
    (measurable_id.prodMk (measurable_const (a := t)) : Measurable fun ω : Ω => (ω, t))
  exact h

/-- Independence of the fields gives independence of the level events. -/
theorem iIndepSet_level {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {q : ℕ+}
    (U : ℤ × ℤ → Ω → ℝ≥0) (hU : ∀ z, Measurable (U z)) (col : ℤ × ℤ → Fin q) (r : Fin q)
    (hind : iIndepFun (fun z : {z : ℤ × ℤ // col z = r} => U z) P) (t : ℝ) :
    iIndepSet (fun z : {z : ℤ × ℤ // col z = r} => {ω | t < (U z ω : ℝ)}) P := by
  have hmeas : MeasurableSet {x : ℝ≥0 | t < (x : ℝ)} :=
    measurable_coe_nnreal_real measurableSet_Ioi
  have hset : ∀ z : {z : ℤ × ℤ // col z = r}, MeasurableSet {ω | t < (U z ω : ℝ)} :=
    fun z => hU z hmeas
  rw [iIndepSet_iff_meas_biInter hset]
  intro s
  exact hind.measure_inter_preimage_eq_mul s (sets := fun _ => {x : ℝ≥0 | t < (x : ℝ)})
    (fun _ _ => hmeas)

end AhlbergHoffman.Strict.Improvement.IntegratedTailsAux
