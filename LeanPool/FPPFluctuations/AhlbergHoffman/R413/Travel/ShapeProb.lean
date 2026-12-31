/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Glue.Events
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Radial
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic

/-!
# The shape theorem in probability

From the almost sure shape theorem `IsShapeNorm P μ` we derive two limits:

* `tendsto_measure_shapeBad`: for `δ > 0`, the probability that some `z` with `‖z‖ ≥ R` has
  `|T(0, z) - μ(z)| > δ ‖z‖` tends to `0` as `R → ∞`;
* `tendsto_measure_lt_passageTime`: each passage time is a finite random variable;
* `tendsto_measure_shapeGood_compl`: for `C ≥ 0`, `η > 0`, `ρ > 0` and `κ ≤ c ρ / 2`
  (`c` a lower norm constant of `μ`), with probability tending to one as `s → ∞` every `z` with
  `‖z‖ ≤ C s` has `T(0, z) ≤ μ(z) + η s` and every `z` with `‖z‖ ≥ ρ s` has `T(0, z) ≥ κ s`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Convex

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm}

/-- Some lattice point of norm at least `R` has `|T(0, z) - μ(z)| > δ ‖z‖`. -/
def shapeBad (μ : PlaneNorm) (δ R : ℝ) : Set Config :=
  {ω | ∃ z : ℤ × ℤ, R ≤ ‖toPlane z‖ ∧
    δ * ‖toPlane z‖ < |(passageTime ω 0 z : ℝ) - μ.val (toPlane z)|}

theorem measurableSet_shapeBad (μ : PlaneNorm) (δ R : ℝ) : MeasurableSet (shapeBad μ δ R) := by
  have : shapeBad μ δ R = ⋃ z : ℤ × ℤ, ⋃ (_ : R ≤ ‖toPlane z‖),
      {ω | δ * ‖toPlane z‖ < |(passageTime ω 0 z : ℝ) - μ.val (toPlane z)|} := by
    ext ω; simp [shapeBad]
  rw [this]
  refine MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((Shape.measurable_passageTime_real 0 z).sub measurable_const))

theorem shapeBad_anti (μ : PlaneNorm) (δ : ℝ) : Antitone (shapeBad μ δ) := by
  intro R R' h ω ⟨z, hz, hlt⟩
  exact ⟨z, h.trans hz, hlt⟩

/-- **The shape theorem in probability.** -/
theorem tendsto_measure_shapeBad (hμ : IsShapeNorm P μ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun R : ℝ => P (shapeBad μ δ R)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := P)
    (fun R => (measurableSet_shapeBad μ δ R).nullMeasurableSet) (shapeBad_anti μ δ)
    ⟨0, measure_ne_top _ _⟩
  have hnull : P (⋂ R : ℝ, shapeBad μ δ R) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hμ)
    intro hconv
    have hev := hconv.eventually (gt_mem_nhds hδ)
    rw [Filter.eventually_cofinite] at hev
    obtain ⟨M, hM⟩ := (hev.image fun z => ‖toPlane z‖).bddAbove
    obtain ⟨z, hz, hlt⟩ := mem_iInter.1 hω (max M 1 + 1)
    have hpos : 0 < ‖toPlane z‖ := by linarith [le_max_right M 1]
    have hz' : δ ≤ |(passageTime ω 0 z : ℝ) - μ.val (toPlane z)| / ‖toPlane z‖ := by
      rw [le_div_iff₀ hpos]; exact hlt.le
    have := hM ⟨z, not_lt.2 hz', rfl⟩
    linarith [le_max_left M 1]
  rw [hnull] at h
  exact h

/-- Each passage time is finite: `P(T(0, z) > x) → 0` as `x → ∞`. -/
theorem tendsto_measure_lt_passageTime (z : ℤ × ℤ) :
    Tendsto (fun x : ℝ => P {ω | x < (passageTime ω 0 z : ℝ)}) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun x : ℝ => {ω | x < (passageTime ω 0 z :
    ℝ)})
    (fun x => (measurableSet_lt measurable_const
      (Shape.measurable_passageTime_real 0 z)).nullMeasurableSet)
    (fun x x' h ω hω => lt_of_le_of_lt h hω) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ x : ℝ, {ω : Config | x < (passageTime ω 0 z : ℝ)}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨_, le_rfl⟩
  rw [hempty, measure_empty] at h
  exact h

/-! ### The shape theorem in probability at scale `s` -/

/-- The shape theorem in probability at the origin, at scale `s`. -/
def shapeGood (μ : PlaneNorm) (C η ρ κ s : ℝ) : Set Config :=
  {ω | (∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ C * s → (passageTime ω 0 z : ℝ) ≤ μ.val (toPlane z) + η * s) ∧
    ∀ z : ℤ × ℤ, ρ * s ≤ ‖toPlane z‖ → κ * s ≤ (passageTime ω 0 z : ℝ)}

/-- The lattice points in the Euclidean ball of radius `R`. -/
noncomputable def ballPts (R : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-⌈R⌉, -⌈R⌉) (⌈R⌉, ⌈R⌉)

theorem toPlane_apply_le_norm (z : ℤ × ℤ) :
    |(z.1 : ℝ)| ≤ ‖toPlane z‖ ∧ |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
  have h0 := abs_apply_le_norm (toPlane z) 0
  have h1 := abs_apply_le_norm (toPlane z) 1
  simp only [toPlane] at h0 h1 ⊢
  simpa using And.intro h0 h1

theorem mem_ballPts {R : ℝ} {z : ℤ × ℤ} (hz : ‖toPlane z‖ ≤ R) : z ∈ ballPts R := by
  obtain ⟨h1, h2⟩ := toPlane_apply_le_norm z
  have c1 : |(z.1 : ℝ)| ≤ ⌈R⌉ := (h1.trans hz).trans (Int.le_ceil R)
  have c2 : |(z.2 : ℝ)| ≤ ⌈R⌉ := (h2.trans hz).trans (Int.le_ceil R)
  rw [abs_le] at c1 c2
  simp only [ballPts, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> [exact_mod_cast c1.1; exact_mod_cast c2.1; exact_mod_cast c1.2;
    exact_mod_cast c2.2]

/-- With probability tending to one, `T(0, z) ≤ μ(z) + ηs` for `‖z‖ ≤ Cs` and
`T(0, z) ≥ κ s` for `‖z‖ ≥ ρ s`, provided `κ ≤ c ρ / 2` for a lower norm constant `c`. -/
theorem tendsto_measure_shapeGood_compl (hμ : IsShapeNorm P μ) {c : ℝ} (hc : 0 < c)
    (hcμ : ∀ x, c * ‖x‖ ≤ μ.val x) {C η ρ κ : ℝ} (hC : 0 ≤ C) (hη : 0 < η) (hρ : 0 < ρ)
    (hκ : κ ≤ c * ρ / 2) :
    Tendsto (fun s : ℝ => P (shapeGood μ C η ρ κ s)ᶜ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set δ₁ := η / (C + 1) with hδ₁
  have hδ₁pos : 0 < δ₁ := by positivity
  have hc2 : 0 < c / 2 := by positivity
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 ((tendsto_measure_shapeBad hμ hδ₁pos).eventually
    (Iic_mem_nhds hε3))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 ((tendsto_measure_shapeBad hμ hc2).eventually
    (Iic_mem_nhds hε3))
  set R := max (max R₁ R₂) 1 with hR
  -- the finitely many small lattice points
  have hsmall : Tendsto (fun s : ℝ => ∑ z ∈ ballPts R, P {ω | η * s < (passageTime ω 0 z : ℝ)})
      atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := ballPts R) (M := ℝ≥0∞)]
    refine tendsto_finsetSum _ fun z _ => ?_
    exact (tendsto_measure_lt_passageTime z).comp (tendsto_id.const_mul_atTop hη)
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hsmall.eventually (Iic_mem_nhds hε3))
  filter_upwards [eventually_ge_atTop s₁, eventually_ge_atTop (R / ρ)] with s hs hsR
  have hρs : R ≤ ρ * s := by rwa [div_le_iff₀ hρ, mul_comm] at hsR
  have hsub : (shapeGood μ C η ρ κ s)ᶜ ⊆ shapeBad μ δ₁ R₁ ∪ shapeBad μ (c / 2) R₂ ∪
      ⋃ z ∈ ballPts R, {ω | η * s < (passageTime ω 0 z : ℝ)} := by
    intro ω hω
    simp only [shapeGood, mem_compl_iff, mem_ofPred_eq, not_and_or, not_forall, not_le,
      exists_prop] at hω
    rcases hω with ⟨z, hz, hlt⟩ | ⟨z, hz, hlt⟩
    · by_cases hzR : ‖toPlane z‖ ≤ R
      · refine Or.inr (mem_iUnion₂.2 ⟨z, mem_ballPts hzR, ?_⟩)
        have := apply_nonneg μ.val (toPlane z)
        change η * s < (passageTime ω 0 z : ℝ)
        linarith
      · push Not at hzR
        refine Or.inl (Or.inl ⟨z, (le_max_left _ _).trans ((le_max_left _ _).trans hzR.le), ?_⟩)
        have hs0 : 0 ≤ s := by
          have := (le_max_right (max R₁ R₂) 1).trans hρs
          nlinarith
        have h1 : δ₁ * ‖toPlane z‖ ≤ δ₁ * (C * s) := by gcongr
        have h2 : δ₁ * (C * s) ≤ η * s := by
          rw [hδ₁, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        refine lt_of_lt_of_le ?_ (le_abs_self _)
        linarith
    · refine Or.inl (Or.inr ⟨z, (le_max_right _ _).trans ((le_max_left _ _).trans
        (hρs.trans hz)), ?_⟩)
      have h1 := hcμ (toPlane z)
      have h2 : κ * s ≤ c / 2 * ‖toPlane z‖ := by
        have hs0 : 0 ≤ s := by
          have := (le_max_right (max R₁ R₂) 1).trans hρs
          nlinarith
        calc κ * s ≤ c * ρ / 2 * s := by gcongr
          _ = c / 2 * (ρ * s) := by ring
          _ ≤ c / 2 * ‖toPlane z‖ := by gcongr
      rw [abs_sub_comm]
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      linarith
  calc P (shapeGood μ C η ρ κ s)ᶜ
      ≤ P (shapeBad μ δ₁ R₁ ∪ shapeBad μ (c / 2) R₂ ∪
          ⋃ z ∈ ballPts R, {ω | η * s < (passageTime ω 0 z : ℝ)}) := measure_mono hsub
    _ ≤ P (shapeBad μ δ₁ R₁) + P (shapeBad μ (c / 2) R₂) +
          ∑ z ∈ ballPts R, P {ω | η * s < (passageTime ω 0 z : ℝ)} := by
        refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_)
        exact measure_biUnion_finset_le _ _
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact hR₁ R₁ le_rfl
        · exact hR₂ R₂ le_rfl
        · exact hs₁ s hs
    _ = ε := ENNReal.add_thirds ε

end AhlbergHoffman.R413
