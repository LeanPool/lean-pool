/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import all LeanPool.KPZDirectedLandscape.Brownian.Modification.CompactWindow
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Order.OrderClosed

/-! Simultaneous agreement on compact overlaps and gluing on the half-line. -/

public section

namespace KPZDirectedLandscape.Brownian

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

private def windowInclusion {S T : ℝ≥0} (hST : S ≤ T)
    (t : Icc (0 : ℝ≥0) S) : Icc (0 : ℝ≥0) T :=
  ⟨t, t.property.1, t.property.2.trans hST⟩

private theorem continuous_windowInclusion {S T : ℝ≥0} (hST : S ≤ T) :
    Continuous (windowInclusion hST) :=
  continuous_subtype_val.subtype_mk _

private theorem agreement_of_dense {S T : ℝ≥0} (hST : S ≤ T)
    (f : C(Icc (0 : ℝ≥0) S, ℝ)) (g : C(Icc (0 : ℝ≥0) T, ℝ))
    {D : Set (Icc (0 : ℝ≥0) S)} (hd : Dense D)
    (he : ∀ t : D, f t = g (windowInclusion hST t)) :
    ∀ t, f t = g (windowInclusion hST t) := by
  intro t
  exact congrFun (f.continuous.ext_on hd (g.continuous.comp (continuous_windowInclusion hST))
    (fun x hx => he ⟨x, hx⟩)) t

/-- Two continuous modifications agree simultaneously throughout their common window. -/
theorem ae_window_modifications_agree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {S T : ℝ≥0} (hST : S ≤ T)
    (f : Ω → C(Icc (0 : ℝ≥0) S, ℝ)) (g : Ω → C(Icc (0 : ℝ≥0) T, ℝ))
    (hf : ∀ t : Icc (0 : ℝ≥0) S, (fun ω => f ω t) =ᵐ[P] X t)
    (hg : ∀ t : Icc (0 : ℝ≥0) T, (fun ω => g ω t) =ᵐ[P] X t) :
    ∀ᵐ ω ∂P, ∀ t : Icc (0 : ℝ≥0) S, f ω t = g ω ⟨t, t.property.1, t.property.2.trans hST⟩ := by
  obtain ⟨D, hc, hD⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ≥0) S)
  let : Countable D := hc.to_subtype
  have he : ∀ t : D, (fun ω => f ω t) =ᵐ[P] fun ω => g ω (windowInclusion hST t) :=
    fun t => (hf t).trans (hg (windowInclusion hST t)).symm
  filter_upwards [ae_all_iff.2 he] with ω hω
  exact agreement_of_dense hST (f ω) (g ω) hD hω

private theorem measurableSet_window_agreement {Ω : Type*} [MeasurableSpace Ω]
    {S T : ℝ≥0} (hST : S ≤ T)
    {f : Ω → C(Icc (0 : ℝ≥0) S, ℝ)} {g : Ω → C(Icc (0 : ℝ≥0) T, ℝ)}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | ∀ t, f ω t = g ω (windowInclusion hST t)} := by
  obtain ⟨D, hc, hD⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ≥0) S)
  let : Countable D := hc.to_subtype
  have he : {ω | ∀ t, f ω t = g ω (windowInclusion hST t)} =
      ⋂ (t : D), {ω | f ω t = g ω (windowInclusion hST t)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h t => h t, agreement_of_dense hST (f ω) (g ω) hD⟩
  rw [he]
  exact MeasurableSet.iInter fun t => measurableSet_eq_fun
    (ContinuousMap.measurable_iff_eval.1 hf t)
    (ContinuousMap.measurable_iff_eval.1 hg (windowInclusion hST t))

private noncomputable def modWindowIndex (t : ℝ≥0) : ℕ := ⌊t⌋₊ + 1

private theorem lt_modWindowIndex (t : ℝ≥0) : t < (modWindowIndex t : ℝ≥0) := by
  simpa [modWindowIndex] using Nat.lt_floor_add_one t

private noncomputable def modWindowPoint (t : ℝ≥0) : Icc (0 : ℝ≥0) (modWindowIndex t) :=
  ⟨t, zero_le, (lt_modWindowIndex t).le⟩

private def clampWindow (n : ℕ) (t : ℝ≥0) : Icc (0 : ℝ≥0) (n : ℝ≥0) :=
  ⟨min t n, zero_le, min_le_right _ _⟩

private theorem continuous_clampWindow (n : ℕ) : Continuous (clampWindow n) :=
  (continuous_id.min continuous_const).subtype_mk _

private theorem glueWindow_eq_clamp
    (W : ∀ n : ℕ, C(Icc (0 : ℝ≥0) (n : ℝ≥0), ℝ))
    (hW : ∀ m n (hmn : m ≤ n) t, W m t =
      W n (windowInclusion (by exact_mod_cast hmn) t))
    (n : ℕ) (t : ℝ≥0) (ht : t ≤ n) :
    W (modWindowIndex t) (modWindowPoint t) = W n (clampWindow n t) := by
  rcases le_total (modWindowIndex t) n with h | h
  · rw [hW _ _ h (modWindowPoint t)]
    congr 1
    exact Subtype.ext (min_eq_left ht).symm
  · rw [hW _ _ h (clampWindow n t)]
    congr 1
    exact Subtype.ext (min_eq_left ht).symm

private theorem continuous_gluedWindows
    (W : ∀ n : ℕ, C(Icc (0 : ℝ≥0) (n : ℝ≥0), ℝ))
    (hW : ∀ m n (hmn : m ≤ n) t, W m t =
      W n (windowInclusion (by exact_mod_cast hmn) t)) :
    Continuous (fun t => W (modWindowIndex t) (modWindowPoint t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let n := modWindowIndex t
  refine ((W n).continuous.comp (continuous_clampWindow n)).continuousAt.congr ?_
  filter_upwards [gt_mem_nhds (lt_modWindowIndex t)] with x hx
  exact (glueWindow_eq_clamp W hW n x hx.le).symm

private theorem glue_modifications {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (W : ∀ n : ℕ, Ω → C(Icc (0 : ℝ≥0) (n : ℝ≥0), ℝ))
    (hWm : ∀ n, Measurable (W n))
    (hWe : ∀ (n : ℕ) (t : Icc (0 : ℝ≥0) (n : ℝ≥0)), (fun ω => W n ω t) =ᵐ[P] X t) :
    ∃ f : Ω → C(ℝ≥0, ℝ), Measurable f ∧ ∀ t, (fun ω => f ω t) =ᵐ[P] X t := by
  classical
  let G := {ω | ∀ m n (h : m ≤ n) t,
    W m ω t = W n ω (windowInclusion (by exact_mod_cast h) t)}
  have hmG : MeasurableSet G := by
    have hG : G = ⋂ m : ℕ, ⋂ n : ℕ, ⋂ h : m ≤ n,
        {ω | ∀ t, W m ω t = W n ω (windowInclusion (by exact_mod_cast h) t)} := by
      ext ω
      simp only [G, mem_ofPred_eq, mem_iInter]
    rw [hG]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun h =>
        measurableSet_window_agreement (by exact_mod_cast h) (hWm m) (hWm n)
  have heG : ∀ᵐ ω ∂P, ω ∈ G :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun n => ae_all_iff.2 fun h =>
      ae_window_modifications_agree (by exact_mod_cast h) (W m) (W n) (hWe m) (hWe n)
  let f (ω : Ω) : C(ℝ≥0, ℝ) :=
    if h : ω ∈ G then
      ⟨fun t => W (modWindowIndex t) ω (modWindowPoint t),
        continuous_gluedWindows (fun n => W n ω) h⟩
    else ContinuousMap.const _ 0
  have hf (t : ℝ≥0) (ω : Ω) :
      f ω t = G.piecewise (fun ω => W (modWindowIndex t) ω (modWindowPoint t)) (fun _ => 0) ω := by
    by_cases h : ω ∈ G <;> simp [f, Set.piecewise, h]
  refine ⟨f, ContinuousMap.measurable_iff_eval.2 fun t => ?_, fun t => ?_⟩
  · simp only [hf]
    exact (ContinuousMap.measurable_iff_eval.1 (hWm (modWindowIndex t))
      (modWindowPoint t)).piecewise hmG measurable_const
  · filter_upwards [heG, hWe (modWindowIndex t) (modWindowPoint t)] with ω hG he
    simpa [hf, Set.piecewise, hG, modWindowPoint] using he

/-- A process with a fourth increment moment bound has a measurable continuous
modification on the nonnegative half-line. -/
theorem exists_glued_window_modification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t))
    (A : ℝ≥0) (hA : ∀ s t : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal (|X t ω - X s ω| ^ 4) ∂P) ≤
        ENNReal.ofReal ((A : ℝ) * ((t : ℝ) - (s : ℝ)) ^ 2)) :
    ∃ f : Ω → C(ℝ≥0, ℝ), Measurable f ∧ ∀ t, (fun ω => f ω t) =ᵐ[P] X t :=
  glue_modifications (fun n => compactWindowModification X (n : ℝ≥0))
    (fun n => (compactWindowModification_spec P X hX A hA n).1)
    (fun n => (compactWindowModification_spec P X hX A hA n).2)

end KPZDirectedLandscape.Brownian
