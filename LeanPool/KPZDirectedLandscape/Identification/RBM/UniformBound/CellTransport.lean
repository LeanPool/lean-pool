/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.OnDomain
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
public import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.Volterra
public import LeanPool.KPZDirectedLandscape.TASEP.Gap.GapCarrier
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Threshold
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fredholm series on the lattice as Fredholm series on the line

The map `(i, z) ↦ (i, ⌊r²t + rz⌋)` pushes counting ⊗ Lebesgue measure to `r^{−1}` times counting
measure. Hence the Fredholm determinant of a lattice kernel `K` on `{x ≤ r²t + r a_i}` is that of
`r K(⌊·⌋, ⌊·⌋)` on the cells of the allowed sites (`detOneSub_gapMeasure_eq_cells`).
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace KPZIdentification.RBM.UniformBound

open KPZDirectedLandscape KPZIdentification.RBM.TasepLimit

/-- A kernel pulled back along a map that multiplies the measure by `c^{−1}`, times `c`, has the
same Fredholm determinant. -/
theorem detOneSub_comp_of_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable Y]
    [MeasurableSingletonClass Y] {μ : Measure X} [SigmaFinite μ] {ν : Measure Y} [SigmaFinite ν]
    {f : X → Y} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (hmap : μ.map f = ENNReal.ofReal c⁻¹ • ν) {K : Y → Y → ℝ} (hK : Fredholm.IsAdmissible ν K) :
    ∃ h : Fredholm.IsAdmissible μ (fun x x' => c * K (f x) (f x')),
      Fredholm.detOneSub (⟨_, h⟩ : Fredholm.Kernel ℝ μ) =
        Fredholm.detOneSub (⟨K, hK⟩ : Fredholm.Kernel ℝ ν) := by
  have hσ : SigmaFinite (ENNReal.ofReal c⁻¹ • ν) := by
    refine Measure.sigmaFinite_iff_measure_singleton_lt_top.mpr fun v => ?_
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_singleton_lt_top (μ := ν))
  have htuple (k : ℕ) : (Fredholm.tupleMeasure μ k).map (fun z i => f (z i)) =
      ENNReal.ofReal c⁻¹ ^ k • Fredholm.tupleMeasure ν k := by
    have hm : ∀ _ : Fin k, SigmaFinite (μ.map f) := fun _ => hmap ▸ hσ
    unfold Fredholm.tupleMeasure
    rw [Measure.pi_map_pi (hμ := hm) (fun _ => hf.aemeasurable), hmap]
    apply Measure.ext_of_singleton
    intro v
    simp only [Measure.pi_singleton, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfk (k : ℕ) : Measurable fun (z : Fin k → X) i => f (z i) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hminor (k : ℕ) : Fredholm.minor (k := k) (fun x x' => c * K (f x) (f x')) =
      fun z => c ^ k * Fredholm.minor K fun i => f (z i) := by
    funext z
    have h := Matrix.det_smul (Matrix.of fun i j : Fin k => K (f (z i)) (f (z j))) c
    rw [Fintype.card_fin] at h
    exact h
  have hint (k : ℕ) (g : (Fin k → Y) → ℝ) (hg : Integrable g (Fredholm.tupleMeasure ν k)) :
      Integrable (fun z => c ^ k * g fun i => f (z i)) (Fredholm.tupleMeasure μ k) ∧
        (∫ z, c ^ k * g (fun i => f (z i)) ∂Fredholm.tupleMeasure μ k) =
          ∫ z, g z ∂Fredholm.tupleMeasure ν k := by
    have hm : Integrable g ((Fredholm.tupleMeasure μ k).map fun z i => f (z i)) := by
      rw [htuple]
      exact hg.smul_measure (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    refine ⟨(hm.comp_measurable (hfk k)).const_mul _, ?_⟩
    rw [integral_const_mul, ← integral_map (hfk k).aemeasurable hm.aestronglyMeasurable, htuple,
      integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul]
  have hnorm (k : ℕ) : (∫ z, ‖Fredholm.minor (fun x x' => c * K (f x) (f x')) z‖
      ∂Fredholm.tupleMeasure μ k) = ∫ z, ‖Fredholm.minor K z‖ ∂Fredholm.tupleMeasure ν k := by
    rw [← (hint k _ (hK.integrable_minor k).norm).2, hminor]
    simp only [norm_mul, Real.norm_of_nonneg (pow_nonneg hc.le k)]
  refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
  · rw [hminor]
    exact (hint k _ (hK.integrable_minor k)).1
  · simpa only [hnorm] using hK.summable_abs_integrals
  · unfold Fredholm.detOneSub Fredholm.term
    refine tsum_congr fun k => ?_
    dsimp only
    rw [hminor, (hint k _ (hK.integrable_minor k)).2]

/-- A cut-off kernel on `μ` and the kernel on the restricted measure have the same determinant. -/
theorem detOneSub_tlCutKernel_eq_restrict {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {D : Set X} (hD : MeasurableSet D) {K : X → X → ℝ}
    (h : Fredholm.IsAdmissible μ (tlCutKernel D K))
    (h' : Fredholm.IsAdmissible (μ.restrict D) K) :
    Fredholm.detOneSub (⟨_, h⟩ : Fredholm.Kernel ℝ μ) =
      Fredholm.detOneSub (⟨K, h'⟩ : Fredholm.Kernel ℝ (μ.restrict D)) := by
  unfold Fredholm.detOneSub Fredholm.term
  exact tsum_congr fun k => by rw [integral_minor_tlCutKernel_eq_restrict hD]

/-- The tagged lattice site. -/
@[expose] noncomputable def ubCell {m : ℕ} (r t : ℝ) (p : Fin m × ℝ) : Fin m × ℤ :=
  (p.1, ubSite r t p.2)

/-- The thresholds in lattice units. -/
@[expose] noncomputable def ubLevel {m : ℕ} (r t : ℝ) (a : Fin m → ℝ) (i : Fin m) : ℝ :=
  r ^ 2 * t + r * a i

/-- The cells of the allowed sites. -/
@[expose] def ubDomain {m : ℕ} (r t : ℝ) (a : Fin m → ℝ) : Set (Fin m × ℝ) :=
  {p | (ubSite r t p.2 : ℝ) ≤ ubLevel r t a p.1}

theorem measurable_ubCell {m : ℕ} (r t : ℝ) : Measurable (ubCell (m := m) r t) := by
  refine measurable_fst.prodMk (Int.measurable_floor.comp ?_)
  fun_prop

theorem measurableSet_ubDomain {m : ℕ} (r t : ℝ) (a : Fin m → ℝ) :
    MeasurableSet (ubDomain r t a) := by
  have hS : MeasurableSet {z : Fin m × ℤ | (z.2 : ℝ) ≤ ubLevel r t a z.1} :=
    (Set.to_countable _).measurableSet
  exact measurable_ubCell r t hS

theorem map_ubCell {m : ℕ} {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ((Measure.count.prod volume : Measure (Fin m × ℝ)).map (ubCell r t)) =
      ENNReal.ofReal r⁻¹ • Measure.count := by
  apply Measure.ext_of_singleton
  rintro ⟨i, x⟩
  have hfib : ubCell r t ⁻¹' {(i, x)} =
      ({i} : Set (Fin m)) ×ˢ Ico ((x - r ^ 2 * t) / r) ((x - r ^ 2 * t) / r + r⁻¹) := by
    ext ⟨j, z⟩
    simp only [ubCell, ubSite, mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_prod, mem_Ico,
      Int.floor_eq_iff]
    refine and_congr_right fun _ => ?_
    rw [div_le_iff₀ hr, ← one_div, ← add_div, lt_div_iff₀ hr]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [Measure.map_apply (measurable_ubCell r t) (measurableSet_singleton _), hfib,
    Measure.prod_prod, Measure.count_singleton, one_mul, Real.volume_Ico, add_sub_cancel_left,
    smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

theorem map_ubCell_restrict {m : ℕ} {r : ℝ} (hr : 0 < r) (t : ℝ) (a : Fin m → ℝ) :
    ((Measure.count.prod volume : Measure (Fin m × ℝ)).restrict (ubDomain r t a)).map
      (ubCell r t) = ENNReal.ofReal r⁻¹ • TASEP.gapMeasure (ubLevel r t a) := by
  have hS : MeasurableSet {z : Fin m × ℤ | (z.2 : ℝ) ≤ ubLevel r t a z.1} :=
    (Set.to_countable _).measurableSet
  have h := Measure.restrict_map (μ := (Measure.count.prod volume : Measure (Fin m × ℝ)))
    (measurable_ubCell r t) hS
  rw [map_ubCell hr, Measure.restrict_smul] at h
  exact h.symm

/-- For `r ≥ 1` the cells of the allowed sites lie in `{z ≤ a + 1}`. -/
theorem restrict_ubDomain {m : ℕ} {r : ℝ} (hr : 1 ≤ r) (t : ℝ) (a : Fin m → ℝ) :
    (rbmGapMeasure fun i => a i + 1).restrict (ubDomain r t a) =
      (Measure.count.prod volume).restrict (ubDomain r t a) := by
  unfold rbmGapMeasure
  rw [Measure.restrict_restrict (measurableSet_ubDomain r t a)]
  congr 1
  refine inter_eq_left.mpr fun p hp => ?_
  have hr0 : 0 < r := by linarith
  have h1 : (ubSite r t p.2 : ℝ) ≤ r ^ 2 * t + r * a p.1 := hp
  have h2 := Int.lt_floor_add_one (r ^ 2 * t + r * p.2)
  change p.2 ≤ a p.1 + 1
  unfold ubSite at h1
  refine le_of_mul_le_mul_left (a := r) ?_ hr0
  linarith

/-- The lattice Fredholm determinant on the line. -/
theorem detOneSub_gapMeasure_eq_cells {m : ℕ} {r : ℝ} (hr : 1 ≤ r) (t : ℝ) (a : Fin m → ℝ)
    {K : Fin m × ℤ → Fin m × ℤ → ℝ}
    (hK : Fredholm.IsAdmissible (TASEP.gapMeasure (ubLevel r t a)) K) :
    ∃ h : Fredholm.IsAdmissible ((rbmGapMeasure fun i => a i + 1).restrict (ubDomain r t a))
        (fun p q => r * K (ubCell r t p) (ubCell r t q)),
      Fredholm.detOneSub (⟨_, h⟩ : Fredholm.Kernel ℝ _) =
        Fredholm.detOneSub (⟨K, hK⟩ : Fredholm.Kernel ℝ (TASEP.gapMeasure (ubLevel r t a))) := by
  have hr0 : 0 < r := by linarith
  refine detOneSub_comp_of_map (measurable_ubCell r t) hr0 ?_ hK
  rw [restrict_ubDomain hr, map_ubCell_restrict hr0]

end KPZIdentification.RBM.UniformBound

end
