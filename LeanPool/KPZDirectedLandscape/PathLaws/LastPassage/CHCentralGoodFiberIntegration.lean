/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralAcceptanceCompletedTilt

/-! # CH central good fiber integration -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PathLaws.DL

/-- Lean's integration of the paper's good-event conditional argument in
Corwin–Hammond Proposition 5.6, equations (52)–(55). A bad event may depend on
both the exterior observation and the central residual path. The contribution
from good exterior fibers is bounded by their section estimate; the remaining
contribution is charged to the exterior complement under the actual conditioned
law. The physical center readout and the pointwise bridge gap estimate enter
separately. -/
theorem ch_central_good_fiber_integration
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G E : Set (Ω × X)} (hG : NullMeasurableSet G (μ.prod ν))
    (hE : MeasurableSet E) (hZ : 0 < (μ.prod ν) G)
    {A : Set Ω} (hA : MeasurableSet A) (p : ℝ≥0∞)
    (hbound : ∀ᵐ ω ∂μ, ω ∈ A →
      ν (Prod.mk ω ⁻¹' (G ∩ E)) ≤ p * ν (Prod.mk ω ⁻¹' G)) :
    (cond (μ.prod ν) G) E ≤ p + ((cond (μ.prod ν) G).map Prod.fst) Aᶜ := by
  classical
  let Q : Measure (Ω × X) := cond (μ.prod ν) G
  let C : Set (Ω × X) := Prod.fst ⁻¹' A
  let gE : Ω → ℝ≥0∞ := fun ω => ν (Prod.mk ω ⁻¹' (G ∩ E))
  let gG : Ω → ℝ≥0∞ := fun ω => ν (Prod.mk ω ⁻¹' G)
  have htilt := ch_central_acceptance_completed_tilt μ ν hG
  change
    (let a : Ω → ℝ≥0∞ := fun ω => ν (Prod.mk ω ⁻¹' G)
     let Z : ℝ≥0∞ := (μ.prod ν) G
     AEMeasurable a μ ∧ Z = ∫⁻ ω, a ω ∂μ ∧
       (cond (μ.prod ν) G).map Prod.fst = μ.withDensity (fun ω => Z⁻¹ * a ω)) at htilt
  rcases htilt with ⟨ha, _, hmargin⟩
  have hC : MeasurableSet C := hA.preimage measurable_fst
  have hGE : NullMeasurableSet (G ∩ E) (μ.prod ν) := hG.inter (MeasurableSet.nullMeasurableSet hE)
  have hGC : NullMeasurableSet (G ∩ E ∩ C) (μ.prod ν) := hGE.inter (MeasurableSet.nullMeasurableSet
    hC)
  have hGint : (μ.prod ν) G = ∫⁻ ω, gG ω ∂μ := by
    simpa [gG] using (Measure.prod_apply₀ hG)
  -- Integrate the fiber estimate over the exterior good event.
  have hgoodmass : (μ.prod ν) (G ∩ E ∩ C) ≤ p * (μ.prod ν) G := by
    rw [Measure.prod_apply₀ hGC]
    have hsec : ∀ᵐ ω ∂μ, ν (Prod.mk ω ⁻¹' (G ∩ E ∩ C)) ≤ p * gG ω := by
      filter_upwards [hbound] with ω hω
      by_cases hωA : ω ∈ A
      · have hfiber : Prod.mk ω ⁻¹' C = Set.univ := by
          ext x
          simp [C, hωA]
        rw [show Prod.mk ω ⁻¹' (G ∩ E ∩ C) = Prod.mk ω ⁻¹' (G ∩ E) from by
          simp only [preimage_inter, hfiber, inter_univ]]
        simpa [gG] using hω hωA
      · have hfiber : Prod.mk ω ⁻¹' C = ∅ := by
          ext x
          simp [C, hωA]
        simp only [preimage_inter, hfiber, inter_empty, measure_empty, zero_le]
    calc
      _ ≤ ∫⁻ ω, p * gG ω ∂μ := lintegral_mono_ae hsec
      _ = p * (μ.prod ν) G := by rw [lintegral_const_mul'' p ha, ← hGint]
  -- Substitute the conditional law on G and cancel its positive total mass.
  have hgoodQ : Q (E ∩ C) ≤ p := by
    change (cond (μ.prod ν) G) (E ∩ C) ≤ p
    rw [cond_apply' (hE.inter hC) (μ.prod ν)]
    have hnum : (μ.prod ν) (G ∩ (E ∩ C)) = (μ.prod ν) (G ∩ E ∩ C) := by
      congr 1
      ext z
      simp only [mem_inter_iff]
      tauto
    rw [hnum]
    change ((μ.prod ν) G)⁻¹ * (μ.prod ν) (G ∩ E ∩ C) ≤ p
    calc
      _ ≤ ((μ.prod ν) G)⁻¹ * (p * (μ.prod ν) G) := by gcongr
      _ = p := by
        by_cases hp : p = ∞
        · simp [hp, ne_of_gt hZ, measure_ne_top]
        · calc
            _ = p * (((μ.prod ν) G)⁻¹ * (μ.prod ν) G) := by ac_rfl
            _ = p := by rw [ENNReal.inv_mul_cancel (ne_of_gt hZ) (measure_ne_top _ _)]; simp
  -- The exceptional exterior fibers are charged to the conditioned marginal.
  have hcompQ : Q (E ∩ Cᶜ) ≤ Q (Prod.fst ⁻¹' Aᶜ) := by
    apply measure_mono
    intro z hz
    change z ∈ E ∩ Cᶜ at hz
    change z.1 ∈ Aᶜ
    simpa [C] using hz.2
  have hsplit : Q E = Q (E ∩ C) + Q (E ∩ Cᶜ) := by
    have hd : Disjoint (E ∩ C) (E ∩ Cᶜ) :=
      disjoint_left.mpr fun _ hz hz' => hz'.2 hz.2
    rw [← measure_union hd (hE.inter hC.compl)]
    congr 1
    ext z
    simp [C]
  rw [hsplit]
  have hcompl : Q (Prod.fst ⁻¹' Aᶜ) = (μ.withDensity (fun ω => ((μ.prod ν) G)⁻¹ * gG ω)) Aᶜ := by
    rw [← hmargin, Measure.map_apply measurable_fst (hA.compl)]
  have hcompl' : Q (Prod.fst ⁻¹' Aᶜ) = (Q.map Prod.fst) Aᶜ := by
    calc
      _ = (μ.withDensity (fun ω => ((μ.prod ν) G)⁻¹ * gG ω)) Aᶜ := hcompl
      _ = ((cond (μ.prod ν) G).map Prod.fst) Aᶜ := by rw [← hmargin]
      _ = (Q.map Prod.fst) Aᶜ := rfl
  calc
    Q (E ∩ C) + Q (E ∩ Cᶜ) ≤ p + Q (Prod.fst ⁻¹' Aᶜ) := add_le_add hgoodQ hcompQ
    _ = p + (Q.map Prod.fst) Aᶜ := by rw [hcompl']

end PathLaws.DL
