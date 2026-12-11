/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualClosedRoofGeometry
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Eq21 Actual Roof Haar Area -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace C181Broader

/-- The filled vertical fibre over any interior point has exactly the
directional height there. The closure only adds possible boundary fibres. -/
theorem eq21_actual_closed_roof_vertical_slice {d : ℕ}
    (F : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ)
    (hg : ContinuousOn g (interior F)) (x : Fin d → ℝ) (hx : x ∈ interior F) :
    (Prod.mk x) ⁻¹' eq21ActualClosedRoof F g = Icc 0 (g x) := by
  ext t
  constructor
  · intro ht
    change (x, t) ∈ eq21ActualClosedRoof F g at ht
    have hlow : eq21ActualClosedRoof F g ⊆ Prod.snd ⁻¹' Ici (0 : ℝ) :=
      closure_minimal (fun _ h => h.2.1) (isClosed_Ici.preimage continuous_snd)
    have ht₀ : 0 ≤ t := hlow ht
    refine ⟨ht₀, ?_⟩
    by_contra! hlt
    have hgc : ContinuousAt g x := (hg x hx).continuousAt (isOpen_interior.mem_nhds hx)
    have hgc' : Tendsto (fun q : (Fin d → ℝ) × ℝ => g q.1) (𝓝 (x, t)) (𝓝 (g x)) :=
      (hgc.comp continuousAt_fst).tendsto
    have ht' : Tendsto (fun q : (Fin d → ℝ) × ℝ => q.2) (𝓝 (x, t)) (𝓝 t) :=
      continuousAt_snd.tendsto
    obtain ⟨q, hq, hbad⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually
      (hgc'.eventually_lt ht' hlt)).exists
    exact (not_lt_of_ge hq.2.2) hbad
  · intro ht
    exact subset_closure ⟨hx, ht.1, ht.2⟩

/-- Exact product Haar area of the original closed hypograph. No
continuity is assumed or asserted at boundary points of the original body. -/
theorem eq21_actual_closed_roof_volume_eq_integral {d : ℕ}
    (F : Set (Fin d → ℝ)) (hF : IsClosed F) (hc : Convex ℝ F)
    (g : (Fin d → ℝ) → ℝ) (hg : ContinuousOn g (interior F))
    (hgi : Integrable g volume) (hn : ∀ x ∈ interior F, 0 ≤ g x)
    (hz : ∀ x ∉ interior F, g x = 0) :
    volume.real (eq21ActualClosedRoof F g) = ∫ x, g x := by
  let K := eq21ActualClosedRoof F g
  have hm : MeasurableSet K := isClosed_closure.measurableSet
  have hμ : (volume : Measure (Fin d → ℝ)) (frontier F) = 0 :=
    hc.addHaar_frontier volume
  have hf : ∀ᵐ x : Fin d → ℝ ∂volume, x ∉ frontier F :=
    measure_eq_zero_iff_ae_notMem.mp hμ
  have hbound : K ⊆ Prod.fst ⁻¹' F :=
    closure_minimal (fun q h => show q.1 ∈ F from interior_subset h.1) (hF.preimage continuous_fst)
  have hAE : (fun x : Fin d → ℝ => (volume : Measure ℝ) ((Prod.mk x) ⁻¹' K))
      =ᵐ[volume] (fun x => ENNReal.ofReal (g x)) := by
    filter_upwards [hf] with x hx
    by_cases hi : x ∈ interior F
    · rw [eq21_actual_closed_roof_vertical_slice F g hg x hi, Real.volume_Icc, sub_zero]
    · have ho : x ∉ F := fun h => hx ⟨subset_closure h, hi⟩
      have he : (Prod.mk x) ⁻¹' K = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun _ hy => ho (hbound hy))
      rw [he, measure_empty, hz x hi, ENNReal.ofReal_zero]
  have hnn : 0 ≤ᵐ[(volume : Measure (Fin d → ℝ))] g := Eventually.of_forall (fun x => by
    change 0 ≤ g x
    by_cases hx : x ∈ interior F
    · exact hn x hx
    · rw [hz x hx])
  have hV : (volume : Measure ((Fin d → ℝ) × ℝ)) K = ENNReal.ofReal (∫ x, g x) := by
    change ((volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ)) K = _
    rw [Measure.prod_apply hm, lintegral_congr_ae hAE,
      ← ofReal_integral_eq_lintegral_ofReal hgi hnn]
  rw [measureReal_def, hV, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

end C181Broader
