/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call46NativeFullActionSeat

/-! # Exact common-exit transport to the restricted physical state law -/
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace C173.Call46
open Pathwise
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P Q : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- A coupled shifted target solution need only be seated under the actual
tilted law. Its physical path and the reference path then induce the same
restricted law on the original strict no-exit set. -/
theorem native_noExit_restrict_eq_of_coupled_solution (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) {u R H : ℝ} (hu : 0 ≤ u) (hR : 0 < R) (hH : 0 < H)
    (hAC : Q ≪ P) (y : Ω → StatePath ι H) (ν : Measure (StatePath ι H))
    (hGraph : ∀ᵐ w ∂Q,
      (mixedCorrectedInput path K u R H w, y w) ∈ shiftedSolutionGraph hH.le K (fun _ ↦ u) 0)
    (hLaw : HasLaw (fun w ↦ y w + (mixedCorrectedInput path K u R H w).2) ν Q) :
    (Q.map (path.stateSegment H)).restrict (noExitStateSet R H) =
      ν.restrict (noExitStateSet R H) := by
  let q (w : Ω) := y w + (mixedCorrectedInput path K u R H w).2
  have hz : ∀ᵐ w ∂P, ∀ i, path.noise i 0 w = 0 :=
    ae_all_iff.mpr fun i ↦ (path.brownian i).eval_zero_ae_eq_zero
  have hE := measurableSet_noExitStateSet (ι := ι) R H
  have hSeat : ∀ᵐ w ∂Q,
      (path.stateSegment H w ∈ noExitStateSet R H ↔ q w ∈ noExitStateSet R H) ∧
      (path.stateSegment H w ∈ noExitStateSet R H → path.stateSegment H w = q w) := by
    filter_upwards [hAC.ae_le (path.pathwise H hH), hAC.ae_le (path.stateSegment_ae_extend hH),
      hAC.ae_le hz, hGraph] with w hw he hw0 hg
    have ho := native_mixed_common_exit_on_graph path K hu hH.le w hw.1 hw.2 hw0 (y w) hg
    let X (t : ℝ) := path.state t w
    let Y (t : ℝ) := extendPath hH.le (q w) t
    have hx : path.stateSegment H w ∈ noExitStateSet R H ↔ noExitOn R H X := by
      rw [mem_noExitStateSet_iff hR hH.le]
      constructor
      · intro h s hs
        simpa only [he s hs] using h s hs
      · intro h s hs
        simpa only [he s hs] using h s hs
    have hy : q w ∈ noExitStateSet R H ↔ noExitOn R H Y :=
      mem_noExitStateSet_iff hR hH.le (q w)
    have hh : noExitOn R H X ↔ noExitOn R H Y := ho.2.1
    refine ⟨hx.trans (hh.trans hy.symm), fun h ↦ ?_⟩
    have heq : EqOn X Y (Icc 0 H) := ho.2.2 (hx.mp h)
    apply ContinuousMap.ext
    intro s
    have hs : extendPath hH.le (path.stateSegment H w) s = extendPath hH.le (q w) s :=
      (he s s.property).trans (heq s.property)
    simpa only [extendPath, projIcc_val] using hs
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, ← hLaw.map_eq]
  rw [Measure.map_apply_of_aemeasurable ((path.stateSegment_aemeasurable hH).mono_ac hAC)
    (hs.inter hE), Measure.map_apply_of_aemeasurable hLaw.aemeasurable (hs.inter hE)]
  apply measure_congr
  filter_upwards [hSeat] with w hw
  change (path.stateSegment H w ∈ s ∩ noExitStateSet R H) ↔ (q w ∈ s ∩ noExitStateSet R H)
  constructor
  · rintro ⟨hs, hEw⟩
    exact ⟨hw.2 hEw ▸ hs, hw.1.mp hEw⟩
  · rintro ⟨hs, hEw⟩
    have h' := hw.1.mpr hEw
    exact ⟨(hw.2 h').symm ▸ hs, h'⟩

end C173.Call46
