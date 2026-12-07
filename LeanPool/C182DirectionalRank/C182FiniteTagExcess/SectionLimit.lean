/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagMasks.SharedLaw
public import LeanPool.C182DirectionalRank.C182FiniteTagSection.VoidLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-! Exact common-law probability side of the genuine normalized trace proof.
No trace identity (finite or infinite) is a premise or a conclusion. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology Matrix
namespace C182FiniteTag
open C182TriadOp
open C182Joint (Config)
variable {d m k : ℕ}

/-- Actual single shared spatial probability of no point with a selected label. -/
def commonMaskedHole {S : Finset (Fin m)} (P : Measure (Config (ProbePoint d S)))
    (J : Finset (Fin m)) : ℝ :=
  P.real {p | ∀ j, (p.2 j).1.val ∉ J}

/-- Printed excess for the actual full law, relative to the product of
singleton voids computed from that very same witness P. -/
def commonMaskedExcess {S : Finset (Fin m)} (P : Measure (Config (ProbePoint d S))) : ℝ :=
  Real.log ((∏ i ∈ S, commonMaskedHole P {i}) / commonMaskedHole P S)

/-- On the fixed common output aperture basis, the literal finite
joint-over-singletons negative log ratio converges to the physical excess
of one constructed full spatial Slater law. All its actual masked voids
are strictly positive, and use that same witness. -/
theorem actual_common_mask_section_excess_limit {I : Type*} [DecidableEq I]
    (hd : 0 < d) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A))) :
    ∃ P : Measure (Config (ProbePoint d S)), IsProbabilityMeasure P ∧
      (∀ J ⊆ S, 0 < commonMaskedHole P J ∧
        commonMaskedHole P J = ∑' n, (-1:ℝ)^n * modeCoefficient u J Ω A R n ∧
        Tendsto (fun F : Finset I =>
          (1-actualApertureSection u unit J Ω A bound hA R b F).det.re)
          atTop (𝓝 (commonMaskedHole P J))) ∧
      Tendsto (fun F : Finset I => -Real.log
        ((1-actualApertureSection u unit S Ω A bound hA R b F).det.re /
          ∏ i ∈ S, (1-actualApertureSection u unit {i} Ω A bound hA R b F).det.re))
        atTop (𝓝 (commonMaskedExcess P)) := by
  classical
  obtain ⟨P,hP,_,_,_,hMask⟩ := actual_tagged_spatial_count_law_common_masks hd u unit S Ω A
    meas bound sep hA ma abound R hR
  let D (J : Finset (Fin m)) (F : Finset I) :=
    (1-actualApertureSection u unit J Ω A bound hA R b F).det.re
  have hdet (J : Finset (Fin m)) (hJ : J ⊆ S) : 0 < commonMaskedHole P J ∧
      commonMaskedHole P J = ∑' n, (-1:ℝ)^n * modeCoefficient u J Ω A R n ∧
      Tendsto (D J) atTop (𝓝 (commonMaskedHole P J)) := by
    obtain ⟨Q,hQ,hI,hM,hlim,hL⟩ := actual_aperture_section_void_limit hd u unit J Ω A
      meas bound sep hA ma abound R hR b
    have hs : Measurable (Sigma.fst : Config (ProbePoint d J) → ℕ) :=
      C182Joint.config_measurable fun _ => measurable_const
    let _ : IsProbabilityMeasure (Q.map Sigma.fst) :=
      (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr hQ
    have hh := actual_mode_void_series_of_factorial_law u unit J Ω A bound hA R hR
      (Q.map Sigma.fst) hI hM
    have eqH : commonMaskedHole P J = ((Q.map Sigma.fst).real {0}) :=
      (hMask J hJ).trans hh.tsum_eq
    rw [eqH]
    exact ⟨(Real.exp_pos _).trans_le hL,hh.tsum_eq.symm,hlim⟩
  refine ⟨P,hP,hdet,?_⟩
  have hS := hdet S (by rfl)
  have one (i : Fin m) (hi : i ∈ S) := hdet {i} (Finset.singleton_subset_iff.mpr hi)
  have hp : 0 < (∏ i ∈ S, commonMaskedHole P {i}) :=
    Finset.prod_pos (fun i hi => (one i hi).1)
  have hlprod : Tendsto (fun F => ∏ i ∈ S, D {i} F) atTop
      (𝓝 (∏ i ∈ S, commonMaskedHole P {i})) :=
    tendsto_finsetProd S (fun i hi => (one i hi).2.2)
  have ratio := hS.2.2.div hlprod hp.ne'
  have rpos := div_pos hS.1 hp
  have logLim := ((Real.continuousAt_log rpos.ne').tendsto.comp ratio).neg
  have recip : -Real.log (commonMaskedHole P S / ∏ i ∈ S, commonMaskedHole P {i}) =
      commonMaskedExcess P := by
    unfold commonMaskedExcess
    rw [Real.log_div hS.1.ne' hp.ne',Real.log_div hp.ne' hS.1.ne']
    ring
  change Tendsto (fun F => -Real.log (D S F / ∏ i ∈ S, D {i} F)) atTop
    (𝓝 (-Real.log (commonMaskedHole P S / ∏ i ∈ S, commonMaskedHole P {i}))) at logLim
  rwa [recip] at logLim

end C182FiniteTag
