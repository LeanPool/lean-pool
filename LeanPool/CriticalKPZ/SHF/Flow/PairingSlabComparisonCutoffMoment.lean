/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.SHF.Flow.PairingSlabComparisonSlabIdentity
public import LeanPool.CriticalKPZ.SHF.Flow.ThinSlabSeparatedMassBound
public import LeanPool.CriticalKPZ.SHF.Flow.ThinSlabSmoothedSlabConnector
import LeanPool.CriticalKPZ.SHF.Flow.ThinSlabVaryingCompactMoment
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Defs
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Convergence of the cut-off slab connector moment -/

@[expose] public noncomputable section

open MeasureTheory Filter
open ProbabilityTheory
open BoundedContinuousFunction
open Critical2DKPZ.SHF.Limit
open Critical2DKPZ.SHF.Tsai
open scoped CompactlySupported Topology BoundedContinuousFunction

namespace Critical2DKPZ.SHF.Flow

private theorem cutoffConnector_nonzero_coordinates
    (Φ : C_c(Plane × Plane, ℝ)) (R : ℝ) (a b : Plane × Plane) (k : ℝ)
    (hconn : Φ (a.1, b.2) * k * ballCutoff R a.2 * ballCutoff R b.1 ≠ 0) :
    let χ : C_c(Plane, ℝ) := ⟨⟨ballCutoff R, continuous_ballCutoff R⟩,
      hasCompactSupport_ballCutoff R⟩
    a.1 ∈ Prod.fst '' tsupport (Φ : (Plane × Plane) → ℝ) ∧
    a.2 ∈ tsupport (χ : Plane → ℝ) ∧
    b.1 ∈ tsupport (χ : Plane → ℝ) ∧
    b.2 ∈ Prod.snd '' tsupport (Φ : (Plane × Plane) → ℝ) := by
  let χ : C_c(Plane, ℝ) := ⟨⟨ballCutoff R, continuous_ballCutoff R⟩,
    hasCompactSupport_ballCutoff R⟩
  have hΦ : Φ (a.1, b.2) ≠ 0 := by
    intro hzero
    apply hconn
    simp only [hzero, zero_mul]
  have hχ₁ : ballCutoff R a.2 ≠ 0 := by
    intro hzero
    apply hconn
    simp only [hzero, zero_mul, mul_zero]
  have hχ₂ : ballCutoff R b.1 ≠ 0 := by
    intro hzero
    apply hconn
    simp only [hzero, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨(a.1, b.2), subset_tsupport _ hΦ, rfl⟩
  · apply subset_tsupport χ
    simpa [χ] using hχ₁
  · apply subset_tsupport χ
    simpa [χ] using hχ₂
  · exact ⟨(a.1, b.2), subset_tsupport _ hΦ, rfl⟩

private theorem cutoffReplica_zero_off_product
    (Φ : C_c(Plane × Plane, ℝ)) (R : ℝ)
    (Kfun : (Plane × Plane) → (Plane × Plane) → ℝ) (q : Fin 4 → Plane × Plane) :
    let χ : C_c(Plane, ℝ) := ⟨⟨ballCutoff R, continuous_ballCutoff R⟩,
      hasCompactSupport_ballCutoff R⟩
    let A := Prod.fst '' tsupport (Φ : (Plane × Plane) → ℝ)
    let B := Prod.snd '' tsupport (Φ : (Plane × Plane) → ℝ)
    let C := tsupport (χ : Plane → ℝ)
    let K4 := Set.univ.pi (fun _ : Fin 4 => (A ∪ C) ×ˢ (C ∪ B))
    q ∉ K4 →
      (Φ ((q 0).1, (q 2).2) * Kfun (q 0) (q 2) * ballCutoff R (q 0).2 * ballCutoff R (q 2).1) *
        (Φ ((q 1).1, (q 3).2) * Kfun (q 1) (q 3) * ballCutoff R (q 1).2 *
          ballCutoff R (q 3).1) = 0 := by
  let χ : C_c(Plane, ℝ) := ⟨⟨ballCutoff R, continuous_ballCutoff R⟩,
    hasCompactSupport_ballCutoff R⟩
  let A := Prod.fst '' tsupport (Φ : (Plane × Plane) → ℝ)
  let B := Prod.snd '' tsupport (Φ : (Plane × Plane) → ℝ)
  let C := tsupport (χ : Plane → ℝ)
  let K4 := Set.univ.pi (fun _ : Fin 4 => (A ∪ C) ×ˢ (C ∪ B))
  change q ∉ K4 → _
  intro hq
  by_contra hne
  have h02' := cutoffConnector_nonzero_coordinates Φ R (q 0) (q 2) (Kfun (q 0) (q 2))
    (fun hz => hne (by rw [hz, zero_mul]))
  have h13' := cutoffConnector_nonzero_coordinates Φ R (q 1) (q 3) (Kfun (q 1) (q 3))
    (fun hz => hne (by rw [hz, mul_zero]))
  have hmem : q ∈ K4 := by
    apply Set.mem_univ_pi.mpr
    intro i
    fin_cases i
    · exact ⟨Set.mem_union_left C h02'.1, Set.mem_union_left B h02'.2.1⟩
    · exact ⟨Set.mem_union_left C h13'.1, Set.mem_union_left B h13'.2.1⟩
    · exact ⟨Set.mem_union_right A h02'.2.2.1, Set.mem_union_right C h02'.2.2.2⟩
    · exact ⟨Set.mem_union_right A h13'.2.2.1, Set.mem_union_right C h13'.2.2.2⟩
  exact hq hmem

private theorem measurable_slabCutoffReplicaValue
    (ϑ : ℝ) (N : ℕ) (t v R : ℝ) (Φ : C_c(Plane × Plane, ℝ)) :
    Measurable (slabCutoffReplicaValue ϑ N t v R Φ) := by
  have hΦ : Measurable (fun p : (Plane × Plane) × (Plane × Plane) =>
      Φ (p.1.1, p.2.2)) := by fun_prop
  have hκarg : Measurable (fun p : (Plane × Plane) × (Plane × Plane) =>
      (p.1.2, p.2.1)) := by fun_prop
  have hκ := (measurable_slabMeanKernel ϑ N t (t + v)).comp hκarg
  have hcut₁ : Measurable (fun p : (Plane × Plane) × (Plane × Plane) =>
      ballCutoff R p.1.2) := (continuous_ballCutoff R).measurable.comp (by fun_prop)
  have hcut₂ : Measurable (fun p : (Plane × Plane) × (Plane × Plane) =>
      ballCutoff R p.2.1) := (continuous_ballCutoff R).measurable.comp (by fun_prop)
  have hconn : Measurable (fun p : (Plane × Plane) × (Plane × Plane) =>
      slabCutoffConnectorValue ϑ N t v R Φ p.1 p.2) := by
    exact hΦ.mul hκ |>.mul hcut₁ |>.mul hcut₂
  have hpair02 : Measurable (fun q : Fin 4 → Plane × Plane => (q 0, q 2)) := by
    fun_prop
  have hpair13 : Measurable (fun q : Fin 4 → Plane × Plane => (q 1, q 3)) := by
    fun_prop
  exact (hconn.comp hpair02).mul (hconn.comp hpair13)

/-- At fixed positive slab width and cutoff, the finite replica connector moment converges to the
compact heat-connector moment, with eventual integrability supplied by
`eventually_slabSeparatedTensorMass_sq_bound`. -/
theorem tendsto_slabCutoffReplicaMoment (ϑ : ℝ)
    (hPolymerMomentInput : PolymerMomentLimit ϑ) (hFlatSixthMomentInput : FlatSixthMomentBound ϑ)
    {s t u : ℝ} (hs : 0 ≤ s) (hst : s < t) (_htu : t < u)
    {v : ℝ} (hv : 0 < v) (hvu : t + v < u)
    (Φ : C_c(Plane × Plane, ℝ)) (R : ℝ) :
    Tendsto
      (fun N => ∫ ω, ∫ q,
        slabCutoffReplicaValue ϑ N t v R Φ q ∂
          slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω)
            (polymerMeasure ϑ N (t + v) u ω) ∂disorderLaw)
      atTop
      (𝓝 (slabSeparatedMomentIntegral (ϑ - Real.eulerMascheroniConstant)
        (t - s) (u - (t + v)) (slabHeatCutoffReplicaTest v R Φ))) := by
  classical
  let χ : C_c(Plane, ℝ) := ⟨⟨ballCutoff R, continuous_ballCutoff R⟩,
    hasCompactSupport_ballCutoff R⟩
  let A : Set Plane := Prod.fst '' tsupport (Φ : (Plane × Plane) → ℝ)
  let B : Set Plane := Prod.snd '' tsupport (Φ : (Plane × Plane) → ℝ)
  let C : Set Plane := tsupport (χ : Plane → ℝ)
  let K : Set (Plane × Plane) := (A ∪ C) ×ˢ (C ∪ B)
  let K4 : Set (Fin 4 → Plane × Plane) := Set.univ.pi fun _ => K
  have hA : IsCompact A := Φ.hasCompactSupport.image continuous_fst
  have hB : IsCompact B := Φ.hasCompactSupport.image continuous_snd
  have hC : IsCompact C := χ.hasCompactSupport
  have hK : IsCompact K := (hA.union hC).prod (hC.union hB)
  have hslabZero (N : ℕ) (q : Fin 4 → Plane × Plane) (hq : q ∉ K4) :
      slabCutoffReplicaValue ϑ N t v R Φ q = 0 := by
    exact cutoffReplica_zero_off_product Φ R
      (fun a b => slabMeanKernel ϑ N t (t + v) a.2 b.1) q hq
  have hheatZero (q : Fin 4 → Plane × Plane) (hq : q ∉ K4) :
      slabHeatCutoffReplicaTest v R Φ q = 0 := by
    rw [slabHeatCutoffReplicaTest_apply]
    exact cutoffReplica_zero_off_product Φ R (fun a b => heatKernel v (b.1 - a.2)) q hq
  have hsupportHeat : Function.support (slabHeatCutoffReplicaTest v R Φ) ⊆ K4 := by
    intro q hq
    by_contra h
    exact hq (hheatZero q h)
  have hsupportSlab (N : ℕ) : Function.support (slabCutoffReplicaValue ϑ N t v R Φ) ⊆ K4 := by
    intro q hq
    by_contra h
    exact hq (hslabZero N q h)
  exact (tendsto_slabTwoBlockCompactIntegral_varying_with_integrability ϑ
    hPolymerMomentInput hFlatSixthMomentInput hs hst (show t ≤ t + v by linarith) hvu
    (slabHeatCutoffReplicaTest v R Φ) (fun N => slabCutoffReplicaValue ϑ N t v R Φ)
    (fun N => measurable_slabCutoffReplicaValue ϑ N t v R Φ) K hK hsupportHeat hsupportSlab
    (fun ε hε => (eventually_slabCutoffReplica_uniform ϑ (hs.trans hst.le) hv R Φ ε hε).mono
      (fun _ h q => (h q).le))).1

end Critical2DKPZ.SHF.Flow

end
