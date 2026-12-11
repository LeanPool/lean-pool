/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourBridgeGaussian
public import LeanPool.C173.C173HierarchyObservedLikelihood
public import LeanPool.C173.C173NativeProfileFourProbeHilbert
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! # Four genuinely observed path probes on the original harmonic readout -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
namespace C173.Call47

open Pathwise RootDensity Hierarchy C173.SpringBridge

/-- The physical four-probe witness is a continuous cylinder on the
unweighted observed path, using three interior dates per probe. -/
def nativeProfileFourBridgeProbe {H : ℝ} (α : ℝ) (a b c : Fin 4 → Horizon H)
    (y : Call34.BrightPath H) : ℝ :=
  C173.Call29.occurrenceProduct (fun i : Fin 4 =>
    measuredBrightBridge α (fun t : Horizon H ↦ (t : ℝ)) (fun t (z : Call34.BrightPath H) ↦ z t)
      (a i) (b i) (c i) y) (List.finRange 4)

private theorem product_continuous {X : Type*} [TopologicalSpace X] {J : Type}
    {r : J → X → ℝ} (hr : ∀ i, Continuous (r i)) (l : List J) :
    Continuous (fun x ↦ C173.Call29.occurrenceProduct (fun i ↦ r i x) l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact (hr i).mul ih

private theorem occurrence_map {I J : Type} (f : I → J) (r : J → ℝ) (l : List I) :
    C173.Call29.occurrenceProduct r (l.map f) = C173.Call29.occurrenceProduct (fun i ↦ r (f
      i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, C173.Call29.occurrenceProduct, ih]

/-- The finite-date witness is continuous on the original readout space. -/
theorem nativeProfileFourBridgeProbe_continuous {H : ℝ} (α : ℝ) (a b c : Fin 4 → Horizon H) :
    Continuous (nativeProfileFourBridgeProbe α a b c) := by
  unfold nativeProfileFourBridgeProbe
  apply product_continuous
  intro i
  unfold measuredBrightBridge
  fun_prop

/-- The four original measured probes on disjoint ordered triplets
produce a centered L² witness under the *literal harmonic observation
measure*. The passage from native finite samples to the observation
space is its original pushforward, not a new measure. -/
theorem nativeProfile_four_bridge_observed_memLp_centered {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    MemLp W 2 ν ∧ (∫ y, W y ∂ν) = 0 := by
  let ν := homogeneousObservedLaw (H := H) R
  let W := nativeProfileFourBridgeProbe α a b c
  let J := Fin 4 × Fin 3
  let d (j : J) := if j.2 = 0 then a j.1 else if j.2 = 1 then b j.1 else c j.1
  let A (i : Fin 4) : J := (i, 0)
  let B (i : Fin 4) : J := (i, 1)
  let C (i : Fin 4) : J := (i, 2)
  let z (ω : Ω) : Call34.BrightPath H := Call34.observe (R.stateSegment H ω)
  have ha (i : Fin 4) : d (A i) = a i := rfl
  have hb (i : Fin 4) : d (B i) = b i := rfl
  have hc (i : Fin 4) : d (C i) = c i := rfl
  obtain ⟨hPSD, hLaw, _, hCov⟩ := nativeProfile_bridge_native_gaussian_block G h16 hα hκ hT R hRi hH
    d A B C (fun i ↦ by simpa only [ha, hb] using hab i)
    (fun i ↦ by simpa only [hb, hc] using hbc i)
  let p (i : Fin 4) : Fin 4 ⊕ J := Sum.inl i
  let l := List.ofFn p
  let X (w : Ω) : EuclideanSpace ℝ (Fin 4 ⊕ J) :=
    WithLp.toLp 2 (Sum.elim (fun i ↦ measuredBrightBridge α (fun j ↦ (d j : ℝ))
      (fun j ω ↦ z ω (d j)) (A i) (B i) (C i) w) (fun j ↦ z w (d j)))
  let V := Matrix.of (fun i j ↦ cov[fun w ↦ X w i, fun w ↦ X w j; P])
  change V.PosSemidef at hPSD
  change HasLaw X (multivariateGaussian 0 V) P at hLaw
  have hRep (w : Ω) : Call29.occurrenceProduct (fun j ↦ X w j) l = W (z w) := by
    simp only [l, List.ofFn_eq_map, occurrence_map]
    rfl
  have hP : MemLp (W ∘ z) 2 P :=
    (nativeProfile_measured_probe_product_memLp hPSD hLaw l).ae_eq (Eventually.of_forall hRep)
  have hMean : (∫ ω, W (z ω) ∂P) = 0 := by
    have h0 := nativeProfile_measured_probe_injection hPSD hLaw l []
      (List.pairwise_ofFn.mpr fun i j hij ↦
        hCov i j (by simpa only [hc, ha] using hsep i j hij))
    have he := h0.2
    rw [List.append_nil] at he
    have hInj : nativeProfileProbeInjection V l [] = 0 := by rfl
    rw [hInj] at he
    exact (integral_congr_ae (Eventually.of_forall fun w ↦ (hRep w).symm)).trans he
  have hObs : Measurable (Call34.observe (ι := ι) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  have hS : AEMeasurable (R.stateSegment H) P := R.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)
  have hz : AEMeasurable z P := hObs.comp_aemeasurable hS
  have hν : ν = P.map z := hObs.aemeasurable.map_map_of_aemeasurable hS
  have hW : Measurable W := (nativeProfileFourBridgeProbe_continuous α a b c).measurable
  change MemLp W 2 ν ∧ (∫ y, W y ∂ν) = 0
  rw [hν]
  exact ⟨(memLp_map_measure_iff hW.aestronglyMeasurable hz).2 hP,
    (integral_map hz hW.aestronglyMeasurable).trans hMean⟩

end C173.Call47
