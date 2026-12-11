/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourObservedWitness
import LeanPool.C173.C173GaussianOccurrenceMoments
import Mathlib.Data.List.OfFn

/-! # Indexed Gaussian samples and their original observation readback -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace C173.Call47

open Pathwise RootDensity Hierarchy C173.SpringBridge

/-- Probe coordinates, their three evaluation dates, and additional observation dates. -/
abbrev FourBridgeBlockIndex (D : Type*) := Fin 4 ⊕ ((Fin 4 × Fin 3) ⊕ D)

/-- Assign the three probe dates and the additional observation dates to distinct labels. -/
def fourBridgeBlockDates {D : Type*} {H : ℝ} (a b c : Fin 4 → Horizon H)
    (d : D → Horizon H) : ((Fin 4 × Fin 3) ⊕ D) → Horizon H :=
  Sum.elim (fun j ↦ if j.2 = 0 then a j.1 else if j.2 = 1 then b j.1 else c j.1) d

/-- The four bridge probes and their associated samples from the original observation path. -/
def nativeProfileFourBridgeBlock {Ω D : Type*} {H : ℝ} (α : ℝ) (a b c : Fin 4 → Horizon H)
    (d : D → Horizon H) (z : Ω → Call34.BrightPath H) (ω : Ω) :
    EuclideanSpace ℝ (FourBridgeBlockIndex D) :=
  let e := fourBridgeBlockDates a b c d
  WithLp.toLp 2 (Sum.elim (fun i ↦ measuredBrightBridge α (fun j ↦ (e j : ℝ))
    (fun j w ↦ z w (e j)) (Sum.inl (i, 0)) (Sum.inl (i, 1)) (Sum.inl (i, 2)) ω)
    (fun j ↦ z ω (e j)))

/-- At disjoint probe intervals the four probe coordinates are mutually orthogonal.
Their covariances with the additional observations are the physical bridge covariances. -/
theorem nativeProfile_four_bridge_observed_block {ι Ω D : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [Fintype D] [DecidableEq D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j) (d : D → Horizon (H : ℝ)) :
    let z (ω : Ω) := Call34.observe (R.stateSegment H ω)
    let X := nativeProfileFourBridgeBlock α a b c d z
    let V := Matrix.of (fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P])
    V.PosSemidef ∧ HasLaw X (multivariateGaussian 0 V) P ∧
      (∀ i j, V (Sum.inl i) (Sum.inr (Sum.inr j)) =
        brightBridgeCovariance α T (a i) (b i) (c i) (d j)) ∧
      ∀ i j : Fin 4, i ≠ j → V (Sum.inl i) (Sum.inl j) = 0 := by
  let e := fourBridgeBlockDates a b c d
  let A (i : Fin 4) : (Fin 4 × Fin 3) ⊕ D := Sum.inl (i, 0)
  let B (i : Fin 4) : (Fin 4 × Fin 3) ⊕ D := Sum.inl (i, 1)
  let C (i : Fin 4) : (Fin 4 × Fin 3) ⊕ D := Sum.inl (i, 2)
  have ha (i : Fin 4) : e (A i) = a i := rfl
  have hb (i : Fin 4) : e (B i) = b i := rfl
  have hc (i : Fin 4) : e (C i) = c i := rfl
  obtain ⟨hPSD, hLaw, hCross, hCov⟩ := nativeProfile_bridge_native_gaussian_block G h16 hα hκ hT
    R hRi hH e A B C (fun i ↦ by simpa only [ha, hb] using hab i)
    (fun i ↦ by simpa only [hb, hc] using hbc i)
  let X := nativeProfileFourBridgeBlock α a b c d (fun ω ↦ Call34.observe (R.stateSegment H ω))
  let V := Matrix.of (fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P])
  change V.PosSemidef at hPSD
  change HasLaw X (multivariateGaussian 0 V) P at hLaw
  refine ⟨hPSD, hLaw, fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · have hd : e (Sum.inr j) = d j := rfl
    change V (Sum.inl i) (Sum.inr (Sum.inr j)) = _
    have h := hCross i (Sum.inr j)
    change V (Sum.inl i) (Sum.inr (Sum.inr j)) = _ at h
    simpa only [ha, hb, hc, hd] using h
  · change V (Sum.inl i) (Sum.inl j) = 0
    rcases lt_or_gt_of_ne hij with h | h
    · exact hCov i j (by simpa only [hc, ha] using hsep i j h)
    · have hSymm (x y : FourBridgeBlockIndex D) : V x y = V y x := covariance_comm _ _
      rw [hSymm]
      exact hCov j i (by simpa only [hc, ha] using hsep j i h)

/-- A probe-weighted observation product is the same integral on the
observed law as on the underlying sample space, preserving repeated labels. -/
theorem nativeProfile_four_bridge_observed_occurrence_integral {ι Ω D : Type}
    [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Matrix ι ι ℝ} {T α : ℝ} (R : GibbsQuarticPath P K 0 0 T)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (d : D → Horizon (H : ℝ)) (w : List D) :
    let z (ω : Ω) := Call34.observe (R.stateSegment H ω)
    let X := nativeProfileFourBridgeBlock α a b c d z
    (∫ y, nativeProfileFourBridgeProbe α a b c y *
      Call29.occurrenceProduct (fun i ↦ y (d i)) w ∂homogeneousObservedLaw (H := H) R) =
    ∫ ω, Call29.occurrenceProduct (fun j ↦ X ω j)
      (List.ofFn Sum.inl ++ w.map (fun i ↦ Sum.inr (Sum.inr i))) ∂P := by
  let z (ω : Ω) := Call34.observe (R.stateSegment H ω)
  let X := nativeProfileFourBridgeBlock α a b c d z
  let F (y : Call34.BrightPath H) :=
    nativeProfileFourBridgeProbe α a b c y * Call29.occurrenceProduct (fun i ↦ y (d i)) w
  have hReadback (ω : Ω) : Call29.occurrenceProduct (fun j ↦ X ω j)
      (List.ofFn Sum.inl ++ w.map (fun i ↦ Sum.inr (Sum.inr i))) = F (z ω) := by
    rw [List.ofFn_eq_map, Call29.occurrenceProduct_append, Call29.occurrenceProduct_map,
      Call29.occurrenceProduct_map]
    rfl
  have hObs : Measurable (Call34.observe (ι := ι) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  have hState := R.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)
  have hz : AEMeasurable z P := hObs.comp_aemeasurable hState
  have hν : homogeneousObservedLaw (H := H) R = P.map z :=
    hObs.aemeasurable.map_map_of_aemeasurable hState
  have hF : Continuous F := (nativeProfileFourBridgeProbe_continuous α a b c).mul
    (Call29.continuous_occurrenceProduct (fun i ↦ continuous_eval_const (d i)) w)
  change (∫ y, F y ∂homogeneousObservedLaw (H := H) R) = _
  rw [hν, integral_map hz hF.measurable.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ (hReadback ω).symm)

end C173.Call47
