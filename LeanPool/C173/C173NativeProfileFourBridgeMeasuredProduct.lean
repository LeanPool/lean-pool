/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourObservedWitness
public import LeanPool.C173.C173NativeProfileFourProbeWickInjection
import Mathlib.Data.List.OfFn

/-! # Exact measured bright four-probe Wick contraction at actual dates -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
namespace C173.Call47

open Pathwise RootDensity Hierarchy C173.SpringBridge

/-- Ordered physical probe/observation assignments, retaining the exact
chooseOne multiplicity when dates happen to coincide. -/
def nativeProfileFourCrossInjection (C : Fin 4 → Fin 4 → ℝ) :
    List (Fin 4) → List (Fin 4) → ℝ
  | [], _ => 1
  | i::u, v => ((Call17.chooseOne v).map (fun p ↦
    C i p.1 * nativeProfileFourCrossInjection C u p.2)).sum

private theorem observed_choose_relabel {A B : Type} (f : A → B) (l : List A) :
    Call17.chooseOne (l.map f) = (Call17.chooseOne l).map (fun q ↦ (f q.1, q.2.map f)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, Call17.chooseOne, ih, List.map_map, Function.comp_def]

private theorem observed_probe_injection_bind {J : Type} [Fintype J] [DecidableEq J]
    (V : Matrix J J ℝ) (p s : Fin 4 → J) (u v : List (Fin 4)) (h : u.length = v.length) :
    nativeProfileProbeInjection V (u.map p) (v.map s) =
      nativeProfileFourCrossInjection (fun i j ↦ V (p i) (s j)) u v := by
  induction u generalizing v with
  | nil =>
    have hz : v = [] := List.length_eq_zero_iff.mp h.symm
    subst v
    simp [nativeProfileProbeInjection, nativeProfileFourCrossInjection,
      gaussianOccurrenceMoment, Call29.occurrenceProduct]
  | cons i u ih =>
    simp only [List.map_cons, nativeProfileProbeInjection, observed_choose_relabel,
      nativeProfileFourCrossInjection, List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q hq
    have hn := Call17.chooseOne_length v q hq
    have he : u.length = q.2.length := by
      simpa only [List.length_cons] using Nat.add_right_cancel (h.trans hn.symm)
    rw [ih q.2 he]

private theorem cross_occurrence_map {I J : Type} (f : I → J) (r : J → ℝ) (l : List I) :
    Call29.occurrenceProduct r (l.map f) = Call29.occurrenceProduct (fun i ↦ r (f i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, Call29.occurrenceProduct, ih]

private theorem cross_occurrence_append {J : Type} (r : J → ℝ) (u v : List J) :
    Call29.occurrenceProduct r (u++v) = Call29.occurrenceProduct r u *
      Call29.occurrenceProduct r v := by
  induction u with
  | nil => simp [Call29.occurrenceProduct]
  | cons i u ih => simp only [List.cons_append, Call29.occurrenceProduct, ih, mul_assoc]

private theorem cross_occurrence_product (f : Fin 4 → ℝ) :
    Call29.occurrenceProduct f (List.finRange 4) = ∏ i, f i := by
  have h (l : List (Fin 4)) :
      Call29.occurrenceProduct f l = (l.map f).prod := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [Call29.occurrenceProduct, List.map_cons, List.prod_cons, ih]
  rw [h, ← List.ofFn_eq_map, List.prod_ofFn]

/-- The actual original harmonic observed window has the exact bright
Wick contraction of four orthogonal bridge probes with four physical
observation times. The scalar covariance in each of the 24 assignments
is the original bridge covariance, with no replaced Gaussian law. -/
theorem nativeProfile_four_bridge_measured_product_exact {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (t : Fin 4 → Horizon (H : ℝ)) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    (∫ y, W y * (∏ i, y (t i)) ∂ν) =
      nativeProfileFourCrossInjection
        (fun i j ↦ brightBridgeCovariance α T (a i) (b i) (c i) (t j))
        (List.finRange 4) (List.finRange 4) := by
  let ν := homogeneousObservedLaw (H := H) R
  let W := nativeProfileFourBridgeProbe α a b c
  let J := (Fin 4 × Fin 3) ⊕ Fin 4
  let e : J → Horizon (H : ℝ) := Sum.elim
    (fun j : Fin 4 × Fin 3 ↦ if j.2 = 0 then a j.1 else if j.2 = 1 then b j.1 else c j.1) t
  let A (i : Fin 4) : J := Sum.inl (i, 0)
  let B (i : Fin 4) : J := Sum.inl (i, 1)
  let C (i : Fin 4) : J := Sum.inl (i, 2)
  let z (ω : Ω) : Call34.BrightPath H := Call34.observe (R.stateSegment H ω)
  have ha (i : Fin 4) : e (A i) = a i := rfl
  have hb (i : Fin 4) : e (B i) = b i := rfl
  have hc (i : Fin 4) : e (C i) = c i := rfl
  obtain ⟨hPSD, hLaw, hCross, hCov⟩ := nativeProfile_bridge_native_gaussian_block G h16 hα
    hκ hT R hRi hH
    e A B C (fun i ↦ by simpa only [ha, hb] using hab i)
    (fun i ↦ by simpa only [hb, hc] using hbc i)
  let p (i : Fin 4) : Fin 4 ⊕ J := Sum.inl i
  let s (i : Fin 4) : Fin 4 ⊕ J := Sum.inr (Sum.inr i)
  let X (ω : Ω) : EuclideanSpace ℝ (Fin 4 ⊕ J) :=
    WithLp.toLp 2 (Sum.elim (fun i ↦ measuredBrightBridge α (fun j ↦ (e j : ℝ))
      (fun j w ↦ z w (e j)) (A i) (B i) (C i) ω) (fun j ↦ z ω (e j)))
  let V := Matrix.of (fun i j ↦ cov[fun w ↦ X w i, fun w ↦ X w j; P])
  change V.PosSemidef at hPSD
  change HasLaw X (multivariateGaussian 0 V) P at hLaw
  have hX (i j : Fin 4) : V (p i) (s j) =
      brightBridgeCovariance α T (a i) (b i) (c i) (t j) := by
    have he : e (Sum.inr j) = t j := rfl
    simpa only [ha, hb, hc, he] using hCross i (Sum.inr j)
  have hOrth : (List.ofFn p).Pairwise (fun i j ↦ V i j = 0) :=
    List.pairwise_ofFn.mpr (fun i j hij ↦ hCov i j (by simpa only [hc, ha] using hsep i j hij))
  have hRep (w : Ω) : Call29.occurrenceProduct (fun j ↦ X w j) (List.ofFn p ++ List.ofFn s) =
      W (z w) * ∏ i, z w (t i) := by
    simp only [List.ofFn_eq_map, cross_occurrence_append, cross_occurrence_map]
    rw [cross_occurrence_product (fun i ↦ X w (s i))]
    rfl
  have hObs : Measurable (Call34.observe (ι := ι) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  have hState : AEMeasurable (R.stateSegment H) P := R.stateSegment_aemeasurable
    (NNReal.coe_pos.mpr hH)
  have hz : AEMeasurable z P := hObs.comp_aemeasurable hState
  have hν : ν = P.map z := hObs.aemeasurable.map_map_of_aemeasurable hState
  have hC : Continuous (fun y : Call34.BrightPath H ↦ W y * ∏ i, y (t i)) :=
    (nativeProfileFourBridgeProbe_continuous α a b c).mul
      (continuous_finsetProd _ (fun i _ ↦ continuous_eval_const (t i)))
  change (∫ y, W y * ∏ i, y (t i) ∂ν) = _
  rw [hν, integral_map hz hC.measurable.aestronglyMeasurable]
  apply (integral_congr_ae (Eventually.of_forall fun w ↦ (hRep w).symm)).trans
  have hinj := (nativeProfile_measured_probe_injection hPSD hLaw (List.ofFn p) (List.ofFn s)
    hOrth).2
  rw [hinj, List.ofFn_eq_map, List.ofFn_eq_map, observed_probe_injection_bind V p s _ _ rfl,
    funext (fun i ↦ funext (hX i))]

end C173.Call47
