/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourObservedWitness
public import LeanPool.C173.C173NativeProfileFourProbeAnnihilation
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-! # Four measured probes kill fewer than four native occupied time slots -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
namespace C173.Call47

open Pathwise RootDensity Hierarchy C173.SpringBridge

private theorem observed_occurrence_map {I J : Type} (f : I → J) (r : J → ℝ) (l : List I) :
    C173.Call29.occurrenceProduct r (l.map f) = C173.Call29.occurrenceProduct (fun i ↦ r (f
      i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, C173.Call29.occurrenceProduct, ih]

private theorem observed_occurrence_append {J : Type} (r : J → ℝ) (u v : List J) :
    C173.Call29.occurrenceProduct r (u++v) =
      C173.Call29.occurrenceProduct r u * C173.Call29.occurrenceProduct r v := by
  induction u with
  | nil => simp [C173.Call29.occurrenceProduct]
  | cons i u ih => simp only [List.cons_append, C173.Call29.occurrenceProduct, ih, mul_assoc]

private theorem observed_occurrence_continuous {X : Type*} [TopologicalSpace X] {J : Type}
    {r : J → X → ℝ} (hr : ∀ i, Continuous (r i)) (l : List J) :
    Continuous (fun x ↦ C173.Call29.occurrenceProduct (fun i ↦ r i x) l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact (hr i).mul ih

/-- The actual four-date-probe product annihilates every monomial of
the original harmonic path if some probe has zero covariance against
all its observation occurrences. Occupied slots may repeat arbitrarily.
No artificial path, density choice or bound on degree is needed. -/
theorem nativeProfile_four_bridge_observed_annihilates_of_absent {ι Ω D : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [Finite D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (d : D → Horizon (H : ℝ)) (w : List D)
    (hMissing : ∃ i, ∀ j ∈ w, brightBridgeCovariance α T (a i) (b i) (c i) (d j) = 0) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    (∫ y, W y * C173.Call29.occurrenceProduct (fun i ↦ y (d i)) w ∂ν) = 0 := by
  classical
  let : Fintype D := Fintype.ofFinite D
  let ν := homogeneousObservedLaw (H := H) R
  let W := nativeProfileFourBridgeProbe α a b c
  let J := (Fin 4 × Fin 3) ⊕ D
  let e : J → Horizon (H : ℝ) := Sum.elim
    (fun j : Fin 4 × Fin 3 ↦ if j.2 = 0 then a j.1 else if j.2 = 1 then b j.1 else c j.1) d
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
  let s (i : D) : Fin 4 ⊕ J := Sum.inr (Sum.inr i)
  let X (u : Ω) : EuclideanSpace ℝ (Fin 4 ⊕ J) :=
    WithLp.toLp 2 (Sum.elim (fun i ↦ measuredBrightBridge α (fun j ↦ (e j : ℝ))
      (fun j ω ↦ z ω (e j)) (A i) (B i) (C i) u) (fun j ↦ z u (e j)))
  let V := Matrix.of (fun i j ↦ cov[fun u ↦ X u i, fun u ↦ X u j; P])
  change V.PosSemidef at hPSD
  change HasLaw X (multivariateGaussian 0 V) P at hLaw
  have hSymm (i j : Fin 4 ⊕ J) : V i j = V j i := covariance_comm _ _
  have hP (i j : Fin 4) (hij : i ≠ j) : V (p i) (p j) = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hCov i j (by simpa only [hc, ha] using hsep i j h)
    · rw [hSymm]
      exact hCov j i (by simpa only [hc, ha] using hsep j i h)
  have hX (i : Fin 4) (j : D) : V (p i) (s j) =
      brightBridgeCovariance α T (a i) (b i) (c i) (d j) := by
    have he : e (Sum.inr j) = d j := rfl
    simpa only [ha, hb, hc, he] using hCross i (Sum.inr j)
  obtain ⟨i, hi⟩ := hMissing
  let r := (List.finRange 4).erase i
  let ls := r.map p ++ w.map s
  have hPerm : (List.finRange 4).Perm (i::r) := List.perm_cons_erase (List.mem_finRange i)
  have hZero (j : Fin 4 ⊕ J) (hj : j ∈ ls) : V (p i) j = 0 := by
    rcases List.mem_append.mp hj with h | h
    · obtain ⟨k, hk, hkj⟩ := List.mem_map.mp h
      rw [← hkj]
      have hik : i ≠ k := by
        intro he
        subst k
        exact (List.Nodup.not_mem_erase (List.nodup_finRange 4)) hk
      exact hP i k hik
    · obtain ⟨k, hk, hkj⟩ := List.mem_map.mp h
      rw [← hkj, hX]
      exact hi k hk
  have hProductPerm (r : (Fin 4 ⊕ J) → ℝ) {l l' : List (Fin 4 ⊕ J)} (h : l.Perm l') :
      C173.Call29.occurrenceProduct r l = C173.Call29.occurrenceProduct r l' := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp only [C173.Call29.occurrenceProduct, ih]
    | swap _ _ _ => simp only [C173.Call29.occurrenceProduct]; ring
    | trans _ _ h h' => exact h.trans h'
  have hZeroIntegral := nativeProfile_single_absent_probe hPSD hLaw (p i) ls hZero
  let F (y : Call34.BrightPath H) := W y * C173.Call29.occurrenceProduct (fun i ↦ y (d i)) w
  have hRep (u : Ω) : C173.Call29.occurrenceProduct (fun j ↦ X u j)
      (List.ofFn p++w.map s) = F (z u) := by
    simp only [List.ofFn_eq_map, observed_occurrence_append, observed_occurrence_map]
    rfl
  have hObs : Measurable (Call34.observe (ι := ι) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  have hState : AEMeasurable (R.stateSegment H) P := R.stateSegment_aemeasurable
    (NNReal.coe_pos.mpr hH)
  have hz : AEMeasurable z P := hObs.comp_aemeasurable hState
  have hν : ν = P.map z := hObs.aemeasurable.map_map_of_aemeasurable hState
  have hFc : Continuous F := (nativeProfileFourBridgeProbe_continuous α a b c).mul
    (observed_occurrence_continuous (fun i ↦ continuous_eval_const (d i)) w)
  change (∫ y, F y ∂ν) = 0
  rw [hν, integral_map hz hFc.measurable.aestronglyMeasurable]
  apply (integral_congr_ae (Eventually.of_forall fun u ↦ (hRep u).symm)).trans
  have hp : (List.ofFn p ++ w.map s).Perm (p i::ls) := by
    rw [List.ofFn_eq_map]
    exact (hPerm.map p).append_right _
  exact (integral_congr_ae (Eventually.of_forall fun u ↦ hProductPerm (fun j ↦ X u j)
    hp)).trans hZeroIntegral

/-- The four measured interior probes kill any original monomial
on at most four slots when one available time slot is a physical
endpoint. Repetition at the endpoints is allowed. -/
theorem nativeProfile_four_bridge_observed_annihilates_endpoint {ι Ω D : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [Fintype D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (d : D → Horizon (H : ℝ)) (w : List D)
    (hInterior : ∀ i, 0 < (a i : ℝ) ∧ (c i : ℝ) < H)
    (h4 : Fintype.card D ≤ 4) (hEnd : ∃ j, (d j : ℝ) = 0 ∨ (d j : ℝ) = H) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    (∫ y, W y * C173.Call29.occurrenceProduct (fun i ↦ y (d i)) w ∂ν) = 0 := by
  classical
  refine nativeProfile_four_bridge_observed_annihilates_of_absent G h16 hα hκ hT R hRi hH
    a b c hab hbc hsep d w ?_
  let D' := {j : D // (d j : ℝ) ≠ 0 ∧ (d j : ℝ) ≠ H}
  have hc' : Fintype.card D' < 4 := by
    obtain ⟨j, hj⟩ := hEnd
    have hh : Fintype.card D' < Fintype.card D := by
      apply Fintype.card_subtype_lt (x := j)
      intro he
      rcases hj with hz | hz
      · exact he.1 hz
      · exact he.2 hz
    exact hh.trans_le h4
  let K (i : Fin 4) (j : D') := brightBridgeCovariance α T (a i) (b i) (c i) (d j.1)
  have hK (i j : Fin 4) (l : D') (hij : i ≠ j) : K i l * K j l = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact bright_bridge_covariance_disjoint α T (hab _) (hbc _) (hsep i j h) (hab _) (hbc _) _
    · rw [mul_comm]
      exact bright_bridge_covariance_disjoint α T (hab _) (hbc _) (hsep j i h) (hab _) (hbc _) _
  obtain ⟨i, hi⟩ := nativeProfile_disjoint_probes_absent_slot K (by simpa using hc') hK
  refine ⟨i, fun j _ ↦ ?_⟩
  by_cases h0 : (d j : ℝ) = 0
  · apply bright_bridge_covariance_before α T (hab _) (hbc _)
    rw [h0]
    exact (hInterior i).1.le
  by_cases h1 : (d j : ℝ) = H
  · apply bright_bridge_covariance_after α T (hab _) (hbc _)
    rw [h1]
    exact (hInterior i).2.le
  exact hi ⟨j, h0, h1⟩

end C173.Call47
