/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Coordinate permutations of independent identically distributed fields

Let `P` be a law on `ι → β` under which the coordinates are independent with common law `ν`, and
let `σ` be a permutation of `ι` that eventually moves every finite set off itself:
for every finite `s`, `σ^[n] '' s` is disjoint from `s` for all large `n`. Then the shift
`ω ↦ ω ∘ σ` preserves `P`, is mixing, and is ergodic.

## Proof

`P` is the product measure `Measure.infinitePi fun _ ↦ ν`, which is invariant under permutations of
the coordinates. The `n`-th iterate of the shift is `ω ↦ ω ∘ σ^[n]`; it maps events depending on
the coordinates in `t` to events depending on the coordinates in `σ^[n] '' t`. For cylinder events
`A` (on `s`) and `B` (on `t`), the coordinate sets `s` and `σ^[n] '' t` are eventually disjoint,
so `A` and the `n`-th preimage of `B` are independent. General measurable events are approximated
by cylinder events in measure.

## Main statements

* `AhlbergHoffman.measurePreserving_comp_perm`
* `AhlbergHoffman.tendsto_measure_inter_preimage_iterate_comp_perm` (mixing)
* `AhlbergHoffman.ergodic_comp_perm`
-/

public section

namespace AhlbergHoffman

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped symmDiff

variable {ι β : Type*} [MeasurableSpace β] {P : Measure (ι → β)} {ν : Measure β}

/-- A law with independent coordinates of common law `ν` is the product measure. -/
theorem eq_infinitePi_of_iIndepFun
    (hind : iIndepFun (fun i (ω : ι → β) ↦ ω i) P)
    (hlaw : ∀ i, HasLaw (fun ω : ι → β ↦ ω i) ν P) :
    P = Measure.infinitePi fun _ : ι ↦ ν := by
  have h := hind.map_fun_eq_infinitePi_map (fun i ↦ measurable_pi_apply i)
  simp only [(hlaw _).map_eq] at h
  simpa using h

/-- Coordinate permutations preserve a law with independent identically distributed
coordinates. -/
theorem measurePreserving_comp_perm [IsProbabilityMeasure ν]
    (hind : iIndepFun (fun i (ω : ι → β) ↦ ω i) P)
    (hlaw : ∀ i, HasLaw (fun ω : ι → β ↦ ω i) ν P) (σ : ι ≃ ι) :
    MeasurePreserving (fun ω : ι → β ↦ ω ∘ σ) P P := by
  rw [eq_infinitePi_of_iIndepFun hind hlaw]
  have heq : (fun ω : ι → β ↦ ω ∘ σ) =
      MeasurableEquiv.piCongrLeft (fun _ : ι ↦ β) σ.symm := by
    funext ω i
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp
  refine ⟨measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ i), ?_⟩
  rw [heq]
  exact Measure.infinitePi_map_piCongrLeft (μ := fun _ : ι ↦ ν) σ.symm

omit [MeasurableSpace β] in
theorem iterate_comp_perm (σ : ι ≃ ι) (n : ℕ) (ω : ι → β) :
    (fun ω : ι → β ↦ ω ∘ σ)^[n] ω = ω ∘ σ^[n] := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ', Function.comp_assoc]

/-- Composition with `τ` maps events on the coordinates `t` to events on the coordinates
`τ '' t`. -/
theorem measurable_comp_cylinderEvents (τ : ι → ι) (t : Set ι) :
    @Measurable _ _ (cylinderEvents (X := fun _ : ι ↦ β) (τ '' t))
      (cylinderEvents (X := fun _ : ι ↦ β) t) (fun ω : ι → β ↦ ω ∘ τ) := by
  rw [measurable_cylinderEvents_iff]
  intro i hi
  exact measurable_cylinderEvent_apply (mem_image_of_mem τ hi)

/-- Events on disjoint sets of coordinates `s` and `σ^[n] '' t` are independent. -/
theorem measure_inter_preimage_iterate_eq_mul [IsProbabilityMeasure ν]
    (hind : iIndepFun (fun i (ω : ι → β) ↦ ω i) P)
    (hlaw : ∀ i, HasLaw (fun ω : ι → β ↦ ω i) ν P) (σ : ι ≃ ι) {s t : Set ι} {n : ℕ}
    (hdisj : Disjoint s (σ^[n] '' t)) {A B : Set (ι → β)}
    (hA : MeasurableSet[cylinderEvents s] A) (hB : MeasurableSet[cylinderEvents t] B) :
    P (A ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B) = P A * P B := by
  have hind' : iIndep (fun i ↦ (‹MeasurableSpace β›).comap (fun ω : ι → β ↦ ω i)) P :=
    (iIndepFun_iff_iIndep _ _ _).1 hind
  have hI := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hind' hdisj
  have hB' : MeasurableSet[cylinderEvents (X := fun _ : ι ↦ β) (σ^[n] '' t)]
      ((fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B) := by
    rw [show (fun ω : ι → β ↦ ω ∘ σ)^[n] = fun ω ↦ ω ∘ σ^[n] from
      funext (iterate_comp_perm σ n)]
    exact measurable_comp_cylinderEvents (σ^[n]) t hB
  rw [(Indep_iff _ _ P).1 hI _ _ hA hB',
    ((measurePreserving_comp_perm hind hlaw σ).iterate n).measure_preimage
      (cylinderEvents_le_pi _ hB).nullMeasurableSet]

/-- **Mixing.** -/
theorem tendsto_measure_inter_preimage_iterate_comp_perm [IsProbabilityMeasure ν]
    (hind : iIndepFun (fun i (ω : ι → β) ↦ ω i) P)
    (hlaw : ∀ i, HasLaw (fun ω : ι → β ↦ ω i) ν P) {σ : ι ≃ ι}
    (hσ : ∀ s : Finset ι, ∀ᶠ n in atTop, Disjoint (σ^[n] '' (s : Set ι)) s)
    {A B : Set (ι → β)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n ↦ P (A ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B)) atTop (𝓝 (P A * P B)) := by
  classical
  have hPeq := eq_infinitePi_of_iIndepFun hind hlaw
  have : IsProbabilityMeasure P := by rw [hPeq]; infer_instance
  have hS := measurePreserving_comp_perm hind hlaw σ
  /- Mixing for cylinder events. -/
  have hres : ∀ s : Finset ι, Measurable[cylinderEvents (X := fun _ : ι ↦ β) (s : Set ι)]
      (Finset.restrict (π := fun _ : ι ↦ β) s) := fun s ↦ by
    rw [@measurable_pi_iff]
    exact fun i ↦ measurable_cylinderEvent_apply (Finset.mem_coe.2 i.property)
  have hcyl : ∀ A' ∈ measurableCylinders (fun _ : ι ↦ β),
      ∀ B' ∈ measurableCylinders (fun _ : ι ↦ β),
      ∀ᶠ n in atTop, P (A' ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B') = P A' * P B' := by
    intro A' hA' B' hB'
    obtain ⟨s, SA, hSA, rfl⟩ := (mem_measurableCylinders A').1 hA'
    obtain ⟨t, SB, hSB, rfl⟩ := (mem_measurableCylinders B').1 hB'
    filter_upwards [hσ (s ∪ t)] with n hn
    rw [Finset.coe_union] at hn
    exact measure_inter_preimage_iterate_eq_mul hind hlaw σ
      (hn.mono (image_mono subset_union_right) subset_union_left).symm (hres s hSA) (hres t hSB)
  /- Approximation by cylinder events. -/
  have hD : ∃ D : Set (Set (ι → β)), D.Countable ∧ D ⊆ measurableCylinders (fun _ : ι ↦ β) ∧
      P (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.2 (univ_mem_measurableCylinders _),
      by simp⟩
  have hcylm : ∀ C ∈ measurableCylinders (fun _ : ι ↦ β), MeasurableSet C := fun C hC ↦ by
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
    exact hS.cylinder s
  rw [← ENNReal.tendsto_toReal_iff (fun n ↦ measure_ne_top P _)
    (ENNReal.mul_ne_top (measure_ne_top P A) (measure_ne_top P B)), ENNReal.toReal_mul,
    Metric.tendsto_atTop]
  intro ε hε
  have hε4 : (0 : ENNReal) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨A', hA'C, hA'⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hD generateFrom_measurableCylinders.symm hA hε4
  obtain ⟨B', hB'C, hB'⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hD generateFrom_measurableCylinders.symm hB hε4
  have hA'm := hcylm A' hA'C
  have hB'm := hcylm B' hB'C
  have eA : P.real (A' ∆ A) < ε / 4 := ENNReal.toReal_lt_of_lt_ofReal hA'
  have eB : P.real (B' ∆ B) < ε / 4 := ENNReal.toReal_lt_of_lt_ofReal hB'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hcyl A' hA'C B' hB'C)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hSn := hS.iterate n
  have hpm : ∀ C, MeasurableSet C →
      MeasurableSet ((fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' C) := fun C hC ↦ hSn.measurable hC
  have hmix : P.real (A' ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B') = P.real A' * P.real B' := by
    rw [measureReal_def, hN n hn, ENNReal.toReal_mul]
    rfl
  have d1 : |P.real (A ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B) -
      P.real (A' ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B')| < ε / 2 := by
    refine (abs_measureReal_sub_le_measureReal_symmDiff
      (hA.inter (hpm B hB)).nullMeasurableSet (hA'm.inter (hpm B' hB'm)).nullMeasurableSet).trans_lt
      ?_
    have hsub : (A ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B) ∆
        (A' ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B') ⊆
        (A' ∆ A) ∪ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' (B' ∆ B) := by
      intro x hx
      simp only [mem_symmDiff, mem_inter_iff, mem_union, mem_preimage] at hx ⊢
      tauto
    have hpre : P.real ((fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' (B' ∆ B)) = P.real (B' ∆ B) :=
      hSn.measureReal_preimage (hB'm.symmDiff hB).nullMeasurableSet
    calc _ ≤ P.real ((A' ∆ A) ∪ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' (B' ∆ B)) :=
          measureReal_mono hsub
      _ ≤ P.real (A' ∆ A) + P.real ((fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' (B' ∆ B)) :=
          measureReal_union_le _ _
      _ < ε / 2 := by rw [hpre]; linarith
  have d2 : |P.real A' * P.real B' - P.real A * P.real B| ≤ ε / 2 := by
    have hA1 : |P.real A' - P.real A| ≤ P.real (A' ∆ A) :=
      abs_measureReal_sub_le_measureReal_symmDiff hA'm.nullMeasurableSet hA.nullMeasurableSet
    have hB1 : |P.real B' - P.real B| ≤ P.real (B' ∆ B) :=
      abs_measureReal_sub_le_measureReal_symmDiff hB'm.nullMeasurableSet hB.nullMeasurableSet
    have hb0 : 0 ≤ P.real B' := measureReal_nonneg
    have hb1 : P.real B' ≤ 1 := measureReal_le_one
    have ha0 : 0 ≤ P.real A := measureReal_nonneg
    have ha1 : P.real A ≤ 1 := measureReal_le_one
    have h1 : |(P.real A' - P.real A) * P.real B'| ≤ ε / 4 := by
      rw [abs_mul, abs_of_nonneg hb0]
      calc _ ≤ |P.real A' - P.real A| * 1 := mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
        _ ≤ ε / 4 := by linarith
    have h2 : |P.real A * (P.real B' - P.real B)| ≤ ε / 4 := by
      rw [abs_mul, abs_of_nonneg ha0]
      calc _ ≤ 1 * |P.real B' - P.real B| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
        _ ≤ ε / 4 := by linarith
    calc _ = |(P.real A' - P.real A) * P.real B' + P.real A * (P.real B' - P.real B)| := by
          ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ ε / 2 := by linarith
  have hreal : (P (A ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B)).toReal =
      P.real (A ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B) := rfl
  rw [Real.dist_eq, hreal, ← measureReal_def, ← measureReal_def]
  calc _ ≤ |P.real (A ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B) -
        P.real (A' ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' B')| +
        |P.real A' * P.real B' - P.real A * P.real B| := by
        rw [← hmix]
        exact abs_sub_le _ _ _
    _ < ε := by linarith

/-- **Ergodicity of coordinate permutations.** If the coordinates are independent and identically
distributed under `P`, and `σ` eventually moves every finite set of coordinates off itself, then
`ω ↦ ω ∘ σ` is ergodic. -/
theorem ergodic_comp_perm [IsProbabilityMeasure ν]
    (hind : iIndepFun (fun i (ω : ι → β) ↦ ω i) P)
    (hlaw : ∀ i, HasLaw (fun ω : ι → β ↦ ω i) ν P) {σ : ι ≃ ι}
    (hσ : ∀ s : Finset ι, ∀ᶠ n in atTop, Disjoint (σ^[n] '' (s : Set ι)) s) :
    Ergodic (fun ω : ι → β ↦ ω ∘ σ) P := by
  have : IsProbabilityMeasure P := by rw [eq_infinitePi_of_iIndepFun hind hlaw]; infer_instance
  have hpres := measurePreserving_comp_perm hind hlaw σ
  refine ⟨hpres, ⟨fun s hs hinv ↦ ?_⟩⟩
  let t := toMeasurable P s
  have ht : t =ᵐ[P] s := hs.toMeasurable_ae_eq
  have hpre (n : ℕ) : (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' t =ᵐ[P] s :=
    ((hpres.iterate n).quasiMeasurePreserving.preimage_ae_eq ht).trans
      (hpres.quasiMeasurePreserving.preimage_iterate_ae_eq n hinv)
  have hmix := tendsto_measure_inter_preimage_iterate_comp_perm hind hlaw hσ
    (measurableSet_toMeasurable P s) (measurableSet_toMeasurable P s)
  have hconstant (n : ℕ) : P (t ∩ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' t) = P s := by
    apply measure_congr
    filter_upwards [ht, hpre n] with ω hω₁ hω₂
    change (ω ∈ t ∧ ω ∈ (fun ω : ι → β ↦ ω ∘ σ)^[n] ⁻¹' t) ↔ ω ∈ s
    rw [hω₁, hω₂, and_self]
  have heq : P s = P s * P s := by
    have constantLimit : Tendsto (fun _ : ℕ ↦ P s) atTop (𝓝 (P t * P t)) :=
      hmix.congr hconstant
    simpa only [measure_congr ht] using tendsto_nhds_unique tendsto_const_nhds constantLimit
  have hreal : P.real s = P.real s * P.real s := by
    conv_lhs => rw [measureReal_def, heq, ENNReal.toReal_mul]
    rfl
  have h01 : P.real s = 0 ∨ P.real s = 1 := by
    have : P.real s * (P.real s - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [EventuallyEmptyOrUniv, eventuallyConst_pred]
  rcases h01 with h | h
  · right
    exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top P s)).1 h)
  · left
    have h1 : P s = 1 := by
      rw [← ofReal_measureReal (measure_ne_top P s), h, ENNReal.ofReal_one]
    exact (mem_ae_iff_prob_eq_one₀ hs).2 h1

end AhlbergHoffman
