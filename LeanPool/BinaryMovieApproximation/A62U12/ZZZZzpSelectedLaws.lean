/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzoRegisterLaw

/-! Full product measure on an arbitrary selected subarray, including infinitely
many B visits and fewer than 2r prespecified A visits. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory A62U12.Mark A62U12.Bridge A62U12.Family A62U12.Accuracy Set
open scoped ENNReal NNReal
instance : IsProbabilityMeasure expLaw where
  measure_univ := by
    rw [expLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      time_integral age (by unfold age; fun_prop) age_int (fun t _ => (Real.exp_pos _).le)]
    exact_mod_cast
      (by rw [show (∫ t, age t ∂posVol) = 1 from age_areas.1, ENNReal.ofReal_one] :
        ENNReal.ofReal (∫ t, age t ∂posVol) = 1)
theorem exp_mean : (∫⁻ t : ℝ≥0,(t:ℝ≥0∞) ∂expLaw)=1 := by
  rw [expLaw,lintegral_withDensity_eq_lintegral_mul _ (by unfold lift age;fun_prop) (by fun_prop)]
  simpa [mul_comm] using origin_exp_mass
/-- Integer sites having the specified phase in a finite set of indices. -/
def colorSites (b : Bool) (I : Finset Ix) := (I.filter (fun i => i.1=b)).image Prod.snd
theorem selected_colors (I : Finset Ix) : selected (colorSites false I) (colorSites true I)=I := by
  ext i
  have recover (b : Bool) (j : Ix) (hj : j.1 = b) : indexEmb b j.2 = j := by
    change (b, j.2) = j
    exact Prod.ext hj.symm rfl
  have mapped (b : Bool) : i ∈ (colorSites b I).map (indexEmb b) ↔ i ∈ I ∧ i.1 = b := by
    constructor
    · intro h
      obtain ⟨z, hz, he⟩ := Finset.mem_map.mp h
      change z ∈ (I.filter (fun j => j.1 = b)).image Prod.snd at hz
      obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp hz
      obtain ⟨mem, hjb⟩ := Finset.mem_filter.mp hj
      have eq : j = i := (recover b j hjb).symm.trans ((congrArg (indexEmb b) hjz).trans he)
      exact eq ▸ ⟨mem, hjb⟩
    · rintro ⟨hi, hib⟩
      apply Finset.mem_map.mpr
      refine ⟨i.2, ?_, recover b i hib⟩
      change i.2 ∈ (I.filter (fun j => j.1 = b)).image Prod.snd
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hib⟩, rfl⟩
  change i ∈ (colorSites false I).map (indexEmb false) ∪
    (colorSites true I).map (indexEmb true) ↔ i ∈ I
  rw [Finset.mem_union, mapped, mapped]
  cases i.1 <;> simp
theorem low_order_rectangle (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (I : Finset Ix)
    (low : (colorSites true I) = ∅ ∨ (colorSites false I).card < 2 * (k + 1))
    (E : Ix → Set ℝ≥0) (mE : ∀ i, MeasurableSet (E i)) :
    indexed k c hc ((I : Set Ix).pi E) = ∏ i ∈ I, expLaw (E i) := by
  simpa only [selected_colors] using
    camouflage k c hc (colorSites false I) (colorSites true I) low E mE
theorem indexed_restriction (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (U : Set Ix)
    (low : ∀ I : Finset Ix,(I:Set Ix) ⊆ U → colorSites true I=∅ ∨
      (colorSites false I).card<2*(k+1)) :
    (indexed k c hc).map U.domRestrict=Measure.infinitePi (fun _ : U => expLaw) := by
  classical
  apply Measure.eq_infinitePi;intro s t ht
  let I := s.map (Function.Embedding.subtype (· ∈ U))
  let E i := if hi : i ∈ U then if (⟨i, hi⟩ : U) ∈ s then t ⟨i, hi⟩ else univ else univ
  have e (i : U) (hi : i ∈ s) : E i.val = t i := by simp [E, i.property, hi]
  have eq : U.domRestrict ⁻¹' ((s:Set U).pi t)=(I:Set Ix).pi E := by
    ext v;constructor
    · intro h i hi;obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact (e j hj).symm ▸ h j hj
    · intro h j hj
      rw [← e j hj]; exact h j.val (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
  have mE (i) : MeasurableSet (E i) := by
    unfold E
    split
    · split
      · exact ht _ ‹_ ∈ s›
      · exact MeasurableSet.univ
    · exact MeasurableSet.univ
  have md : Measurable (U.domRestrict : Holds → U→ℝ≥0) := Measurable.of_eval (fun j :
    U => measurable_pi_apply j.val)
  rw [Measure.map_apply md (.pi s.countable_toSet ht),eq,
    low_order_rectangle k c hc I (low I (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact j.property)) E mE, Finset.prod_map]
  exact Finset.prod_congr rfl (fun j hj => congrArg expLaw (e j hj))
theorem order_bound (k : ℕ) (I : Finset Ix) (h : I.card ≤ 2 * (k + 1)) :
    colorSites true I = ∅ ∨ (colorSites false I).card < 2 * (k + 1) := by
  by_cases e : colorSites true I = ∅
  · exact Or.inl e
  · right; obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp e
    obtain ⟨p, hp, _⟩ := Finset.mem_image.mp hi
    have pt := Finset.mem_filter.mp hp
    have strict : I.filter (fun q => q.1 = false) ⊂ I :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun eq => by
          have z : p ∈ I.filter (fun q => q.1 = false) := by rw [eq]; exact pt.1
          have b := (Finset.mem_filter.mp z).2; rw [pt.2] at b; contradiction⟩
    exact (Finset.card_image_le.trans_lt (Finset.card_lt_card strict)).trans_le h
theorem indexed_marginal (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (i : Ix) :
    (indexed k c hc).map (fun v => v i)=expLaw := by
  classical
  ext E hE;let I := ({i}:Finset Ix)
  have H := low_order_rectangle k c hc I (order_bound k I
    (by simp [I];omega)) (fun _ => E) (fun _ => hE)
  rw [Measure.map_apply (measurable_pi_apply i) hE];simpa [I] using H
end A62U12.Ideal
