/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzlMaskedRank

/-! Haar invariance of the iid field under arbitrary bit translations.
Push it through the actual surjection to identify the whole mark vector
as uniform; no independence of XORs is posited. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Family MeasureTheory Set
open scoped ENNReal
/-- Uniform measure obtained by dividing counting measure by the finite cardinality. -/
def fair (X : Type*) [Fintype X] [MeasurableSpace X] : Measure X :=
  (Fintype.card X:ℝ≥0∞)⁻¹ • Measure.count
theorem fair_atom {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] (x : X) :
    fair X {x}=(Fintype.card X:ℝ≥0∞)⁻¹ := by simp [fair]
instance {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X] :
    IsProbabilityMeasure (fair X) where
  measure_univ := by simp [fair,Measure.count_apply_finite,ENNReal.inv_mul_cancel]
theorem iid_add (k : ℕ) (v : Env k) : MeasurePreserving (fun w : Env k => w+v) (iid k) (iid k) := by
  have a (i : ℤ) : (wordLaw k).map (fun z => z+v i)=wordLaw k := by
    apply Measure.ext_of_singleton;intro x
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have e : (fun z => z + v i) ⁻¹' {x} = {x - v i} := by
      ext s
      change s + v i = x ↔ s = x - v i
      exact eq_sub_iff_add_eq.symm
    simp [e,wordLaw]
  refine ⟨Measurable.of_eval (fun _ => (measurable_pi_apply _).add_const _),?_⟩
  exact (Measure.infinitePi_map_pi _ (fun i => measurable_of_countable (fun z :
    Word k => z+v i))).trans (by simp_rw [a];rfl)
theorem uniform_push {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [MeasurableSpace X]
    [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [Fintype Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X →+ Y) (onto : Function.Surjective T) (mt : Measurable T)
    (pres : ∀ v : X, MeasurePreserving (fun x => x+v) μ μ) : μ.map T=fair Y := by
  classical
  let ν := μ.map T
  have prob : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    mt.aemeasurable).mpr inferInstance
  apply Measure.ext_of_singleton;intro b
  have atom (y : Y) : ν {y}=ν {b} := by
    obtain ⟨v,hv⟩ := onto (b-y)
    rw [show ν {y}=μ (T ⁻¹' {y}) from Measure.map_apply mt (measurableSet_singleton _),
      show ν {b}=μ (T ⁻¹' {b}) from Measure.map_apply mt (measurableSet_singleton _)]
    have eq : (fun x => x+v) ⁻¹' (T ⁻¹' {b})=T ⁻¹' {y} := by
      ext x;change T (x+v)=b ↔ T x=y
      rw [map_add,hv];have e : y+(b-y)=b := by abel
      exact ⟨fun h => add_right_cancel (h.trans e.symm),fun h => h ▸ e⟩
    rw [←eq];exact (pres v).measure_preimage (mt (measurableSet_singleton b)).nullMeasurableSet
  have h := MeasureTheory.sum_measure_singleton (μ:=ν) (s:=Finset.univ)
  simp only [atom,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.coe_univ,measure_univ] at h
  rw [fair_atom]
  change ν {b}=_
  have hc : (Fintype.card Y:ℝ≥0∞)≠0 := by simp
  calc
    _ = ((Fintype.card Y:ℝ≥0∞)⁻¹*(Fintype.card
      Y:ℝ≥0∞))*ν {b} := by rw [ENNReal.inv_mul_cancel hc (by simp),one_mul]
    _ = _ := by rw [mul_assoc,h,mul_one]
/-- Read protected words and selected parity bits simultaneously from an environment. -/
def observe (k : ℕ) (S A : Finset ℤ) : Env k →+ (A→Word k) × (S→F₂) where
  toFun w := (fun i => w i,fun r => digit k w r)
  map_zero' := by ext1 <;> first | rfl | exact funext (fun r => (parity k).map_zero)
  map_add' w v := Prod.ext rfl (funext (fun r => digit_add k w v r))
theorem observe_meas (k : ℕ) (S A : Finset ℤ) : Measurable (observe k S A) :=
  (Measurable.of_eval (fun i : A => measurable_pi_apply i.val)).prodMk
    (Measurable.of_eval (fun r : S => digit_meas k r))
theorem uniform_marks (k : ℕ) (S A : Finset ℤ) (hA : A.card < 2 * (k + 1)) :
    (iid k).map (observe k S A) = fair ((A → Word k) × (S → F₂)) :=
  uniform_push _ _ (paired_surjective k S A hA) (observe_meas ..) (iid_add k)
theorem only_a_marks (k : ℕ) (A : Finset ℤ) :
    (iid k).map (observe k ∅ A)=fair ((A→Word k) × ((∅ : Finset ℤ)→F₂)) := by
  apply uniform_push _ _ _ (observe_meas ..) (iid_add k)
  rintro ⟨a,b⟩
  refine ⟨fun i => if hi : i∈A then a ⟨i,hi⟩ else 0,Prod.ext ?_ (Subsingleton.elim _ _)⟩
  funext i;change (if hi : i.val∈A then a ⟨i.val,hi⟩ else 0)=_
  simp [i.property]
end A62U12.Ideal
