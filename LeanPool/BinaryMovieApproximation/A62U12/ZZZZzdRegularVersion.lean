/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzcOneSidedTraces

/-! A measurable regularization using rational traces only. Every output,
including on the exceptional set, is right continuous and has left
limits. On good traces the value at a jump is selected on the right. -/

@[expose] public section
noncomputable section


namespace A62U12.Path
open Set MeasureTheory Filter
open scoped ENNReal Topology
variable {S : Type*}
/-- At each time the path is constant immediately to the right and has a constant left germ. -/
def stepRegular (f : ℝ → S) := ∀ t : ℝ,
    (∃ b : ℝ,t<b ∧ ∀ s,t≤s→s<b→f s=f t) ∧ (∃ a : ℝ,a<t ∧ ∃ y,∀ s,a<s→s<t→f s=y)
open scoped Classical in
/-- Choose the right-germ values of rationally bounded-change paths, using the seed otherwise. -/
def regularize (seed : S) (f : ℝ → S) (t : ℝ) : S := if h : rationalGood f then
    ((interval_germs f h t (t+1) (by linarith)).1).choose else seed
theorem regularize_germ (seed : S) {f : ℝ → S} (good : rationalGood f) (t : ℝ) :
    rightGerm f t (regularize seed f t) := by
  simp only [regularize,dite_eq_left good];exact Exists.choose_spec _
theorem paths_regular (seed : S) (f : ℝ → S) : stepRegular (regularize seed f) := by
  intro t;by_cases h : rationalGood f
  · obtain ⟨b,tb,ub⟩ := regularize_germ seed h t
    obtain ⟨y,a,at',ua⟩ := (interval_germs f h (t-1) t (by linarith)).2
    refine ⟨⟨b,tb,?_⟩,⟨a,at',y,?_⟩⟩
    · intro s ts sb
      exact right_unique (regularize_germ seed h s) ⟨b,sb,fun q sq qb => ub q
        (lt_of_le_of_lt ts sq) qb⟩
    · intro s as' st;obtain ⟨b,sb,bt⟩ := exists_rat_btwn st
      exact right_unique (regularize_germ seed h s) ⟨b,sb,fun q sq qb => ua q
        (by exact_mod_cast as'.trans sq) ((by exact_mod_cast qb : (q:ℝ)<b).trans bt)⟩
  · refine ⟨⟨t+1,by linarith,?_⟩,⟨t-1,by linarith,seed,?_⟩⟩ <;> intros <;> simp [regularize,h]
theorem cadlag_of_stepRegular [TopologicalSpace S] {f : ℝ → S} (h : stepRegular f) (t : ℝ) :
    ContinuousWithinAt f (Ici t) t ∧ ∃ y,Tendsto f (𝓝[<] t) (𝓝 y) := by
  obtain ⟨⟨b,tb,hr⟩,a,at',y,hl⟩ := h t
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds tb)] with s ts sb
    exact (hr s ts sb).symm
  · refine ⟨y,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds at')] with s st as'
    exact (hl s as' st).symm
variable [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S]
omit [Fintype S] in
theorem germ_meas (t : ℝ) (y : S) : MeasurableSet {f : ℝ→S | rightGerm f t y} := by
  classical
  simp only [rightGerm,ofPred_exists]
  apply MeasurableSet.iUnion;intro b
  by_cases tb : t<(b:ℝ)
  · simp only [tb,true_and,ofPred_forall]
    apply MeasurableSet.iInter;intro q
    by_cases hq : t < (q : ℝ)
    · by_cases qb : q < b
      · have hm : Measurable (fun f : ℝ → S => f (q : ℝ) ∈ ({y} : Set S)) :=
          measurableSet_setOfPred.mp
            ((measurable_pi_apply (X := fun _ : ℝ => S) (q : ℝ)) (measurableSet_singleton y))
        simpa [hq, qb] using hm
      · simp [hq, qb]
    · simp [hq]
  · simp [tb]
omit [Fintype S] in
theorem regularize_meas [Finite S] (seed : S) : Measurable (regularize seed) := by
  let : Fintype S := Fintype.ofFinite S
  classical
  apply Measurable.of_eval;intro t;apply measurable_to_countable';intro x
  let G := {f : ℝ→S | rationalGood f}
  have e : (fun f => regularize seed f t) ⁻¹' {x} = (G ∩ {f | rightGerm f t x}) ∪
      (Gᶜ ∩ {_f : ℝ→S | seed=x}) := by
    ext f;change regularize seed f t=x ↔ (rationalGood f ∧ _) ∨ (¬rationalGood f ∧ seed=x)
    by_cases h : rationalGood f
    · simp only [h,true_and,not_true_eq_false,false_and,or_false,mem_ofPred_eq]
      exact ⟨fun ex => ex ▸ regularize_germ seed h t,fun hg => right_unique
        (regularize_germ seed h t) hg⟩
    · simp [h,regularize]
  rw [e];
  exact (good_meas.inter (germ_meas t x)).union (good_meas.compl.inter (MeasurableSet.const _))
end A62U12.Path
