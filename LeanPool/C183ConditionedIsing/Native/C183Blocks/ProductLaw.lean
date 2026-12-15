/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Blocks.Geometry
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Disjoint physical reads have the true joint fair product law,
not merely the covariance supplied by the cubic moment theorem. -/

@[expose] public section

namespace C183Blocks
noncomputable section

open Classical Finset MeasureTheory ProbabilityTheory C183Fair C183Gradient C183Screened in
open scoped ENNReal in
/-- The uniform measure on the two Boolean marks. -/
def literalFairBitMeasure : Measure Bool := Measure.uniformOfFinset univ

open Classical Finset MeasureTheory ProbabilityTheory C183Fair C183Gradient C183Screened in
open scoped ENNReal in
instance literalFairBitProbability : IsProbabilityMeasure literalFairBitMeasure := by
  constructor
  unfold literalFairBitMeasure
  rw [Measure.uniformOfFinset_apply]
  simp only [Bool.univ_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Bool.eq_false_or_eq_true_self, filter_true, Fintype.univ_bool, mem_singleton,
    Bool.true_eq_false, not_false_eq_true, card_insert_of_notMem, card_singleton,
    Nat.reduceAdd, Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

open Classical Finset MeasureTheory ProbabilityTheory C183Fair C183Gradient C183Screened in
open scoped ENNReal in
theorem actual_fair_bit_singleton (x : Bool) :
    literalFairBitMeasure {x} = (1/2:ℝ≥0∞) := by
  unfold literalFairBitMeasure
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ _)]
  norm_num

open Classical Finset MeasureTheory ProbabilityTheory C183Fair C183Gradient C183Screened in
open scoped ENNReal in
/-- The product measure of independent uniform Boolean marks indexed by `I`. -/
def literalFairWordMeasure (I : Type*) [Fintype I] : Measure (I→Bool) :=
  Measure.pi (fun _ : I=>literalFairBitMeasure)

open Classical Finset MeasureTheory ProbabilityTheory C183Fair C183Gradient C183Screened in
open scoped ENNReal in
instance literalFairWordProbability (I : Type*) [Fintype I] :
    IsProbabilityMeasure (literalFairWordMeasure I) := by
  unfold literalFairWordMeasure
  infer_instance

open Classical Finset MeasureTheory ProbabilityTheory C183Fair C183Gradient C183Screened in
open scoped ENNReal in
theorem actual_fair_word_singleton {I : Type*} [Fintype I] (x : I → Bool) :
    literalFairWordMeasure I {x}=(1/2:ℝ≥0∞)^(Fintype.card I) := by
  unfold literalFairWordMeasure
  rw [Measure.pi_singleton]
  simp [actual_fair_bit_singleton]

open Classical Finset MeasureTheory ProbabilityTheory C183Fair C183Gradient C183Screened in
open scoped ENNReal in
theorem literal_fair_word_integral {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F : (I → Bool) → E) :
    (∫ a, F a ∂literalFairWordMeasure I)=
      ∑ a : I→Bool, ((1/2:ℝ)^(Fintype.card I)) • F a := by
  have h : Integrable F (literalFairWordMeasure I) := by
    rw [←integrableOn_univ]
    exact IntegrableOn.of_finite Set.finite_univ
  rw [integral_fintype h]
  apply sum_congr rfl
  intro a _
  rw [Measure.real_def,actual_fair_word_singleton,ENNReal.toReal_pow]
  norm_num

open Classical Finset MeasureTheory ProbabilityTheory C183Fair C183Gradient C183Screened in
open scoped ENNReal in
theorem actual_grid_fairMean_is_integral {L : ℕ} [NeZero L] (F : (Site L → Bool) → ℝ) :
    fairMean F=∫ a,F a ∂literalFairWordMeasure (Site L) := by
  rw [fair_mean_uniform_word,literal_fair_word_integral]
  apply sum_congr (by ext x; simp)
  intro _ _
  simp [smul_eq_mul]

open Classical Finset MeasureTheory ProbabilityTheory C183Fair C183Gradient C183Screened in
open scoped ENNReal in
theorem actual_grid_fairEvent_is_measure {L : ℕ} [NeZero L] (P : (Site L → Bool) → Prop) :
    gridEvent (fun _=>fairMark) P=(literalFairWordMeasure (Site L)).real {w | P w} := by
  change fairMean (fun a=>if P a then 1 else 0)=_
  rw [actual_grid_fairMean_is_integral]
  have ms : MeasurableSet {w : Site L→Bool | P w} := (Set.toFinite _).measurableSet
  simpa [Set.indicator] using
    (integral_indicator_const (μ:=literalFairWordMeasure (Site L)) (s_meas:=ms) (1:ℝ))

open Classical Finset MeasureTheory ProbabilityTheory C183Fair C183Gradient C183Screened in
open scoped ENNReal in
theorem fair_word_restriction_injective_map {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J) :
    (literalFairWordMeasure J).map (fun a : J→Bool=>fun i : I=>a (e i))=
      literalFairWordMeasure I := by
  apply Measure.ext_of_singleton
  intro w
  have m : Measurable (fun a : J→Bool=>fun i : I=>a (e i)) := measurable_of_finite _
  rw [Measure.map_apply m (MeasurableSet.singleton _),actual_fair_word_singleton]
  let S : Finset J := univ.map e
  let f (j : J) : Set Bool := if h : ∃ i,e i=j then {w (Classical.choose h)} else Set.univ
  have fe (i : I) : f (e i)={w i} := by
    unfold f
    let h : ∃ k,e k=e i := ⟨i,rfl⟩
    rw [dite_eq_left h]
    rw [e.injective (Classical.choose_spec h)]
  have pre : (fun a : J→Bool=>fun i : I=>a (e i)) ⁻¹' {w}=(S:Set J).pi f := by
    ext a
    constructor
    · intro Ha
      have aeq : (fun i=>a (e i))=w := Set.mem_singleton_iff.mp Ha
      intro j hj
      have hr : ∃ i,e i=j := by
        obtain ⟨i,_,eq⟩ := Finset.mem_map.mp hj
        exact ⟨i,eq⟩
      obtain ⟨i,rfl⟩ := hr
      rw [fe]
      exact Set.mem_singleton_iff.mpr (congrFun aeq i)
    · intro Ha
      apply Set.mem_singleton_iff.mpr
      funext i
      have hi : e i∈(S:Set J) := Finset.mem_map.mpr ⟨i,mem_univ _,rfl⟩
      have q := Ha (e i) hi
      rw [fe] at q
      exact Set.mem_singleton_iff.mp q
  rw [pre]
  unfold literalFairWordMeasure
  rw [Measure.pi_pi_finset]
  have each (j : J) (hj : j∈S) : literalFairBitMeasure (f j)=(1/2:ℝ≥0∞) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    rw [fe,actual_fair_bit_singleton]
  rw [prod_congr rfl each,prod_const]
  simp [S]

open Classical Finset MeasureTheory ProbabilityTheory C183Fair C183Gradient C183Screened in
open scoped ENNReal in
theorem fair_word_product_regroup {I J : Type*} [Fintype I] [Fintype J] :
    (literalFairWordMeasure (I×J)).map (fun a : (I×J)→Bool=>fun i j=>a (i,j))=
      Measure.pi (fun _ : I=>literalFairWordMeasure J) := by
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton _)]
  have eq : (fun a : (I×J)→Bool=>fun i j=>a (i,j)) ⁻¹' {w}={fun x : I×J=>w x.1 x.2} := by
    ext a
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro aeq
      funext ⟨i,j⟩
      exact congrFun (congrFun aeq i) j
    · intro aeq
      funext i j
      exact congrFun aeq (i,j)
  rw [eq,actual_fair_word_singleton,Measure.pi_singleton]
  simp only [actual_fair_word_singleton,prod_const,card_univ,Fintype.card_prod,←pow_mul]
  rw [Nat.mul_comm]

variable {L b : ℕ} [NeZero L]

open Classical Finset MeasureTheory ProbabilityTheory C183Fair C183Gradient C183Screened in
open scoped ENNReal in
theorem literal_physical_block_joint_product_law :
    (literalFairWordMeasure (Site L)).map (fun a=>readPhysicalBlock (L:=L) (b:=b) a)=
      Measure.pi (fun _ : BlockIndex L b=>literalFairWordMeasure (LocalVertex b)) := by
  let e : BlockIndex L b×LocalVertex b ↪ Site L :=
    ⟨fun z=>placedVertex z.1 z.2,actual_placed_vertex_injective⟩
  let f := fun a : Site L→Bool=>fun z : BlockIndex L b×LocalVertex b=>a (e z)
  let g := fun a : (BlockIndex L b×LocalVertex b)→Bool=>fun i j=>a (i,j)
  change (literalFairWordMeasure (Site L)).map (g∘f)=_
  rw [←Measure.map_map (measurable_of_finite g) (measurable_of_finite f)]
  rw [show (literalFairWordMeasure (Site L)).map f=
    literalFairWordMeasure (BlockIndex L b×LocalVertex b)
    from fair_word_restriction_injective_map e]
  exact fair_word_product_regroup

end
end C183Blocks
