/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183BiasLimit.CurrentBlocks
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the majority-minus window, the actual vertical current is
exactly the signed count of occupied physical right-angle triples,
not an independent count chosen to match its variance. -/

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
namespace C183Rare
variable {L b : ℕ} [NeZero L]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The Bernoulli parameter zero as an element of the unit interval. -/
def zeroBias : I := ⟨0,by constructor <;> norm_num⟩

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- Every mark at an index in `s` is true. -/
def allOn {A : Type*} (s : Finset A) (a : A → Bool) : Prop :=
  ∀ i∈s,a i=true

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The real-valued indicator that all marks indexed by `s` are true. -/
def rareHit {A : Type*} (s : Finset A) (a : A → Bool) : ℝ :=
  if allOn s a then 1 else 0

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
theorem literal_all_on_measure {A : Type*} [Fintype A] (p : I) (s : Finset A) :
    (biasedWords p A).real {a | allOn s a}=(p:ℝ)^s.card := by
  have q : {a | allOn s a}=(↑s : Set A).pi (fun _=>({true}:Set Bool)) := by
    ext a
    simp [allOn,Set.pi]
  rw [q,Measure.real_def,biasedWords,Measure.pi_pi_finset,ENNReal.toReal_prod]
  simp

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem zero_center (v : Bool) : centered zeroBias v=2*(if v then 1 else 0) := by
  cases v <;> norm_num [centered,zeroBias,C183X.spin]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem prod_bit {A : Type*} (s : Finset A) (a : A → Bool) :
    (∏ i∈s,(if a i then (1:ℝ) else 0))=rareHit s a := by
  by_cases h : allOn s a
  · simp only [rareHit,h,ite_true]
    apply prod_eq_one
    intro i hi
    simp [h i hi]
  · simp only [rareHit,h,ite_false]
    obtain ⟨i,hi,f⟩ : ∃ i∈s,a i=false := by
      unfold allOn at h
      push Not at h
      simpa using h
    apply prod_eq_zero hi
    simp [f]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
omit [NeZero L] in
theorem actual_rare_triple_weight (L3 : 3 ≤ L) (j : Site L × Corner) (a : Site L → Bool) :
    cubicTerm zeroBias j a=cubicSign j.2*rareHit (physicalTriple j.1 j.2) a := by
  unfold cubicTerm character
  simp_rw [zero_center,prod_mul_distrib,prod_const,physical_triple_count_three L3,prod_bit]
  ring

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
theorem actual_vertical_is_signed_rare_count (L3 : 3 ≤ L) (a : Site L → Bool) :
    verticalCurrent (curryMarks a)=
      ∑ j : Site L×Corner,cubicSign j.2*rareHit (physicalTriple j.1 j.2) a := by
  rw [current_sum_of_centered L3 zeroBias]
  simp_rw [actual_rare_triple_weight L3]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The origin and omitted corner indexing a local three-site pattern. -/
abbrev LocalKey (b : ℕ) := LocalOrigin b×Corner

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The three local vertices obtained from the four corners by removing the indexed corner. -/
def localTriple (j : LocalKey b) : Finset (LocalVertex b) :=
  (univ.erase j.2).image (localCornerVertex j.1)

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
omit [NeZero L] in
private theorem local_placed_triple (k : BlockIndex L b) (j : LocalKey b) :
    (localTriple j).image (placedVertex k)=physicalTriple (placedOrigin k j.1) j.2 := by
  unfold localTriple physicalTriple
  rw [image_image]
  congr 1
  funext d
  exact (physical_placed_origin_corner k j.1 d).symm

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private def baseBlock (b : ℕ) (hb : 3 ≤ b) : BlockIndex b b := by
  have h0 : 0<b := by omega
  exact ⟨⟨0,by simp [Nat.div_self h0]⟩,⟨0,by simp [Nat.div_self h0]⟩⟩

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
omit [NeZero L] in
theorem local_rare_triple_card (b3 : 3 ≤ b) (j : LocalKey b) :
    (localTriple j).card=3 := by
  let : NeZero b := ⟨by omega⟩
  let k := baseBlock b b3
  have inj : Function.Injective (placedVertex k) := by
    intro i j h
    have q : (k,i)=(k,j) := actual_placed_vertex_injective (L:=b) h
    exact congrArg Prod.snd q
  rw [←card_image_of_injective (localTriple j) inj,local_placed_triple,
    physical_triple_count_three b3]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
omit [NeZero L] in
theorem local_rare_triple_injective (b3 : 3 ≤ b) : Function.Injective (localTriple (b:=b)) := by
  let : NeZero b := ⟨by omega⟩
  let k := baseBlock b b3
  intro i j q
  have h := congrArg (Finset.image (placedVertex k)) q
  simp only [local_placed_triple] at h
  have e : (placedOrigin k i.1,i.2)=(placedOrigin k j.1,j.2) :=
    true_physical_triple_label_injective b3 h
  have q : (k,i.1)=(k,j.1) :=
    actual_placed_origin_injective (L:=b) (congrArg Prod.fst e)
  have h₂ : i.2=j.2 := congrArg (fun x : Site b×Corner=>x.2) e
  exact Prod.ext (congrArg Prod.snd q) h₂

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
omit [NeZero L] in
theorem local_block_exact_signed_rare (b3 : 3 ≤ b) (a : LocalVertex b → Bool) :
    localCenteredBlock zeroBias a=∑ j : LocalKey b,cubicSign j.2*rareHit (localTriple j) a := by
  let : NeZero b := ⟨by omega⟩
  let k := baseBlock b b3
  rw [Fintype.sum_prod_type]
  unfold localCenteredBlock
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro d _
  let key : LocalKey b := (j,d)
  have inj : Function.Injective (localCornerVertex j) := by
    intro s t h
    apply true_physical_corner_injective b3 (placedOrigin k j)
    rw [physical_placed_origin_corner,physical_placed_origin_corner,h]
  have hp : (univ.erase d : Finset Corner).card=3 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_prod,Fintype.card_bool]
  have w : rareHit (localTriple key) a=
      ∏ s∈univ.erase d,(if a (localCornerVertex j s) then (1:ℝ) else 0) := by
    rw [←prod_bit]
    unfold localTriple key
    exact prod_image (fun _ _ _ _ h=>inj h)
  change _=cubicSign d*rareHit (localTriple key) a
  rw [w]
  simp_rw [zero_center,prod_mul_distrib,prod_const,hp]
  ring

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- Error at the real seam is bounded by the probability of any omitted
occupied actual triple; no independence is used across that seam. -/
theorem actual_rare_seam_event (L3 : 3 ≤ L) (p : I) (b : ℕ) :
    (biasedWords p (Site L)).real {a |
      verticalCurrent (curryMarks a)≠centeredSubset zeroBias (keptOrigins L b) a}≤
      4*((seamOrigins L b).card:ℝ)*(p:ℝ)^3 := by
  let S := seamOrigins L b
  let E (j : ↥S×Corner) : Set (Site L→Bool) := {a | allOn (physicalTriple j.1.val j.2) a}
  have sub : {a | verticalCurrent (curryMarks a)≠centeredSubset zeroBias (keptOrigins L b) a} ⊆
      ⋃ j,E j := by
    intro a ha
    by_contra no
    have none (j : Site L×Corner) (hj : j∈S×ˢ(univ : Finset Corner)) :
        ¬allOn (physicalTriple j.1 j.2) a := by
      intro h
      apply no
      exact Set.mem_iUnion.mpr ⟨(⟨j.1,(mem_product.mp hj).1⟩,j.2),h⟩
    have z : centeredSubset zeroBias S a=0 := by
      unfold centeredSubset
      apply sum_eq_zero
      intro j hj
      rw [actual_rare_triple_weight L3]
      simp [rareHit,none j hj]
    apply ha
    rw [actual_biased_vertical_is_retained_plus_seam L3 zeroBias b a,z,add_zero]
  have U := measureReal_iUnion_fintype_le (μ:=biasedWords p (Site L)) E
  calc
    _≤_ := measureReal_mono sub
    _≤_ := U
    _=_ := by
      have one (j : ↥S×Corner) : (biasedWords p (Site L)).real (E j)=(p:ℝ)^3 := by
        unfold E
        rw [literal_all_on_measure,physical_triple_count_three L3]
      rw [sum_congr rfl (fun j _=>one j),sum_const,nsmul_eq_mul,card_univ,
        Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
      norm_num [Corner,S]
      exact Or.inl (mul_comm _ _)

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The pushforward of the disorder measure under the native vertical current, with a point mass
at zero for side length zero. -/
def nativeRareCurrentMeasure (p : I) (L : ℕ) : Measure ℝ :=
  if h : L=0 then Measure.dirac 0 else
    letI : NeZero L := ⟨h⟩
    (biasedWords p (Site L)).map (fun a=>verticalCurrent (curryMarks a))

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
theorem nativeRareCurrentMeasure_prob (p : I) (L : ℕ) :
    IsProbabilityMeasure (nativeRareCurrentMeasure p L) := by
  unfold nativeRareCurrentMeasure
  split
  · infer_instance
  · rename_i h
    let : NeZero L := ⟨h⟩
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_of_finite _).aemeasurable).mpr inferInstance

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The probability law of the native vertical current under Bernoulli disorder. -/
def nativeRareCurrentLaw (p : I) (L : ℕ) : ProbabilityMeasure ℝ :=
  ⟨nativeRareCurrentMeasure p L,nativeRareCurrentMeasure_prob p L⟩

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
theorem nativeRareCurrentLaw_actual (p : I) (L : ℕ) [NeZero L] :
    (nativeRareCurrentLaw p L : Measure ℝ) =
      (biasedWords p (Site L)).map (fun a=>verticalCurrent (curryMarks a)) := by
  change nativeRareCurrentMeasure p L=_
  unfold nativeRareCurrentMeasure
  rw [dite_eq_right (NeZero.ne L)]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The Poisson measure of rate `r`, transported from the naturals to the reals. -/
def poissonReal (r : ℝ≥0) : Measure ℝ := (poissonMeasure r).map (Nat.cast : ℕ→ℝ)

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
instance poissonReal_probability (r : ℝ≥0) : IsProbabilityMeasure (poissonReal r) :=
  (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (f := (Nat.cast : ℕ→ℝ))).aemeasurable).mpr inferInstance

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The convolution of two rate-`r` Poisson measures with the second reflected about zero. -/
def signedPoissonPair (r : ℝ≥0) : Measure ℝ :=
  poissonReal r ∗ (poissonReal r).map (fun x : ℝ=> (-1)*x)

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
theorem signedPoissonPair_probability (r : ℝ≥0) :
    IsProbabilityMeasure (signedPoissonPair r) := by
  have : IsProbabilityMeasure ((poissonReal r).map (fun x : ℝ=> (-1)*x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  unfold signedPoissonPair
  infer_instance

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- This law is the difference of two independent Poisson variables,
each of rate `r`, not merely matched first and second moments. -/
def signedPoissonLaw (r : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨signedPoissonPair r,signedPoissonPair_probability r⟩

end C183Rare
