/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183RareStrict.Selection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite native common-bias mark cube, using the original unnormalized
physical characters. The selected statistic's energy is controlled by its
literal three-site updates once the first three grades are exactly zero. -/

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
namespace C183RareStrict
variable {L : ℕ} [NeZero L]

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
/-- The variance `p (1 - p)` of a Bernoulli mark represented as zero or one. -/
def exposure (p : I) : ℝ := (p:ℝ)*(1-(p:ℝ))

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
theorem exposure_pos (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1) : 0<exposure p :=
  mul_pos p0 (sub_pos.mpr p1)

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
private theorem second_eq (p : I) : second p=4*exposure p := by unfold second exposure; ring

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
/-- The mass of a Boolean value under the Bernoulli law of parameter `p`. -/
def bitMass (p : I) (b : Bool) : ℝ := if b then (p:ℝ) else 1-(p:ℝ)

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
private theorem expect_literal_mass (p : I) (F : (Site L → Bool) → ℝ) :
    expect p F=∑ w : Site L→Bool,(∏ i : Site L,bitMass p (w i))*F w := by
  have h : Integrable F (biasedWords p (Site L)) := by
    rw [←integrableOn_univ]
    exact IntegrableOn.of_finite Set.finite_univ
  rw [actual_bias_expectation_integral,integral_fintype h]
  apply sum_congr rfl
  intro w _
  rw [Measure.real_def,biasedWords,Measure.pi_singleton,ENNReal.toReal_prod,smul_eq_mul]
  congr 1
  apply prod_congr rfl
  intro i _
  change (bernoulliMeasure true false p).real {w i} = _
  cases w i <;> simp [bitMass]

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
/-- The coefficient of the centered Bernoulli character on `S`, normalized by its squared norm. -/
def nativeCoef (p : I) (f : (Site L → Bool) → ℝ) (S : Finset (Site L)) : ℝ :=
  expect p (fun a=>f a*character p S a)/(second p)^S.card

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
private theorem cube_kernel_factor (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    (a b : Bool) :
    (1+centered p a*centered p b/second p)*bitMass p b= if a=b then 1 else 0 := by
  have h : (p:ℝ)≠0 := p0.ne'
  have h' : 1-(p:ℝ)≠0 := (sub_pos.mpr p1).ne'
  cases a <;> cases b <;> simp [centered,C183X.spin,second,bitMass] <;>
    field_simp [h,h'] <;> ring_nf <;> simp

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
private theorem cube_kernel (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    (a b : Site L → Bool) :
    (∑ S : Finset (Site L), (character p S a*character p S b/(second p)^S.card))*
      (∏ i : Site L,bitMass p (b i)) = if a=b then 1 else 0 := by
  let v (i : Site L) := centered p (a i)*centered p (b i)/second p
  have factor : (∑ S : Finset (Site L), (character p S a*character p S b/(second p)^S.card))=
      ∏ i : Site L,(v i+1) := by
    rw [Fintype.prod_add]
    simp only [prod_const_one,mul_one]
    apply sum_congr rfl
    intro S _
    unfold v character
    rw [prod_div_distrib,prod_mul_distrib,prod_const]
  rw [factor,←prod_mul_distrib]
  have e (i : Site L) : (v i+1)*bitMass p (b i)=if a i=b i then 1 else 0 := by
    rw [add_comm]
    exact cube_kernel_factor p p0 p1 (a i) (b i)
  simp_rw [e]
  by_cases h : a=b
  · subst b
    simp
  · have neq : ∃ i,a i≠b i := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨i,hi⟩ := neq
    rw [ite_eq_right h]
    apply prod_eq_zero (mem_univ i)
    simp [hi]

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
private theorem actual_native_cube_expansion (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    (f : (Site L → Bool) → ℝ) (a : Site L → Bool) :
    f a=∑ S : Finset (Site L),nativeCoef p f S*character p S a := by
  let w (b : Site L→Bool) := ∏ i : Site L,bitMass p (b i)
  let K (S : Finset (Site L)) (b : Site L→Bool) :=
    character p S a*character p S b/(second p)^S.card
  have rs (S : Finset (Site L)) :
      nativeCoef p f S*character p S a=∑ b : Site L→Bool,(w b*f b)*K S b := by
    unfold nativeCoef
    rw [expect_literal_mass,sum_div,sum_mul]
    apply sum_congr rfl
    intro b _
    unfold w K
    ring
  symm
  simp_rw [rs]
  rw [sum_comm]
  simp_rw [←mul_sum]
  have k (b : Site L→Bool) : (w b*f b)*(∑ S,K S b)=if a=b then f a else 0 := by
    have h := cube_kernel p p0 p1 a b
    change (∑ S,K S b)*w b=_ at h
    calc
      _=f b*((∑ S,K S b)*w b) := by ring
      _=_ := by
        rw [h]
        by_cases e : a=b
        · subst b
          simp
        · simp [e]
  simp_rw [k]
  simp

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
private theorem energy_finite_orthogonal {A : Type*} [Fintype A]
    (p : I) (g : A → (Site L → Bool) → ℝ) (d : A → ℝ)
    (h : ∀ i j, expect p (fun a => g i a * g j a) = if i = j then d i else 0) :
    expect p (fun a=>(∑ i,g i a)^2)=∑ i,d i := by
  simp_rw [pow_two,sum_mul,mul_sum,expect_sum,h]
  simp

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
private theorem actual_native_cube_energy (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    (f : (Site L → Bool) → ℝ) :
    expect p (fun a=>(f a)^2)=∑ S : Finset (Site L),(nativeCoef p f S)^2*(second p)^S.card := by
  conv_lhs =>
    enter [2,a]
    rw [actual_native_cube_expansion p p0 p1 f a]
  apply energy_finite_orthogonal
  intro i j
  have h (a : Site L→Bool) : nativeCoef p f i*character p i a*(nativeCoef p f j*character p j a)=
      (nativeCoef p f i*nativeCoef p f j)*(character p i a*character p j a) := by ring
  simp_rw [h,expect_const_mul,centered_character_pair]
  split_ifs with hh
  · subst j
    ring
  · ring

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
/-- The change in the observable when mark `i` is set to true instead of false. -/
def diff {A : Type*} [DecidableEq A] (i : A) (f : (A → Bool) → ℝ) (a : A → Bool) : ℝ :=
  f (Function.update a i true)-f (Function.update a i false)

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
/-- The iterated finite difference in the three indicated mark coordinates. -/
def diffThree (i j k : Site L) (f : (Site L → Bool) → ℝ) : (Site L→Bool)→ℝ :=
  diff i (diff j (diff k f))

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
omit [NeZero L] in
private theorem diff_char (p : I) (i : Site L) (S : Finset (Site L)) (a : Site L → Bool) :
    diff i (character p S) a=if i∈S then 2*character p (S.erase i) a else 0 := by
  by_cases hi : i∈S
  · have fac (b : Bool) :
        character p S (Function.update a i b)=centered p b*character p (S.erase i) a := by
      unfold character
      rw [←mul_prod_erase S (fun j=>centered p (Function.update a i b j)) hi,
        Function.update_self]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [diff,fac,fac,ite_eq_left hi,←sub_mul]
    congr 1
    simp [centered,C183X.spin]
    ring
  · have same (b : Bool) : character p S (Function.update a i b)=character p S a := by
      unfold character
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j≠i from fun h=>hi (h ▸ hj))]
    rw [diff,same,same,ite_eq_right hi,sub_self]

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
omit [NeZero L] in
private theorem diff_char_sum {A : Type*} [Fintype A] (p : I) (i : Site L)
    (T : A → Finset (Site L)) (c : A → ℝ) (a : Site L → Bool) :
    diff i (fun w=>∑ S,c S*character p (T S) w) a=
      ∑ S,(if i∈T S then 2*c S else 0)*character p ((T S).erase i) a := by
  unfold diff
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  rw [←mul_sub]
  change c S*diff i (character p (T S)) a=_
  rw [diff_char]
  split_ifs <;> ring

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
private theorem diff_three_expansion (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    (i j k : Site L) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (f : (Site L → Bool) → ℝ) (a : Site L → Bool) :
    diffThree i j k f a=
      ∑ S : Finset (Site L),(if ({i,j,k}:Finset (Site L))⊆S then 8*nativeCoef p f S else 0)*
        character p (S\{i,j,k}) a := by
  let c := nativeCoef p f
  have eq : f=(fun a=>∑ S,c S*character p S a) :=
    funext (actual_native_cube_expansion p p0 p1 f)
  let c1 (S : Finset (Site L)) := if k∈S then 2*c S else 0
  let c2 (S : Finset (Site L)) := if j∈S.erase k then 2*c1 S else 0
  have eq1 : diff k f=(fun a=>∑ S,c1 S*character p (S.erase k) a) := by
    rw [eq]
    funext a
    exact diff_char_sum p k id c a
  have eq2 : diff j (diff k f)=(fun a=>∑ S,c2 S*character p ((S.erase k).erase j) a) := by
    rw [eq1]
    funext a
    exact diff_char_sum p j (fun S=>S.erase k) c1 a
  rw [diffThree,eq2,diff_char_sum]
  apply sum_congr rfl
  intro S _
  have e : ((S.erase k).erase j).erase i=S\{i,j,k} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [e]
  simp only [mem_erase,ij,ik,ne_eq,not_false_eq_true,true_and]
  have sub : ({i,j,k}:Finset (Site L))⊆S ↔ i∈S ∧ j∈S ∧ k∈S := by
    simp [Finset.insert_subset_iff]
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> by_cases hk : k∈S <;>
    simp [hi,hj,hk,sub,c,c1,c2,jk]; ring_nf; simp

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
private theorem diff_three_energy (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    (i j k : Site L) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (f : (Site L → Bool) → ℝ) :
    (exposure p)^3*expect p (fun a=>(diffThree i j k f a)^2)=
      ∑ S : Finset (Site L), if ({i,j,k}:Finset (Site L))⊆S then
        (nativeCoef p f S)^2*(second p)^S.card else 0 := by
  let S3 : Finset (Site L) := {i,j,k}
  let c := nativeCoef p f
  let C (S : Finset (Site L)) : ℝ := if S3⊆S then 8*c S else 0
  let D (S : Finset (Site L)) : ℝ := (C S)^2*(second p)^(S\S3).card
  have EE : expect p (fun a=>(diffThree i j k f a)^2)=∑ S,D S := by
    conv_lhs =>
      enter [2,a]
      rw [diff_three_expansion p p0 p1 i j k ij ik jk f a]
    apply energy_finite_orthogonal
    intro S T
    change expect p (fun a=>C S*character p (S\S3) a*(C T*character p (T\S3) a))=_
    have h (a : Site L→Bool) : C S*character p (S\S3) a*(C T*character p (T\S3) a)=
        (C S*C T)*(character p (S\S3) a*character p (T\S3) a) := by ring
    simp_rw [h,expect_const_mul,centered_character_pair]
    by_cases e : S=T
    · subst T
      simp [D,pow_two]
    · by_cases liveS : S3⊆S <;> by_cases liveT : S3⊆T
      · have ds : S\S3≠T\S3 := by
          intro h
          apply e
          ext x
          by_cases q : x∈S3
          · simp [liveS q,liveT q]
          · have z := congrArg (fun Q : Finset (Site L)=>x∈Q) h
            simpa [mem_sdiff,q] using z
        simp [e,ds]
      · simp [e,C,liveT]
      · simp [e,C,liveS]
      · simp [e,C,liveS]
  have Ic : S3.card=3 := by
    unfold S3
    rw [card_insert_of_notMem (by simp [ij,ik]),card_insert_of_notMem (by simp [jk]),card_singleton]
  rw [EE,mul_sum]
  apply sum_congr rfl
  intro S _
  change (exposure p)^3*D S=(if S3⊆S then (c S)^2*(second p)^S.card else 0)
  by_cases h : S3⊆S
  · rw [ite_eq_left h]
    unfold D C
    rw [ite_eq_left h]
    have card : (S\S3).card+3=S.card := by
      simpa only [Ic] using card_sdiff_add_card_eq_card h
    rw [←card,pow_add,second_eq]
    ring
  · simp [D,C,h]

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
/-- The three sites are pairwise distinct. -/
def distinctThree (i j k : Site L) : Prop := i≠j ∧ i≠k ∧ j≠k

open scoped Classical ENNReal in
open C183Bias C183BiasLimit C183Gradient C183Screened in
/-- Literal mark-cube variance inequality for an observable with the
checked physical reflection selection. Only distinct physical triples
and actual coordinate updates are used. -/
theorem selected_native_third_variance (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    (f : (Site L → Bool) → ℝ)
    (h : ∀ S : Finset (Site L),S.card≤2→expect p (fun a=>f a*character p S a)=0) :
    expect p (fun a=>(f a)^2)≤(exposure p)^3*∑ ijk : Site L×Site L×Site L,
      (if distinctThree ijk.1 ijk.2.1 ijk.2.2 then
        expect p (fun a=>(diffThree ijk.1 ijk.2.1 ijk.2.2 f a)^2) else 0) := by
  let P := Site L×Site L×Site L
  let A (S : Finset (Site L)) : ℝ := (nativeCoef p f S)^2*(second p)^S.card
  let T (ijk : P) := ({ijk.1,ijk.2.1,ijk.2.2}:Finset (Site L))
  let U (ijk : P) := distinctThree ijk.1 ijk.2.1 ijk.2.2
  have E (ijk : P) :
      (exposure p)^3*
        (if U ijk then expect p (fun a=>(diffThree ijk.1 ijk.2.1 ijk.2.2 f a)^2) else 0)=
        ∑ S : Finset (Site L),if U ijk ∧ T ijk⊆S then A S else 0 := by
    by_cases u : U ijk
    · simpa only [U,u,ite_eq_left,true_and,T,A] using
        diff_three_energy p p0 p1 ijk.1 ijk.2.1 ijk.2.2 u.1 u.2.1 u.2.2 f
    · simp [u]
  rw [actual_native_cube_energy p p0 p1 f,mul_sum]
  change (∑ S,A S)≤∑ ijk : P,(exposure p)^3*(if U ijk then _ else 0)
  rw [sum_congr rfl (fun ijk _=>E ijk),sum_comm]
  apply sum_le_sum
  intro S _
  have n : 0≤A S := by
    have ep := exposure_pos p p0 p1
    unfold A
    rw [second_eq]
    positivity
  by_cases low : S.card≤2
  · have z : A S=0 := by
      unfold A nativeCoef; rw [h S low,zero_div,zero_pow (by decide : (2:ℕ)≠0),zero_mul]
    rw [z]
    exact sum_nonneg (fun _ _=>by positivity)
  · obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<S.card)
    have S1 := card_erase_of_mem hi
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0<(S.erase i).card)
    have S2 := card_erase_of_mem hj
    obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0<((S.erase i).erase j).card)
    have di : j≠i := (mem_erase.mp hj).1
    have dk : k≠j := (mem_erase.mp hk).1
    have dl : k≠i := (mem_erase.mp (mem_erase.mp hk).2).1
    let Z : P := (i,j,k)
    have z : U Z ∧ T Z⊆S := by
      refine ⟨⟨di.symm,dl.symm,dk.symm⟩,?_⟩
      intro t ht
      simp only [T,Z,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact hi
      · exact (mem_erase.mp hj).2
      · exact (mem_erase.mp (mem_erase.mp hk).2).2
    have zz := single_le_sum (s:=univ) (f:=fun i : P=>if U i ∧ T i⊆S then A S else 0)
      (fun _ _=>ite_nonneg n (by norm_num)) (mem_univ Z)
    simpa [z] using zz

end C183RareStrict
