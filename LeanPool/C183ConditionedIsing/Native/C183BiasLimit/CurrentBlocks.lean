/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Bias.Current
public import LeanPool.C183ConditionedIsing.Native.C183Blocks.CurrentLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Literal C183 fixed-bias centered blocks. The finite observation law is
the existing native `gridExpectation` under a common bias, and the marked
vertex placement is exactly the existing torus placement. A cropped block
contains centered triples, not the signed cubic written in uncentered spins. -/

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory unitInterval
namespace C183BiasLimit

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- Bernoulli word measure matching the finite weighted physical word. -/
def biasedWords (p : I) (A : Type*) [Fintype A] : Measure (A → Bool) :=
  Measure.pi (fun _ : A => bernoulliMeasure true false p)

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
instance biasedWordsProbability (p : I) (A : Type*) [Fintype A] :
    IsProbabilityMeasure (biasedWords p A) := by
  unfold biasedWords
  infer_instance

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem wordMass {A : Type*} [Fintype A] (p : I) (w : A → Bool) :
    (biasedWords p A).real {w} = ∏ i, if w i then (p:ℝ) else 1-(p:ℝ) := by
  simp only [Measure.real_def,biasedWords,Measure.pi_singleton,ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  change (bernoulliMeasure true false p).real {w i} = _
  cases w i <;> simp

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
theorem actual_bias_expectation_integral {L : ℕ} [NeZero L] (p : I) (f : (Site L → Bool) → ℝ) :
    C183Bias.expect p f = ∫ w, f w ∂biasedWords p (Site L) := by
  have hin : Integrable f (biasedWords p (Site L)) := by
    rw [← integrableOn_univ]
    exact IntegrableOn.of_finite Set.finite_univ
  rw [integral_fintype hin]
  unfold C183Bias.expect gridExpectation
  rw [bitExpect_actual_product]
  let e := gridIndex L
  let E : (Site L → Bool) ≃ (Fin (Fintype.card (Site L)) → Bool) :=
    Equiv.arrowCongr e (Equiv.refl Bool)
  rw [← E.sum_comp (fun a => binaryWordMass (gridBias (fun _ : Site L => p)) a * f (gridWord a))]
  apply sum_congr rfl
  intro w _
  rw [wordMass,smul_eq_mul]
  have hw : gridWord (E w) = w := by
    funext x
    change w (e.symm (e x)) = w x
    rw [e.symm_apply_apply]
  rw [hw]
  congr 1
  unfold binaryWordMass
  change (∏ i, if w (e.symm i) then (p:ℝ) else 1-(p:ℝ)) = _
  exact e.symm.prod_comp (fun i => if w i then (p:ℝ) else 1-(p:ℝ))

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem wordRestriction {A B : Type*} [Fintype A] [Fintype B]
    (p : I) (e : A ↪ B) :
    (biasedWords p B).map (fun a : B → Bool => fun i : A => a (e i)) = biasedWords p A := by
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton _)]
  let S : Finset B := univ.map e
  let f (j : B) : Set Bool := if h : ∃ i,e i=j then {w (Classical.choose h)} else Set.univ
  have fe (i : A) : f (e i) = {w i} := by
    unfold f
    let h : ∃ k,e k=e i := ⟨i,rfl⟩
    rw [dite_eq_left h]
    rw [e.injective (Classical.choose_spec h)]
  have pre : (fun a : B→Bool=>fun i : A=>a (e i)) ⁻¹' {w} = (S:Set B).pi f := by
    ext a
    constructor
    · intro ha
      have eq : (fun i=>a (e i))=w := Set.mem_singleton_iff.mp ha
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      rw [fe]
      exact Set.mem_singleton_iff.mpr (congrFun eq i)
    · intro ha
      apply Set.mem_singleton_iff.mpr
      funext i
      have hi : e i∈(S:Set B) := Finset.mem_map.mpr ⟨i,mem_univ _,rfl⟩
      have q := ha (e i) hi
      rw [fe] at q
      exact Set.mem_singleton_iff.mp q
  rw [pre]
  unfold biasedWords
  rw [Measure.pi_pi_finset,Measure.pi_singleton]
  simp [S,fe]

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem wordRegroup {A B : Type*} [Fintype A] [Fintype B] (p : I) :
    (biasedWords p (A × B)).map (fun a : (A × B) → Bool => fun i j => a (i,j)) =
      Measure.pi (fun _ : A => biasedWords p B) := by
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton _)]
  have eq : (fun a : (A × B) → Bool => fun i j => a (i,j)) ⁻¹' {w} =
      {fun x : A×B => w x.1 x.2} := by
    ext a
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro h
      funext ⟨i,j⟩
      exact congrFun (congrFun h i) j
    · intro h
      funext i j
      exact congrFun h (i,j)
  rw [eq,Measure.pi_singleton]
  simp only [biasedWords,Measure.pi_singleton,Fintype.prod_prod_type]

variable {L b : ℕ} [NeZero L]

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
theorem actual_biased_block_words_map (p : I) :
    (biasedWords p (Site L)).map (fun a => readPhysicalBlock (L:=L) (b:=b) a) =
      Measure.pi (fun _ : BlockIndex L b => biasedWords p (LocalVertex b)) := by
  let e : BlockIndex L b × LocalVertex b ↪ Site L :=
    ⟨fun z => placedVertex z.1 z.2,actual_placed_vertex_injective⟩
  let f := fun a : Site L → Bool => fun z : BlockIndex L b × LocalVertex b => a (e z)
  let g := fun a : (BlockIndex L b × LocalVertex b) → Bool => fun i j => a (i,j)
  change (biasedWords p (Site L)).map (g ∘ f) = _
  rw [← Measure.map_map (measurable_of_finite g) (measurable_of_finite f),
    show (biasedWords p (Site L)).map f = _ from wordRestriction p e]
  exact wordRegroup p

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- Sum of the actual centered physical triples over a retained origin set. -/
def centeredSubset (p : I) (S : Finset (Site L)) (a : Site L → Bool) : ℝ :=
  ∑ key ∈ S ×ˢ (univ : Finset Corner), cubicTerm p key a

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The per-origin variance of the genuine vertical-domino current. -/
def siteVariance (p : I) : ℝ := 4*((p:ℝ)*(1-(p:ℝ)))^3

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
theorem actual_centered_subset_moments (L3 : 3 ≤ L) (p : I) (S : Finset (Site L)) :
    (∫ w, centeredSubset p S w ∂biasedWords p (Site L)) = 0 ∧
      (∫ w, (centeredSubset p S w)^2 ∂biasedWords p (Site L)) =
        (S.card:ℝ) * siteVariance p := by
  rw [← actual_bias_expectation_integral,← actual_bias_expectation_integral]
  simp only [centeredSubset]
  constructor
  · change C183Bias.expect p (fun a => ∑ key ∈ S ×ˢ (univ : Finset Corner), cubicTerm p key a) = 0
    rw [expect_sum]
    simp [term_mean L3]
  · simp_rw [pow_two,sum_mul,mul_sum,expect_sum,term_pair L3]
    let R := S ×ˢ (univ : Finset Corner)
    have h (j) (hj : j∈R) : (∑ k ∈ R, if j=k then second p^3/64 else 0) =
        second p^3/64 := by
      rw [sum_ite_eq,ite_eq_left hj]
    change (∑ j ∈ R, ∑ k ∈ R, if j=k then second p^3/64 else 0) = _
    rw [sum_congr rfl h]
    simp [R,siteVariance,second,Corner]
    ring

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
theorem actual_biased_vertical_is_retained_plus_seam (L3 : 3 ≤ L) (p : I) (b : ℕ)
    (w : Site L → Bool) :
    verticalCurrent (curryMarks w) =
      centeredSubset p (keptOrigins L b) w + centeredSubset p (seamOrigins L b) w := by
  rw [current_sum_of_centered L3 p]
  rw [Fintype.sum_prod_type (fun key : Site L × Corner => cubicTerm p key w)]
  unfold centeredSubset seamOrigins
  simp only [Finset.sum_product]
  rw [add_comm,Finset.sum_sdiff (subset_univ (keptOrigins L b))]

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The same centered triples as on the physical torus, on one actually read
block of measured marks. Local lower-degree cancellation is not assumed. -/
def localCenteredBlock (p : I) (w : LocalVertex b → Bool) : ℝ :=
  ∑ j : LocalOrigin b, ∑ c : Corner,
    (cubicSign c / 8) * ∏ k ∈ univ.erase c, centered p (w (localCornerVertex j k))

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
omit [NeZero L] in
private theorem cubic_placement (L3 : 3 ≤ L) (p : I) (w : Site L → Bool)
    (k : BlockIndex L b) (j : LocalOrigin b) (c : Corner) :
    cubicTerm p (placedOrigin k j,c) w =
      (cubicSign c / 8) * ∏ d ∈ univ.erase c, centered p
        (readPhysicalBlock w k (localCornerVertex j d)) := by
  unfold cubicTerm character physicalTriple
  rw [prod_image (fun i _ j _ h => true_physical_corner_injective L3 _ h)]
  congr 1
  apply prod_congr rfl
  intro d _
  rw [physical_placed_origin_corner]
  rfl

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
omit [NeZero L] in
theorem actual_biased_kept_equals_block_sum (L3 : 3 ≤ L) (p : I) (w : Site L → Bool) :
    centeredSubset p (keptOrigins L b) w =
      ∑ k : BlockIndex L b, localCenteredBlock p (readPhysicalBlock w k) := by
  unfold centeredSubset keptOrigins
  rw [Finset.sum_product,
    sum_image (fun _ _ _ _ h => actual_placed_origin_injective h), Fintype.sum_prod_type]
  simp_rw [cubic_placement L3]
  rfl

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
omit [NeZero L] in
private theorem actual_single_block_sum (L3 : 3 ≤ L) (p : I) (k : BlockIndex L b)
    (w : Site L → Bool) :
    centeredSubset p (oneBlockOrigins k) w = localCenteredBlock p (readPhysicalBlock w k) := by
  have hinj : Function.Injective (placedOrigin k) := by
    intro i j h
    have eq : (k,i) = (k,j) := actual_placed_origin_injective h
    exact congrArg (fun z : BlockIndex L b × LocalOrigin b => z.2) eq
  unfold centeredSubset oneBlockOrigins
  rw [Finset.sum_product,sum_image (fun _ _ _ _ h => hinj h)]
  simp_rw [cubic_placement L3]
  rfl

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- Exact mean and variance for a native fixed block, read out at a literal
placement and not an independent proxy with matched variance. -/
theorem actual_biased_local_block_moments (p : I) (b : ℕ) [NeZero b] (b3 : 3 ≤ b) :
    (∫ w, localCenteredBlock p w ∂biasedWords p (LocalVertex b)) = 0 ∧
      (∫ w, (localCenteredBlock p w)^2 ∂biasedWords p (LocalVertex b)) =
        ((b-1:ℕ):ℝ)^2 * siteVariance p := by
  have bp : 0<b := by omega
  let k : BlockIndex b b := ⟨⟨0,by simp [Nat.div_self bp]⟩,⟨0,by simp [Nat.div_self bp]⟩⟩
  let e : LocalVertex b ↪ Site b := ⟨placedVertex k,by
    intro i j h
    have eq : (k,i) = (k,j) := actual_placed_vertex_injective h
    exact congrArg (fun z : BlockIndex b b × LocalVertex b => z.2) eq⟩
  let f := fun a : Site b → Bool => readPhysicalBlock a k
  have hm : (biasedWords p (Site b)).map f = biasedWords p (LocalVertex b) := wordRestriction p e
  have transfer (G : (LocalVertex b → Bool) → ℝ) :
      (∫ w, G w ∂biasedWords p (LocalVertex b)) = ∫ a, G (f a) ∂biasedWords p (Site b) := by
    rw [← hm]
    exact integral_map (measurable_of_finite f).aemeasurable
      (measurable_of_finite G).aestronglyMeasurable
  constructor
  · rw [transfer]
    simp_rw [show ∀ a, localCenteredBlock p (f a) = centeredSubset p (oneBlockOrigins k) a
      from fun a => (actual_single_block_sum b3 p k a).symm]
    exact (actual_centered_subset_moments b3 p _).1
  · rw [transfer]
    simp_rw [show ∀ a, localCenteredBlock p (f a) = centeredSubset p (oneBlockOrigins k) a
      from fun a => (actual_single_block_sum b3 p k a).symm]
    rw [(actual_centered_subset_moments b3 p _).2,one_physical_block_origin_count,Nat.cast_pow]

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- Standard deviation per site, equal to `2*(p*(1-p))^(3/2)`. -/
def siteStandardDeviation (p : I) : ℝ := Real.sqrt (siteVariance p)

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The native normalized pushforward, assigning a harmless point mass at side zero. -/
def normalizedCurrentMeasure (p : I) (L : ℕ) : Measure ℝ :=
  if h : L=0 then Measure.dirac 0 else
    letI : NeZero L := ⟨h⟩
    (biasedWords p (Site L)).map (fun a =>
      verticalCurrent (curryMarks a)/((L:ℝ)*siteStandardDeviation p))

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- Normalization preserves total probability. -/
theorem normalizedCurrentMeasure_prob (p : I) (L : ℕ) :
    IsProbabilityMeasure (normalizedCurrentMeasure p L) := by
  unfold normalizedCurrentMeasure
  split
  · infer_instance
  · rename_i h
    let : NeZero L := ⟨h⟩
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_of_finite _).aemeasurable).mpr inferInstance

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- Law of the actual current divided by L times the native per-site standard
deviation. The zero-side value is irrelevant to the large-torus limit. -/
def normalizedCurrentLaw (p : I) (L : ℕ) : ProbabilityMeasure ℝ :=
  ⟨normalizedCurrentMeasure p L,normalizedCurrentMeasure_prob p L⟩

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- Read back the normalized law as the literal pushforward of the observed marks. -/
theorem normalizedCurrentLaw_measure (p : I) (L : ℕ) [NeZero L] :
    (normalizedCurrentLaw p L : Measure ℝ) =
      (biasedWords p (Site L)).map (fun a =>
        verticalCurrent (curryMarks a)/((L:ℝ)*siteStandardDeviation p)) := by
  change normalizedCurrentMeasure p L=_
  unfold normalizedCurrentMeasure
  rw [dite_eq_right (NeZero.ne L)]

open scoped ENNReal NNReal Classical in
open C183Bias C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- Standard Gaussian law of the normalized fixed-interior-bias current. -/
def standardGaussian : ProbabilityMeasure ℝ := ⟨gaussianReal 0 (1:ℝ≥0),inferInstance⟩

end C183BiasLimit
