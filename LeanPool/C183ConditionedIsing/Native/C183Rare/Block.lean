/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Rare.Native
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent actual finite blocks, with a quartic error tied to
two distinct occupied physical triples. -/

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
namespace C183Rare
variable {L b : ℕ} [NeZero L]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The Fourier phase evaluated at frequency `u` and location `x`. -/
def phase (u x : ℝ) : ℂ := Complex.exp ((u:ℂ)*(x:ℂ)*Complex.I)

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem phase_one_norm (u x : ℝ) : ‖phase u x‖=1 := by
  simp [phase,Complex.norm_exp]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem phase_minus_one_norm (u x : ℝ) : ‖phase u x-1‖≤2 :=
  (norm_sub_le _ _).trans_eq (by rw [phase_one_norm,norm_one]; norm_num)

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem finiteInt {A E : Type*} [Fintype A] [NormedAddCommGroup E]
    (p : I) (f : (A → Bool) → E) : Integrable f (biasedWords p A) := by
  rw [←integrableOn_univ]
  exact IntegrableOn.of_finite Set.finite_univ

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem actual_char_integral {A : Type*} [Fintype A] (p : I) (F : (A → Bool) → ℝ) (u : ℝ) :
    charFun ((biasedWords p A).map F) u=∫ a,phase u (F a) ∂biasedWords p A := by
  rw [charFun_apply_real,integral_map (measurable_of_finite F).aemeasurable (by fun_prop)]
  rfl

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The characteristic function of the zero-bias block statistic under Bernoulli disorder of
parameter `p`. -/
def blockChar (p : I) (b : ℕ) (u : ℝ) : ℂ :=
  charFun ((biasedWords p (LocalVertex b)).map (localCenteredBlock zeroBias)) u

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The combined changes in Fourier phase from a positive and a negative unit jump. -/
def phaseFactor (u : ℝ) : ℂ := phase u 1+phase u (-1)-2

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The coefficient of `p³` in the rare-mark block characteristic function. -/
def blockFirst (b : ℕ) (u : ℝ) : ℂ := 2*((b-1:ℕ):ℂ)^2*phaseFactor u

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The coefficient bounding the order-`p⁴` error from multiple triple hits in one block. -/
def blockError (b : ℕ) : ℝ :=
  (2+2*(Fintype.card (LocalKey b):ℝ))*(Fintype.card (LocalKey b):ℝ)^2

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private def twoHits (b : ℕ) : Set (LocalVertex b→Bool) :=
  {a | ∃ i j : LocalKey b,i≠j ∧ allOn (localTriple i) a ∧ allOn (localTriple j) a}

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem two_hits_prob (p : I) (b3 : 3 ≤ b) :
    (biasedWords p (LocalVertex b)).real (twoHits b) ≤
      (Fintype.card (LocalKey b):ℝ)^2*(p:ℝ)^4 := by
  let E (ij : LocalKey b × LocalKey b) : Set (LocalVertex b→Bool) :=
    {a | ij.1≠ij.2 ∧ allOn (localTriple ij.1) a ∧ allOn (localTriple ij.2) a}
  have es : twoHits b=⋃ ij,E ij := by
    ext a
    constructor
    · rintro ⟨i,j,h,hi,hj⟩
      exact Set.mem_iUnion.mpr ⟨(i,j),h,hi,hj⟩
    · intro h
      obtain ⟨⟨i,j⟩,h,hi,hj⟩ := Set.mem_iUnion.mp h
      exact ⟨i,j,h,hi,hj⟩
  have each (ij : LocalKey b×LocalKey b) : (biasedWords p (LocalVertex b)).real (E ij)≤(p:ℝ)^4 := by
    obtain ⟨i,j⟩ := ij
    by_cases h : i=j
    · subst j
      have hE : E (i, i) = ∅ := by
        ext a
        simp [E]
      rw [hE, measureReal_empty]
      positivity
    · have eq : E (i,j)={a | allOn (localTriple i∪localTriple j) a} := by
        ext a
        change (i≠j ∧ allOn (localTriple i) a ∧ allOn (localTriple j) a) ↔
          allOn (localTriple i∪localTriple j) a
        constructor
        · rintro ⟨_,x,y⟩ z hz
          exact (mem_union.mp hz).elim (x z) (y z)
        · intro o
          exact ⟨h,fun z hz=>o z (mem_union_left _ hz),fun z hz=>o z (mem_union_right _ hz)⟩
      rw [eq,literal_all_on_measure]
      have ss : localTriple i ⊂ localTriple i ∪ localTriple j := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,?_⟩
        intro zz
        have q : localTriple j ⊆ localTriple i := by rw [zz]; exact subset_union_right
        have ee := eq_of_subset_of_card_le q (by rw [local_rare_triple_card b3,
          local_rare_triple_card b3])
        exact h ((local_rare_triple_injective b3 ee).symm)
      have bb := card_lt_card ss
      rw [local_rare_triple_card b3] at bb
      exact pow_le_pow_of_le_one p.property.1 p.property.2 (by omega)
  rw [es]
  calc
    _≤∑ ij, (biasedWords p (LocalVertex b)).real (E ij) :=
      measureReal_iUnion_fintype_le (μ:=biasedWords p (LocalVertex b)) E
    _≤∑ _ij : LocalKey b×LocalKey b,(p:ℝ)^4 := sum_le_sum (fun ij _=>each ij)
    _=_ := by simp [Fintype.card_prod,nsmul_eq_mul,pow_two]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem only_one_phase {b : ℕ} (b3 : 3 ≤ b) (u : ℝ) (a : LocalVertex b → Bool)
    (no : a ∉ twoHits b) :
    phase u (localCenteredBlock zeroBias a)=
      1+∑ j : LocalKey b,(if allOn (localTriple j) a then phase u (cubicSign j.2)-1 else 0) := by
  rw [local_block_exact_signed_rare b3]
  by_cases ex : ∃ j : LocalKey b,allOn (localTriple j) a
  · obtain ⟨j,jh⟩ := ex
    have nt (i : LocalKey b) (ne : i≠j) : ¬allOn (localTriple i) a :=
      fun hi=>no ⟨i,j,ne,hi,jh⟩
    rw [sum_eq_single j,sum_eq_single j]
    · simp [rareHit,jh]
    · intro i _ h; simp [nt i h]
    · intro h; exact False.elim (h (mem_univ _))
    · intro i _ h; simp [rareHit,nt i h]
    · intro h; exact False.elim (h (mem_univ _))
  · push Not at ex
    have z₁ (j : LocalKey b) : cubicSign j.2*rareHit (localTriple j) a=0 := by simp [rareHit,ex j]
    have z₂ (j : LocalKey b) : (if allOn (localTriple j) a then phase u (cubicSign j.2)-1 else 0)=
      0 := by
      simp [ex j]
    simp only [z₁,z₂,sum_const_zero,add_zero]
    simp [phase]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem exact_corner_sum (b : ℕ) (u : ℝ) :
    (∑ j : LocalKey b,(phase u (cubicSign j.2)-1))=blockFirst b u := by
  rw [Fintype.sum_prod_type]
  have inn : (∑ v : Corner,(phase u (cubicSign v)-1))=2*phaseFactor u := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp [cubicSign,phaseFactor]
    ring
  simp_rw [inn]
  simp [blockFirst,LocalOrigin,Fintype.card_prod,nsmul_eq_mul]
  ring

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- The original local block has exactly two signed orientations per
origin at first order in the rare triple intensity. The error comes only
from a second distinct original triple, which requires at least four marks. -/
theorem actual_rare_block_expansion (p : I) (b3 : 3 ≤ b) (u : ℝ) :
    ‖blockChar p b u-(1+blockFirst b u*(p:ℂ)^3)‖≤blockError b*(p:ℝ)^4 := by
  let μ := biasedWords p (LocalVertex b)
  let F (a : LocalVertex b→Bool) : ℂ := phase u (localCenteredBlock zeroBias a)
  let W (j : LocalKey b) (a : LocalVertex b→Bool) : ℂ :=
    if allOn (localTriple j) a then phase u (cubicSign j.2)-1 else 0
  let G (a : LocalVertex b→Bool) : ℂ := 1+∑ j,W j a
  let C : ℝ := 2+2*(Fintype.card (LocalKey b):ℝ)
  have C0 : 0≤C := by unfold C; positivity
  have point (a : LocalVertex b→Bool) : ‖F a-G a‖≤ if a∈twoHits b then C else 0 := by
    split_ifs with bad
    · have term (j : LocalKey b) : ‖W j a‖≤2 := by unfold W; split_ifs <;> first
        | exact phase_minus_one_norm _ _
        | simp
      have sumN : ‖∑ j,W j a‖≤2*(Fintype.card (LocalKey b):ℝ) := by
        exact (norm_sum_le _ _).trans ((sum_le_sum fun j _=>term j).trans_eq (by
          simp [nsmul_eq_mul,mul_comm]))
      unfold G
      have h₁ : ‖(1:ℂ)+∑ j,W j a‖≤1+2*(Fintype.card (LocalKey b):ℝ) := by
        exact (norm_add_le _ _).trans (by simpa only [norm_one] using add_le_add le_rfl sumN)
      exact (norm_sub_le _ _).trans (by unfold F C; rw [phase_one_norm]; linarith only [h₁])
    · have e := only_one_phase b3 u a bad
      simp [F,G,W,e]
  have intW (j : LocalKey b) : (∫ a,W j a ∂μ) =
      (phase u (cubicSign j.2)-1)*(p:ℂ)^3 := by
    let E : Set (LocalVertex b→Bool) := {a | allOn (localTriple j) a}
    have me : MeasurableSet E := (Set.toFinite _).measurableSet
    change (∫ a,E.indicator (fun _=>phase u (cubicSign j.2)-1) a ∂μ)=_
    rw [integral_indicator_const (s_meas:=me)]
    have h : μ.real E=(p:ℝ)^3 := by
      unfold μ E
      rw [literal_all_on_measure,local_rare_triple_card b3]
    rw [h,Complex.real_smul]
    push_cast
    ring
  have intG : (∫ a,G a ∂μ)=1+blockFirst b u*(p:ℂ)^3 := by
    unfold G
    rw [integral_add (finiteInt p _) (finiteInt p _),integral_const,
      integral_finsetSum _ (fun j _=>finiteInt p _)]
    have un : μ.real Set.univ=1 := by simp [μ,Measure.real_def]
    rw [un,one_smul]
    rw [sum_congr rfl (fun j _=>intW j),←sum_mul,exact_corner_sum]
  rw [blockChar,actual_char_integral]
  change ‖(∫ a,F a ∂μ)-(1+blockFirst b u*(p:ℂ)^3)‖≤_
  rw [←intG,←integral_sub (finiteInt p F) (finiteInt p G)]
  calc
    _≤∫ a,‖F a-G a‖ ∂μ := norm_integral_le_integral_norm _
    _≤∫ a, (if a∈twoHits b then C else 0) ∂μ :=
      integral_mono (finiteInt p _) (finiteInt p _) point
    _=C*μ.real (twoHits b) := by
      have me : MeasurableSet (twoHits b) := (Set.toFinite _).measurableSet
      change (∫ a,(twoHits b).indicator (fun _=>C) a ∂μ)=_
      rw [integral_indicator_const (s_meas:=me),smul_eq_mul,mul_comm]
    _≤_ := (mul_le_mul_of_nonneg_left (two_hits_prob p b3) C0).trans_eq
      (by unfold C blockError; ring)

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
theorem actual_retained_rare_char_power (L3 : 3 ≤ L) (p : I) (u : ℝ) (b : ℕ) :
    charFun ((biasedWords p (Site L)).map (centeredSubset zeroBias (keptOrigins L b))) u =
      (blockChar p b u)^((L/b)^2) := by
  rw [show centeredSubset zeroBias (keptOrigins L b) =
    (fun a=>∑ k : BlockIndex L b,localCenteredBlock zeroBias (readPhysicalBlock a k))
    from funext (actual_biased_kept_equals_block_sum L3 zeroBias)]
  let f (a : Site L→Bool) := readPhysicalBlock (L:=L) (b:=b) a
  let g (a : BlockIndex L b→LocalVertex b→Bool) (k : BlockIndex L b) :=
    localCenteredBlock zeroBias (a k)
  let sumBlock (w : BlockIndex L b→ℝ) := ∑ k,w k
  change charFun ((biasedWords p (Site L)).map ((sumBlock∘g)∘f)) u=_
  have sums : Measurable sumBlock := by unfold sumBlock; fun_prop
  rw [←Measure.map_map (measurable_of_finite (sumBlock∘g)) (measurable_of_finite f),
    show (biasedWords p (Site L)).map f=_ from actual_biased_block_words_map p,
    ←Measure.map_map sums (measurable_of_finite g)]
  have gp : (Measure.pi (fun _ : BlockIndex L b=>biasedWords p (LocalVertex b))).map g =
      Measure.pi (fun _ : BlockIndex L b=>(biasedWords p (LocalVertex b)).map
        (localCenteredBlock (b:=b) zeroBias)) :=
    Measure.pi_map_pi (fun _=>(measurable_of_finite _).aemeasurable)
  rw [gp]
  have (k : BlockIndex L b) :
      IsProbabilityMeasure
        ((biasedWords p (LocalVertex b)).map (localCenteredBlock (b:=b) zeroBias)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  unfold sumBlock blockChar
  rw [charFun_map_sum_pi_eq_prod]
  simp [Finset.prod_apply,Fintype.card_prod,pow_two]

open scoped Classical ENNReal NNReal in
open C183Bias C183BiasLimit C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
theorem actual_rare_seam_char (L3 : 3 ≤ L) (p : I) (u : ℝ) (b : ℕ) :
    dist (charFun ((biasedWords p (Site L)).map (fun a=>verticalCurrent (curryMarks a))) u)
      ((blockChar p b u)^((L/b)^2))≤8*((seamOrigins L b).card:ℝ)*(p:ℝ)^3 := by
  let F (a : Site L→Bool) := verticalCurrent (curryMarks a)
  let G := centeredSubset zeroBias (keptOrigins L b)
  let μ := biasedWords p (Site L)
  let E : Set (Site L→Bool) := {a | F a≠G a}
  rw [←actual_retained_rare_char_power L3 p u b,dist_eq_norm,actual_char_integral,
    actual_char_integral]
  change ‖(∫ a,phase u (F a) ∂μ)-(∫ a,phase u (G a) ∂μ)‖≤_
  rw [←integral_sub (finiteInt p _) (finiteInt p _)]
  have bd (a : Site L→Bool) : ‖phase u (F a)-phase u (G a)‖≤ if a∈E then (2:ℝ) else 0 := by
    by_cases h : F a=G a
    · simp [E,h]
    · have d := norm_sub_le (phase u (F a)) (phase u (G a))
      norm_num [E,h,phase_one_norm] at d ⊢
      exact d
  calc
    _≤∫ a,‖phase u (F a)-phase u (G a)‖ ∂μ := norm_integral_le_integral_norm _
    _≤∫ a,(if a∈E then (2:ℝ) else 0) ∂μ :=
      integral_mono (finiteInt p _) (finiteInt p _) bd
    _=2*μ.real E := by
      have me : MeasurableSet E := (Set.toFinite _).measurableSet
      simpa only [Set.indicator,smul_eq_mul,mul_comm] using
        (integral_indicator_const (μ:=μ) (s_meas:=me) (2:ℝ))
    _≤_ := (mul_le_mul_of_nonneg_left (actual_rare_seam_event L3 p b) (by norm_num)).trans_eq
      (by ring)

end C183Rare
