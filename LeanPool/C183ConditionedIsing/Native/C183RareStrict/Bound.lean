/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183RareStrict.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical locality plus the exact spatial selection makes the genuine
thermal remainder small even at the original dilute scale. -/

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
namespace C183RareStrict
variable {L : ℕ} [NeZero L]

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
omit [NeZero L] in
private theorem diff_swap (i j : Site L) (h : i ≠ j) (f : (Site L → Bool) → ℝ) :
    diff i (diff j f)=diff j (diff i f) := by
  funext a
  unfold diff
  have t (u v : Bool) : Function.update (Function.update a i u) j v =
      Function.update (Function.update a j v) i u :=
    Function.update_comm (β:=fun _=>Bool) h u v a
  simp_rw [t]
  ring

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
omit [NeZero L] in
private theorem double_diff_bound (j k : Site L) (f : (Site L → Bool) → ℝ)
    {C : ℝ} (h : ∀ a, |f a| ≤ C) (a : Site L → Bool) :
    |diff j (diff k f) a|≤4*C := by
  have step (b : Site L→Bool) : |diff k f b|≤2*C :=
    (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans_eq (by ring))
  exact (abs_sub _ _).trans ((add_le_add (step _) (step _)).trans_eq (by ring))

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
private def rolled (x : Site L) : ℝ := torusEnvelope 1 (1/84) x

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
omit [NeZero L] in
private theorem rolled_pos (x : Site L) : 0<rolled x := by unfold rolled torusEnvelope; positivity

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
omit [NeZero L] in
private theorem rolled_le_one (x : Site L) : rolled x≤1 := by
  unfold rolled torusEnvelope
  rw [one_mul,←Real.exp_zero,Real.exp_le_exp]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
omit [NeZero L] in
private theorem thinner (A : ℝ) (x : Site L) :
    torusEnvelope A (1/28) x=A*(rolled x)^3 := by
  unfold rolled
  unfold torusEnvelope
  rw [one_mul,←Real.exp_natCast_mul]
  congr 2
  ring

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
private theorem third_point {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (i j k x : Site L) (un : distinctThree i j k) (a : Site L → Bool) :
    |diffThree i j k (fun w=>exactLocalRemainder β J t r w x) a|≤
      (4*exactLocalScale β J t)*(rolled (x-i)*rolled (x-j)*rolled (x-k)) := by
  let A := 4*exactLocalScale β J t
  let f (w : Site L→Bool) := exactLocalRemainder β J t r w x
  let q := diffThree i j k f a
  have A0 : 0≤A := by
    unfold A exactLocalScale highSiteScale nativeMultiAmplitude screenedAmplitude nativeMultiRatio
      quantitativeNativeRow nativeSiteConstant
    positivity
  have unit (z : Site L) (w : Site L→Bool) : |diff z f w|≤
    torusEnvelope (exactLocalScale β J t) (1/28) (x-z) :=
    actual_remainder_folded_influence t0 L4 H r poly w z x
  have hi : |q|≤A*(rolled (x-i))^3 := by
    unfold q diffThree
    rw [diff_swap i j un.1,show diff i (diff k f)=diff k (diff i f) from diff_swap i k un.2.1 f]
    exact (double_diff_bound j k (diff i f) (unit i) a).trans_eq (by rw [thinner]; unfold A; ring)
  have hj : |q|≤A*(rolled (x-j))^3 := by
    unfold q diffThree
    rw [show diff j (diff k f)=diff k (diff j f) from diff_swap j k un.2.2 f]
    exact (double_diff_bound i k (diff j f) (unit j) a).trans_eq (by rw [thinner]; unfold A; ring)
  have hk : |q|≤A*(rolled (x-k))^3 :=
    (double_diff_bound i j (diff k f) (unit k) a).trans_eq (by rw [thinner]; unfold A; ring)
  have hprod :
      |q| *|q| *|q|≤(A*(rolled (x-i))^3)*(A*(rolled (x-j))^3)*(A*(rolled (x-k))^3) :=
    mul_le_mul (mul_le_mul hi hj (abs_nonneg _) (mul_nonneg A0 (pow_nonneg (rolled_pos _).le _)))
      hk (abs_nonneg _) (mul_nonneg (mul_nonneg A0 (pow_nonneg (rolled_pos _).le _))
        (mul_nonneg A0 (pow_nonneg (rolled_pos _).le _)))
  have cubes : |q| ^3≤(A*(rolled (x-i)*rolled (x-j)*rolled (x-k)))^3 := by
    convert hprod using 1 <;> ring
  have R : 0≤A*(rolled (x-i)*rolled (x-j)*rolled (x-k)) :=
    mul_nonneg A0 (mul_nonneg (mul_nonneg (rolled_pos _).le (rolled_pos _).le) (rolled_pos _).le)
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) R (by decide)).mp cubes

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
private theorem diff_sum {A B : Type*} [DecidableEq A] [Fintype B] (i : A)
    (f : B → (A → Bool) → ℝ) (a : A → Bool) :
    diff i (fun w=>∑ x,f x w) a=∑ x,diff i (f x) a := by
  unfold diff
  rw [sum_sub_distrib]

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
omit [NeZero L] in
private theorem three_sum {B : Type*} [Fintype B] (i j k : Site L)
    (f : B → (Site L → Bool) → ℝ) (a : Site L → Bool) :
    diffThree i j k (fun w=>∑ x,f x w) a=∑ x,diffThree i j k (f x) a := by
  unfold diffThree
  have k_eq : diff k (fun w=>∑ x,f x w)=(fun w=>∑ x,diff k (f x) w) := funext (diff_sum k f)
  have j_eq : diff j (fun w=>∑ x,diff k (f x) w)=(fun w=>∑ x,diff j (diff k (f x)) w) :=
    funext (diff_sum j (fun x=>diff k (f x)))
  rw [k_eq,j_eq,diff_sum]

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
private def commonReach (i j k : Site L) : ℝ :=
  ∑ x,rolled (x-i)*rolled (x-j)*rolled (x-k)

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
private def rollMass (L : ℕ) [NeZero L] : ℝ := ∑ x : Site L,rolled x

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
/-- A side-length-independent bound on the total mass of the folded exponential envelope. -/
def rollConstant : ℝ := (2/(1-Real.exp (-(1/84:ℝ))))^2

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
private theorem common_reach_bound (i j k : Site L) :
    0≤commonReach i j k ∧ commonReach i j k≤rollMass L := by
  unfold commonReach rollMass
  refine ⟨sum_nonneg (fun x _=>mul_nonneg (mul_nonneg (rolled_pos (x-i)).le
    (rolled_pos (x-j)).le) (rolled_pos (x-k)).le),?_⟩
  rw [←translated_sum rolled i]
  apply sum_le_sum
  intro x _
  calc
    _≤(rolled (x-i)*1)*1 := mul_le_mul
      (mul_le_mul_of_nonneg_left (rolled_le_one _) (rolled_pos _).le) (rolled_le_one _)
      (rolled_pos _).le (mul_nonneg (rolled_pos _).le (by norm_num))
    _=_ := by ring

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
private theorem total_common_reach :
    (∑ p : Site L×Site L×Site L,commonReach p.1 p.2.1 p.2.2)=
      (L:ℝ)^2*(rollMass L)^3 := by
  unfold commonReach rollMass
  rw [sum_comm]
  have mass (x : Site L) :
      (∑ p : Site L×Site L×Site L,rolled (x-p.1)*rolled (x-p.2.1)*rolled (x-p.2.2))=
        (∑ y : Site L,rolled y)^3 := by
    let W := ∑ y : Site L,rolled y
    have u (i j : Site L) :
        (∑ k,rolled (x-i)*rolled (x-j)*rolled (x-k))=rolled (x-i)*rolled (x-j)*W := by
      rw [←mul_sum,reverse_translated_sum rolled x]
    have w (i : Site L) :
        (∑ j : Site L,∑ k : Site L,rolled (x-i)*rolled (x-j)*rolled (x-k))=rolled (x-i)*W^2 := by
      rw [sum_congr rfl (fun j _=>u i j),←sum_mul,←mul_sum,reverse_translated_sum rolled x]
      ring
    calc
      _=∑ i : Site L,∑ j : Site L,∑ k : Site L,rolled (x-i)*rolled (x-j)*rolled (x-k) := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        rw [Fintype.sum_prod_type]
      _=W^3 := by
        rw [sum_congr rfl (fun i _=>w i),←sum_mul,reverse_translated_sum rolled x]
        ring
  rw [sum_congr rfl (fun x _=>mass x),sum_const,nsmul_eq_mul,card_univ,grid_card,Nat.cast_pow]

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
private theorem rollMass_bound : 0≤rollMass L ∧ rollMass L≤rollConstant := by
  refine ⟨sum_nonneg (fun _ _=>(rolled_pos _).le),?_⟩
  unfold rollMass rolled rollConstant
  simpa only [one_mul] using
    (torus_envelope_uniform_mass (L:=L) (A:=1) (c:=1/84) (by norm_num) (by norm_num))

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
private theorem expect_bound_const (p : I) (F : (Site L → Bool) → ℝ) {c : ℝ} (H : ∀ a, F a ≤ c) :
    expect p F≤c := by
  rw [actual_bias_expectation_integral]
  have integ (f : (Site L→Bool)→ℝ) : Integrable f (biasedWords p (Site L)) := by
    rw [←integrableOn_univ]
    exact IntegrableOn.of_finite Set.finite_univ
  exact (integral_mono (integ _) (integ _) H).trans_eq (by simp)

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
/-- The size factor in the second-moment bound for the short-empty thermal remainder. -/
def nativeDiluteAmplitude (β J t : ℝ) (L : ℕ) : ℝ :=
  (4*exactLocalScale β J t)*(L:ℝ)*rollConstant^2

open scoped Classical in
open C183Bias C183BiasLimit C183BiasThermal C183Gradient C183Screened C183Local in
open C183Reach C183First C183LogLaw C183Fair C183Dipole in
/-- The actual original short-empty thermal residual has its missing
common-bias (u^3) variance factor, using the true mixed mark updates. -/
theorem actual_dilute_empty_variance {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (R6 : 6 < R) (small : 2 * R < L) (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1) :
    expect p (fun a=>(emptyRemainder β J t r a)^2)≤
      (exposure p)^3*(nativeDiluteAmplitude β J t L)^2 := by
  let A := 4*exactLocalScale β J t
  let F := emptyRemainder β J t r
  let f (x : Site L) (a : Site L→Bool) := exactLocalRemainder β J t r a x
  have Af : 0≤A := by
    unfold A exactLocalScale highSiteScale nativeMultiAmplitude screenedAmplitude
      nativeMultiRatio quantitativeNativeRow nativeSiteConstant
    positivity
  have word : F=(fun a=>∑ x,f x a) :=
    funext (actual_empty_remainder_local_sum t0 L4 H r poly R6)
  have point (i j k : Site L) (d : distinctThree i j k) (a : Site L→Bool) :
      |diffThree i j k F a|≤A*commonReach i j k := by
    rw [word,three_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    unfold commonReach
    rw [mul_sum]
    exact sum_le_sum (fun x _=>third_point t0 L4 H r poly i j k x d a)
  have fixed (i j k : Site L) (d : distinctThree i j k) :
      expect p (fun a=>(diffThree i j k F a)^2)≤A^2*rollMass L*commonReach i j k := by
    apply expect_bound_const
    intro a
    have NN := common_reach_bound i j k
    have pp := pow_le_pow_left₀ (abs_nonneg _) (point i j k d a) 2
    rw [sq_abs,mul_pow] at pp
    rw [pow_two (commonReach i j k)] at pp
    apply pp.trans
    have ll := mul_le_mul_of_nonneg_right NN.2 NN.1
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ll (sq_nonneg A)
  have h := selected_native_third_variance p p0 p1 F
    (fun S hs=>actual_remainder_low_grade_zero p β J t r small S hs)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (exposure_pos p p0 p1).le _)
  calc
    _≤∑ g : Site L×Site L×Site L,A^2*rollMass L*commonReach g.1 g.2.1 g.2.2 := by
      apply sum_le_sum
      intro z _
      split_ifs with hs
      · exact fixed _ _ _ hs
      · exact mul_nonneg (mul_nonneg (sq_nonneg A) rollMass_bound.1) (common_reach_bound _ _ _).1
    _=A^2*rollMass L*((L:ℝ)^2*(rollMass L)^3) := by rw [←mul_sum,total_common_reach]
    _=(A*(L:ℝ))^2*(rollMass L)^4 := by ring
    _≤_ := by
      have mul := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (rollMass_bound (L:=L)).1 (rollMass_bound (L:=L)).2 4)
        (sq_nonneg (A*(L:ℝ)))
      unfold nativeDiluteAmplitude
      exact mul.trans_eq (by unfold A; ring)

end C183RareStrict
