/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183LocalBias.Variance
public import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The conditional law of the centered current on magnitude fibers. -/

@[expose] public section
namespace C183Centered
open C183Inference C183Posterior C183Dipole C183Gradient C183Unsigned C183X
open MeasureTheory ProbabilityTheory Finset unitInterval
noncomputable section

variable {L : ℕ} [NeZero L]

open scoped Classical in
/-- Center on the actual observation fiber, not on the unconditional law. -/
def residualCenter (p : I) (t : ℝ) (a : Mark L) : ℝ :=
  conditioned p t a verticalCurrent

open scoped Classical in
/-- A literal posterior test of the centered and scaled native current. -/
def residualTest (p : I) (t k : ℝ) (a : Mark L) (f : ℝ → ℝ) : ℝ :=
  conditioned p t a (fun b=>f (k*(verticalCurrent b-residualCenter p t a)))

open scoped Classical in
theorem residualTest_same_data (p : I) (t k : ℝ) {a b : Mark L}
    (h : absField t a = absField t b) (f : ℝ → ℝ) :
    residualTest p t k a f=residualTest p t k b f := by
  unfold residualTest residualCenter conditioned observedMass
  rw [h]

open scoped Classical in
/-- Posterior probability of the true orientation of row `y`, as a unit-interval value. -/
def orientProb (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (a : Mark L) (y : ZMod L) : I :=
  ⟨rowPosterior p a y true,by
    obtain ⟨h1,h2,e⟩ := row_posterior_normalized p hp hq a y
    exact ⟨h1.le,(le_add_of_nonneg_right h2.le).trans_eq e⟩⟩

open scoped Classical in
/-- The Bernoulli law of a row's orientation under its posterior. -/
abbrev orientLaw (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (a : Mark L) (y : ZMod L) :
    Measure Bool :=
  bernoulliMeasure true false (orientProb p hp hq a y)

open scoped Classical in
/-- The product of the row orientation posterior laws on a fixed observation fiber. -/
abbrev codeLaw (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (a : Mark L) : Measure (Code L) :=
  Measure.pi (orientLaw p hp hq a)

open scoped Classical in
/-- The posterior mean of the signed orientation of row `y`. -/
def orientMean (p : I) (a : Mark L) (y : ZMod L) : ℝ :=
  rowPosterior p a y true-rowPosterior p a y false

open scoped Classical in
/-- The scaled centered contribution of row `y` with orientation `d`. -/
def rowResidual (p : I) (k : ℝ) (a : Mark L) (y : ZMod L) (d : Bool) : ℝ :=
  k*canonicalWeight a y*(spin d-orientMean p a y)

open scoped Classical in
/-- The vertical current reconstructed from row orientations and canonical row weights. -/
def codeCurrent (a : Mark L) (d : Code L) : ℝ := ∑ y,spin (d y)*canonicalWeight a y

open scoped Classical in
/-- The total scaled current residual after rowwise posterior centering. -/
def codeResidual (p : I) (k : ℝ) (a : Mark L) (d : Code L) : ℝ :=
  ∑ y,rowResidual p k a y (d y)

open scoped Classical in
/-- The pushforward of the posterior orientation law by the centered, scaled current. -/
def residualLaw (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (k : ℝ) (a : Mark L) :
    ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨codeLaw p hp hq a,inferInstance⟩ : ProbabilityMeasure (Code L))
    (codeResidual p k a)

open scoped Classical in
private theorem code_atom (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (a : Mark L) (d : Code L) :
    (codeLaw p hp hq a).real {d}=∏ y,rowPosterior p a y (d y) := by
  simp only [Measure.real_def,Measure.pi_singleton,ENNReal.toReal_prod]
  apply prod_congr rfl
  intro y _
  have s := (row_posterior_normalized p hp hq a y).2.2
  change (bernoulliMeasure true false (orientProb p hp hq a y)).real {d y}=_
  cases h : d y
  · have e : 1-rowPosterior p a y true=rowPosterior p a y false := by linarith
    simp [orientProb,e]
  · simp [orientProb]

open scoped Classical in
private theorem finite_int {Ω G : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    [NormedAddCommGroup G] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → G) : Integrable f μ := by
  rw [←integrableOn_univ]
  exact IntegrableOn.of_finite Set.finite_univ

open scoped Classical in
theorem fiber_integral (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ} (ht : 0 < t)
    (a : Mark L) (f : ℝ → ℝ) :
    conditioned p t a (fun b=>f (verticalCurrent b))=
      ∫ d,f (codeCurrent a d) ∂codeLaw p hp hq a := by
  rw [(actual_conditioned_native_joint_law p hp hq ht a (fun _ v=>f v)).2,
    integral_fintype (finite_int _ _)]
  simp [code_atom,smul_eq_mul,codeCurrent]

open scoped Classical in
theorem orient_mean_read (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (a : Mark L) (y : ZMod L) :
    (∫ d,spin d ∂orientLaw p hp hq a y)=orientMean p a y := by
  rw [integral_bernoulliMeasure]
  have s := (row_posterior_normalized p hp hq a y).2.2
  change ((orientProb p hp hq a y:ℝ)) • spin true+
    (1-(orientProb p hp hq a y:ℝ)) • spin false=_
  simp [orientProb,orientMean,spin]
  linarith

open scoped Classical in
theorem row_residual_center (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (k : ℝ)
    (a : Mark L) (y : ZMod L) : ∫ d,rowResidual p k a y d ∂orientLaw p hp hq a y=0 := by
  unfold rowResidual
  rw [integral_const_mul,integral_sub (finite_int _ _) (finite_int _ _),orient_mean_read,
    integral_const,probReal_univ,one_smul,sub_self,mul_zero]

open scoped Classical in
private theorem code_eval_map (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (a : Mark L) (y : ZMod L) :
    (codeLaw p hp hq a).map (fun (d : Code L)=>d y)=orientLaw p hp hq a y := by
  simpa [Function.eval] using (Measure.pi_map_eval (orientLaw p hp hq a) y)

open scoped Classical in
theorem code_eval_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (a : Mark L) (y : ZMod L) (f : Bool → G) :
    (∫ d : Code L,f (d y) ∂codeLaw p hp hq a)=∫ d,f d ∂orientLaw p hp hq a y := by
  rw [← integral_map (measurable_pi_apply y).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable,
    code_eval_map]

open scoped Classical in
theorem residual_center_sum (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ} (ht : 0 < t)
    (a : Mark L) :
    residualCenter p t a=∑ y,canonicalWeight a y*orientMean p a y := by
  unfold residualCenter
  have h := fiber_integral p hp hq ht a id
  simp only [id_eq] at h
  rw [h]
  unfold codeCurrent
  rw [integral_finsetSum _ (fun _ _=>finite_int _ _)]
  apply sum_congr rfl
  intro y _
  rw [integral_mul_const,code_eval_integral,orient_mean_read,mul_comm]

open scoped Classical in
theorem code_residual_exact (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ} (ht : 0 < t)
    (k : ℝ) (a : Mark L) (d : Code L) :
    codeResidual p k a d=k*(codeCurrent a d-residualCenter p t a) := by
  rw [residual_center_sum p hp hq ht]
  unfold codeResidual codeCurrent rowResidual
  rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro y _
  ring

open scoped Classical in
/-- The residual law really tests the original absolute-field posterior. -/
theorem residual_test_law (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ} (ht : 0 < t)
    (k : ℝ) (a : Mark L) (f : ℝ → ℝ) (mf : Measurable f) :
    residualTest p t k a f=∫ x,f x ∂(residualLaw p hp hq k a : Measure ℝ) := by
  unfold residualTest
  rw [fiber_integral p hp hq ht a (fun v=>f (k*(v-residualCenter p t a)))]
  change _=∫ x,f x ∂(codeLaw p hp hq a).map (codeResidual p k a)
  rw [integral_map (measurable_of_finite _).aemeasurable mf.aestronglyMeasurable]
  simp_rw [code_residual_exact p hp hq ht]

open scoped Classical in
theorem independent_residual_rows (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (k : ℝ) (a : Mark L) :
    iIndepFun (fun y (d : Code L)=>rowResidual p k a y (d y)) (codeLaw p hp hq a) :=
  iIndepFun_pi (X := rowResidual p k a) (fun _y=>(measurable_of_finite _).aemeasurable)

open scoped Classical in
/-- The posterior second moment of the centered, scaled contribution of one row. -/
def rowVariance (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (k : ℝ) (a : Mark L)
    (y : ZMod L) : ℝ :=
  ∫ d,(rowResidual p k a y d)^2 ∂orientLaw p hp hq a y

open scoped Classical in
theorem row_variance_nonneg (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (k : ℝ) (a : Mark L)
    (y : ZMod L) : 0≤rowVariance p hp hq k a y :=
  integral_nonneg (fun _=>sq_nonneg _)

open scoped Classical in
theorem scaled_variance_sum (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ} (ht : 0 < t)
    (k : ℝ) (a : Mark L) :
    (∑ y,rowVariance p hp hq k a y)=k^2*posteriorVariance p t a := by
  let μ := codeLaw p hp hq a
  let X (y : ZMod L) (d : Code L) := rowResidual p k a y (d y)
  have hX : ∀ y, MemLp (X y) 2 μ := fun y=>finiteMemLp _
  have hind := independent_residual_rows p hp hq k a
  have diag (y : ZMod L) : variance (X y) μ=rowVariance p hp hq k a y := by
    rw [variance_eq_sub (hX y)]
    change (∫ d : Code L,(rowResidual p k a y (d y))^2 ∂μ)-
      (∫ d : Code L,rowResidual p k a y (d y) ∂μ)^2=_
    rw [code_eval_integral p hp hq a y (fun d=>(rowResidual p k a y d)^2),
      code_eval_integral p hp hq a y (rowResidual p k a y),row_residual_center]
    simp [rowVariance]
  have a1 : variance (codeResidual p k a) μ = ∑ y,rowVariance p hp hq k a y := by
    change Var[fun d=>∑ y,X y d;μ]=_
    rw [variance_fun_sum hX]
    apply sum_congr rfl
    intro y _
    rw [sum_eq_single y]
    · rw [covariance_self (hX y).aemeasurable,diag]
    · intro z _ hz
      exact (hind.indepFun hz.symm).covariance_eq_zero (hX _) (hX _)
    · simp
  have a2 : variance (codeCurrent a) μ=posteriorVariance p t a := by
    have e1 := fiber_integral p hp hq ht a id
    simp only [id_eq] at e1
    rw [variance_eq_sub (finiteMemLp (codeCurrent a)),posteriorVariance,e1,
      fiber_integral p hp hq ht a (·^2)]
    rfl
  rw [←a1,←a2]
  rw [show codeResidual p k a=(fun d=>k*(codeCurrent a d-residualCenter p t a)) from
    funext (code_residual_exact p hp hq ht k a),variance_const_mul,show
      (fun d : Code L => codeCurrent a d-residualCenter p t a)=
    (fun d => codeCurrent a d+(-residualCenter p t a)) by funext d;rw [sub_eq_add_neg],
    variance_add_const (measurable_of_finite _).aestronglyMeasurable]

open scoped Classical in
theorem canonical_weight_abs (a : Mark L) (y : ZMod L) :
    |canonicalWeight a y|=|rowCurrent a y| := by
  have h := row_current_action (canon a) (orientation a) y
  rw [recover_marks] at h
  rw [h,abs_mul,spin_abs,one_mul,canonicalWeight]

open scoped Classical in
theorem native_row_abs (a : Mark L) (y : ZMod L) : |rowCurrent a y|≤(L:ℝ)/2 := by
  unfold rowCurrent
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
  have bb :
      |∑ x,grad a x y*(pairMark a x (y-1)+pairMark a x (y+1))|≤(L:ℝ)*4 := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _x : ZMod L,(4:ℝ) := by
        apply sum_le_sum
        intro x _
        have h1 : |grad a x y|≤2 := by
          change |spin (a x y)+ -spin (a (x-1) y)|≤2
          exact (abs_add_le _ _).trans_eq (by norm_num [spin_abs])
        have h2 : |pairMark a x (y-1)+pairMark a x (y+1)|≤2 := by
          exact (abs_add_le _ _).trans_eq (by norm_num [pairMark,abs_mul,spin_abs])
        rw [abs_mul]
        exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      _ = _ := by simp
  linarith

open scoped Classical in
theorem residual_abs_bound (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (k : ℝ)
    (a : Mark L) (y : ZMod L) (d : Bool) :
    |rowResidual p k a y d| ≤ 2*|k| * |rowCurrent a y| := by
  obtain ⟨h1,h2,e⟩ := row_posterior_normalized p hp hq a y
  have hb : |orientMean p a y|≤1 := by unfold orientMean;rw [abs_le]; constructor <;> linarith
  have h : |spin d-orientMean p a y|≤2 := by
    apply (abs_add_le _ _).trans
    rw [spin_abs,abs_neg]
    linarith
  unfold rowResidual
  simp only [abs_mul,canonical_weight_abs]
  calc
    _ ≤ |k| * |rowCurrent a y| * 2 := by gcongr
    _ = _ := by ring

end
end C183Centered
