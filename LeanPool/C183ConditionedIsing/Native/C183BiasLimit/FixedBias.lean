/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183BiasLimit.CurrentBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed nondegenerate bias Gaussian limit for the actual periodic current
in DRE9. This is the native leading current, not a conclusion about
finite-temperature Gibbs sector odds or a varying-bias/dilute limit. -/

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory unitInterval Filter
namespace C183BiasLimit

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem variance_pos (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < siteVariance p := by
  unfold siteVariance
  exact mul_pos (by norm_num) (pow_pos (mul_pos hp0 (sub_pos.mpr hp1)) _)

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem finiteInt {A E : Type*} [Fintype A] [NormedAddCommGroup E]
    (p : I) (f : (A → Bool) → E) : Integrable f (biasedWords p A) := by
  rw [←integrableOn_univ]
  exact IntegrableOn.of_finite Set.finite_univ

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem absMoment_le {A : Type*} [Fintype A] (p : I) (g : (A → Bool) → ℝ) :
    (∫ a, |g a| ∂biasedWords p A) ≤ Real.sqrt (∫ a, (g a)^2 ∂biasedWords p A) := by
  let m := ∫ a, |g a| ∂biasedWords p A
  let μ := biasedWords p A
  have m0 : 0≤m := integral_nonneg (fun _ => abs_nonneg _)
  have h : 0≤∫ a, (|g a|-m)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have sq (a : A → Bool) : (|g a|-m)^2 = (g a)^2 - (2*m)*|g a| + m^2 := by
    rw [← sq_abs (g a)]
    ring
  simp_rw [sq] at h
  rw [integral_add (finiteInt p _) (finiteInt p _),
    integral_sub (finiteInt p _) (finiteInt p _),integral_const_mul,integral_const] at h
  change 0 ≤ (∫ a, (g a)^2 ∂μ) - 2*m*m + (μ.real Set.univ) • m^2 at h
  have hm : μ.real Set.univ = 1 := by simp [μ,Measure.real_def]
  rw [hm,one_smul] at h
  have hv : 0≤∫ a, (g a)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  exact (Real.le_sqrt m0 hv).2 (by linarith only [h])

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem same_word_char {A : Type*} [Fintype A] (p : I)
    (F G : (A → Bool) → ℝ) (u : ℝ) :
    ‖charFun ((biasedWords p A).map F) u-charFun ((biasedWords p A).map G) u‖≤
      |u| *Real.sqrt (∫ a, (F a-G a)^2 ∂biasedWords p A) := by
  let μ := biasedWords p A
  let f (a : A→Bool) := Complex.exp ((u:ℂ)*(F a:ℂ)*Complex.I)
  let g (a : A→Bool) := Complex.exp ((u:ℂ)*(G a:ℂ)*Complex.I)
  rw [charFun_apply_real,charFun_apply_real,
    integral_map (measurable_of_finite F).aemeasurable (by fun_prop),
    integral_map (measurable_of_finite G).aemeasurable (by fun_prop)]
  change ‖(∫ a,f a ∂μ)-(∫ a,g a ∂μ)‖≤_
  rw [←integral_sub (finiteInt p f) (finiteInt p g)]
  calc
    _≤∫ a,‖f a-g a‖ ∂μ := norm_integral_le_integral_norm _
    _≤∫ a,|u| *|F a-G a| ∂μ :=
      integral_mono (finiteInt p _) (finiteInt p _)
        (fun a=>complex_phase_difference_le u (F a) (G a))
    _=|u| *(∫ a,|F a-G a| ∂μ) := integral_const_mul _ _
    _≤_ := mul_le_mul_of_nonneg_left (absMoment_le p _) (abs_nonneg _)

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem finite_block_char_power {L b : ℕ} [NeZero L] (L3 : 3 ≤ L)
    (p : I) (u c : ℝ) :
    charFun ((biasedWords p (Site L)).map (fun a=>c*centeredSubset p (keptOrigins L b) a)) u =
      (charFun ((biasedWords p (LocalVertex b)).map (localCenteredBlock (b:=b) p))
        (c*u))^((L/b)^2) := by
  rw [charFun_map_mul_comp (measurable_of_finite _).aemeasurable]
  rw [show centeredSubset p (keptOrigins L b) =
    (fun a=>∑ k : BlockIndex L b,localCenteredBlock p (readPhysicalBlock a k))
    from funext (actual_biased_kept_equals_block_sum L3 p)]
  let f (a : Site L→Bool) := readPhysicalBlock (L:=L) (b:=b) a
  let g (a : BlockIndex L b→LocalVertex b→Bool) (k : BlockIndex L b) := localCenteredBlock p (a k)
  let sumBlock (w : BlockIndex L b→ℝ) := ∑ k,w k
  change charFun ((biasedWords p (Site L)).map ((sumBlock∘g)∘f)) (c*u)=_
  have sums : Measurable sumBlock := by unfold sumBlock; fun_prop
  rw [←Measure.map_map (measurable_of_finite (sumBlock∘g)) (measurable_of_finite f),
    show (biasedWords p (Site L)).map f=_
      from actual_biased_block_words_map p,
    ←Measure.map_map sums (measurable_of_finite g)]
  have gp : (Measure.pi (fun _ : BlockIndex L b=>biasedWords p (LocalVertex b))).map g =
      Measure.pi (fun _ : BlockIndex L b=>
        (biasedWords p (LocalVertex b)).map (localCenteredBlock (b:=b) p)) :=
    Measure.pi_map_pi (fun _=>(measurable_of_finite _).aemeasurable)
  rw [gp]
  have (k : BlockIndex L b) :
      IsProbabilityMeasure ((biasedWords p (LocalVertex b)).map (localCenteredBlock (b:=b) p)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  unfold sumBlock
  rw [charFun_map_sum_pi_eq_prod]
  simp [Finset.prod_apply,Fintype.card_prod,pow_two]

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private def blockFactor (b : ℕ) : ℝ := ((b-1:ℕ):ℝ)/(b:ℝ)

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private def stdBlock (p : I) (b : ℕ) (w : LocalVertex b → Bool) : ℝ :=
  (((b-1:ℕ):ℝ) * Real.sqrt (siteVariance p))⁻¹ * localCenteredBlock p w

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem stdBlock_moments (p : I) (hp : 0 < siteVariance p) {b : ℕ} [NeZero b] (b3 : 3 ≤ b) :
    (∫ w, stdBlock p b w ∂biasedWords p (LocalVertex b))=0 ∧
      (∫ w, (stdBlock p b w)^2 ∂biasedWords p (LocalVertex b))=1 := by
  have bm : (0:ℝ)<((b-1:ℕ):ℝ) := by exact_mod_cast (show 0<b-1 by omega)
  have h := actual_biased_local_block_moments p b b3
  constructor
  · unfold stdBlock
    rw [integral_const_mul,h.1,mul_zero]
  · unfold stdBlock
    simp_rw [mul_pow]
    have hq : (((b-1:ℕ):ℝ)*Real.sqrt (siteVariance p))^2 =
        ((b-1:ℕ):ℝ)^2 * siteVariance p := by rw [mul_pow,Real.sq_sqrt hp.le]
    rw [integral_const_mul,h.2,←hq,inv_pow,inv_mul_cancel₀
      (pow_ne_zero _ (mul_ne_zero bm.ne' (Real.sqrt_pos.2 hp).ne'))]

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private def frozen (p : I) (L b : ℕ) (u : ℝ) : ℂ :=
  if h : L=0 then 1 else
    letI : NeZero L := ⟨h⟩
    charFun ((biasedWords p (Site L)).map
      (fun a=>(((L/b:ℕ):ℝ)*(b:ℝ)*siteStandardDeviation p)⁻¹*
        centeredSubset p (keptOrigins L b) a)) u

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private def gaussianChar (v : ℝ) : ℂ := Complex.exp (-((v^2:ℝ):ℂ)/2)

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem fixed_b_gaussian (p : I) (hp : 0 < siteVariance p)
    {b : ℕ} [NeZero b] (b3 : 3 ≤ b) (u : ℝ) :
    Tendsto (fun L : ℕ=>frozen p L b u) atTop (𝓝 (gaussianChar (blockFactor b*u))) := by
  let B := stdBlock p b
  let t : ℝ := blockFactor b*u
  have hm := stdBlock_moments p hp b3
  have h := tendsto_charFun_inv_sqrt_mul_pow (P:=biasedWords p (LocalVertex b))
    (X:=B) (measurable_of_finite _).aemeasurable hm.1 (by simpa [Pi.pow_apply] using hm.2) t
  have bp : 0<b := by omega
  have lim : Tendsto (fun L : ℕ=>
    (charFun ((biasedWords p (LocalVertex b)).map B)
      ((Real.sqrt ((((L/b)^2:ℕ):ℝ)))⁻¹*t))^((L/b)^2)) atTop (𝓝 (gaussianChar t)) := by
    simpa [Function.comp_def,gaussianChar] using h.comp (actual_number_of_fixed_blocks_grows bp)
  apply lim.congr'
  filter_upwards [eventually_ge_atTop b] with L Lb
  have L3 : 3≤L := b3.trans Lb
  have L0 : L≠0 := by omega
  let : NeZero L := ⟨L0⟩
  have Bp : (0:ℝ)<(b:ℝ) := by exact_mod_cast bp
  have bm : (0:ℝ)<((b-1:ℕ):ℝ) := by exact_mod_cast (show 0<b-1 by omega)
  have qp : (0:ℝ)<((L/b:ℕ):ℝ) := by exact_mod_cast (Nat.div_pos Lb bp)
  rw [frozen,dite_eq_right L0,finite_block_char_power L3]
  unfold B stdBlock
  rw [charFun_map_mul_comp (measurable_of_finite _).aemeasurable,Nat.cast_pow,Real.sqrt_sq qp.le]
  congr 2
  unfold t blockFactor siteStandardDeviation
  field_simp [Bp.ne',bm.ne',qp.ne',(Real.sqrt_pos.2 hp).ne']

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private def keptChar (p : I) (L b : ℕ) (u : ℝ) : ℂ :=
  if h : L=0 then 1 else
    letI : NeZero L := ⟨h⟩
    charFun ((biasedWords p (Site L)).map
      (fun a=>centeredSubset p (keptOrigins L b) a/((L:ℝ)*siteStandardDeviation p))) u

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem seam_char_error {L : ℕ} (L3 : 3 ≤ L) (p : I) (hp : 0 < siteVariance p)
    (b : ℕ) (u : ℝ) :
    dist (charFun ((normalizedCurrentLaw p L : ProbabilityMeasure ℝ) : Measure ℝ) u)
      (keptChar p L b u) ≤
      |u| *Real.sqrt (16*seamRelativeVariance L b) := by
  have L0 : L≠0 := by omega
  let : NeZero L := ⟨L0⟩
  rw [normalizedCurrentLaw_measure,keptChar,dite_eq_right L0,dist_eq_norm]
  apply (same_word_char p _ _ _).trans
  have q (a : Site L→Bool) :
      verticalCurrent (curryMarks a)/((L:ℝ)*siteStandardDeviation p)-
        centeredSubset p (keptOrigins L b) a/((L:ℝ)*siteStandardDeviation p) =
      centeredSubset p (seamOrigins L b) a/((L:ℝ)*siteStandardDeviation p) := by
    rw [←sub_div,actual_biased_vertical_is_retained_plus_seam L3 p b]
    congr 1
    ring
  simp_rw [q,div_eq_mul_inv,mul_comm _ (((L:ℝ)*siteStandardDeviation p)⁻¹),mul_pow]
  rw [integral_const_mul,(actual_centered_subset_moments L3 p _).2,
    exact_actual_seam_origin_count]
  have hN : (L/b)^2*(b-1)^2≤L^2 := by
    rw [← exact_actual_kept_origin_count L b,←grid_card (L:=L)]
    simpa using card_le_univ (keptOrigins L b)
  rw [Nat.cast_sub hN]
  have eq : (((L:ℝ)*siteStandardDeviation p)⁻¹)^2*
      (((L^2:ℕ):ℝ)-((((L/b)^2*(b-1)^2:ℕ)):ℝ))*siteVariance p = 16*seamRelativeVariance L b := by
    unfold siteStandardDeviation seamRelativeVariance
    push_cast
    have lp : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero L0
    field_simp [lp.ne',(Real.sqrt_pos.2 hp).ne']
    rw [Real.sq_sqrt hp.le]
    ring
  rw [←mul_assoc,eq]

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem rescale_char_error {L b : ℕ} (b3 : 3 ≤ b) (Lb : b ≤ L)
    (p : I) (hp : 0 < siteVariance p) (u : ℝ) :
    dist (keptChar p L b u) (frozen p L b u) ≤
      |u| * (((L%b:ℕ):ℝ)/(L:ℝ)) := by
  have L0 : L≠0 := by omega
  let : NeZero L := ⟨L0⟩
  have bp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have lp : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero L0
  have qp : (0:ℝ)<((L/b:ℕ):ℝ) := by exact_mod_cast (Nat.div_pos Lb (show 0<b by omega))
  have sp : 0<siteStandardDeviation p := Real.sqrt_pos.2 hp
  rw [keptChar,frozen,dite_eq_right L0,dite_eq_right L0,dist_eq_norm]
  let K := centeredSubset p (keptOrigins L b)
  let d := ((L:ℝ)*siteStandardDeviation p)⁻¹-(((L/b:ℕ):ℝ)*(b:ℝ)*siteStandardDeviation p)⁻¹
  have q (a : Site L→Bool) :
      K a/((L:ℝ)*siteStandardDeviation p)-
        (((L/b:ℕ):ℝ)*(b:ℝ)*siteStandardDeviation p)⁻¹*K a=d*K a := by
    unfold d
    rw [div_eq_inv_mul,sub_mul]
  calc
    _≤|u| *Real.sqrt (∫ a,(d*K a)^2 ∂biasedWords p (Site L)) := by
      simpa only [q] using same_word_char p
        (fun a=>K a/((L:ℝ)*siteStandardDeviation p))
        (fun a=>(((L/b:ℕ):ℝ)*(b:ℝ)*siteStandardDeviation p)⁻¹*K a) u
    _=|u| *(|d| *(((L/b:ℕ):ℝ)*((b-1:ℕ):ℝ)*siteStandardDeviation p)) := by
      simp_rw [mul_pow]
      rw [integral_const_mul]
      change |u| *Real.sqrt
        (d^2*(∫ a,(centeredSubset p (keptOrigins L b) a)^2 ∂biasedWords p (Site L))) = _
      rw [(actual_centered_subset_moments (b3.trans Lb) p _).2,exact_actual_kept_origin_count]
      push_cast
      have h : siteStandardDeviation p^2=siteVariance p := Real.sq_sqrt hp.le
      rw [←h]
      congr 1
      rw [show d^2*(((L/b:ℕ):ℝ)^2*((b-1:ℕ):ℝ)^2*siteStandardDeviation p^2) =
          (|d| *(((L/b:ℕ):ℝ)*((b-1:ℕ):ℝ)*siteStandardDeviation p))^2 by
            simp only [mul_pow,sq_abs],
        Real.sqrt_sq (by positivity)]
    _≤_ := by
      have rem : (b:ℝ)*((L/b:ℕ):ℝ)+((L%b:ℕ):ℝ)=L := by exact_mod_cast Nat.div_add_mod L b
      have de : d= -((L%b:ℕ):ℝ)/((L:ℝ)*((L/b:ℕ):ℝ)*(b:ℝ)*siteStandardDeviation p) := by
        unfold d
        field_simp [lp.ne',qp.ne',bp.ne',sp.ne']
        nlinarith only [rem]
      rw [de,abs_div,abs_neg,abs_of_nonneg (by positivity : 0≤((L%b:ℕ):ℝ)),
        abs_of_pos (by positivity : 0<(L:ℝ)*((L/b:ℕ):ℝ)*(b:ℝ)*siteStandardDeviation p)]
      have lb : ((b-1:ℕ):ℝ)≤b := by exact_mod_cast Nat.sub_le b 1
      calc
        _≤|u| * ((((L%b:ℕ):ℝ)/((L:ℝ)*((L/b:ℕ):ℝ)*(b:ℝ)*siteStandardDeviation p))*
          (((L/b:ℕ):ℝ)*(b:ℝ)*siteStandardDeviation p)) := by gcongr
        _=_ := by field_simp [lp.ne',qp.ne',bp.ne',sp.ne']

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem blockFactor_tends_one : Tendsto blockFactor atTop (𝓝 1) := by
  have inv : Tendsto (fun b : ℕ=>(b:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub inv
  apply (show Tendsto (fun b : ℕ=>(1:ℝ)-(b:ℝ)⁻¹) atTop (𝓝 1) from by simpa using h).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with b hb
  have p : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  unfold blockFactor
  rw [Nat.cast_sub hb,Nat.cast_one]
  field_simp [p.ne']

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem seam_limit_small (u : ℝ) :
    Tendsto (fun b : ℕ=>|u| *Real.sqrt (1-(blockFactor b)^2)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub
    (blockFactor_tends_one.pow 2)
  have h0 : Tendsto (fun b : ℕ=>1-(blockFactor b)^2) atTop (𝓝 0) := by simpa using h
  simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h0).const_mul |u|

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem remainder_tends_zero {b : ℕ} (bp : 0 < b) (u : ℝ) :
    Tendsto (fun L : ℕ=>|u| * (((L%b:ℕ):ℝ)/(L:ℝ))) atTop (𝓝 0) := by
  have lim : Tendsto (fun L : ℕ=>|u| *(b:ℝ)*(L:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (|u| *(b:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · exact Eventually.of_forall (fun L=>by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with L Lp
    have rem : (((L%b:ℕ):ℝ))≤b := by exact_mod_cast (Nat.mod_lt L bp).le
    rw [div_eq_mul_inv,mul_assoc]
    gcongr

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
private theorem actual_standard_char_limit (p : I) (hp : 0 < siteVariance p) (u : ℝ) :
    Tendsto (fun L : ℕ=>charFun (normalizedCurrentLaw p L : Measure ℝ) u)
      atTop (𝓝 (gaussianChar u)) := by
  apply Metric.tendsto_nhds.2
  intro ε ep
  have small1 := (seam_limit_small u).eventually
    (Iio_mem_nhds (show (0:ℝ)<ε/4 by positivity))
  have G : Continuous gaussianChar := by unfold gaussianChar; fun_prop
  have hG : Tendsto (fun b : ℕ=>gaussianChar (blockFactor b*u)) atTop (𝓝 (gaussianChar u)) := by
    simpa [Function.comp_def] using
      (G.continuousAt.tendsto.comp (blockFactor_tends_one.mul_const u))
  have small2 := (Metric.tendsto_nhds.1 hG) (ε/4) (by positivity)
  obtain ⟨b,b3,es,eg⟩ := ((eventually_ge_atTop (3:ℕ)).and (small1.and small2)).exists
  have bp : 0<b := by omega
  let : NeZero b := ⟨Nat.ne_of_gt bp⟩
  have eqb : blockFactor b=((b:ℝ)-1)/(b:ℝ) := by
    unfold blockFactor
    rw [Nat.cast_sub (by omega : 1≤b),Nat.cast_one]
  have ob : Tendsto (fun L : ℕ=>|u| *Real.sqrt (16*seamRelativeVariance L b)) atTop
      (𝓝 (|u| *Real.sqrt (1-(blockFactor b)^2))) := by
    have t := (true_seam_variance_limit (by omega : 2≤b)).const_mul (16:ℝ)
    have h : 16 * ((1 - (((b : ℝ) - 1) / (b : ℝ)) ^ 2) / 16) =
        1 - (((b : ℝ) - 1) / (b : ℝ)) ^ 2 := by ring
    simpa only [Function.comp_def, h, eqb] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp t).const_mul |u|
  have ev := ob.eventually (Iio_mem_nhds (Set.mem_Iio.mp es))
  have ec := (remainder_tends_zero bp u).eventually
    (Iio_mem_nhds (show (0:ℝ)<ε/4 by positivity))
  have ef := (Metric.tendsto_nhds.1 (fixed_b_gaussian p hp b3 u)) (ε/4) (by positivity)
  filter_upwards [eventually_ge_atTop b,ev,ec,ef] with L Lb hl hc hf
  let F := charFun (normalizedCurrentLaw p L : Measure ℝ) u
  let K := keptChar p L b u
  let B := frozen p L b u
  let G := gaussianChar (blockFactor b*u)
  have A : dist F K<ε/4 := (seam_char_error (b3.trans Lb) p hp b u).trans_lt (Set.mem_Iio.mp hl)
  have B' : dist K B<ε/4 := (rescale_char_error b3 Lb p hp u).trans_lt (Set.mem_Iio.mp hc)
  have C : dist B G<ε/4 := hf
  have D : dist G (gaussianChar u)<ε/4 := eg
  have t1 := dist_triangle F K (gaussianChar u)
  have t2 := dist_triangle K B (gaussianChar u)
  have t3 := dist_triangle B G (gaussianChar u)
  change dist F (gaussianChar u)<ε
  linarith only [A,B',C,D,t1,t2,t3]

open scoped Classical NNReal Topology in
open C183Blocks C183Gradient C183Fair C183Screened C183Dipole in
/-- DRE9 fixed-bias normal limit for the actual measured vertical-domino
current, under its Bernoulli mark law. No Gibbs transfer is included. -/
theorem actual_fixed_bias_vertical_current_converges_gaussian
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Tendsto (normalizedCurrentLaw p) atTop (𝓝 standardGaussian) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro u
  have h : charFun (standardGaussian : Measure ℝ) u=gaussianChar u := by
    change charFun (gaussianReal 0 (1:ℝ≥0)) u=_
    rw [charFun_gaussianReal]
    unfold gaussianChar
    congr 1
    push_cast
    ring
  rw [h]
  exact actual_standard_char_limit p (variance_pos p hp0 hp1) u

end C183BiasLimit
