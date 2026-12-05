/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Blocks.Seam
public import Mathlib.Probability.CentralLimitTheorem

/-! The exact finite characteristic power and its pinned scalar Gaussian
limit for each fixed physical block size. -/

@[expose] public section

namespace C183Blocks
noncomputable section

variable {L b : ℕ} [NeZero L]

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
/-- The torus origins of plaquettes wholly inside the chosen block. -/
def oneBlockOrigins (k : BlockIndex L b) : Finset (Site L) :=
  (univ : Finset (LocalOrigin b)).image (placedOrigin k)

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
omit [NeZero L] in
theorem one_physical_block_origin_count (k : BlockIndex L b) :
    (oneBlockOrigins k).card=(b-1)^2 := by
  unfold oneBlockOrigins
  have inj : Function.Injective (placedOrigin k) := by
    intro i j h
    have e : (k,i)=(k,j) := actual_placed_origin_injective h
    exact congrArg (fun z : BlockIndex L b×LocalOrigin b=>z.2) e
  rw [card_image_of_injective _ inj,card_univ]
  simp [Fintype.card_prod,pow_two]

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
omit [NeZero L] in
theorem actual_one_local_block_sum_bridge (L3 : 3 ≤ L) (k : BlockIndex L b) (a : Site L → Bool) :
    cubicSubsetSum (oneBlockOrigins k) a=localBlockSum (readPhysicalBlock a k) := by
  unfold cubicSubsetSum oneBlockOrigins localBlockSum
  have inj : Function.Injective (placedOrigin k) := by
    intro i j h
    have e : (k,i)=(k,j) := actual_placed_origin_injective h
    exact congrArg (fun z : BlockIndex L b×LocalOrigin b=>z.2) e
  rw [sum_image (fun _ _ _ _ h=>inj h)]
  simp_rw [actual_physical_cubic_placings_match L3]

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
theorem actual_one_local_block_word_law (k : BlockIndex L b) :
    (literalFairWordMeasure (Site L)).map (fun a=>readPhysicalBlock a k)=
      literalFairWordMeasure (LocalVertex b) := by
  let e : LocalVertex b↪Site L := ⟨placedVertex k,by
    intro i j h
    have eq : (k,i)=(k,j) := actual_placed_vertex_injective h
    exact congrArg (fun z : BlockIndex L b×LocalVertex b=>z.2) eq⟩
  exact fair_word_restriction_injective_map e

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
theorem actual_one_block_integrated_moments (b : ℕ) [NeZero b] (b3 : 3 ≤ b) :
    (∫ w, localBlockSum (b:=b) w ∂literalFairWordMeasure (LocalVertex b))=0 ∧
      (∫ w, (localBlockSum (b:=b) w)^2 ∂literalFairWordMeasure (LocalVertex b))=
        (((b-1:ℕ):ℝ)^2)/16 := by
  have bp : 0<b := by omega
  let k : BlockIndex b b := ⟨⟨0,by simp [Nat.div_self bp]⟩,⟨0,by simp [Nat.div_self bp]⟩⟩
  have e := actual_one_local_block_word_law k
  let f (a : Site b→Bool) := readPhysicalBlock a k
  have fm : AEMeasurable f (literalFairWordMeasure (Site b)) :=
    (measurable_of_finite _).aemeasurable
  have transfer (G : (LocalVertex b→Bool)→ℝ) : (∫ w,G w ∂literalFairWordMeasure (LocalVertex b))=
      ∫ a,G (f a) ∂literalFairWordMeasure (Site b) := by
    rw [←e]
    exact integral_map fm ((measurable_of_finite _).aestronglyMeasurable)
  constructor
  · rw [transfer]
    simp_rw [show ∀ a,localBlockSum (f a)=cubicSubsetSum (oneBlockOrigins k) a
      from fun a=>(actual_one_local_block_sum_bridge b3 k a).symm]
    rw [←actual_grid_fairMean_is_integral]
    exact cubic_subset_exact_fair_center b3 _
  · rw [transfer]
    simp_rw [show ∀ a,localBlockSum (f a)=cubicSubsetSum (oneBlockOrigins k) a
      from fun a=>(actual_one_local_block_sum_bridge b3 k a).symm]
    rw [←actual_grid_fairMean_is_integral,exact_actual_cubic_subset_variance b3,
      one_physical_block_origin_count,Nat.cast_pow]

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
/-- The cubic block sum divided by its fair-law standard deviation for `3 ≤ b`. -/
def standardizedBlock (b : ℕ) (w : LocalVertex b → Bool) : ℝ :=
  4/((b-1:ℕ):ℝ)*localBlockSum w

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
theorem actual_standard_block_centered_unit_square (b : ℕ) [NeZero b] (b3 : 3 ≤ b) :
    (∫ w,standardizedBlock b w ∂literalFairWordMeasure (LocalVertex b))=0 ∧
      (∫ w,(standardizedBlock b w)^2 ∂literalFairWordMeasure (LocalVertex b))=1 := by
  have Hp := actual_one_block_integrated_moments b b3
  have p : (0:ℝ)<((b-1:ℕ):ℝ) := by exact_mod_cast (show 0<b-1 by omega)
  constructor
  · unfold standardizedBlock
    rw [integral_const_mul,Hp.1,mul_zero]
  · unfold standardizedBlock
    simp_rw [mul_pow]
    rw [integral_const_mul,Hp.2]
    field_simp [p.ne']; ring

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
theorem physical_fixed_block_sum_characteristic_power (L3 : 3 ≤ L) (u c : ℝ) :
    charFun ((literalFairWordMeasure (Site L)).map (fun a=>c*cubicSubsetSum (keptOrigins L b) a)) u=
      (charFun ((literalFairWordMeasure (LocalVertex b)).map (localBlockSum (b:=b)))
        (c*u))^((L/b)^2) := by
  rw [charFun_map_mul_comp (measurable_of_finite _).aemeasurable]
  rw [show cubicSubsetSum (keptOrigins L b)=
    (fun a=>∑ k : BlockIndex L b,localBlockSum (readPhysicalBlock a k))
    from funext (true_retained_cubic_equals_block_sum L3)]
  let f (a : Site L→Bool) := readPhysicalBlock (L:=L) (b:=b) a
  let g (a : BlockIndex L b→LocalVertex b→Bool) (k : BlockIndex L b) := localBlockSum (a k)
  let sumBlock (w : BlockIndex L b→ℝ) := ∑ k,w k
  change charFun ((literalFairWordMeasure (Site L)).map ((sumBlock∘g)∘f)) (c*u)=_
  have sums : Measurable sumBlock := by unfold sumBlock; fun_prop
  rw [←Measure.map_map (measurable_of_finite (sumBlock∘g)) (measurable_of_finite f),
    show (literalFairWordMeasure (Site L)).map f=_
      from literal_physical_block_joint_product_law,
    ←Measure.map_map (sums) (measurable_of_finite g)]
  have gp : (Measure.pi (fun _ : BlockIndex L b=>literalFairWordMeasure (LocalVertex b))).map g=
      Measure.pi (fun _ : BlockIndex L b=>
        (literalFairWordMeasure (LocalVertex b)).map (localBlockSum (b:=b))) :=
    Measure.pi_map_pi (fun _=>(measurable_of_finite _).aemeasurable)
  rw [gp]
  have (k : BlockIndex L b) :
    IsProbabilityMeasure ((literalFairWordMeasure (LocalVertex b)).map (localBlockSum (b:=b))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  unfold sumBlock
  rw [charFun_map_sum_pi_eq_prod]
  simp [Finset.prod_apply,Fintype.card_prod,pow_two]

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
theorem actual_number_of_fixed_blocks_grows {b : ℕ} (bp : 0 < b) :
    Tendsto (fun L : ℕ=>(L/b)^2) atTop atTop := by
  apply (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (n*b)] with L h
  exact (Nat.le_div_iff_mul_le bp).mpr h

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
/-- The fair kept-sum characteristic function with normalization `(L / b) * b`. -/
def frozenBlockChar (L b : ℕ) (u : ℝ) : ℂ :=
  if h : L=0 then 1 else
    letI : NeZero L := ⟨h⟩
    charFun ((literalFairWordMeasure (Site L)).map
      (fun a=>(1/((L/b:ℕ):ℝ)/(b:ℝ))*cubicSubsetSum (keptOrigins L b) a)) u

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
theorem fixed_physical_block_characteristic_gaussian_limit (b : ℕ) [NeZero b] (b3 : 3 ≤ b) (u : ℝ) :
    Tendsto (fun L : ℕ=>frozenBlockChar L b u) atTop
      (𝓝 (Complex.exp (-(((((b-1:ℕ):ℝ)/(4*(b:ℝ)))*u)^2:ℝ)/2))) := by
  let B (w : LocalVertex b→Bool) := standardizedBlock b w
  let θ : ℝ := (((b-1:ℕ):ℝ)/(4*(b:ℝ)))*u
  have μ := actual_standard_block_centered_unit_square b b3
  have h := tendsto_charFun_inv_sqrt_mul_pow (P:=literalFairWordMeasure (LocalVertex b))
    (X:=B) (measurable_of_finite _).aemeasurable μ.1 (by simpa [Pi.pow_apply] using μ.2) θ
  have bp : 0<b := by omega
  have seq := h.comp (actual_number_of_fixed_blocks_grows bp)
  have lim : Tendsto (fun L : ℕ=>
      (charFun ((literalFairWordMeasure (LocalVertex b)).map B)
        ((Real.sqrt ((((L/b)^2:ℕ):ℝ)))⁻¹*θ))^((L/b)^2)) atTop
        (𝓝 (Complex.exp (-((θ^2:ℝ):ℂ)/2))) := by simpa [Function.comp_def] using seq
  apply lim.congr'
  filter_upwards [eventually_ge_atTop b] with L Lb
  have L3 : 3≤L := b3.trans Lb
  have L0 : L≠0 := by omega
  let : NeZero L := ⟨L0⟩
  have Bp : (0:ℝ)<(b:ℝ) := by exact_mod_cast bp
  have bm : (0:ℝ)<((b-1:ℕ):ℝ) := by exact_mod_cast (show 0<b-1 by omega)
  have qp : (0:ℝ)<((L/b:ℕ):ℝ) := by
    exact_mod_cast (Nat.div_pos Lb bp)
  rw [frozenBlockChar,dite_eq_right L0,physical_fixed_block_sum_characteristic_power L3]
  change (charFun ((literalFairWordMeasure (LocalVertex b)).map
        (fun w=> (4/((b-1:ℕ):ℝ))*localBlockSum w)) _) ^ _ = _
  rw [charFun_map_mul_comp (measurable_of_finite _).aemeasurable,Nat.cast_pow,
    Real.sqrt_sq qp.le]
  congr 2
  unfold θ
  field_simp [Bp.ne',bm.ne',qp.ne']

end
end C183Blocks
