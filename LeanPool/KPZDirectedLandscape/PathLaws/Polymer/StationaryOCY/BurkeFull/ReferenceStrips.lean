/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Notation
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.FirstMeeting

/-! # Reference strips -/

@[expose] public section

/-!
# Reference-coordinate strips

Z, `eq:small-diagonal`. The first-jump decomposition bounds every
noninitial reference coordinate on an interval of length twice its radius.
The initial coordinate is deterministic and is kept separate.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Pairing

/-- The exponential first-jump law has density at most beta;
Z, `eq:small-diagonal`, using `eq:shifted-reference`. -/
theorem first_jump_interval_bound (β : PositiveReal) (a b : ℝ) :
    StationaryOneLevel.reference β 0 (Icc a b) ≤
      ENNReal.ofReal β.val * ENNReal.ofReal (b - a) := by
  change (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
    (fun t => ENNReal.ofReal (β.val * Real.exp (-β.val * t)))) (Icc a b) ≤ _
  rw [withDensity_apply _ measurableSet_Icc]
  calc
    _ ≤ ∫⁻ _t in Icc a b, ENNReal.ofReal β.val
        ∂(volume : Measure ℝ).restrict (Ioi 0) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioi)] with t _ ht
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_right β.property.le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr β.property.le) ht.le))
    _ = ENNReal.ofReal β.val * ((volume : Measure ℝ).restrict (Ioi 0)) (Icc a b) :=
      setLIntegral_const _ _
    _ ≤ ENNReal.ofReal β.val * volume (Icc a b) :=
      mul_le_mul_right (Measure.restrict_le_self _) _
    _ = _ := by rw [Real.volume_Icc]

/-- Every noninitial jump coordinate has a bounded reference density;
Z, `eq:small-diagonal`. The unused tail contributes only its finite mass. -/
theorem reference_coordinate_interval_bound (β : PositiveReal) (m : ℕ)
    (j : Fin (m + 2)) (hj : 0 < j.val) (a b : ℝ) :
    reference β (m + 1) {γ | jump γ j ∈ Icc a b} ≤
      ENNReal.ofReal β.val * ENNReal.ofReal (b - a) * reference β m univ := by
  have : SigmaFinite (StationaryOneLevel.reference β 0) := by
    change SigmaFinite (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun t => ENNReal.ofReal (β.val * Real.exp (-β.val * t))))
    infer_instance
  have hs : MeasurableSet {γ : JumpTimes (m + 1) | jump γ j ∈ Icc a b} :=
    (measurable_jump j) measurableSet_Icc
  rw [← reference_first_jump β m, Measure.map_apply (firstJumpEquiv m).measurable hs,
    Measure.prod_apply_symm ((firstJumpEquiv m).measurable hs)]
  calc
    _ ≤ ∫⁻ _η : JumpTimes m,
        ENNReal.ofReal β.val * ENNReal.ofReal (b - a) ∂reference β m := by
      apply lintegral_mono
      intro η
      let i : Fin (m + 1) := ⟨j.val - 1, by omega⟩
      have hji : j = i.succ := Fin.ext (by dsimp only [i]; simp only [Fin.val_succ]; omega)
      let c : ℝ := jump η i
      have he : (fun t : ℝ => firstJumpEquiv m (t, η)) ⁻¹'
          {γ | jump γ j ∈ Icc a b} = Icc (a - c) (b - c) := by
        ext t
        change jump (firstJumpEquiv m (t, η)) j ∈ Icc a b ↔ _
        rw [hji, jump_succ]
        have hv : firstJumpEquiv m (t, η) i = t + c := by
          change firstJumpEquiv m (t, η) i = t + jump η i
          refine Fin.cases ?_ (fun l => ?_) i
          · rw [jump_zero, add_zero]
            rfl
          · rw [jump_succ]
            exact add_comm _ _
        rw [hv]
        simp only [mem_Icc]
        constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
      change StationaryOneLevel.reference β 0
        ((fun t : ℝ => firstJumpEquiv m (t, η)) ⁻¹'
          {γ | jump γ j ∈ Icc a b}) ≤ _
      rw [he]
      have hb := first_jump_interval_bound β (a - c) (b - c)
      rw [sub_sub_sub_cancel_right] at hb
      exact hb
    _ = _ := lintegral_const _

/-- A reference coordinate falls in a translated strip with mass proportional
to its width; Z, `eq:small-diagonal`. -/
theorem reference_coordinate_strip_bound (β : PositiveReal) {m : ℕ}
    (j : Fin (m + 1)) (hj : 0 < j.val) (a δ : ℝ) :
    reference β m {γ | |jump γ j - a| ≤ δ} ≤
      (ENNReal.ofReal β.val * reference β (m - 1) univ) * ENNReal.ofReal (2 * δ) := by
  cases m with
  | zero => omega
  | succ m =>
    have he : {γ : JumpTimes (m + 1) | |jump γ j - a| ≤ δ} =
        {γ | jump γ j ∈ Icc (a - δ) (a + δ)} := by
      ext γ
      simp only [mem_ofPred_eq, abs_le, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
    rw [he]
    have hh := reference_coordinate_interval_bound β m j hj (a - δ) (a + δ)
    rw [show a + δ - (a - δ) = 2 * δ by ring] at hh
    rw [show m + 1 - 1 = m by omega]
    exact hh.trans_eq (mul_right_comm _ _ _)

/-- A nonconstant upper coordinate gives a uniform reference product strip
bound, including a deterministic lower initial coordinate; Z, `eq:small-diagonal`. -/
theorem reference_upper_strip_bound (β : PositiveReal) {m l : ℕ}
    (i : Fin (m + 1)) (hi : 0 < i.val) (j : Fin (l + 1)) (a δ : ℝ) :
    ((reference β m).prod (reference β l))
        {z | |a + jump z.1 i - jump z.2 j| ≤ δ} ≤
      ((ENNReal.ofReal β.val * reference β (m - 1) univ) *
        ENNReal.ofReal (2 * δ)) * reference β l univ := by
  have hm : Measurable (fun z : JumpTimes m × JumpTimes l =>
      a + jump z.1 i - jump z.2 j) :=
    (measurable_const.add ((measurable_jump i).comp measurable_fst)).sub
      ((measurable_jump j).comp measurable_snd)
  have hs : MeasurableSet {z : JumpTimes m × JumpTimes l |
      |a + jump z.1 i - jump z.2 j| ≤ δ} :=
    measurableSet_le hm.norm measurable_const
  rw [Measure.prod_apply_symm hs]
  calc
    _ ≤ ∫⁻ _γ : JumpTimes l,
        (ENNReal.ofReal β.val * reference β (m - 1) univ) *
          ENNReal.ofReal (2 * δ) ∂reference β l := by
      apply lintegral_mono
      intro γ
      have he : (fun η : JumpTimes m => (η, γ)) ⁻¹'
          {z | |a + jump z.1 i - jump z.2 j| ≤ δ} =
          {η | |jump η i - (jump γ j - a)| ≤ δ} := by
        ext η
        change |a + jump η i - jump γ j| ≤ δ ↔ |jump η i - (jump γ j - a)| ≤ δ
        rw [show a + jump η i - jump γ j = jump η i - (jump γ j - a) by ring]
      change (reference β m) ((fun η : JumpTimes m => (η, γ)) ⁻¹'
        {z | |a + jump z.1 i - jump z.2 j| ≤ δ}) ≤ _
      rw [he]
      exact reference_coordinate_strip_bound β i hi _ δ
    _ = _ := lintegral_const _

/-- A nonconstant lower coordinate gives the complementary reference strip
bound, including a deterministic upper initial coordinate; Z, `eq:small-diagonal`. -/
theorem reference_lower_strip_bound (β : PositiveReal) {m l : ℕ}
    (i : Fin (m + 1)) (j : Fin (l + 1)) (hj : 0 < j.val) (a δ : ℝ) :
    ((reference β m).prod (reference β l))
        {z | |a + jump z.1 i - jump z.2 j| ≤ δ} ≤
      ((ENNReal.ofReal β.val * reference β (l - 1) univ) *
        ENNReal.ofReal (2 * δ)) * reference β m univ := by
  have hm : Measurable (fun z : JumpTimes m × JumpTimes l =>
      a + jump z.1 i - jump z.2 j) :=
    (measurable_const.add ((measurable_jump i).comp measurable_fst)).sub
      ((measurable_jump j).comp measurable_snd)
  have hs : MeasurableSet {z : JumpTimes m × JumpTimes l |
      |a + jump z.1 i - jump z.2 j| ≤ δ} :=
    measurableSet_le hm.norm measurable_const
  rw [Measure.prod_apply hs]
  calc
    _ ≤ ∫⁻ _η : JumpTimes m,
        (ENNReal.ofReal β.val * reference β (l - 1) univ) *
          ENNReal.ofReal (2 * δ) ∂reference β m := by
      apply lintegral_mono
      intro η
      have he : Prod.mk η ⁻¹'
          {z | |a + jump z.1 i - jump z.2 j| ≤ δ} =
          {γ | |jump γ j - (a + jump η i)| ≤ δ} := by
        ext γ
        change |a + jump η i - jump γ j| ≤ δ ↔ |jump γ j - (a + jump η i)| ≤ δ
        rw [abs_sub_comm]
      change (reference β l) (Prod.mk η ⁻¹'
        {z | |a + jump z.1 i - jump z.2 j| ≤ δ}) ≤ _
      rw [he]
      exact reference_coordinate_strip_bound β j hj _ δ
    _ = _ := lintegral_const _

/-- Every nonconstant coordinate difference has a reference strip bound
uniform in the spatial shift; Z, `eq:small-diagonal`. -/
theorem reference_product_strip_real_bound (β : PositiveReal) {m l : ℕ}
    (i : Fin (m + 1)) (j : Fin (l + 1)) (hij : 0 < i.val ∨ 0 < j.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a δ : ℝ, 0 ≤ δ →
      (((reference β m).prod (reference β l))
        {z | |a + jump z.1 i - jump z.2 j| ≤ δ}).toReal ≤ C * δ := by
  have hβ : 0 < β.val := β.property
  rcases hij with hi | hj
  · let C := 2 * β.val * (reference β (m - 1) univ).toReal *
      (reference β l univ).toReal
    refine ⟨C, by dsimp only [C]; positivity, fun a δ hδ => ?_⟩
    have hfin : ((ENNReal.ofReal β.val * reference β (m - 1) univ) *
        ENNReal.ofReal (2 * δ)) * reference β l univ ≠ ∞ :=
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top _ _)) ENNReal.ofReal_ne_top) (measure_ne_top _ _)
    have hh := ENNReal.toReal_mono hfin (reference_upper_strip_bound β i hi j a δ)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal β.property.le,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hδ)] at hh
    exact hh.trans_eq (by dsimp only [C]; ring)
  · let C := 2 * β.val * (reference β (l - 1) univ).toReal *
      (reference β m univ).toReal
    refine ⟨C, by dsimp only [C]; positivity, fun a δ hδ => ?_⟩
    have hfin : ((ENNReal.ofReal β.val * reference β (l - 1) univ) *
        ENNReal.ofReal (2 * δ)) * reference β m univ ≠ ∞ :=
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top _ _)) ENNReal.ofReal_ne_top) (measure_ne_top _ _)
    have hh := ENNReal.toReal_mono hfin (reference_lower_strip_bound β i j hj a δ)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal β.property.le,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hδ)] at hh
    exact hh.trans_eq (by dsimp only [C]; ring)

/-- Jump coordinates are continuous, including the deterministic initial one;
Z, `eq:covariance-kernel`. -/
theorem continuous_jump_coordinate {m : ℕ} (i : Fin (m + 1)) :
    Continuous (fun γ : JumpTimes m => jump γ i) := by
  unfold jump
  split
  · exact continuous_const
  · exact continuous_apply _

/-- The reference density is jointly measurable in the environment and tail;
Z, `eq:Q`. -/
theorem measurable_reference_density {β : PositiveReal} {n : ℕ}
    (x : ℝ) (k : Fin (n + 1)) :
    Measurable (fun z : Model β n × JumpTimes (n - k.val) =>
      normalization β (n - k.val) * weight β z.1.val x k z.2 / Z z.1 x k) := by
  have hh := (continuous_H_joint k).comp
    (show Continuous (fun z : Model β n × JumpTimes (n - k.val) =>
      ((z.1.val, x), z.2)) by fun_prop)
  have hz : Measurable (fun z : Model β n × JumpTimes (n - k.val) => Z z.1 x k) :=
    (measurable_Z_F k).1.comp (measurable_fst.prodMk measurable_const)
  exact ((hh.measurable.const_mul β.val).exp.const_mul _).div hz

/-- Bounded covariance kernels are measurable in the actual model;
Z, `eq:covariance-kernel`. -/
theorem measurable_kernel {β : PositiveReal} {n : ℕ}
    (ψ : Primitive) (k : Fin (n + 1)) (x y : ℝ) :
    Measurable (fun M : Model β n => K M ψ k x y) := by
  have hu : Measurable (fun z : Model β n × (JumpTimes (n - k.val) × JumpTimes n) =>
      normalization β (n - k.val) * weight β z.1.val y k z.2.1 / Z z.1 y k) :=
    (measurable_reference_density (β := β) (n := n) y k).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hl : Measurable (fun z : Model β n × (JumpTimes (n - k.val) × JumpTimes n) =>
      normalization β n * weight β z.1.val x 0 z.2.2 / Z z.1 x 0) :=
    (measurable_reference_density (β := β) (n := n) x 0).comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have ht := ((pairing_measurable ψ k x y).comp measurable_snd).mul (hu.mul hl)
  have hm := (ht.stronglyMeasurable.integral_prod_right'
    (ν := (reference β (n - k.val)).prod (reference β n))).measurable
  have he : (fun M : Model β n => K M ψ k x y) = fun M =>
      ∫ z, pairingIntegrand ψ.val k x y z *
        ((normalization β (n - k.val) * weight β M.val y k z.1 / Z M y k) *
          (normalization β n * weight β M.val x 0 z.2 / Z M x 0))
        ∂(reference β (n - k.val)).prod (reference β n) := by
    funext M
    exact (integral_Q_prod M M y x k 0 _ (kernel_spec M ψ k x y).1).2
  rw [he]
  exact hm

/-- Mollifying the environment is measurable on the polynomial carrier;
Z, `eq:mollification`. -/
theorem measurable_smoothed_model {β : PositiveReal} {n : ℕ}
    (φ : RealMollifier) (ε : Scale) :
    Measurable (fun M : PolyModel β n => smoothedModel M φ ε) := by
  apply Measurable.subtype_mk
  change Measurable (fun M : PolyModel β n =>
    mollifiedEnvironment M.val.val φ.toFun (mollifier_domain φ)
      ⟨ε.val, ε.property.1.le⟩)
  exact (continuous_mollifiedEnvironment_input φ.toFun (mollifier_domain φ) _).measurable.comp
    (measurable_subtype_coe.comp measurable_subtype_coe)

/-- A continuous bounded primitive gives continuous spatial kernel sections;
Z, `eq:spatial-TV-continuity`, `eq:covariance-kernel`. -/
theorem continuous_kernel {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (ψ : Primitive) (hψ : Continuous ψ.val) (k : Fin (n + 1)) :
    Continuous (fun p : ℝ × ℝ => K M ψ k p.1 p.2) := by
  let d := fun (i : Fin (n + 1)) u (γ : JumpTimes (n - i.val)) =>
    normalization β (n - i.val) * weight β M.val u i γ / Z M u i
  have hd (i : Fin (n + 1)) (γ : JumpTimes (n - i.val)) :
      Continuous (fun u => d i u γ) :=
    ((Real.continuous_exp.comp ((continuous_H_start M.val i γ).const_mul β.val)).const_mul _).div
      (continuous_Z_of_polynomial M A hA hb i) (fun u => (M.property u i).2.ne')
  have hj (i : Fin (n - k.val + 1)) :
      Continuous (fun z : (ℝ × ℝ) × (JumpTimes (n - k.val) × JumpTimes n) =>
        jump z.2.1 i) :=
    (continuous_jump_coordinate i).comp (continuous_fst.comp continuous_snd)
  have hl (i : Fin (n + 1)) :
      Continuous (fun z : (ℝ × ℝ) × (JumpTimes (n - k.val) × JumpTimes n) =>
        jump z.2.2 i) :=
    (continuous_jump_coordinate i).comp (continuous_snd.comp continuous_snd)
  have hp : Continuous (fun z : (ℝ × ℝ) × (JumpTimes (n - k.val) × JumpTimes n) =>
      pairingIntegrand ψ.val k z.1.1 z.1.2 z.2) := by
    unfold pairingIntegrand
    fun_prop
  have he : (fun p : ℝ × ℝ => K M ψ k p.1 p.2) =
      fun p => ∫ z, pairingIntegrand ψ.val k p.1 p.2 z *
        (d k p.2 z.1 * d 0 p.1 z.2)
        ∂(reference β (n - k.val)).prod (reference β n) := by
    funext p
    exact (integral_Q_prod M M p.2 p.1 k 0 _ (kernel_spec M ψ k p.1 p.2).1).2
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro a
  let R := max |a.1| |a.2| + 1
  let S : TopologicalSpace.Compacts ℝ := ⟨Icc (-R) R, isCompact_Icc⟩
  let U := densityOn M A hA hb S k
  let L := densityOn M A hA hb S 0
  let C : ℝ := 2 * (n - k.val : ℕ) + 1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hi : Integrable (fun z : JumpTimes (n - k.val) × JumpTimes n =>
      C * (‖U z.1‖ * ‖L z.2‖))
      ((reference β (n - k.val)).prod (reference β n)) :=
    (((integrable_densityOn M A hA hb S k).norm).mul_prod
      (integrable_densityOn M A hA hb S 0).norm).const_mul C
  have hdb (i : Fin (n + 1)) (u : ℝ) (hu : u ∈ S)
      (γ : JumpTimes (n - i.val)) :
      ‖d i u γ‖ ≤ ‖densityOn M A hA hb S i γ‖ := by
    have hh := ContinuousMap.norm_coe_le_norm (densityOn M A hA hb S i γ) ⟨u, hu⟩
    rw [densityOn_apply] at hh
    exact hh
  apply continuousAt_of_dominated (bound := fun z => C * (‖U z.1‖ * ‖L z.2‖))
  · apply Eventually.of_forall
    intro p
    have hdk := ((Real.continuous_exp.comp ((continuous_H M.val p.2 k).const_mul β.val)).const_mul
      (normalization β (n - k.val))).div_const (Z M p.2 k)
    have hdl := ((Real.continuous_exp.comp ((continuous_H M.val p.1 0).const_mul β.val)).const_mul
      (normalization β n)).div_const (Z M p.1 0)
    exact ((hp.comp (continuous_const.prodMk continuous_id)).mul
      ((hdk.comp continuous_fst).mul (hdl.comp continuous_snd))).aestronglyMeasurable
  · have ha1 : a.1 ∈ Ioo (-R) R := by
      have hh := le_max_left |a.1| |a.2|
      have h := abs_le.mp (show |a.1| ≤ max |a.1| |a.2| from hh)
      constructor <;> dsimp only [R] <;> linarith only [h.1, h.2]
    have ha2 : a.2 ∈ Ioo (-R) R := by
      have h := abs_le.mp (le_max_right |a.1| |a.2|)
      constructor <;> dsimp only [R] <;> linarith only [h.1, h.2]
    filter_upwards [((isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_Ioo.preimage continuous_snd)).mem_nhds ⟨ha1, ha2⟩] with p hp'
    apply Eventually.of_forall
    intro z
    rw [norm_mul, norm_mul]
    apply mul_le_mul (pairing_bound ψ k p.1 p.2 z) _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC
    exact mul_le_mul (hdb k p.2 ⟨hp'.2.1.le, hp'.2.2.le⟩ z.1)
      (hdb 0 p.1 ⟨hp'.1.1.le, hp'.1.2.le⟩ z.2) (norm_nonneg _) (norm_nonneg _)
  · exact hi
  · apply Eventually.of_forall
    intro z
    exact ((hp.comp (continuous_id.prodMk continuous_const)).continuousAt).mul
      (((hd k z.1).comp continuous_snd).mul ((hd 0 z.2).comp continuous_fst)).continuousAt

end PathLaws.StationaryOCY.BF.Pairing
