/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Notation
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.FirstMeetingAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CornerVertices

import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # First jump derivative -/

@[expose] public section

/-!
# The first-jump tail integral

Z, `eq:first-jump-tail`. The first-jump disintegration supplies both
integrability and the partition identity, including the reference rate.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Gamma

open CornerGaussian

/-- A corner direction with stationary upper coordinates differentiates only
the chosen horizontal increment and the corner ratio; Z, `eq:corner-derivative`
and `eq:corner-telescoping`. -/
theorem vertex_direction {p q m : ℕ} (f : FullCornerTest p q m) (b : ℝ)
    (z w : Fin (VertexCount p q m) → ℝ) (j : Fin m) (c d : ℝ)
    (hw : rawMap p q m w = ((0, c • Pi.single j 1), d)) :
    (∑ r, testPartial (vertexTest f b) r z * w r) =
      c * horizontalPartial f j (expCorner b (rawMap p q m z)) +
      (b * (expCorner b (rawMap p q m z)).2 * d) *
        verticalPartial f (expCorner b (rawMap p q m z)) := by
  classical
  let v := rawMap p q m z
  let Q := expCorner b v
  let e : CornerSpace p q m := ((0, Pi.single j 1), 0)
  let g := fun t : ℝ =>
    ((Q.1.1, Q.1.2 + t • (c • Pi.single j 1)), Real.exp (b * (v.2 + t * d)))
  have hg : HasDerivAt g ((0, c • Pi.single j 1), b * Q.2 * d) 0 := by
    have hh := HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) Q.1.1)
      (((hasDerivAt_id (0 : ℝ)).smul_const (c • Pi.single j 1)).const_add Q.1.2)
    have hv := ((((hasDerivAt_id (0 : ℝ)).mul_const d).const_add v.2).const_mul b).exp
    simpa only [g, Q, expCorner, id_eq, one_smul, mul_zero, add_zero,
      zero_mul, one_mul, mul_assoc, mul_comm b] using HasDerivAt.prodMk hh hv
  have hline : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
    simpa only [one_smul, id_eq] using! ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hd := ((vertexTest f b).property.1.differentiable one_ne_zero z).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hline (by simp only [zero_smul, add_zero])
  have hg0 : g 0 = Q := by
    simp only [g, Q, expCorner, zero_smul, add_zero, zero_mul]
  have htest := (f.property.1.differentiable one_ne_zero Q).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hg hg0.symm
  have he (t : ℝ) : (vertexTest f b).val (z + t • w) = f.val (g t) := by
    simp only [vertexTest, map_add, map_smul, hw, expCorner, g, Q, v,
      Prod.fst_add, Prod.snd_add, Prod.smul_mk,
      smul_zero, add_zero, smul_eq_mul]
  have hde : (fderiv ℝ (vertexTest f b).val z) w =
      fderiv ℝ f.val Q ((0, c • Pi.single j 1), b * Q.2 * d) :=
    (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (he t).symm)).unique htest
  have hs : (∑ r, w r • Pi.single r (1 : ℝ)) = w := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hedir : (((0, c • Pi.single j 1), b * Q.2 * d) : CornerSpace p q m) =
      c • e + (b * Q.2 * d) • ((0, 0), 1) := by
    simp only [e, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk,
      mul_zero, add_zero, zero_add]
  calc
    _ = fderiv ℝ (vertexTest f b).val z (∑ r, w r • Pi.single r 1) := by
      simp only [map_sum, map_smul, smul_eq_mul, testPartial]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    _ = _ := by
      rw [hs, hde, hedir, map_add, map_smul, map_smul]
      rfl

/-- Integrating the first-jump entrance density gives the partition,
with integrability on the actual polynomial domain; Z, `eq:first-jump-tail`.
The integration variable is the positive first-jump increment. -/
theorem first_jump_tail_increments {β : PositiveReal} {n : ℕ}
    (M : Model β (n + 1)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ) :
    IntegrableOn (fun s =>
      Real.exp (β.val * (M.val 0 (x + s) - M.val 0 x - s)) *
        Z (upperModel M A hA hb) (x + s) 0) (Ioi 0) ∧
    Z M x 0 = ∫ s in Ioi 0,
      Real.exp (β.val * (M.val 0 (x + s) - M.val 0 x - s)) *
        Z (upperModel M A hA hb) (x + s) 0 := by
  let U := upperModel M A hA hb
  let a : ℝ → ℝ := fun s =>
    β.val⁻¹ * Real.exp (β.val * (M.val 0 (x + s) - M.val 0 x)) *
      Z U (x + s) 0 / Z M x 0
  have hz : 0 < Z M x 0 := (M.property x 0).2
  have ha : Measurable a := by
    have hZ : Measurable (fun s : ℝ => Z U (x + s) 0) :=
      (measurable_Z_F 0).1.comp
        (measurable_const.prodMk (measurable_const.add measurable_id))
    have hB := (M.val 0).continuous.measurable
    dsimp only [a]
    fun_prop
  have ha₀ (s : ℝ) : 0 ≤ a s := by
    exact div_nonneg (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr β.property.le) (Real.exp_nonneg _))
      (U.property (x + s) 0).2.le) hz.le
  -- The accepted disintegration has a probability entrance marginal.
  have hprob : IsProbabilityMeasure (firstJumpLaw M A hA hb x) :=
    firstJumpLaw_probability M A hA hb x
  let := hprob
  have hunit : Integrable (fun _ : ℝ => (1 : ℝ))
      (firstJumpLaw M A hA hb x) := integrable_const 1
  have hai : Integrable a (StationaryOneLevel.reference β 0) := by
    have hi := (integrable_withDensity_iff ha.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hunit
    simpa only [ENNReal.toReal_ofReal (ha₀ _), one_mul] using hi
  have hae : (∫ s, a s ∂StationaryOneLevel.reference β 0) = 1 := by
    have he : (∫ _s : ℝ, (1 : ℝ) ∂firstJumpLaw M A hA hb x) = 1 := by
      rw [integral_const, probReal_univ, one_smul]
    rw [firstJumpLaw,
      integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at he
    simpa only [a, ENNReal.toReal_ofReal (ha₀ _), smul_eq_mul, mul_one] using he
  -- Multiplying by the exponential reference cancels its rate.
  let d : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (β.val * Real.exp (-β.val * s))
  have hd : Measurable d := by fun_prop
  have hdtop : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), d s < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have href : StationaryOneLevel.reference β 0 =
      (volume.restrict (Ioi (0 : ℝ))).withDensity d := rfl
  have hc (s : ℝ) : Z M x 0 * (a s * (d s).toReal) =
      Real.exp (β.val * (M.val 0 (x + s) - M.val 0 x - s)) *
        Z U (x + s) 0 := by
    dsimp only [a, d]
    rw [ENNReal.toReal_ofReal
      (mul_nonneg β.property.le (Real.exp_nonneg _))]
    have he : Real.exp (β.val * (M.val 0 (x + s) - M.val 0 x - s)) =
        Real.exp (β.val * (M.val 0 (x + s) - M.val 0 x)) *
          Real.exp (-β.val * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    field_simp [hz.ne', β.property.ne']
  rw [href] at hai hae
  have hi := ((integrable_withDensity_iff hd hdtop).mp hai).const_mul (Z M x 0)
  refine ⟨by simpa only [IntegrableOn, hc] using hi, ?_⟩
  have he := congrArg (fun r : ℝ => Z M x 0 * r) hae
  rw [integral_withDensity_eq_integral_toReal_smul hd hdtop,
    ← integral_const_mul] at he
  simpa only [smul_eq_mul, mul_comm (d _).toReal, hc, mul_one] using he.symm

/-- Changing from the first-jump increment to its absolute position gives
the integrable upper tail in Z, `eq:first-jump-tail`. -/
theorem first_jump_tail {β : PositiveReal} {n : ℕ}
    (M : Model β (n + 1)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ) :
    IntegrableOn (fun t => Real.exp (β.val * (M.val 0 t - t)) *
      Z (upperModel M A hA hb) t 0) (Ioi x) ∧
    Z M x 0 = Real.exp (β.val * (x - M.val 0 x)) *
      ∫ t in Ioi x, Real.exp (β.val * (M.val 0 t - t)) *
        Z (upperModel M A hA hb) t 0 := by
  let U := upperModel M A hA hb
  let f : ℝ → ℝ := fun t =>
    Real.exp (β.val * (M.val 0 t - t)) * Z U t 0
  let c := Real.exp (β.val * (x - M.val 0 x))
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  have hfac (s : ℝ) :
      Real.exp (β.val * (M.val 0 (x + s) - M.val 0 x - s)) *
        Z U (x + s) 0 = c * f (x + s) := by
    dsimp only [c, f]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  obtain ⟨hi, he⟩ := first_jump_tail_increments M A hA hb x
  have hfun : (fun s =>
      Real.exp (β.val * (M.val 0 (x + s) - M.val 0 x - s)) *
        Z (upperModel M A hA hb) (x + s) 0) =
      (fun s => c * f (x + s)) := funext hfac
  rw [hfun] at hi he
  have hfi : Integrable (fun s => f (x + s)) (volume.restrict (Ioi 0)) := by
    have hh := hi.const_mul c⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using hh
  -- Translation sends positive increments to positions strictly above x.
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft x
  have hpre : e ⁻¹' Ioi x = Ioi 0 := by
    ext s
    change x < x + s ↔ 0 < s
    exact lt_add_iff_pos_right x
  have hmap : (volume.restrict (Ioi (0 : ℝ))).map e =
      volume.restrict (Ioi x) := by
    rw [← hpre, ← e.restrict_map]
    exact congrArg (fun μ : Measure ℝ => μ.restrict (Ioi x))
      (map_add_left_eq_self volume x)
  have htail : IntegrableOn f (Ioi x) := by
    rw [IntegrableOn, ← hmap]
    exact e.measurableEmbedding.integrable_map_iff.mpr hfi
  refine ⟨htail, ?_⟩
  rw [← hmap, e.measurableEmbedding.integral_map]
  change Z M x 0 = c * ∫ s in Ioi 0, f (x + s)
  rw [integral_const_mul] at he
  exact he

private theorem tail_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f)
    (hi : ∀ x, IntegrableOn f (Ioi x)) (x : ℝ) :
    HasDerivAt (fun u => ∫ t in Ioi u, f t) (-f x) x := by
  -- Write the moving tail as a fixed tail minus a finite-interval primitive.
  have he (u : ℝ) : (∫ t in Ioi u, f t) =
      (∫ t in Ioi x, f t) - ∫ t in x..u, f t := by
    have hh := intervalIntegral.integral_Ioi_sub_Ioi' (hi x) (hi u)
    linarith only [hh]
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable x x) hf.stronglyMeasurable.stronglyMeasurableAtFilter
      hf.continuousAt
  have hderiv := (hasDerivAt_const x (∫ t in Ioi x, f t)).sub hd
  simp only [zero_sub] at hderiv
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall he)

/-- Differentiating the positive first-jump tail keeps the lower endpoint
term. This is the deterministic calculus in Z, `eq:first-jump-derivative`,
for an environment differentiable on its bottom level. -/
theorem first_jump_free_energy_hasDerivAt {β : PositiveReal} {n : ℕ}
    (M : Model β (n + 1)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (x b : ℝ) (hB : HasDerivAt (M.val 0) b x) :
    HasDerivAt (fun u => F M u 0)
      (-b + 1 - Z (upperModel M A hA hb) x 0 / (β.val * Z M x 0)) x := by
  let U := upperModel M A hA hb
  let f : ℝ → ℝ := fun t =>
    Real.exp (β.val * (M.val 0 t - t)) * Z U t 0
  let I : ℝ → ℝ := fun u => ∫ t in Ioi u, f t
  have hZu : Continuous (fun t => Z U t 0) :=
    continuous_Z_of_polynomial U A hA (fun i t => hb i.succ t) 0
  have hf : Continuous f := by
    exact (Real.continuous_exp.comp
      (((M.val 0).continuous.sub continuous_id).const_mul β.val)).mul hZu
  have hi : ∀ u, IntegrableOn f (Ioi u) :=
    fun u => (first_jump_tail M A hA hb u).1
  have htail (u : ℝ) : Z M u 0 =
      Real.exp (β.val * (u - M.val 0 u)) * I u :=
    (first_jump_tail M A hA hb u).2
  have hIpos (u : ℝ) : 0 < I u := by
    have hh : 0 < Z M u 0 := (M.property u 0).2
    rw [htail u] at hh
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hh
  have hI : 0 < I x := hIpos x
  have hlog (u : ℝ) : F M u 0 =
      -M.val 0 u + u + β.val⁻¹ * Real.log (I u) := by
    have hIu : 0 < I u := hIpos u
    rw [F, htail u, Real.log_mul (Real.exp_pos _).ne' hIu.ne', Real.log_exp]
    field_simp [β.property.ne']
    ring
  have hId := tail_hasDerivAt f hf hi x
  have hd := (hB.neg.add (hasDerivAt_id x)).add ((hId.log hI.ne').const_mul β.val⁻¹)
  have hdF : HasDerivAt (fun u => F M u 0)
      (-b + 1 + β.val⁻¹ * (-f x / I x)) x :=
    hd.congr_of_eventuallyEq (Eventually.of_forall hlog)
  convert hdF using 1
  dsimp only [f]
  rw [htail x]
  have he : Real.exp (β.val * (x - M.val 0 x)) *
      Real.exp (β.val * (M.val 0 x - x)) = 1 := by
    rw [← Real.exp_add]
    rw [show β.val * (x - M.val 0 x) + β.val * (M.val 0 x - x) = 0 by ring,
      Real.exp_zero]
  field_simp [β.property.ne', hI.ne', (Real.exp_pos _).ne']
  dsimp only [U]
  linear_combination (Z (upperModel M A hA hb) x 0) * he

/-- Relabeling the upper environment preserves its partition function;
Z, `eq:first-jump-tail`. -/
theorem upper_partition_eq {β : PositiveReal} {n : ℕ}
    (M : Model β (n + 1)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ) :
    Z (upperModel M A hA hb) x 0 = Z M x (⟨1, by omega⟩ : Fin (n + 2)) := by
  simp only [Z, Fin.val_zero, Fin.val_mk, Nat.sub_zero, Nat.add_sub_cancel]
  congr 2
  funext γ
  unfold weight
  congr 1
  simp only [H, Fin.val_zero, Fin.val_mk, Nat.sub_zero, zero_add,
    upperModel]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj : (⟨j.val, by omega⟩ : Fin (n + 1)).succ =
      (⟨1 + j.val, by omega⟩ : Fin (n + 2)) := by
    apply Fin.ext
    simp only [Fin.val_succ]
    omega
  rw [hj]

/-- The actual compact convolution is differentiable at positive scale;
Z, `eq:mollification`. Its derivative is the guarded noise notation. -/
theorem smoothed_hasDerivAt {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (i : Fin (n + 1)) (x : ℝ) :
    HasDerivAt ((smoothedModel M φ ε).val i) (noiseε M φ ε i x) x := by
  let δ : PositiveReal := ⟨ε.val, ε.property.1⟩
  let B : Fin 2 → C(ℝ, ℝ) := fun _ => M.val.val i
  have hd := (StationaryOneLevel.continuous_mollification_provider
    φ.toFun (mollifier_domain φ) δ).2.2.2 B 0 x
  have heq : (fun t => ∫ z,
      StationaryOneLevel.smoothingIntegrand φ.toFun δ (fun j t => B j t) 0 t z) =
      (smoothedModel M φ ε).val i := by
    funext t
    exact (mollification_change_variable M.val.val i φ.toFun (mollifier_domain φ) δ t).2.2
  have hdiff := hd.differentiableAt
  rw [heq] at hdiff
  exact hdiff.hasDerivAt

/-- The spatial derivative plus bottom noise is the ratio factor
used in the combined contraction; Z, `eq:first-jump-derivative`. -/
theorem first_jump_derivative {β : PositiveReal} {n : ℕ}
    (M : PolyModel β (n + 1)) (φ : RealMollifier) (ε : Scale) (x : ℝ) :
    deriv (fun u => Fε M φ ε u 0) x + noiseε M φ ε 0 x =
      1 - G (smoothedModel M φ ε) x 0 / β.val := by
  let N := smoothedModel M φ ε
  obtain ⟨D, hD, hb⟩ := mollified_models_polynomial_bound (β := β) M.val.val
    _ ENNReal.toReal_nonneg (polynomial_bound M) φ.toFun (mollifier_domain φ)
  have hN (i : Fin (n + 2)) (t : ℝ) :
      |N.val i t| ≤ D * (1 + |t| ^ (3 / 4 : ℝ)) :=
    (hb ⟨ε.val, ε.property.1.le⟩ ε.property.2).1 i t
  have hd := first_jump_free_energy_hasDerivAt N D (zero_le_one.trans hD) hN x
    (noiseε M φ ε 0 x) (smoothed_hasDerivAt M φ ε 0 x)
  rw [upper_partition_eq N D (zero_le_one.trans hD) hN x] at hd
  change deriv (fun u => F N u 0) x + noiseε M φ ε 0 x = _
  rw [hd.deriv]
  unfold G
  change (-noiseε M φ ε 0 x + 1 - Z N x ⟨1, by omega⟩ / (β.val * Z N x 0)) +
    noiseε M φ ε 0 x = 1 - (Z N x ⟨1, by omega⟩ / Z N x 0) / β.val
  field_simp [β.property.ne', (N.property x 0).2.ne']
  ring


/-- Actual mollification converges at each marked free energy; R,
`LPcvg_eps`, used in Z, `eq:combined-contraction`. -/
theorem free_energy_tendsto {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (u : ℝ) (k : Fin (n + 1)) :
    Tendsto (fun ε => Fε M φ ε u k) smoothingLimit (𝓝 (F M.val u k)) := by
  have : smoothingLimit.IsCountablyGenerated := by unfold smoothingLimit; infer_instance
  apply tendsto_of_seq_tendsto
  intro σ hσ
  let ε : ℕ → ℝ≥0 := fun r => ⟨(σ r).val, (σ r).property.1.le⟩
  have hε : Tendsto ε atTop (𝓝 0) := NNReal.tendsto_coe.mp
    (((tendsto_comap : Tendsto Subtype.val smoothingLimit
      (𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).comp hσ)
  let K : TopologicalSpace.Compacts ℝ := ⟨{u}, isCompact_singleton⟩
  obtain ⟨D, hD, hbε, hb₀, _, hF, _, _⟩ :=
    compact_uniform_mollifier_limits M.val M.property.1 _ ENNReal.toReal_nonneg
      (polynomial_bound M) φ.toFun (mollifier_domain φ) ε hε
      (fun r => (σ r).property.2) K k
  exact ((continuous_eval_const (⟨u, mem_singleton u⟩ : K)).tendsto _).comp hF

/-- The marked mollified free-energy vector is measurable; Z,
`eq:white-noise-expansion`. -/
theorem measurable_smoothed_vector {β : PositiveReal} {n N : ℕ}
    (φ : RealMollifier) (ε : Scale) (y : Fin N → ℝ) (k : Fin N → Fin (n + 1)) :
    Measurable (fun M : PolyModel β n => Fvecε M φ ε y k) := by
  have hs : Measurable (fun M : PolyModel β n => smoothedModel M φ ε) := by
    apply Measurable.subtype_mk
    exact (continuous_mollifiedEnvironment_input φ.toFun (mollifier_domain φ)
      ⟨ε.val, ε.property.1.le⟩).measurable.comp
        (measurable_subtype_coe.comp measurable_subtype_coe)
  exact Measurable.of_eval fun r => (measurable_Z_F (k r)).2.comp
    (hs.prodMk measurable_const)

/-- Bounded-gradient tests have continuous, uniformly bounded coordinate
partials; Z, `eq:white-noise-expansion`. -/
theorem partial_regular_bound {N : ℕ} (f : BoundedGradientTest N) :
    (∀ j, Continuous (testPartial f j)) ∧
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j z, |testPartial f j z| ≤ D := by
  obtain ⟨D, hD⟩ := f.property.2
  refine ⟨fun _ => (f.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const,
    max D 0, le_max_right _ _, fun j z => ?_⟩
  have hh := (fderiv ℝ f.val z).le_opNorm (Pi.single j 1)
  simp only [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at hh
  exact hh.trans ((hD z).trans (le_max_left _ _))

/-- Compact tests and their weighted derivatives pass to expectations by
bounded convergence; Z, `eq:combined-contraction`. -/
theorem compact_expectation_limit {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (q : Scale → Ω → E) (q₀ : Ω → E)
    (hm : ∀ ε, Measurable (q ε)) (hm₀ : Measurable q₀)
    (ht : ∀ ω, Tendsto (fun ε => q ε ω) smoothingLimit (𝓝 (q₀ ω)))
    (f : E → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∀ ε, Integrable (fun ω => f (q ε ω)) P) ∧
    Integrable (fun ω => f (q₀ ω)) P ∧
    Tendsto (fun ε => ∫ ω, f (q ε ω) ∂P) smoothingLimit (𝓝 (∫ ω, f (q₀ ω) ∂P)) := by
  have : smoothingLimit.IsCountablyGenerated := by unfold smoothingLimit; infer_instance
  obtain ⟨D, hD⟩ := hs.exists_bound_of_continuous hf
  have hi ε : Integrable (fun ω => f (q ε ω)) P :=
    (integrable_const D).mono' (hf.measurable.comp (hm ε)).aestronglyMeasurable
      (Eventually.of_forall fun ω => hD (q ε ω))
  refine ⟨hi, (integrable_const D).mono' (hf.measurable.comp hm₀).aestronglyMeasurable
    (Eventually.of_forall fun ω => hD (q₀ ω)), ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => D)
    (Eventually.of_forall fun ε => (hi ε).aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall fun ω => hD (q ε ω))
    (integrable_const D) (Eventually.of_forall fun ω => hf.continuousAt.tendsto.comp (ht ω))

/-- Compact tests on two coordinate blocks have a compact product;
Z, the auxiliary cutoff in `eq:global-Gamma-Stein`. -/
theorem compact_product {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [T2Space E] [T2Space F] {f : E → ℝ} {g : F → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun z : E × F => f z.1 * g z.2) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.isCompact.prod hg.isCompact)
  intro z hz
  exact ⟨subset_tsupport _ (mul_ne_zero_iff.mp hz).1,
    subset_tsupport _ (mul_ne_zero_iff.mp hz).2⟩

/-- Add the auxiliary horizontal cutoff used for the empty mesh in Z,
`eq:global-Gamma-Stein`. -/
noncomputable def liftEmpty {p q : ℕ} (f : FullCornerTest p q 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hsχ : HasCompactSupport χ) :
    FullCornerTest p q 1 := by
  let e : CornerSpace p q 1 ≃ₜ (CornerSpace p q 0 × ℝ) :=
    { toFun := fun z => (((z.1.1, 0), z.2), z.1.2 0)
      invFun := fun z => ((z.1.1.1, fun _ => z.2), z.1.2)
      left_inv := fun z => by
        refine Prod.ext (Prod.ext rfl ?_) rfl
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      right_inv := fun z => by
        refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
        funext i
        exact Fin.elim0 i
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨fun z => f.val ((z.1.1, 0), z.2) * χ (z.1.2 0), ?_, ?_, ?_⟩
  · exact (f.property.1.comp (by fun_prop)).mul (hχ.comp (by fun_prop))
  · exact (compact_product f.property.2.1 hsχ).comp_homeomorph e
  · intro z hz
    exact f.property.2.2 ((tsupport_comp_subset_preimage f.val
      (show Continuous (fun z : CornerSpace p q 1 =>
        ((z.1.1, (0 : Fin 0 → ℝ)), z.2)) by fun_prop))
        (tsupport_mul_subset_left hz))

/-- The auxiliary cutoff is constant in the vertical coordinate;
Z, the empty-mesh passage in `eq:global-Gamma-Stein`. -/
theorem liftEmpty_vertical {p q : ℕ} (f : FullCornerTest p q 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hsχ : HasCompactSupport χ)
    (z : CornerSpace p q 1) :
    verticalPartial (liftEmpty f χ hχ hsχ) z =
      verticalPartial f ((z.1.1, 0), z.2) * χ (z.1.2 0) := by
  have hline := HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) z.1) ((hasDerivAt_id 0).const_add z.2)
  have hline₀ := HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (z.1.1, (0 : Fin 0 → ℝ)))
    ((hasDerivAt_id 0).const_add z.2)
  have h₁ := ((liftEmpty f χ hχ hsχ).property.1.differentiable one_ne_zero z).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hline (by simp only [id_eq, add_zero, Prod.mk.eta])
  have h₀ := ((f.property.1.differentiable one_ne_zero ((z.1.1, 0), z.2)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hline₀ (by simp only [id_eq, add_zero])).mul_const (χ (z.1.2 0))
  exact h₁.unique h₀


/-- The vertex exponential map is continuous; Z, `eq:corner-vertices`. -/
theorem continuous_exp_corner {p q m : ℕ} (b : ℝ) :
    Continuous (expCorner (p := p) (q := q) (m := m) b) := by
  apply Continuous.prodMk
  · apply Continuous.prodMk
    · apply continuous_pi
      intro r
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simp only [Fin.append_left]
        fun_prop
      · simp only [Fin.append_right]
        fun_prop
    · exact continuous_snd.comp continuous_fst
  · exact Real.continuous_exp.comp (continuous_const.mul continuous_snd)

/-- The first-jump identity at any positive terminal level;
Z, `eq:first-jump-derivative`. -/
theorem first_jump_derivative_pos {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale) (x : ℝ) :
    deriv (fun u => Fε M φ ε u 0) x + noiseε M φ ε 0 x =
      1 - G (smoothedModel M φ ε) x 0 / β.val := by
  rcases n with ⟨n, hn⟩
  cases n with
  | zero => omega
  | succ r => exact first_jump_derivative M φ ε x

end PathLaws.StationaryOCY.BF.Gamma
