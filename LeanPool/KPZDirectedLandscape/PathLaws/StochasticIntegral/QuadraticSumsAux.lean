/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.PartitionLimits
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Order.Fin.Clamp
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Gaussian fourth moments for quadratic sums

General moment calculations used in [BI-3.4a]. No nonsingularity assumption
is imposed on the Gaussian covariance.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- An integrable function of a future Brownian increment has its Gaussian
expectation conditionally on the specified past; [BI-3.4a]. -/
theorem condExp_increment_eq_integral
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P) (s t : Set.Iic T) (hst : s ≤ t)
    (f : EuclideanSpace ℝ ι → ℝ) (hf : Measurable f)
    (hfi : Integrable f (multivariateGaussian 0 (((t.val : ℝ) - (s.val : ℝ)) • a))) :
    P[(fun ω => f (B t ω - B s ω)) | ℱ s.val] =ᵐ[P]
      (fun _ => ∫ x, f x ∂multivariateGaussian 0 (((t.val : ℝ) - (s.val : ℝ)) • a)) := by
  have : IsProbabilityMeasure P := hB.probability
  have hm : Measurable (fun ω => B t ω - B s ω) :=
    ((hB.adapted t).mono (ℱ.le t.val) le_rfl).sub
      ((hB.adapted s).mono (ℱ.le s.val) le_rfl)
  -- Independence from the specified past makes the conditional moment constant.
  have hs : StronglyMeasurable[MeasurableSpace.comap (fun ω => B t ω - B s ω)
      inferInstance] (fun ω => f (B t ω - B s ω)) :=
    (hf.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hc := condExp_indep_eq hm.comap_le (ℱ.le s.val) hs (hB.indep_past s t hst)
  have hi := (hB.hasLaw_sub s t hst).integral_comp hfi.aestronglyMeasurable
  simp only [Function.comp_def] at hi
  simpa only [hi] using hc


/-- The fourth moment of a centered real Gaussian, also at variance zero;
the scalar moment input to [BI-3.4a]. -/
theorem integral_four_gaussianReal (v : ℝ≥0) :
    Integrable (fun x => x ^ 4) (gaussianReal 0 v) ∧
      (∫ x, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add]⟩
  have hLp : MemLp (fun x : ℝ => x) 4 (gaussianReal 0 v) := by
    have hid : (id : ℝ → ℝ) = (fun x => x) := funext fun x => id_eq x
    rw [← hid]
    exact memLp_id_gaussianReal' (μ := 0) (v := v) 4 (by norm_num)
  have hprod : MemLp (fun x : ℝ => x * x) 2 (gaussianReal 0 v) := hLp.fun_mul hLp
  refine ⟨?_, ?_⟩
  · convert hprod.integrable_sq using 1
    ext x
    ring
  -- Differentiate the Gaussian moment-generating function four times.
  let e := fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2)
  have he (t : ℝ) : HasDerivAt e ((v : ℝ) * t * e t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (v : ℝ) |>.div_const 2).exp using 1
    all_goals simp only [id_eq, Pi.pow_def, e]
    ring
  have h₁ : deriv e = fun t => (v : ℝ) * t * e t :=
    funext fun t => (he t).deriv
  have h₂ : deriv (fun t => (v : ℝ) * t * e t) =
      fun t => ((v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) * e t := by
    funext t
    have hd := (((hasDerivAt_id t).const_mul (v : ℝ)).mul (he t)).deriv
    simp only [id_eq, Pi.mul_def] at hd
    rw [hd]
    ring
  have h₃ : deriv (fun t => ((v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) * e t) =
      fun t => (3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) * e t := by
    funext t
    have hd := (((((hasDerivAt_id t).pow 2).const_mul ((v : ℝ) ^ 2)).const_add
      (v : ℝ)).mul (he t)).deriv
    simp only [id_eq, Pi.mul_def, Pi.pow_def] at hd
    rw [hd]
    ring
  have h₄ : deriv (fun t => (3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) * e t) 0 =
      3 * (v : ℝ) ^ 2 := by
    have hd := ((((hasDerivAt_id (0 : ℝ)).const_mul (3 * (v : ℝ) ^ 2)).add
      (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul ((v : ℝ) ^ 3))).mul (he 0)).deriv
    norm_num [e, id_eq, Pi.mul_apply, Pi.add_apply, Pi.pow_apply] at hd ⊢
    exact hd
  have hm := iteratedDeriv_mgf_zero (X := fun x : ℝ => x)
    (μ := gaussianReal 0 v) (by simp) 4
  change iteratedDeriv 4 (mgf (fun x : ℝ => x) (gaussianReal 0 v)) 0 =
    (∫ x, x ^ 4 ∂gaussianReal 0 v) at hm
  rw [← hm, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  change iteratedDeriv 4 e 0 = _
  norm_num only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [h₁, h₂, h₃, h₄]

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsGaussian μ]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Four continuous linear observations of a Gaussian have an integrable
product; the integrability assertion used in [BI-3.4a]. -/
theorem integrable_four_dual_gaussian (L₁ L₂ L₃ L₄ : StrongDual ℝ E) :
    Integrable (fun x => L₁ x * L₂ x * L₃ x * L₄ x) μ := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add]⟩
  have hp (L : StrongDual ℝ E) : MemLp L 4 μ :=
    IsGaussian.memLp_dual μ L 4 (by norm_num)
  have h₁₂ : MemLp (fun x => L₁ x * L₂ x) 2 μ := (hp L₁).fun_mul (hp L₂)
  have h₃₄ : MemLp (fun x => L₃ x * L₄ x) 2 μ := (hp L₃).fun_mul (hp L₄)
  simpa only [Pi.mul_def, mul_assoc] using h₁₂.integrable_mul h₃₄

/-- The diagonal fourth-moment identity for a centered Gaussian linear
observation, used in the polarization argument of [BI-3.4a]. -/
theorem integral_four_dual_gaussian (hcenter : (∫ x, x ∂μ) = 0)
    (L : StrongDual ℝ E) :
    Integrable (fun x => (L x) ^ 4) μ ∧
      (∫ x, (L x) ^ 4 ∂μ) = 3 * (covarianceBilinDual μ L L) ^ 2 := by
  refine ⟨?_, ?_⟩
  · simpa only [pow_succ, pow_zero, one_mul] using integrable_four_dual_gaussian L L L L
  have hmean : (∫ x, L x ∂μ) = 0 := by
    have hm := L.integral_comp_comm (μ := μ) IsGaussian.integrable_id
    simp only [id_eq, hcenter, map_zero] at hm
    exact hm
  have hmap := IsGaussian.map_eq_gaussianReal (μ := μ) L
  rw [hmean] at hmap
  calc
    _ = ∫ y, y ^ 4 ∂μ.map L := (integral_map L.measurable.aemeasurable (by fun_prop)).symm
    _ = 3 * (covarianceBilinDual μ L L) ^ 2 := by
      rw [hmap, (integral_four_gaussianReal _).2, Real.coe_toNNReal _ (variance_nonneg _ _),
        covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id]

/-- The Gaussian pairing formula for four continuous linear observations
of a centered Gaussian measure, without a nondegeneracy hypothesis;
used for the Brownian cell fourth moments in [BI-3.4a]. -/
theorem integral_mul_four_dual_gaussian (hcenter : (∫ x, x ∂μ) = 0)
    (L₁ L₂ L₃ L₄ : StrongDual ℝ E) :
    Integrable (fun x => L₁ x * L₂ x * L₃ x * L₄ x) μ ∧
      (∫ x, L₁ x * L₂ x * L₃ x * L₄ x ∂μ) =
      covarianceBilinDual μ L₁ L₂ * covarianceBilinDual μ L₃ L₄ +
      covarianceBilinDual μ L₁ L₃ * covarianceBilinDual μ L₂ L₄ +
      covarianceBilinDual μ L₁ L₄ * covarianceBilinDual μ L₂ L₃ := by
  refine ⟨integrable_four_dual_gaussian L₁ L₂ L₃ L₄, ?_⟩
  -- Polarize the diagonal fourth moment with the eight signed sums.
  let A := L₁ + L₂ + L₃ + L₄
  let B := L₁ + L₂ + L₃ - L₄
  let C := L₁ + L₂ - L₃ + L₄
  let D := L₁ + L₂ - L₃ - L₄
  let E' := L₁ - L₂ + L₃ + L₄
  let F := L₁ - L₂ + L₃ - L₄
  let G := L₁ - L₂ - L₃ + L₄
  let H := L₁ - L₂ - L₃ - L₄
  let q := fun (L : StrongDual ℝ E) x => (L x) ^ 4
  have hi (L : StrongDual ℝ E) : Integrable (q L) μ := by
    simpa only [q, pow_succ, pow_zero, one_mul] using
      integrable_four_dual_gaussian L L L L
  have hpolar : 192 * (∫ x, L₁ x * L₂ x * L₃ x * L₄ x ∂μ) =
      (∫ x, q A x ∂μ) - (∫ x, q B x ∂μ) - (∫ x, q C x ∂μ) +
      (∫ x, q D x ∂μ) - (∫ x, q E' x ∂μ) + (∫ x, q F x ∂μ) +
      (∫ x, q G x ∂μ) - (∫ x, q H x ∂μ) := by
    rw [← integral_const_mul]
    calc
      _ = ∫ x, q A x - q B x - q C x + q D x - q E' x + q F x + q G x - q H x ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          dsimp only [q, A, B, C, D, E', F, G, H]
          simp only [add_apply, sub_apply]
          ring
      _ = _ := by
        rw [integral_sub ((((((hi A).sub' (hi B)).sub' (hi C)).fun_add (hi D)).sub'
            (hi E')).fun_add (hi F) |>.fun_add (hi G)) (hi H),
          integral_add (((((hi A).sub' (hi B)).sub' (hi C)).fun_add (hi D)).sub'
            (hi E') |>.fun_add (hi F)) (hi G),
          integral_add ((((hi A).sub' (hi B)).sub' (hi C)).fun_add (hi D) |>.sub' (hi E')) (hi F),
          integral_sub (((hi A).sub' (hi B)).sub' (hi C) |>.fun_add (hi D)) (hi E'),
          integral_add (((hi A).sub' (hi B)).sub' (hi C)) (hi D),
          integral_sub ((hi A).sub' (hi B)) (hi C), integral_sub (hi A) (hi B)]
  -- Bilinearity and symmetry reduce the polarized covariance polynomial.
  have hdiag (L : StrongDual ℝ E) := (integral_four_dual_gaussian hcenter L).2
  dsimp only [q] at hpolar
  simp only [hdiag] at hpolar
  dsimp only [A, B, C, D, E', F, G, H] at hpolar
  simp only [map_add, map_sub, add_apply,
    sub_apply] at hpolar
  rw [covarianceBilinDual_comm (μ := μ) L₂ L₁,
    covarianceBilinDual_comm (μ := μ) L₃ L₁,
    covarianceBilinDual_comm (μ := μ) L₄ L₁,
    covarianceBilinDual_comm (μ := μ) L₃ L₂,
    covarianceBilinDual_comm (μ := μ) L₄ L₂,
    covarianceBilinDual_comm (μ := μ) L₄ L₃] at hpolar
  linarith only [hpolar]

end Gaussian

section Multivariate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

/-- The mixed fourth moment of a centered multivariate Gaussian is the
sum of its three covariance pairings; [BI-3.4a]. -/
theorem integral_mul_four_multivariateGaussian (hS : S.PosSemidef) (i j k l : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι => x i * x j * x k * x l)
      (multivariateGaussian 0 S) ∧
      (∫ x : EuclideanSpace ℝ ι, x i * x j * x k * x l ∂multivariateGaussian 0 S) =
      S i j * S k l + S i k * S j l + S i l * S j k := by
  have hc (u v : ι) : covarianceBilinDual (multivariateGaussian 0 S)
      (EuclideanSpace.proj u) (EuclideanSpace.proj v) = S u v := by
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
    exact covariance_eval_multivariateGaussian hS u v
  have hm := integral_mul_four_dual_gaussian
    (μ := multivariateGaussian 0 S) (by simp only [integral_id_multivariateGaussian])
    (EuclideanSpace.proj i) (EuclideanSpace.proj j) (EuclideanSpace.proj k)
    (EuclideanSpace.proj l)
  simpa only [hc, EuclideanSpace.coe_proj] using hm

/-- The second coordinate moment of a centered multivariate Gaussian is
its covariance entry; [BI-3.4a]. -/
theorem integral_mul_two_multivariateGaussian (hS : S.PosSemidef) (i j : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι => x i * x j) (multivariateGaussian 0 S) ∧
      (∫ x : EuclideanSpace ℝ ι, x i * x j ∂multivariateGaussian 0 S) = S i j := by
  refine ⟨?_, ?_⟩
  · simpa only [Pi.mul_def, Function.comp_def, id_eq, EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (μ := multivariateGaussian 0 S)
        IsGaussian.memLp_two_id).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (μ := multivariateGaussian 0 S)
        IsGaussian.memLp_two_id)
  have hz (u : ι) : (∫ x : EuclideanSpace ℝ ι, x u ∂multivariateGaussian 0 S) = 0 := by
    have hm := (EuclideanSpace.proj (𝕜 := ℝ) u).integral_comp_comm
      (μ := multivariateGaussian 0 S) IsGaussian.integrable_id
    simpa only [id_eq, EuclideanSpace.coe_proj, integral_id_multivariateGaussian, map_zero] using hm
  have hc := covariance_eq_sub
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (μ := multivariateGaussian 0 S)
      IsGaussian.memLp_two_id)
    ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (μ := multivariateGaussian 0 S)
      IsGaussian.memLp_two_id)
  simp only [Function.comp_def, id_eq, EuclideanSpace.coe_proj, Pi.mul_def, hz,
    mul_zero, sub_zero, covariance_eval_multivariateGaussian hS] at hc
  exact hc.symm

end Multivariate

/-- Finite orthogonal square-integrable sums have the sum of the second
moments, as used for the cell orthogonality argument in [BI-3.4a]. -/
theorem integral_sq_sum_of_orthogonal {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} (f : κ → Ω → ℝ) (hf : ∀ k, MemLp (f k) 2 P)
    (hoff : ∀ k l, k ≠ l → (∫ ω, f k ω * f l ω ∂P) = 0) :
    Integrable (fun ω => (∑ k, f k ω) ^ 2) P ∧
      (∫ ω, (∑ k, f k ω) ^ 2 ∂P) = ∑ k, ∫ ω, (f k ω) ^ 2 ∂P := by
  classical
  refine ⟨(memLp_finsetSum _ (fun k _ => hf k)).integrable_sq, ?_⟩
  have hp (k l : κ) : Integrable (fun ω => f k ω * f l ω) P := by
    simpa only [Pi.mul_def] using (hf k).integrable_mul (hf l)
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hp k l))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ => hp k l)]
  exact Finset.sum_eq_single k (fun l _ hlk => hoff k l (Ne.symm hlk))
    (fun h => False.elim (h (Finset.mem_univ k)))

/-- A monotone finite sequence has total increment norm bounded by the
variation, the deterministic estimate used in [BI-3.4a]. -/
theorem sum_norm_increments_le_variation {α G : Type*} [LinearOrder α]
    [NormedAddCommGroup G] {g : α → G} (hg : BoundedVariationOn g Set.univ)
    {m : ℕ} (u : Fin (m + 1) → α) (hu : Monotone u) :
    (∑ k : Fin m, ‖g (u k.succ) - g (u k.castSucc)‖) ≤
      (eVariationOn g Set.univ).toReal := by
  let v := fun n => u (Fin.clamp n m)
  have hsum := eVariationOn.sum_le (f := g) (s := Set.univ) (n := m) (hu.comp Fin.clamp_monotone)
    (fun _ => Set.mem_univ _)
  have heq : (∑ n ∈ Finset.range m, edist (g (v (n + 1))) (g (v n))) =
      ∑ k : Fin m, edist (g (u k.succ)) (g (u k.castSucc)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    have h₁ : Fin.clamp (k.val + 1) m = k.succ := by
      ext; simp only [Fin.val_clamp, Fin.val_succ]; exact min_eq_left (by omega)
    have h₀ : Fin.clamp k.val m = k.castSucc := by
      ext; simp only [Fin.val_clamp, Fin.val_castSucc]; exact min_eq_left (by omega)
    simp only [v, h₁, h₀]
  change (∑ n ∈ Finset.range m, edist (g (v (n + 1))) (g (v n))) ≤ _ at hsum
  rw [heq] at hsum
  have hr := ENNReal.toReal_mono hg hsum
  rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at hr
  simpa only [edist_dist, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using hr

/-- Uniformly small increments of a continuous path kill its cross sums
with any path of finite variation; this pathwise estimate is [BI-3.4a]. -/
theorem tendsto_sum_norm_mul_norm_of_small_cells
    {α E G : Type*} [LinearOrder α] [PseudoMetricSpace α] [CompactSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup G]
    (m : ℕ → ℕ) (u : (n : ℕ) → Fin (m n + 1) → α) (hu : ∀ n, Monotone (u n))
    (hclose : ∀ δ > 0, ∀ᶠ n in atTop, ∀ k : Fin (m n),
      dist (u n k.succ) (u n k.castSucc) < δ)
    (f : α → E) (g : α → G) (hf : Continuous f)
    (hg : BoundedVariationOn g Set.univ) :
    Tendsto (fun n => ∑ k : Fin (m n),
      ‖f (u n k.succ) - f (u n k.castSucc)‖ *
        ‖g (u n k.succ) - g (u n k.castSucc)‖) atTop (𝓝 0) := by
  let V := (eVariationOn g Set.univ).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hden : 0 < V + 1 := by positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf)
    (ε / (V + 1)) (div_pos hε hden)
  filter_upwards [hclose δ hδ] with n hn
  have hnonneg : 0 ≤ ∑ k : Fin (m n), ‖f (u n k.succ) - f (u n k.castSucc)‖ *
      ‖g (u n k.succ) - g (u n k.castSucc)‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  calc
    _ ≤ ∑ k : Fin (m n), (ε / (V + 1)) * ‖g (u n k.succ) - g (u n k.castSucc)‖ := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hsmall : ‖f (u n k.succ) - f (u n k.castSucc)‖ < ε / (V + 1) := by
        simpa only [dist_eq_norm] using hcont (hn k)
      exact hsmall.le
    _ = (ε / (V + 1)) * ∑ k : Fin (m n), ‖g (u n k.succ) - g (u n k.castSucc)‖ :=
      (Finset.mul_sum ..).symm
    _ ≤ (ε / (V + 1)) * V := mul_le_mul_of_nonneg_left
      (sum_norm_increments_le_variation hg (u n) (hu n)) (div_nonneg hε.le hden.le)
    _ < ε := by
      have heq : ε / (V + 1) * (V + 1) = ε := div_mul_cancel₀ _ hden.ne'
      have hpos := div_pos hε hden
      nlinarith only [heq, hpos]

/-- A finite sum of real errors converging in probability to zero also
converges to zero; [BI-3.4a]. -/
theorem tendstoInMeasure_real_sum_zero {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsFiniteMeasure P] (f : κ → ℕ → Ω → ℝ)
    (hm : ∀ k n, Measurable (f k n))
    (hf : ∀ k, TendstoInMeasure P (f k) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => ∑ k, f k n ω) atTop (fun _ => 0) := by
  simpa only [Finset.sum_const_zero] using
    tendstoInMeasure_real_sum f (fun _ _ => 0) hm hf

/-- Small cross sums and small squared perturbation sums preserve the
quadratic sum limit; this is the finite-variation removal in [BI-3.4a]. -/
theorem tendsto_sum_sq_norm_add_error {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : ℕ → ℕ) (b a : (n : ℕ) → Fin (m n) → E)
    (hc : Tendsto (fun n => ∑ k, ‖b n k‖ * ‖a n k‖) atTop (𝓝 0))
    (ha : Tendsto (fun n => ∑ k, ‖a n k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ k, ‖b n k + a n k‖ ^ 2) - ∑ k, ‖b n k‖ ^ 2)
      atTop (𝓝 0) := by
  have hbound n : ‖(∑ k, ‖b n k + a n k‖ ^ 2) - ∑ k, ‖b n k‖ ^ 2‖ ≤
      2 * (∑ k, ‖b n k‖ * ‖a n k‖) + ∑ k, ‖a n k‖ ^ 2 := by
    have heq : (∑ k, ‖b n k + a n k‖ ^ 2) - ∑ k, ‖b n k‖ ^ 2 =
        2 * (∑ k, inner ℝ (b n k) (a n k)) + ∑ k, ‖a n k‖ ^ 2 := by
      simp only [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [heq]
    calc
      _ ≤ ‖2 * (∑ k, inner ℝ (b n k) (a n k))‖ + ‖∑ k, ‖a n k‖ ^ 2‖ := norm_add_le _ _
      _ ≤ 2 * (∑ k, ‖b n k‖ * ‖a n k‖) + ∑ k, ‖a n k‖ ^ 2 := by
        rw [norm_mul, Real.norm_ofNat, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg
          _)]
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_inner_le_norm _ _)
  apply squeeze_zero_norm hbound
  simpa only [mul_zero, zero_add] using (hc.const_mul 2).add ha

/-- Continuous finite-variation perturbations change squared increment
sums by an error tending to zero pathwise; [BI-3.4a]. -/
theorem tendsto_sum_sq_norm_add_of_small_cells
    {α E : Type*} [LinearOrder α] [PseudoMetricSpace α] [CompactSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ → ℕ) (u : (n : ℕ) → Fin (m n + 1) → α) (hu : ∀ n, Monotone (u n))
    (hclose : ∀ δ > 0, ∀ᶠ n in atTop, ∀ k : Fin (m n),
      dist (u n k.succ) (u n k.castSucc) < δ)
    (f g : α → E) (hf : Continuous f) (hg : Continuous g)
    (hv : BoundedVariationOn g Set.univ) :
    Tendsto (fun n => (∑ k : Fin (m n),
      ‖(f (u n k.succ) + g (u n k.succ)) -
        (f (u n k.castSucc) + g (u n k.castSucc))‖ ^ 2) -
      ∑ k : Fin (m n), ‖f (u n k.succ) - f (u n k.castSucc)‖ ^ 2) atTop (𝓝 0) := by
  have hc := tendsto_sum_norm_mul_norm_of_small_cells m u hu hclose f g hf hv
  have ha := tendsto_sum_norm_mul_norm_of_small_cells m u hu hclose g g hg hv
  have hh := tendsto_sum_sq_norm_add_error m
    (fun n k => f (u n k.succ) - f (u n k.castSucc))
    (fun n k => g (u n k.succ) - g (u n k.castSucc)) hc
    (by simpa only [pow_two] using ha)
  have hsub (x y z w : E) : (x + y) - (z + w) = (x - z) + (y - w) := by abel
  simpa only [hsub] using hh

/-- A spatial second-order Taylor remainder is bounded by the oscillation
of the Hessian on the increment segment times the squared increment norm;
the local remainder estimate in [BI-3.4a]. -/
theorem norm_second_order_remainder_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x h : E)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hH : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + r • h) - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε) :
    |f (x + h) - f x - fderiv ℝ f x h -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x h h| ≤ ε * ‖h‖ ^ 2 := by
  let H := fderiv ℝ (fderiv ℝ f)
  let R := fun r : ℝ => f (x + r • h) - f x - r * fderiv ℝ f x h - (r ^ 2 / 2) * H x h h
  let D := fun r : ℝ => fderiv ℝ f (x + r • h) h - fderiv ℝ f x h - r * H x h h
  have hpath r : HasDerivAt (fun r : ℝ => x + r • h) h r := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id r).smul_const h).const_add x
  have hdf r : HasDerivAt (fun r : ℝ => f (x + r • h))
      (fderiv ℝ f (x + r • h) h) r := by
    simpa only [Function.comp_def] using
      ((hf.differentiable (by norm_num)) (x + r • h)).hasFDerivAt.comp_hasDerivAt r (hpath r)
  have hdF r : HasDerivAt (fun r : ℝ => fderiv ℝ f (x + r • h) h) (H (x + r • h) h h) r := by
    have hd := (((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
      (x + r • h)).hasFDerivAt.comp_hasDerivAt r (hpath r)
    simpa only [Function.comp_def, H, map_zero, add_zero] using
      hd.clm_apply (hasDerivAt_const r h)
  have hR r : HasDerivAt R (D r) r := by
    have hd := (((hdf r).sub_const (f x)).sub
      ((hasDerivAt_id r).mul_const (fderiv ℝ f x h))).sub
      ((((hasDerivAt_id r).pow 2).div_const 2).mul_const (H x h h))
    simp only [Pi.sub_def, Pi.pow_def, id_eq] at hd
    convert hd using 1
    dsimp only [R, D]
    ring
  have hD r : HasDerivAt D ((H (x + r • h) - H x) h h) r := by
    have hd := ((hdF r).sub_const (fderiv ℝ f x h)).sub
      ((hasDerivAt_id r).mul_const (H x h h))
    simp only [Pi.sub_def, id_eq] at hd
    simpa only [D, sub_apply, one_mul] using hd
  have hD0 : D 0 = 0 := by simp only [D, zero_smul, add_zero, sub_self, zero_mul]
  have hR0 : R 0 = 0 := by norm_num [R]
  have hDbound r (hr : r ∈ Set.Icc (0 : ℝ) 1) : ‖D r‖ ≤ ε * ‖h‖ ^ 2 := by
    have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖(H (x + t • h) - H x) h h‖ ≤ ε * ‖h‖ ^ 2 := by
      intro t ht
      calc
        _ ≤ ‖H (x + t • h) - H x‖ * ‖h‖ * ‖h‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ ε * ‖h‖ ^ 2 := by
          rw [pow_two, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hH t ⟨ht.1, ht.2.le⟩) (norm_nonneg _)) (norm_nonneg _)
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (hD t).hasDerivWithinAt) hb r hr
    rw [hD0, sub_zero, sub_zero] at hh
    exact hh.trans (mul_le_of_le_one_right (mul_nonneg hε (sq_nonneg _)) hr.2)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun r _ => (hR r).hasDerivWithinAt) (fun r hr => hDbound r ⟨hr.1, hr.2.le⟩)
  rw [hR0, sub_zero] at hh
  simpa only [R, one_smul, one_pow, one_div, one_mul, Real.norm_eq_abs] using hh

/-- On a continuous path, a jointly continuous spatial Hessian makes
Taylor remainders negligible whenever squared increment sums converge;
the deterministic remainder argument of [BI-3.4a]. -/
theorem tendsto_sum_abs_remainder_of_small_cells
    {α E : Type*} [PseudoMetricSpace α] [CompactSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ → ℕ) (u : (n : ℕ) → Fin (m n + 1) → α)
    (hclose : ∀ δ > 0, ∀ᶠ n in atTop, ∀ k : Fin (m n),
      dist (u n k.succ) (u n k.castSucc) < δ)
    (F : α → E → ℝ) (hF : ∀ t, ContDiff ℝ 2 (F t))
    (hH : Continuous (fun z : α × E => fderiv ℝ (fderiv ℝ (F z.1)) z.2))
    (x : α → E) (hx : Continuous x) (L : ℝ)
    (hsq : Tendsto (fun n => ∑ k : Fin (m n), ‖x (u n k.succ) - x (u n k.castSucc)‖ ^ 2)
      atTop (𝓝 L)) :
    Tendsto (fun n => ∑ k : Fin (m n),
      let t := u n k.castSucc
      let h := x (u n k.succ) - x t
      |F t (x t + h) - F t (x t) - fderiv ℝ (F t) (x t) h -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (F t)) (x t) h h|) atTop (𝓝 0) := by
  let : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let H := fun z : α × E => fderiv ℝ (fderiv ℝ (F z.1)) z.2
  let G := fun z : α × α × Set.Icc (0 : ℝ) 1 =>
    H (z.1, x z.1 + z.2.2.val • (x z.2.1 - x z.1)) - H (z.1, x z.1)
  have hHC : Continuous H := hH
  have hGC : Continuous G := by dsimp only [G]; fun_prop
  have hG0 (t : α) (r : Set.Icc (0 : ℝ) 1) : G (t, t, r) = 0 := by
    simp only [G, sub_self, smul_zero, add_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := |L| + 1
  have hC : 0 < C := by positivity
  let η := ε / (C + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hgNorm : Continuous (fun z : α × α × Set.Icc (0 : ℝ) 1 => ‖G z‖) := by
    exact hGC.norm
  obtain ⟨δ, hδ, hG⟩ := (Metric.uniformContinuous_iff (f := fun z => ‖G z‖)).mp
    (CompactSpace.uniformContinuous_of_continuous hgNorm) η hη
  have hLC : L < C := lt_add_of_le_of_pos (le_abs_self L) zero_lt_one
  filter_upwards [hclose δ hδ, hsq.eventually_lt_const hLC] with n hn hsn
  have hcell (k : Fin (m n)) := norm_second_order_remainder_le
    (F (u n k.castSucc)) (hF _) (x (u n k.castSucc))
    (x (u n k.succ) - x (u n k.castSucc)) η hη.le
  have hbound : ∀ k : Fin (m n), ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖H (u n k.castSucc, x (u n k.castSucc) + r • (x (u n k.succ) - x (u n k.castSucc))) -
        H (u n k.castSucc, x (u n k.castSucc))‖ ≤ η := by
    intro k r hr
    have hd : dist (u n k.castSucc, u n k.succ, (⟨r, hr⟩ : Set.Icc (0 : ℝ) 1))
        (u n k.castSucc, u n k.castSucc, (⟨r, hr⟩ : Set.Icc (0 : ℝ) 1)) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg),
        max_eq_right (dist_nonneg)] using hn k
    have hh := hG hd
    rw [hG0, norm_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hh
    exact hh.le
  have hb := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hcell k (hbound k))
  have hnneg : 0 ≤ ∑ k : Fin (m n),
      |F (u n k.castSucc) (x (u n k.castSucc) + (x (u n k.succ) - x (u n k.castSucc))) -
        F (u n k.castSucc) (x (u n k.castSucc)) -
        fderiv ℝ (F (u n k.castSucc)) (x (u n k.castSucc)) (x (u n k.succ) - x (u n k.castSucc)) -
        (1 / 2 : ℝ) * H (u n k.castSucc, x (u n k.castSucc))
          (x (u n k.succ) - x (u n k.castSucc)) (x (u n k.succ) - x (u n k.castSucc))| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnneg]
  refine lt_of_le_of_lt hb ?_
  rw [← Finset.mul_sum]
  calc
    _ ≤ η * C := mul_le_mul_of_nonneg_left hsn.le hη.le
    _ < ε := by
      have heq : η * (C + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith only [heq, hη]

end PathLaws

end
