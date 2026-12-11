/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1ActualVertices
public import LeanPool.C173.C173StaticEq30GibbsNormalization
public import LeanPool.C173.C173StaticScalarGaussianMoments
import Mathlib.Tactic.Ring

/-! # Averaging the literal Gibbs correction from the actual initial law -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace C173.Call47
open Call38 Pathwise StaticEq30

private theorem init_site_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α k T : ℝ} (hK : (pairStiffness G α k).PosDef) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) (i : Site) (t : Horizon (H : ℝ)) :
    Integrable (fun x ↦ (x t i) ^ 4)
      (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y) := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let row (_ : Fin 1) := Call43.pairLegRow G α k 0 i
  have hg := (native_harmonic_conditional_legs_gaussian _ hK hT path hind hH y row (fun _ ↦
    t)).eval 0
  let : IsProbabilityMeasure μ := hg.isProbabilityMeasure
  have hLp : MemLp (fun x ↦ nativePathLegs row (fun _ ↦ t) x 0) (↑(2 * 2 : ℕ)) μ :=
    hg.memLp (by simp)
  have hi := hLp.integrable_norm_pow'
  have hx (x : StatePath Site H) : nativePathLegs row (fun _ ↦ t) x 0 = x t i := by
    change (((pairStiffness G α k) ^ ((0 : Fin 2).val)) *ᵥ x t) i = _
    simp
  have hn (x : ℝ) : |x|^(2 * 2 : ℕ) = x ^ 4 := by rw [pow_mul, sq_abs]; ring
  simpa only [hx, Real.norm_eq_abs, hn] using hi

/-- The exact mean physical initial quartic action under the actual harmonic
Gibbs reference. The uniform bright shift is averaged against the literal
unweighted native scalar initial observation, not an independent substitute. -/
theorem nativeProfile_E1_gibbs_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α k T : ℝ} (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H) :
    let v := nativeProfileDarkVariance α k T
    (∫ x, Call36.staticQuartic T x ∂initialReference G α k T) =
      3 * 16 * (v + T/(16 * α)) ^ 2/(4 * T) := by
  let v := nativeProfileDarkVariance α k T
  have hK : (pairStiffness G α k).PosDef := by
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hk
  have hm : Measurable (Call36.staticQuartic (ι := Site) T) := by
    unfold Call36.staticQuartic
    exact (Finset.univ.measurable_fun_sum (fun i _ ↦ (measurable_pi_apply i).pow_const
      4)).div_const _
  have hI : Integrable (Call36.staticQuartic (ι := Site) T) (initialReference G α k T) := by
    let : IsProbabilityMeasure (gibbsMeasure 0 0 (pairStiffness G α k) T) :=
      initial_reference_isProbability G hα hk hT
    exact (Call36.staticQuartic_memLp _ hK hT 1 one_ne_zero).integrable (by norm_num)
  have hk' (z : ℝ) :
      (∫ x, Call36.staticQuartic T x ∂scalarKernel G α k T z) =
        16/(4 * T) * ((z/16) ^ 4 + 6 * v * (z/16) ^ 2 + 3 * v ^ 2) := by
    let y : Call34.BrightPath H := ContinuousMap.const _ z
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let Z := zeroDate H
    have hMap : μ.map (fun x ↦ x Z) = scalarKernel G α k T z :=
      initial_path_pushforward_eq_scalarShift G path hH y
    rw [← hMap, integral_map (ContinuousMap.measurable_eval Z).aemeasurable hm.aestronglyMeasurable]
    change (∫ x : StatePath Site H, (∑ i : Site, (x Z i) ^ 4)/(4 * T) ∂μ) = _
    rw [integral_div]
    rw [integral_finsetSum _ (fun i _ ↦ init_site_integrable G hK hT path hind hH y i Z)]
    have hv (i : Site) : (∫ x, (x Z i) ^ 4 ∂μ) = (z/16) ^ 4 + 6 * v * (z/16) ^ 2 + 3 * v ^ 2 :=
      (nativeProfile_E1_vertex_moments G hα hk hT path hind hH y i Z).2.1
    change (∑ i : Site, ∫ x, (x Z i) ^ 4 ∂μ)/(4 * T) = _
    simp_rw [hv]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [Site]
    ring
  rw [← (integrate_scalarKernel_eq_initial G hα hk hT hm hI).2,
    observedReference_eq_gaussian G hα hk hT]
  simp_rw [hk']
  let s := Real.toNNReal (16 * T/α)
  let ν := gaussianReal 0 s
  let b (z : ℝ) := z/16
  have hp (n : ℕ) (_hn : n ≠ 0) : Integrable (fun z ↦ b z ^ (2 * n)) ν := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := s)
      (↑(2 * n : ℕ)) (ENNReal.natCast_ne_top _)).integrable_norm_pow'
    have hq : Integrable (fun z : ℝ ↦ z ^ (2 * n)) ν := by
      simpa only [id_eq, Real.norm_eq_abs, pow_mul, sq_abs] using h
    simpa only [b, div_pow] using hq.div_const (16 ^ (2 * n))
  have hp2 : Integrable (fun z ↦ b z ^ 2) ν := hp 1 one_ne_zero
  have hp4 : Integrable (fun z ↦ b z ^ 4) ν := hp 2 (by decide)
  have hs : (s : ℝ) = 16 * T/α := Real.coe_toNNReal _ (by positivity)
  have h2 : (∫ z, b z ^ 2 ∂ν) = T/(16 * α) := by
    simp only [b, div_pow, integral_div, ν]
    have h := centered_gaussian_even_moment s 1
    norm_num at h
    rw [h, hs]
    ring
  have h4 : (∫ z, b z ^ 4 ∂ν) = 3 * (T/(16 * α)) ^ 2 := by
    simp only [b, div_pow, integral_div, ν]
    have h := centered_gaussian_even_moment s 2
    norm_num [Nat.doubleFactorial] at h
    rw [h, hs]
    ring
  change (∫ z, 16/(4 * T) * (b z ^ 4 + 6 * v * b z ^ 2 + 3 * v ^ 2) ∂ν) = _
  rw [integral_const_mul]
  let f (z : ℝ) := b z ^ 4
  let g (z : ℝ) := 6 * v * b z ^ 2
  have hf : Integrable f ν := hp4
  have hg : Integrable g ν := hp2.const_mul _
  change 16/(4 * T) * (∫ z, (f + g) z + 3 * v ^ 2 ∂ν) = _
  rw [integral_add (hf.add hg) (integrable_const _)]
  change 16/(4 * T) * ((∫ z, f z + g z ∂ν) + (∫ _ : ℝ, 3 * v ^ 2 ∂ν)) = _
  rw [integral_add hf hg]
  change 16/(4 * T) * ((∫ z, b z ^ 4 ∂ν) + (∫ z, 6 * v * b z ^ 2 ∂ν) + (∫ _ : ℝ, 3 * v ^ 2 ∂ν)) = _
  rw [integral_const_mul, h2, h4, integral_const]
  simp only [probReal_univ, one_smul]
  change 16/(4 * T) * (3 * (T/(16 * α)) ^ 2 + 6 * v * (T/(16 * α)) + 3 * v ^ 2) = 3 * 16 *
    (v + T/(16 * α)) ^ 2/(4 * T)
  ring

end C173.Call47
