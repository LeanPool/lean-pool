/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Total variation by compact tests

For a finite signed measure `s` on a locally compact, second-countable metric space, the Hahn
sign of `s` is approximated in `L¹(|s|)` by compactly supported continuous functions clipped to
`[-1, 1]`. Consequences:

* `PLaplace.Radon.tv_eq_iSup_cc`: `|s|(X)` is the supremum of `|∫ φ ds|` over `φ ∈ C_c(X, ℝ)`
  with `|φ| ≤ 1`;
* `PLaplace.Radon.norm_c0Action`: the operator norm of `f ↦ ∫ f ds` on `C₀(X, ℝ)` is `|s|(X)`;
* `PLaplace.Radon.tv_le_liminf`: `|s|(X)` is lower semicontinuous under vague convergence.
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ZeroAtInfty

namespace PLaplace.Radon

/-- A bounded measurable integrand gives the difference of the two Jordan integrals. -/
theorem signed_integral_parts {X : Type*} [MeasurableSpace X] (ζ : SignedMeasure X)
    {φ : X → ℝ} (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    (∫ᵛ x, φ x ∂<•ζ) =
      (∫ x, φ x ∂ζ.toJordanDecomposition.posPart) -
        ∫ x, φ x ∂ζ.toJordanDecomposition.negPart := by
  let j := ζ.toJordanDecomposition
  have hp : j.posPart.toSignedMeasure.Integrable φ := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)
  have hn : j.negPart.toSignedMeasure.Integrable φ := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)
  calc
    _ = ∫ᵛ x, φ x ∂<•(j.posPart.toSignedMeasure - j.negPart.toSignedMeasure) := by
      exact congrArg (fun z : SignedMeasure X => ∫ᵛ x, φ x ∂<•z)
        (SignedMeasure.toSignedMeasure_toJordanDecomposition ζ).symm
    _ = _ := by
      rw [VectorMeasure.integral_sub_vectorMeasure hp hn, VectorMeasure.integral_toSignedMeasure,
        VectorMeasure.integral_toSignedMeasure]

/-- For a supported function, the Jordan integrals may be taken on the supporting subset. -/
theorem local_integral_parts {X : Type*} [MeasurableSpace X]
    {O : Set X} (hO : MeasurableSet O) (ζ : SignedMeasure X)
    {φ : X → ℝ} (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C)
    (hφ0 : ∀ x ∉ O, φ x = 0) :
    (∫ᵛ x, φ x ∂<•ζ) =
      (∫ x : O, φ x ∂ζ.toJordanDecomposition.posPart.comap Subtype.val) -
        ∫ x : O, φ x ∂ζ.toJordanDecomposition.negPart.comap Subtype.val := by
  rw [Radon.signed_integral_parts ζ hφ C hC, integral_subtype_comap hO φ,
    integral_subtype_comap hO φ, setIntegral_eq_integral_of_forall_compl_eq_zero hφ0,
    setIntegral_eq_integral_of_forall_compl_eq_zero hφ0]

/-- The Jordan decomposition of a finite positive measure has zero negative part. -/
theorem toJordan_nonnegative {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition.posPart = μ ∧
      μ.toSignedMeasure.toJordanDecomposition.negPart = 0 := by
  let J : JordanDecomposition X := ⟨μ, 0, Measure.MutuallySingular.zero_right⟩
  have hJ : μ.toSignedMeasure.toJordanDecomposition = J :=
    SignedMeasure.toJordanDecomposition_eq (by simp [J, JordanDecomposition.toSignedMeasure])
  exact ⟨congrArg JordanDecomposition.posPart hJ, congrArg JordanDecomposition.negPart hJ⟩

/-- Restriction commutes with the signed measure induced by an integrable density. -/
theorem density_restrict {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) {O : Set X} (hO : MeasurableSet O) :
    (μ.withDensityᵥ f).restrict O = (μ.restrict O).withDensityᵥ f := by
  ext1 A hA
  rw [VectorMeasure.restrict_apply _ hO hA, withDensityᵥ_apply hf (hA.inter hO),
    withDensityᵥ_apply hf.restrict hA, Measure.restrict_restrict hA]

/-- Split a signed measure above a level, using the agreeing measure on the bounded band. -/
theorem split_upper_restriction {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) {l k : ℝ} (hl : 0 ≤ l) (hk : l < k)
    (m mstar : SignedMeasure X)
    (hm : m.restrict {x | |f x| < k} = mstar.restrict {x | |f x| < k}) :
    m.restrict {x | l < f x} =
      mstar.restrict {x | l < f x ∧ f x < k} + m.restrict {x | k ≤ f x} := by
  let A := {x | l < f x}
  let B := {x | l < f x ∧ f x < k}
  let C := {x | k ≤ f x}
  let D := {x | |f x| < k}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  have hB : MeasurableSet B := hA.inter (measurableSet_lt hf measurable_const)
  have hC : MeasurableSet C := measurableSet_le measurable_const hf
  have hD : MeasurableSet D := measurableSet_lt (continuous_abs.measurable.comp hf) measurable_const
  have hBD : B ⊆ D := fun x hx => abs_lt.2 ⟨by linarith [hx.1], hx.2⟩
  have hAB : A = B ∪ C := by
    ext x
    change l < f x ↔ (l < f x ∧ f x < k) ∨ k ≤ f x
    constructor
    · intro hx
      rcases lt_or_ge (f x) k with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact h.1
      · exact hk.trans_le h
  have hDisj : Disjoint B C := Set.disjoint_left.2 fun _ hx hxc => hx.2.not_ge hxc
  have hBrest : m.restrict B = mstar.restrict B := by
    have h := congrArg (fun s : SignedMeasure X => s.restrict B) hm
    change (m.restrict D).restrict B = (mstar.restrict D).restrict B at h
    simpa [VectorMeasure.restrict_restrict, hD, hB, Set.inter_eq_left.2 hBD,
      Set.inter_eq_right.2 hBD] using h
  change m.restrict A = mstar.restrict B + m.restrict C
  rw [hAB, VectorMeasure.restrict_union hDisj hB hC, hBrest]

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- The integral against a signed measure is bounded by the `L¹(|s|)` norm. -/
theorem R2_enorm_integral_le (s : SignedMeasure X) (f : X → ℝ) :
    ‖∫ᵛ x, f x ∂<•s‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂s.totalVariation := by
  have h := VectorMeasure.eNorm_integral_le_lintegral_eNorm_transpose (μ := s)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip) (f := f)
  rwa [VectorMeasure.variation_transpose_lsmul_flip,
    ← SignedMeasure.totalVariation_eq_variation] at h

omit [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- The integral of a function bounded by `C` is bounded by `C |s|(X)`. -/
theorem R2_abs_integral_le (s : SignedMeasure X) {f : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, |f x| ≤ C) :
    |∫ᵛ x, f x ∂<•s| ≤ C * s.totalVariation.real Set.univ := by
  have h1 := R2_enorm_integral_le s f
  have h2 : ∫⁻ x, ‖f x‖ₑ ∂s.totalVariation ≤
      ENNReal.ofReal C * s.totalVariation Set.univ := by
    calc ∫⁻ x, ‖f x‖ₑ ∂s.totalVariation ≤ ∫⁻ _, ENNReal.ofReal C ∂s.totalVariation := by
          refine lintegral_mono fun x => ?_
          rw [← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (hf x)
      _ = ENNReal.ofReal C * s.totalVariation Set.univ := lintegral_const _
  have h3 := ENNReal.toReal_mono (by finiteness) (h1.trans h2)
  rwa [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ← measureReal_def] at h3

omit [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- A bounded measurable function is integrable against a finite signed measure. -/
theorem R2_integrable_of_bound (s : SignedMeasure X) {f : X → ℝ} (hf : Measurable f) (C : ℝ)
    (hfC : ∀ x, |f x| ≤ C) : s.Integrable f := by
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfC x)

/-- Clipping to `[-1, 1]`. -/
noncomputable def r2Clamp (a : ℝ) : ℝ := max (min a 1) (-1)

theorem R2_abs_clamp_sub_le {a b : ℝ} (hb : |b| ≤ 1) : |r2Clamp a - b| ≤ |a - b| := by
  have hb' : r2Clamp b = b := by
    rw [abs_le] at hb
    simp [r2Clamp, min_eq_left hb.2, max_eq_left hb.1]
  calc |r2Clamp a - b| = |r2Clamp a - r2Clamp b| := by rw [hb']
    _ ≤ |min a 1 - min b 1| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |a - b| |1 - 1| := abs_min_sub_min_le_max _ _ _ _
    _ = |a - b| := by simp

theorem R2_abs_clamp_le (a : ℝ) : |r2Clamp a| ≤ 1 := by
  rw [abs_le]
  constructor
  · exact le_max_right _ _
  · exact max_le (min_le_right _ _) (by norm_num)

theorem R2_continuous_clamp : Continuous r2Clamp :=
  (continuous_id.min continuous_const).max continuous_const

omit [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- The Hahn sign integrates to the total variation mass. -/
theorem R2_hahn_integral (s : SignedMeasure X) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
      s.totalVariation Set.univ = ‖∫ᵛ x, g x ∂<•s‖ₑ := by
  obtain ⟨P, hP, hpos, hneg, hposPart, hnegPart⟩ := s.toJordanDecomposition_spec
  have hsP : 0 ≤ s P := s.nonneg_of_zero_le_restrict hpos
  have hsPc : s Pᶜ ≤ 0 := s.nonpos_of_restrict_le_zero hneg
  refine ⟨fun x => P.indicator (fun _ => (1 : ℝ)) x + Pᶜ.indicator (fun _ => (-1 : ℝ)) x,
    (measurable_const.indicator hP).add (measurable_const.indicator hP.compl), ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ P
    · have hx' : x ∉ Pᶜ := fun h => h hx
      simp [hx, hx']
    · have hx' : x ∈ Pᶜ := hx
      simp [hx, hx']
  · have hint1 : s.Integrable (P.indicator (fun _ => (1 : ℝ))) :=
      R2_integrable_of_bound s (measurable_const.indicator hP) 1 fun x => by
        by_cases hx : x ∈ P <;> simp [hx]
    have hint2 : s.Integrable (Pᶜ.indicator (fun _ => (-1 : ℝ))) :=
      R2_integrable_of_bound s (measurable_const.indicator hP.compl) 1 fun x => by
        by_cases hx : x ∈ Pᶜ <;> simp [hx]
    have hfin : IsFiniteMeasure (VectorMeasure.variation s) := by
      rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
    rw [VectorMeasure.integral_fun_add hint1 hint2,
      VectorMeasure.integral_indicator_const _ hP,
      VectorMeasure.integral_indicator_const _ hP.compl]
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      mul_one, mul_neg]
    rw [SignedMeasure.totalVariation, add_apply, hposPart, hnegPart,
      SignedMeasure.toMeasureOfZeroLE_apply _ hpos hP MeasurableSet.univ,
      SignedMeasure.toMeasureOfLEZero_apply _ hneg hP.compl MeasurableSet.univ]
    simp only [Set.inter_univ]
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      ENNReal.ofReal_add hsP (by linarith), ENNReal.ofReal_eq_coe_nnreal hsP,
      ENNReal.ofReal_eq_coe_nnreal (by linarith : 0 ≤ -s Pᶜ)]

/-- The total variation mass is at most the compact-test supremum. -/
theorem R2_le_iSup (s : SignedMeasure X) :
    s.totalVariation Set.univ ≤
      ⨆ (φ : C_c(X, ℝ)) (_ : ∀ x, |φ x| ≤ 1), ENNReal.ofReal |∫ᵛ x, φ x ∂<•s| := by
  obtain ⟨g, hg, hg1, hgs⟩ := R2_hahn_integral s
  have hgi : Integrable g s.totalVariation :=
    Integrable.of_bound hg.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg1 x)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨φ₀, hφ₀s, hφ₀ε, hφ₀c, -⟩ :=
    hgi.exists_hasCompactSupport_lintegral_sub_le (ε := (ε : ENNReal)) (by simpa using hε.ne')
  let ψ : C_c(X, ℝ) :=
    ⟨⟨r2Clamp ∘ φ₀, R2_continuous_clamp.comp hφ₀c⟩,
      HasCompactSupport.comp_left (g := r2Clamp) hφ₀s (by norm_num [r2Clamp])⟩
  have hψ : ∀ x, ψ x = r2Clamp (φ₀ x) := fun _ => rfl
  have hψ1 : ∀ x, |ψ x| ≤ 1 := fun x => by rw [hψ]; exact R2_abs_clamp_le _
  have hψm : Measurable (fun x => ψ x) := ψ.continuous.measurable
  have hgint : s.Integrable g := R2_integrable_of_bound s hg 1 hg1
  have hψint : s.Integrable (fun x => ψ x) := R2_integrable_of_bound s hψm 1 hψ1
  have hdiff : ‖∫ᵛ x, (g x - ψ x) ∂<•s‖ₑ ≤ ε := by
    refine (R2_enorm_integral_le s _).trans (le_trans ?_ hφ₀ε)
    refine lintegral_mono fun x => ?_
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
      abs_sub_comm (g x)]
    exact ENNReal.ofReal_le_ofReal (by rw [hψ]; exact R2_abs_clamp_sub_le (hg1 x))
  have hsplit : ∫ᵛ x, g x ∂<•s = ∫ᵛ x, ψ x ∂<•s + ∫ᵛ x, (g x - ψ x) ∂<•s := by
    rw [VectorMeasure.integral_fun_sub hgint hψint]; abel
  rw [hgs, hsplit]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ hdiff)
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact le_iSup₂_of_le (f := fun (φ : C_c(X, ℝ)) (_ : ∀ x, |φ x| ≤ 1) =>
    ENNReal.ofReal |∫ᵛ x, φ x ∂<•s|) ψ hψ1 le_rfl

/-- The total variation mass is the supremum of `|∫ φ ds|` over compactly supported continuous
tests with `|φ| ≤ 1`. -/
theorem tv_eq_iSup_cc (s : SignedMeasure X) :
    s.totalVariation Set.univ =
      ⨆ (φ : C_c(X, ℝ)) (_ : ∀ x, |φ x| ≤ 1), ENNReal.ofReal |∫ᵛ x, φ x ∂<•s| := by
  refine le_antisymm (R2_le_iSup s) (iSup₂_le fun φ hφ => ?_)
  rw [← Real.norm_eq_abs, ofReal_norm]
  refine (R2_enorm_integral_le s _).trans ?_
  calc ∫⁻ x, ‖φ x‖ₑ ∂s.totalVariation ≤ ∫⁻ _, 1 ∂s.totalVariation := by
        refine lintegral_mono fun x => ?_
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hφ x)
    _ = s.totalVariation Set.univ := lintegral_one

/-- The operator norm of integration against `s` on `C₀(X, ℝ)` is the total variation mass of
`s`. -/
theorem norm_c0Action (s : SignedMeasure X) (L : StrongDual ℝ C₀(X, ℝ))
    (hL : ∀ f : C₀(X, ℝ), L f = ∫ᵛ x, f x ∂<•s) :
    ‖L‖ = s.totalVariation.real Set.univ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ measureReal_nonneg fun f => ?_
    rw [hL, Real.norm_eq_abs, mul_comm]
    refine R2_abs_integral_le s (norm_nonneg f) fun x => ?_
    rw [← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x
  · rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg L) ?_
    rw [tv_eq_iSup_cc s]
    refine iSup₂_le fun φ hφ => ENNReal.ofReal_le_ofReal ?_
    let f : C₀(X, ℝ) := ⟨φ.toContinuousMap, ZeroAtInftyContinuousMapClass.zero_at_infty φ⟩
    have hf : ‖f‖ ≤ 1 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (BoundedContinuousFunction.norm_le zero_le_one).2 fun x => by
        rw [Real.norm_eq_abs]; exact hφ x
    have h1 : ∫ᵛ x, φ x ∂<•s = L f := (hL f).symm
    rw [h1, ← Real.norm_eq_abs]
    calc ‖L f‖ ≤ ‖L‖ * ‖f‖ := L.le_opNorm f
      _ ≤ ‖L‖ * 1 := by gcongr
      _ = ‖L‖ := mul_one _

/-- Total variation mass is lower semicontinuous under vague convergence of finite signed
measures. -/
theorem tv_le_liminf {s : ℕ → SignedMeasure X} {t : SignedMeasure X}
    (h : ∀ φ : C_c(X, ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(s j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•t))) :
    t.totalVariation Set.univ ≤ atTop.liminf (fun j => (s j).totalVariation Set.univ) := by
  rw [tv_eq_iSup_cc t]
  refine iSup₂_le fun φ hφ => ?_
  have hlim : Tendsto (fun j => ENNReal.ofReal |∫ᵛ x, φ x ∂<•(s j)|) atTop
      (𝓝 (ENNReal.ofReal |∫ᵛ x, φ x ∂<•t|)) :=
    ((ENNReal.continuous_ofReal.comp continuous_abs).tendsto _).comp (h φ)
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
  rw [tv_eq_iSup_cc (s j)]
  exact le_iSup₂_of_le (f := fun (ψ : C_c(X, ℝ)) (_ : ∀ x, |ψ x| ≤ 1) =>
    ENNReal.ofReal |∫ᵛ x, ψ x ∂<•(s j)|) φ hφ le_rfl

end PLaplace.Radon

end
