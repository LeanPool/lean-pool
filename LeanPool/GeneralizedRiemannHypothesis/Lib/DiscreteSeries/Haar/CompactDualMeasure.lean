/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Topology.Separation.CountableSeparatingOn
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Haar.LogDerivative

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume growth
(known result; see Lib.DiscreteSeries.Haar.RegularRepL2).

This file: Cayley chart density gives Haar measure on U(J); area inequality; invariance under
isometries. -/

@[expose] public section

namespace GRH

open scoped Pointwise

noncomputable section


open Matrix MeasureTheory Measure Set IsHermInvolution Norms.L2Operator ComplexOrder Fintype Haar
  MatMul

section

variable {n} [Fintype.{0} n] (J J' : Matrix n n ℂ) [IsHermInvolution J] (y : Matrix n n ℝ)

/-- The matrix 1 − ½J⁻¹Y, where Y is the skew-hermitian matrix `skewOfReal` y attached to the real
matrix y; the denominator in Cayley's chart. -/
def cayleyDenom := 1 - (2⁻¹ : ℂ) • (J⁻¹ * skewOfReal y)

attribute [local simp] det_ne_zero inv_smul cayleyDenom Function.comp_def logDerivU InjOn mul_assoc
  subset_def ENNReal.mul_lt_top_iff isUnit_iff_isUnit_det

/-- The Cayley chart: the element of U(J) with matrix (1+X)(1−X)⁻¹, X = ½J⁻¹Y, Y = `skewOfReal` y
skew-hermitian; it is −1 when 1−X is singular. -/
@[simps! -isSimp coe_val] def cayleyChart : U J :=
  U.of isUnit ((2 : ℂ) • (cayleyDenom J y)⁻¹ - 1) <| (cayleyDenom J
  y).nonsing_inv_cancel_or_zero.elim (fun ⟨_, e⟩ ↦ have e := congr((cayleyDenom J y)⁻¹ᴴ * J * $e)
  by have := congr($eᴴ); simp [isHermitian.eq, two_smul] at *; grind) (by aesop)

/-- For J and a real matrix y, the real number (|det J|·|det(1−½J⁻¹S)|²)^(−n), S the
skew-hermitian matrix with coordinates y. -/
abbrev cayleyDensity := ((‖J.det‖ * ‖(cayleyDenom J y).det‖ ^ 2) ^ card n)⁻¹

/-- The number 2π^k r^{k−1}/(k−1)!; for k ≥ 1 the sphere of radius ρ in ℂ^k has area ρ times its
value at r = ρ². -/
@[simp] abbrev sphereDensity k (r : ℝ) := 2 * .pi ^ k / (k - 1).factorial * r ^ (k - 1)

/-- The volume ∏_{i<j} 2π^(i+1)/i! of the compact unitary group U(j). -/
def volU j := ∏ i ∈ .range j, sphereDensity (i + 1) 1

/-- The image under Cayley's chart of Lebesgue measure with density `cayleyDensity` divided by vol
U(n), on the y with det(`cayleyDenom` J y) ≠ 0; for hermitian involutions J, the compact dual
Haar measure. -/
def haarU := ((volume.withDensity (.ofReal <| cayleyDensity J · / volU (card n))).comap (↑)).map
    ({y | (cayleyDenom J y).det ≠ 0}.domRestrict (cayleyChart J))

instance measureSpaceU : MeasureSpace (U J) := ⟨haarU J⟩

@[simp] lemma volU_pos j : 0 < volU j := by delta volU; positivity

@[simp] lemma det_cayleyDenom_one_ne_zero : (cayleyDenom 1 y).det ≠ 0 :=
  IsAccretive.det_ne_zero (by norm_num [IsAccretive, PosDef.ofNat])

section

variable {J J' y} (g : U J) [IsHermInvolution J'] (a b : GL n ℂ) (ε : ℝˣ) (φ : U J ≃ U J')
  (hb : b.valᴴ * ε • J * b = J') (hφ : ∀ g, (φ g).val = a * g * b) {V}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (e : V ≃ₗ[ℝ] Matrix n n ℝ)

@[fun_prop] lemma measurable_cayleyChart : Measurable (cayleyChart J) := by
  apply isClosedEmbedding_U.measurableEmbedding.measurable_comp_iff.1
  change Measurable (fun y ↦ (cayleyChart J y).val.val)
  simp only [val_cayleyChart_coe]
  have continuousDenom : Continuous (cayleyDenom J) := by fun_prop [cayleyDenom]
  have measurableInverse : Measurable (fun y ↦ (cayleyDenom J y)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (continuousDenom.matrix_det.measurable.inv).smul
      continuousDenom.matrix_adjugate.measurable
  exact (measurableInverse.const_smul (2 : ℂ)).sub measurable_const

omit [IsHermInvolution J] in
@[fun_prop] lemma continuous_cayleyDenom : Continuous (cayleyDenom J) := by fun_prop [cayleyDenom]

/-- Let J be a hermitian involution and S(y) the skew-hermitian matrix with coordinates y. Where
det(1−½J⁻¹S(y)) ≠ 0, the Cayley chart is differentiable and Jg⁻¹dg takes the value X*S(v)X
on a direction v, X = (1−½J⁻¹S(y))⁻¹. -/
lemma logDerivU_cayleyChart (h : (cayleyDenom J y).det ≠ 0) : DifferentiableAtU (cayleyChart J) y ∧
    ∀ v, logDerivU (cayleyChart J) y v =
  (cayleyDenom J y)⁻¹ᴴ * skewOfReal v * (cayleyDenom J y)⁻¹ := by
  have d :=
    ((hasFDerivAt_ringInverse (IsUnit.unit (by simpa))).comp y (((skewOfReal.toContinuousLinearMap
    ).hasFDerivAt.const_mul ((2⁻¹ : ℂ) • J⁻¹)).const_sub 1)).fun_const_smul (2 : ℂ)
  simp [← nonsing_inv_eq_ringInverse,
    ← (inv_smul_eq_iff₀ _).2 (add_eq_of_eq_sub (val_cayleyChart_coe ..))] at *
  simp [d.fderiv, d.differentiableAt, ← mul_assoc, -Matrix.mul_assoc, mem_U.1]; grind

/-- For g in U(J), the real n×n matrix of coordinates of the complex matrix 2J(1−2(g+1)⁻¹). -/
def cayleyChartInv := skewCoords ((2 : ℂ) • (J * (1 - (2 : ℂ) • (g.val.val + 1)⁻¹)))

lemma cayleyChart_injOn : {y | (cayleyDenom J y).det ≠ 0}.InjOn (cayleyChart J) :=
  .of_comp (g := cayleyChartInv) (by simp_all [cayleyChartInv, val_cayleyChart_coe])

lemma cayleyChart_cayleyChartInv (h : IsUnit (g.val.val + 1)) :
  (cayleyDenom J (cayleyChartInv g)).det ≠ 0 ∧ cayleyChart J (cayleyChartInv g) = g := by
  obtain _ := h.mul_val_inv, U.gram_invariant g h.unit.inv h.unit.inv; erw [Subtype.ext_iff,
    Units.ext_iff, val_cayleyChart_coe, cayleyDenom,
    skewOfReal_skewCoords]
  · aesop
  · simp_all [isHermitian.eq, two_smul, ← eq_sub_iff_add_eq]
    grind

lemma measurableEmbedding_cayleyChart : MeasurableEmbedding ({y | (cayleyDenom J
  y).det ≠ 0}.domRestrict (cayleyChart J)) := by
  let : SecondCountableTopology (U J) := isClosedEmbedding_U.toIsEmbedding.secondCountableTopology
  let separated : MeasurableSpace.CountablySeparated (U J) :=
    ⟨(show HasCountableSeparatingOn (U J) IsOpen Set.univ from inferInstance).mono
      (fun _ openSet ↦ openSet.measurableSet) Set.Subset.rfl⟩
  apply_rules [Measurable.measurableEmbedding, MeasurableSet.standardBorel,
    cayleyChart_injOn.injective]
  all_goals measurability

/-- For a hermitian involution J of size n and any f: U(J) → [0,∞], the integral of f against
`haarU` equals the integral of (`cayleyDensity` divided by vol U(n)) times f∘`cayleyChart`
over the real matrices y with det(`cayleyDenom` J y) ≠ 0.

Known result: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume
growth. -/
lemma lintegral_eq_cayleyChart f : lintegral volume f = ∫⁻ y in {y | (cayleyDenom J y).det ≠ 0},
  .ofReal (cayleyDensity J
  y / volU (card n)) * f (cayleyChart J y) := by erw [measurableEmbedding_cayleyChart.lintegral_map,
  ← setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable, ← lintegral_subtype_comap] <;>
  measurability

include hb in
lemma cayleyChart_jacobian {y p L} (hy : HasFDerivAt y L p) {Φ : V → U J'} (h : (cayleyDenom J
  (y p)).det ≠ 0) (E : ∀ᶠ q in nhds p, (Φ q).val.val = a * cayleyChart J (y q) * b := by simp [*]) :
  DifferentiableAtU Φ p ∧ |(e.symm ∘ₗ skewCoords ∘ₗ logDerivU Φ p).det| =
  |(e.symm ∘ₗ L.toLinearMap).det| * cayleyDensity J (y p) := by
  obtain ⟨differentiable, logDerivative⟩ := logDerivU_cayleyChart h
  have detInvolution : ‖J'.det‖ = 1 := by
    simpa [← pow_two, pow_eq_one_iff_of_nonneg] using
      congrArg (fun M ↦ ‖det M‖) (IsHermInvolution.mul_self (J := J'))
  have gramDet : ‖b.val.det‖ ^ 2 * |(ε : ℝ)| ^ card n * ‖J.det‖ = 1 := by
    rw [← detInvolution, ← hb]
    simp [ε.smul_def, ← Complex.coe_smul]
    ring
  have derivative :=
    (((differentiable.hasFDerivAt.comp p hy).const_mul _).mul_const' _).congr_of_eventuallyEq E
  have derivativeValue (v : V) : fderiv ℝ (fun q : V ↦ (Φ q).val.val) p v =
      a.val * fderiv ℝ (fun x ↦ (cayleyChart J x).val.val) (y p) (L v) * b.val := by
    simp [derivative.fderiv]
  have cancelLeft : (Φ p).val.valᴴ * J' * a.val =
      ε • b.valᴴ * ((cayleyChart J (y p)).val.valᴴ * J) := by
    subst hb
    rw [← U.form_mul_inv_eq, ← U.form_mul_inv_eq]
    simp [E.self_of_nhds, Matrix.mul_inv_rev]
  let C : Matrix n n ℂ := (cayleyDenom J (y p))⁻¹ * b.val
  have congruence : logDerivU Φ p =
      LinearMap.mulLeftRight ℝ (Cᴴ, C) ∘ₗ skewOfReal ∘ₗ (ε • L).toLinearMap := by
    ext1 v
    calc logDerivU Φ p v
      _ = (Φ p).val.valᴴ * J' * a.val * fderiv ℝ (fun x ↦ (cayleyChart J x).val.val) (y p) (L v) *
          b.val := by simp [derivativeValue]
      _ = ε • b.valᴴ * logDerivU (cayleyChart J) (y p) (L v) * b.val := by
        simp [cancelLeft]
      _ = Cᴴ * skewOfReal (ε • L v) * C := by
        rw [logDerivative]
        simp [C, ε.smul_def]
      _ = _ := by simp
  have scaledDet : |(e.symm ∘ₗ (ε • L).toLinearMap).det| =
      |(ε : ℝ)| ^ (card n * card n) * |(e.symm ∘ₗ L.toLinearMap).det| := by
    simp [LinearMap.comp_smul, e.finrank_eq, Module.finrank_matrix, ε.smul_def]
  have baseDensity : ‖C.det‖ ^ 2 * |(ε : ℝ)| ^ card n =
      (‖J.det‖ * ‖(cayleyDenom J (y p)).det‖ ^ 2)⁻¹ := by
    rw [mul_inv, ← eq_inv_of_mul_eq_one_left gramDet]
    simp [C, mul_pow]
    ring
  have density :
      ‖C.det‖ ^ (2 * card n) * |(ε : ℝ)| ^ (card n * card n) = cayleyDensity J (y p) := by
    rw [pow_mul, pow_mul, ← mul_pow, baseDensity, inv_pow]
  refine ⟨derivative.differentiableAt, ?_⟩
  rw [congruence, abs_det_skew_congruence, scaledDet, ← density]
  ring

/-- For a hermitian involution J and Y the skew-hermitian matrix with coordinates y, if
det(1−½J⁻¹Y) ≠ 0 then Cayley's chart is differentiable at y, and the form Jg⁻¹dg in real
coordinates has absolute determinant (|det J|·|det(1−½J⁻¹Y)|²)^(−n) there. -/
lemma abs_det_logDerivU_cayleyChart (h : (cayleyDenom J y).det ≠ 0) : DifferentiableAtU
  (cayleyChart J) y ∧ |(skewCoords ∘ₗ logDerivU (cayleyChart J) y).det| = cayleyDensity J
  y := by simpa using cayleyChart_jacobian 1 1 1 (by simp) (.refl ..) (hasFDerivAt_id y) h

private lemma Haar.lintegral_chart_le_of_rotation [FiniteDimensional ℝ V] [MeasureSpace V]
    [BorelSpace V] [(@volume V _).IsAddHaarMeasure] (he : MeasurePreserving e) {A} {Φ : V → U J}
    (hA : MeasurableSet A) (hi : A.InjOn Φ) {w : V → ℝ}
    (hΦ : ∀ p ∈ A, DifferentiableAtU Φ p ∧ |(e.symm ∘ₗ
      skewCoords ∘ₗ logDerivU Φ p).det| = w p) (t : ℝ)
    (h : ∀ᵐ x ∂((volume.restrict A).map (fun p ↦ (Φ p).val.val)),
      IsUnit ((circleScalar t : U J).val.val * x + 1))
    (f : U J → ENNReal) :
    ∫⁻ p in A, .ofReal (w p / volU (card n)) * f (circleScalar t * Φ p) ≤
      lintegral volume f := by
  have continuous : ContinuousOn (fun p ↦ (Φ p).val.val) A :=
    fun p hp ↦ (hΦ p hp).1.continuousAt.continuousWithinAt
  have ⟨O, o, m, h⟩ :=
    ((ae_restrict_mem hA).and (ae_of_ae_map (continuous.aemeasurable hA) h)).exists_measurable_mem
  let c : U J := circleScalar t
  let Ψ (p : V) : Matrix n n ℝ := cayleyChartInv (c * Φ p)
  have chart (p : V) (hp : p ∈ O) :
      (cayleyDenom J (Ψ p)).det ≠ 0 ∧ cayleyChart J (Ψ p) = c * Φ p :=
    cayleyChart_cayleyChartInv _ (h p hp).2
  have differentiable (p : V) (hp : p ∈ O) : DifferentiableAt ℝ Ψ p := by
    have := (hΦ p (h p hp).1).1
    refine skewCoords.toContinuousLinearMap.differentiableAt.comp p ?_
    simp only [Subgroup.coe_mul, Units.val_mul, nonsing_inv_eq_ringInverse]
    fun_prop (disch := aesop)
  have jacobian (p : V) (hp : p ∈ O) :
      w p = |(e.symm ∘ₗ (fderiv ℝ Ψ p).toLinearMap).det| * cayleyDensity J (Ψ p) := by
    have nearby : ∀ᶠ q in nhds p, (Φ q).val.val = ((c.val)⁻¹ * (cayleyChart J (Ψ q)).val *
        1).val := by
      filter_upwards [(((hΦ p (h p hp).1).1.const_mul _).add_const _).continuousAt
        (Units.nhds (h p hp).2.unit)] with q (hq : IsUnit _)
      simp [Ψ, cayleyChart_cayleyChartInv (c * Φ q) hq]
    rw [← (hΦ p (h p hp).1).2]
    exact (cayleyChart_jacobian c.val⁻¹ 1 1 (by simp) e (differentiable p hp).hasFDerivAt
      (chart p hp).1 nearby).2
  let F (y : Matrix n n ℝ) : ENNReal :=
    ENNReal.ofReal (cayleyDensity J y / volU (card n)) * f (cayleyChart J y)
  let e' : Matrix n n ℝ ≃L[ℝ] V := e.symm.toContinuousLinearEquiv
  have injective : InjOn (e' ∘ Ψ) O := fun p hp q hq eq ↦ by
    apply hi (h p hp).1 (h q hq).1
    apply mul_left_cancel (a := c)
    rw [← (chart p hp).2, ← (chart q hq).2, e'.injective eq]
  calc
    _ ≤ ∫⁻ p in O, .ofReal (w p / volU (card n)) * f (c * Φ p) :=
      lintegral_mono_set' (ae_imp_of_ae_restrict o)
    _ = ∫⁻ p in O, .ofReal |(e'.toContinuousLinearMap ∘L fderiv ℝ Ψ p).det| * F (e (e' (Ψ p))) :=
      setLIntegral_congr_fun m fun p hp ↦ by
        simp [F, e', jacobian p hp, chart p hp, mul_div_assoc, mul_assoc, ContinuousLinearMap.det,
          ContinuousLinearMap.toLinearMap_comp]
    _ = ∫⁻ v in (e' ∘ Ψ) '' O, F (e v) :=
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul _ m (fun p hp ↦
        (e'.hasFDerivAt.comp p (differentiable p hp).hasFDerivAt).hasFDerivWithinAt)
        injective (F ∘ e)).symm
    _ ≤ ∫⁻ v in e ⁻¹' {y | (cayleyDenom J y).det ≠ 0}, F (e v) :=
      lintegral_mono_set <| image_subset_iff.2 fun p hp ↦ by simpa [e'] using (chart p hp).1
    _ = lintegral volume f := by
      rw [he.setLIntegral_comp_preimage_emb (he.measurable.measurableEmbedding e.injective),
        lintegral_eq_cayleyChart]

private lemma rotationAlmostEverywhere (x : Matrix n n ℂ) : ∀ᵐ t : ℝ,
    IsUnit ((circleScalar t : U J).val.val * x + 1) := by
  have countable : (circleMap 0 1 ⁻¹' (spectrum ℂ (-x))⁻¹).Countable :=
    (-x).finite_spectrum.inv.countable.preimage_circleMap 0 one_ne_zero
  filter_upwards [countable.ae_notMem volume] with t outside
  have resolvent : IsUnit (algebraMap ℂ (Matrix n n ℂ) (circleMap 0 1 t)⁻¹ - -x) :=
    of_not_not outside
  simpa [Algebra.smul_def, circleScalar, circleMap, add_comm, ← map_mul, Matrix.mul_add] using
    (circleScalar t : U J).val.isUnit.mul resolvent

private lemma ae_isUnit_rotated_matrix (ν : Measure (Matrix n n ℂ)) [SFinite ν] :
    ∀ᵐ t : ℝ, ∀ᵐ x ∂ν, IsUnit ((circleScalar t : U J).val.val * x + 1) := by
  let predicate (x : Matrix n n ℂ) (t : ℝ) := IsUnit ((circleScalar t : U J).val.val * x + 1)
  have rotationContinuous : Continuous (fun t : ℝ ↦ (circleScalar t : U J).val.val) := by
    change Continuous (fun t : ℝ ↦ ((t : ℂ) * Complex.I).exp • (1 : Matrix n n ℂ))
    exact ((Complex.continuous_ofReal.mul continuous_const).cexp).smul continuous_const
  have shifted : Continuous (fun z : Matrix n n ℂ × ℝ ↦ (circleScalar z.2 : U J).val.val * z.1 +
      1) :=
    ((rotationContinuous.comp continuous_snd).mul continuous_fst).add continuous_const
  have measurable : MeasurableSet {z : Matrix n n ℂ × ℝ | predicate z.1 z.2} := by
    simp only [predicate, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (isOpen_ne_fun shifted.matrix_det continuous_const).measurableSet
  have pointwise : ∀ᵐ x ∂ν, ∀ᵐ t : ℝ, predicate x t :=
    Filter.Eventually.of_forall (rotationAlmostEverywhere (J := J))
  exact (ae_ae_comm (μ := ν) (ν := volume) measurable).1 pointwise

/-- Let J be a hermitian involution, Φ: V → U(J) injective and differentiable on a measurable A,
with Jacobian w for Jg⁻¹dg in measure preserving coordinates e. For almost every real t and
all f ≥ 0, ∫_A (w(p)/vol U(n)) f(e^{it}Φ(p)) dp ≤ ∫ f d`haarU`. -/
lemma Haar.lintegral_chart_rotate_le [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [(@volume V _).IsAddHaarMeasure] (he : MeasurePreserving e) {A} {Φ : V → U J} (hA :
  MeasurableSet A) (hi : A.InjOn Φ) {w : V → ℝ} (hΦ : ∀ p ∈ A, DifferentiableAtU Φ p ∧ |(e.symm ∘ₗ
  skewCoords ∘ₗ logDerivU Φ p).det| = w p) : ∀ᵐ t, ∀ f, ∫⁻ p in A, .ofReal (w p / volU (card n)) * f
  (circleScalar t * Φ p) ≤ lintegral volume f := by
  let ν : Measure (Matrix n n ℂ) := (volume.restrict A).map (fun p ↦ (Φ p).val.val)
  have invertible : ∀ᵐ t : ℝ, ∀ᵐ x ∂ν, IsUnit ((circleScalar t : U J).val.val * x + 1) :=
    ae_isUnit_rotated_matrix (J := J) ν
  filter_upwards [invertible] with t h
  exact Haar.lintegral_chart_le_of_rotation e he hA hi hΦ t h

include hb hφ

lemma lintegral_comp_le_haarU f : lintegral volume f ≥ ∫⁻ g, f (φ g) := by
  have ⟨t, h, k⟩ := ((lintegral_chart_rotate_le (.refl ..) (.id _) (by measurability)
    (φ.injective.comp_injOn cayleyChart_injOn) (cayleyChart_jacobian a b ε hb _ <|
    hasFDerivAt_id ·)).and ((quasiMeasurePreserving_neg _).ae (lintegral_chart_rotate_le 1 (.id _)
    (by measurability) cayleyChart_injOn (@abs_det_logDerivU_cayleyChart _ _ J' _)))).exists
  have cancel (g : U J') : circleScalar (-t) * (circleScalar t * g) = g :=
    Subtype.ext <| Units.ext <| by simp [circleScalar, Complex.exp_neg]
  calc ∫⁻ g, f (φ g)
      = ∫⁻ y in {y | (cayleyDenom J y).det ≠ 0}, .ofReal (cayleyDensity J y / volU (card n)) *
          f (circleScalar (-t) * (circleScalar t * φ (cayleyChart J y))) := by
        simp only [lintegral_eq_cayleyChart, cancel]
    _ ≤ ∫⁻ g, f (circleScalar (-t) * g) := by
      simpa using h (fun g ↦ f (circleScalar (-t) * g))
    _ = ∫⁻ y in {y | (cayleyDenom J' y).det ≠ 0}, .ofReal (cayleyDensity J' y / volU (card n)) *
          f (circleScalar (-t) * cayleyChart J' y) := lintegral_eq_cayleyChart _
    _ ≤ lintegral volume f := k f

/-- Let J, J' be hermitian involutions, a, b invertible, ε real nonzero, bᴴ(εJ)b = J'. A bijection
φ: U(J) → U(J') given by g ↦ agb carries the measure `haarU` of U(J) to that of U(J'). -/
lemma measurePreserving_haarU : MeasurePreserving φ := have c := .subtype_mk (by measurability)
  ⟨c, ext_of_lintegral _ fun f h ↦
    lintegral_map h c ▸ (lintegral_comp_le_haarU a b ε φ hb hφ f).antisymm (by
                  simpa using lintegral_comp_le_haarU a⁻¹ b⁻¹ ε⁻¹ φ.symm
                    (gram_inv_of_gram_eq (by aesop)) (by simp_all [↓reindex_equiv φ]) (f ∘ φ))⟩

end

instance : (@volume (U J) _).IsHaarMeasure := by
  have : SigmaFinite (haarU J) := by apply_rules [(measurePreserving_subtypeVal
    _).sigmaFinite, measurableEmbedding_cayleyChart.sigmaFinite_map]
  have := exists_subset_measure_lt_top .univ (by
    rw [← lintegral_one, @lintegral_eq_cayleyChart _ _ J, setLIntegral_pos_iff, inter_eq_right.2]
    · exact continuous_cayleyDenom.matrix_det.isOpen_support.measure_pos _
        ⟨0, by simp [Function.mem_support, cayleyDenom]⟩
    all_goals measurability)
  have : (haarU J).IsMulLeftInvariant := ⟨fun g ↦
    (measurePreserving_haarU g.val 1 1 (.mulLeft g) (by simp) (by simp)).map_eq⟩
  rw [haarMeasure_unique volume Classical.ofNonempty] at *; apply IsHaarMeasure.smul <;> aesop

end

end

end GRH
