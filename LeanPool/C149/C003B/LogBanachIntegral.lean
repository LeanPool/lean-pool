/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.LogCompactResolvent
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Banach-space integral and Fréchet derivatives of the logarithm on faithful matrices. -/

@[expose] public section

noncomputable section
open scoped Interval ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Matrix Unitary MeasureTheory
namespace C003B.LogBanachIntegral
open ArithmeticResolvent LogSpectralSlice LogCompactResolvent
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The integration parameter on the closed unit interval. -/
abbrev UnitInterval := Set.Icc (0 : ℝ) 1
attribute [local instance] Measure.Subtype.measureSpace

instance : IsFiniteMeasure (volume : Measure UnitInterval) := by
  constructor
  change (Measure.comap Subtype.val (volume : Measure ℝ)) Set.univ < ⊤
  rw [(MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply]
  have hs : Subtype.val '' (Set.univ : Set UnitInterval) = Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [UnitInterval]
  rw [hs]
  exact isCompact_Icc.measure_lt_top

lemma integrable_continuousMap (f : C(UnitInterval, Matrix n n ℂ)) : Integrable f := by
  borelize (Matrix n n ℂ)
  exact (BoundedContinuousFunction.mkOfCompact f).integrable volume

/-- Integration over the compact parameter interval as a genuine bounded real-linear map. -/
def averageCLM : C(UnitInterval, Matrix n n ℂ) →L[ℝ] Matrix n n ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t, f t
      map_add' := fun f g => integral_add (integrable_continuousMap f) (integrable_continuousMap g)
      map_smul' := fun r f => integral_smul r f }
    ((volume : Measure UnitInterval).real Set.univ)
    (fun f => by
      exact (norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall f.norm_coe_le_norm)).trans_eq (by simp [mul_comm]))

/-- Constant embedding of matrices into the interval Banach algebra. -/
def constCLM : Matrix n n ℂ →L[ℝ] C(UnitInterval, Matrix n n ℂ) :=
  ContinuousLinearMap.const ℝ UnitInterval

/-- The matrix-valued path of scalar multiples of the identity. -/
def timeMatrix : C(UnitInterval, Matrix n n ℂ) :=
  ⟨fun t => (t : ℝ) • (1 : Matrix n n ℂ), by fun_prop⟩

/-- Left multiplication by the time-dependent scalar matrix. -/
def timeMultiplyCLM : C(UnitInterval, Matrix n n ℂ) →L[ℝ]
    C(UnitInterval, Matrix n n ℂ) :=
  ContinuousLinearMap.mul ℝ _ timeMatrix

/-- The affine pencil, now simultaneously on the whole compact parameter set. -/
def pencilCM (A : Matrix n n ℂ) : C(UnitInterval, Matrix n n ℂ) :=
  1 + timeMultiplyCLM ((constCLM) (A - 1))

@[simp] lemma pencilCM_apply (A : Matrix n n ℂ) (t : UnitInterval) :
    pencilCM A t = pencil A t := by
  simp [pencilCM, pencil, timeMultiplyCLM, timeMatrix, constCLM]

lemma pencilCM_isUnit (A : Matrix n n ℂ) (hA : A.PosDef) : IsUnit (pencilCM A) := by
  rw [ContinuousMap.isUnit_iff_forall_isUnit]
  intro t
  simpa only [pencilCM_apply] using pencil_isUnit A hA t t.property

/-- The ambient logarithm extension from the compact-interval integral. -/
def compactLog (A : Matrix n n ℂ) : Matrix n n ℂ :=
  averageCLM (constCLM (A - 1) * Ring.inverse (pencilCM A))

/-- The full ambient derivative of the analytic extension. -/
def compactLogDerivative (A : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  averageCLM.comp
    ((ContinuousLinearMap.mulLeftRight ℝ _
      (Ring.inverse (pencilCM A)) (Ring.inverse (pencilCM A))).comp constCLM)

lemma hasFDerivAt_compactLog (A : Matrix n n ℂ) (hA : A.PosDef) :
    HasFDerivAt compactLog (compactLogDerivative A) A := by
  have hp : HasFDerivAt pencilCM (timeMultiplyCLM.comp constCLM) A := by
    exact ((timeMultiplyCLM.hasFDerivAt.comp A
      (constCLM.hasFDerivAt.comp A ((hasFDerivAt_id A).sub_const 1))).const_add 1)
  obtain ⟨u, hu⟩ := pencilCM_isUnit A hA
  have hi0 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi0
  have hi := hi0.comp A hp
  have hd : HasFDerivAt (fun B : Matrix n n ℂ => constCLM (B-1)) constCLM A := by
    convert! constCLM.hasFDerivAt.comp A ((hasFDerivAt_id (𝕜 := ℝ) A).sub_const 1) using 1
  have hh := hd.mul' hi
  have hh' := averageCLM.hasFDerivAt.comp A hh
  convert! hh' using 1
  apply congrArg (averageCLM.comp)
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousMap.ext
  intro t
  simp only [ContinuousLinearMap.comp_apply]
  change (Ring.inverse (pencilCM A) t * X * Ring.inverse (pencilCM A) t) = _
  have hright := Ring.mul_inverse_cancel (pencilCM A) (pencilCM_isUnit A hA)
  have hi' : Ring.inverse (pencilCM A) t =
      1 - (t : ℝ) • ((A - 1) * Ring.inverse (pencilCM A) t) := by
    have ht := congrArg (fun f : C(UnitInterval, Matrix n n ℂ) => f t) hright
    simp only [mul_apply, one_apply, pencilCM_apply, pencil] at ht
    rw [add_mul, one_mul, smul_mul_assoc] at ht
    exact eq_sub_iff_add_eq.mpr ht
  rw [← Ring.inverse_unit u, hu]
  change Ring.inverse (pencilCM A) t * X * Ring.inverse (pencilCM A) t =
    (A - 1) * (-(Ring.inverse (pencilCM A) t *
      (((t : ℝ) • (1 : Matrix n n ℂ)) * X) * Ring.inverse (pencilCM A) t)) +
      X * Ring.inverse (pencilCM A) t
  calc
    Ring.inverse (pencilCM A) t * X * Ring.inverse (pencilCM A) t =
        (1 - (t : ℝ) • ((A - 1) * Ring.inverse (pencilCM A) t)) * X *
          Ring.inverse (pencilCM A) t := by rw [← hi']
    _ = _ := by
      simp only [sub_mul, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_neg]
      abel

lemma inverse_pencilCM_apply (A : Matrix n n ℂ) (hA : A.PosDef) (t : UnitInterval) :
    Ring.inverse (pencilCM A) t = Ring.inverse (pencil A t) := by
  let ev : C(UnitInterval, Matrix n n ℂ) →* Matrix n n ℂ :=
    (Pi.evalMonoidHom (fun _ : UnitInterval => Matrix n n ℂ) t).comp
      (FunLike.coeMonoidHom C(UnitInterval, Matrix n n ℂ) UnitInterval
        (fun _ => Matrix n n ℂ))
  have h := (pencilCM_isUnit A hA).map_ringInverse ev
  simpa only [ev, MonoidHom.comp_apply, Pi.evalMonoidHom_apply,
    FunLike.coeMonoidHom_apply, pencilCM_apply] using h

lemma compactLog_eq_matrixLog (A : Matrix n n ℂ) (hA : A.PosDef) :
    compactLog A = matrixLog A := by
  change (∫ t : UnitInterval,
      ((constCLM (A - 1) * Ring.inverse (pencilCM A) : C(UnitInterval, Matrix n n ℂ)) t)) =
    matrixLog A
  calc
    _ = ∫ t : UnitInterval, logIntegrand A (t : ℝ) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
        simp [logIntegrand, inverse_pencilCM_apply A hA t, constCLM])
    _ = ∫ t in Set.Icc (0 : ℝ) 1, logIntegrand A t :=
      integral_subtype measurableSet_Icc (logIntegrand A)
    _ = ∫ t in (0 : ℝ)..1, logIntegrand A t := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    _ = matrixLog A := (matrixLog_eq_integral_logIntegrand A hA).symm

lemma compactLogDerivative_apply (A : Matrix n n ℂ) (hA : A.PosDef) (X : Matrix n n ℂ) :
    compactLogDerivative A X = faithfulDividedLog A hA X := by
  change (∫ t : UnitInterval,
      (Ring.inverse (pencilCM A) * constCLM X * Ring.inverse (pencilCM A)) t) = _
  calc
    _ = ∫ t : UnitInterval, sandwichCLM A (t : ℝ) X := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
        simp [sandwichCLM, inverse_pencilCM_apply A hA t, constCLM])
    _ = ∫ t in Set.Icc (0 : ℝ) 1, sandwichCLM A t X :=
      integral_subtype measurableSet_Icc (fun t => sandwichCLM A t X)
    _ = ∫ t in (0 : ℝ)..1, sandwichCLM A t X := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    _ = faithfulDividedLog A hA X := integral_sandwichCLM A hA X

/-- A true within derivative on the faithful cone, obtained from the ambient
analytic extension and its pointwise CFC identification. -/
theorem hasFDerivWithinAt_matrixLog_posDef (A : Matrix n n ℂ) (hA : A.PosDef) :
    HasFDerivWithinAt matrixLog (compactLogDerivative A) {B | B.PosDef} A := by
  apply (hasFDerivAt_compactLog A hA).hasFDerivWithinAt.congr
  · intro B hB
    exact (compactLog_eq_matrixLog B hB).symm
  · exact (compactLog_eq_matrixLog A hA).symm

/-- The real Hermitian tangent space. -/
abbrev HermitianSpace := selfAdjoint.submodule ℝ (Matrix n n ℂ)

omit [Fintype n] [DecidableEq n] in
lemma posDef_eventually_hermitian [Finite n]
    (A : HermitianSpace (n := n)) (hA : (A : Matrix n n ℂ).PosDef) :
    ∀ᶠ B : HermitianSpace (n := n) in 𝓝 A, (B : Matrix n n ℂ).PosDef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  rcases isEmpty_or_nonempty n with hempty | hnonempty
  · exact Filter.Eventually.of_forall (fun B => by
      have heq : (B : Matrix n n ℂ) = (A : Matrix n n ℂ) := Subsingleton.elim _ _
      rwa [heq])
  · obtain ⟨r, hr, hrA⟩ := (CFC.exists_pos_algebraMap_le_iff
      (A : Matrix n n ℂ) A.property).mpr (fun x hx => hA.isStrictlyPositive.spectrum_pos hx)
    have hn : ∀ᶠ B : HermitianSpace (n := n) in 𝓝 A,
        ‖(B : Matrix n n ℂ) - (A : Matrix n n ℂ)‖ < r := by
      exact (by fun_prop : Continuous (fun B : HermitianSpace (n := n) =>
        ‖(B : Matrix n n ℂ) - (A : Matrix n n ℂ)‖)).continuousAt.eventually
          (Iio_mem_nhds (by simpa using hr))
    filter_upwards [hn] with B hB
    have hsa : IsSelfAdjoint ((B : Matrix n n ℂ) - (A : Matrix n n ℂ)) :=
      B.property.sub A.property
    have hbound := hsa.neg_algebraMap_norm_le_self
    have hlow : algebraMap ℝ (Matrix n n ℂ)
        (r - ‖(B : Matrix n n ℂ) - (A : Matrix n n ℂ)‖) ≤ (B : Matrix n n ℂ) := by
      rw [map_sub]
      convert (add_le_add hrA hbound) using 1 <;> abel
    exact ((isStrictlyPositive_algebraMap (sub_pos.mpr hB)).of_le hlow).posDef

/-- Genuine real Fréchet derivative of the actual CFC logarithm on the entire
Hermitian space at a faithful point. Arbitrary Hermitian directions are admitted;
no commutation hypothesis occurs. -/
theorem hasFDerivAt_matrixLog_hermitian
    (A : HermitianSpace (n := n)) (hA : (A : Matrix n n ℂ).PosDef) :
    HasFDerivAt (fun B : HermitianSpace (n := n) => matrixLog (B : Matrix n n ℂ))
      ((compactLogDerivative (A : Matrix n n ℂ)).comp
        (HermitianSpace (n := n)).subtypeL) A := by
  have h := (hasFDerivAt_compactLog (A : Matrix n n ℂ) hA).comp A
    (HermitianSpace (n := n)).subtypeL.hasFDerivAt
  apply h.congr_of_eventuallyEq
  filter_upwards [posDef_eventually_hermitian A hA] with B hB
  exact (compactLog_eq_matrixLog (B : Matrix n n ℂ) hB).symm

/-- Value of the verified real Hermitian differential as the exact earlier
inverse-arithmetic Bochner integral. -/
theorem hermitian_derivative_eq_arithmeticIntegral
    (A : HermitianSpace (n := n)) (hA : (A : Matrix n n ℂ).PosDef)
    (X : HermitianSpace (n := n)) :
    ((compactLogDerivative (A : Matrix n n ℂ)).comp
      (HermitianSpace (n := n)).subtypeL) X =
      ∫ t in (0 : ℝ)..1, faithfulResolvent (A : Matrix n n ℂ) hA t (X : Matrix n n ℂ) := by
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    compactLogDerivative_apply _ hA, integral_faithfulResolvent]

/-- The actual `fderiv`, evaluated at an arbitrary Hermitian tangent, is the
faithful divided-log map constructed independently from inverse arithmetic means. -/
theorem fderiv_matrixLog_hermitian_apply
    (A : HermitianSpace (n := n)) (hA : (A : Matrix n n ℂ).PosDef)
    (X : HermitianSpace (n := n)) :
    fderiv ℝ (fun B : HermitianSpace (n := n) => matrixLog (B : Matrix n n ℂ)) A X =
      faithfulDividedLog (A : Matrix n n ℂ) hA (X : Matrix n n ℂ) := by
  rw [(hasFDerivAt_matrixLog_hermitian A hA).fderiv]
  exact compactLogDerivative_apply (A : Matrix n n ℂ) hA (X : Matrix n n ℂ)

/-- The actual Hermitian `fderiv` equals the inverse-arithmetic Bochner integral. -/
theorem fderiv_matrixLog_hermitian_eq_arithmeticIntegral
    (A : HermitianSpace (n := n)) (hA : (A : Matrix n n ℂ).PosDef)
    (X : HermitianSpace (n := n)) :
    fderiv ℝ (fun B : HermitianSpace (n := n) => matrixLog (B : Matrix n n ℂ)) A X =
      ∫ t in (0 : ℝ)..1, faithfulResolvent (A : Matrix n n ℂ) hA t (X : Matrix n n ℂ) := by
  rw [fderiv_matrixLog_hermitian_apply A hA X, integral_faithfulResolvent]


end C003B.LogBanachIntegral
