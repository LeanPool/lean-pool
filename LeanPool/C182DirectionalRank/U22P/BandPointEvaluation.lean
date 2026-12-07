/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.PhysicalPocketSector
public import LeanPool.C182DirectionalRank.U22P.FourierPhaseVolume

/-! A reproducing vector for evaluation in any measurable pocket of finite
cyclic volume. It has squared norm exactly pocket volume; Plancherel plus
this vector bounds any orthonormal family's aperture trace. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory FourierTransform Set U22V
open scoped FourierTransform ComplexConjugate
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
theorem C182PortInternal_U22P_BandPointEvaluation_point_mem {Q : Set X} (hQ : MeasurableSet
    Q) (fin : volume Q < ⊤) (x : X) :
    MemLp (Q.indicator ⇑(bandWave (-(2*Real.pi)) x)) 2 := by
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr fin.ne
  apply (memLp_indicator_iff_restrict hQ.nullMeasurableSet).mpr
  apply MemLp.of_bound (bandWave (-(2*Real.pi)) x).continuous.aestronglyMeasurable 1
  exact .of_forall fun ξ => (Complex.norm_exp_ofReal_mul_I _).le

/-- The pocket-supported Fourier vector representing point evaluation at `x`. -/
def evaluationVec (Q : Set X) (hQ : MeasurableSet Q) (fin : volume Q < ⊤) (x : X) :=
  (C182PortInternal_U22P_BandPointEvaluation_point_mem hQ fin x).toLp _
theorem evaluationVec_norm {Q : Set X} (hQ : MeasurableSet Q) (fin : volume Q < ⊤) (x : X) :
    ‖evaluationVec Q hQ fin x‖^2 = volume.real Q := by
  rw [evaluationVec,normSq_of_rep _ (C182PortInternal_U22P_BandPointEvaluation_point_mem hQ fin
      x).coeFn_toLp]
  have e : (fun ξ => ‖Q.indicator ⇑(bandWave (-(2*Real.pi)) x) ξ‖^2) = Q.indicator (fun _ =>
      (1:ℝ)) := by
    funext ξ; by_cases hx : ξ∈Q
    · simp only [indicator_of_mem hx]; change ‖Complex.exp (_*Complex.I)‖^2=1
      rw [Complex.norm_exp_ofReal_mul_I,one_pow]
    · simp [hx]
  rw [e,integral_indicator hQ,setIntegral_const]; simp

theorem point_rep {Q : Set X} (hQ : MeasurableSet Q) (fin : volume Q < ⊤)
    (v : Lp ℂ 2 (volume : Measure X)) (h : ∀ᵐ ξ ∂volume, ξ ∉ Q → (𝓕 v : Lp ℂ 2 volume) ξ = 0) :
    ⇑v =ᵐ[volume] (fun x => inner ℂ (evaluationVec Q hQ fin x) (𝓕 v : Lp ℂ 2 volume)) := by
  let f : Lp ℂ 2 (volume : Measure X) := 𝓕 v
  have hi : Q.indicator (⇑f) =ᵐ[volume] (f : X → ℂ) := by
    filter_upwards [h] with ξ hz; by_cases hx : ξ∈Q <;> simp [hx,f,hz]
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr fin.ne
  have l1 : Integrable (f : X → ℂ) := by
    apply Integrable.congr _ hi
    rw [integrable_indicator_iff hQ]
    exact ((Lp.memLp f).restrict Q).integrable (by norm_num)
  have inv := C182Rank.unitary_eq_classical_inverse_ae l1 (Lp.memLp f)
  have hf : (Lp.memLp f).toLp _=f := Lp.ext (Lp.memLp f).coeFn_toLp
  rw [hf,show (𝓕⁻ f : Lp ℂ 2 volume)=v from fourierInv_fourier_eq v] at inv
  apply inv.trans
  filter_upwards with x
  rw [Real.fourierInv_eq',L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(C182PortInternal_U22P_BandPointEvaluation_point_mem hQ fin x).coeFn_toLp,
      h] with ξ hx hz
  change evaluationVec Q hQ fin x ξ = _ at hx
  rw [hx]
  by_cases hξ : ξ∈Q
  · rw [indicator_of_mem hξ,smul_eq_mul]
    change Complex.exp _ * f ξ = f ξ * conj (Complex.exp _)
    rw [←Complex.exp_conj,mul_comm]
    congr 2
    push_cast
    simp only [neg_mul, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg,
      mul_eq_mul_right_iff, Complex.ofReal_eq_zero, Real.pi_ne_zero, or_false, Complex.I_ne_zero]
    left
    rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  · rw [indicator_of_notMem hξ,inner_zero_left,hz hξ,smul_zero]

end U22P
