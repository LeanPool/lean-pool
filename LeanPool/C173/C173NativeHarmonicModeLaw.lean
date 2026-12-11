/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173UniformModePairLimit
public import LeanPool.C173.C173HarmonicGridCrossCovariance
public import LeanPool.C173.C173HarmonicGaussianLimit

/-! # Exact continuum Gaussian laws of the native physical harmonic modes -/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace Topology

namespace C173

noncomputable section

variable {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable [Fintype J] [DecidableEq J] {P : Measure Ω}

/-- The physical stationary covariance between a finite collection of
eigenmode evaluations, retaining repeated labels. -/
def harmonicModeCovariance (T : ℝ) (v : J → ι → ℝ) (rate t : J → ℝ) :
    Matrix J J ℝ :=
  fun p q ↦ (T / rate q) * (v p ⬝ᵥ v q) * Real.exp (-rate q * |t q - t p|)

omit [DecidableEq ι] in
/-- The exact native harmonic Gaussian law of any finite collection of
eigenmode evaluations, and positive semidefiniteness of its covariance. -/
theorem native_harmonic_mode_law_and_covariance [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (v : J → ι → ℝ) (rate t : J → ℝ)
    (hv : ∀ j, K *ᵥ v j = rate j • v j) (hr : ∀ j, 0 < rate j)
    (ht : ∀ j, t j ∈ Icc 0 (H : ℝ)) :
    (harmonicModeCovariance T v rate t).PosSemidef ∧
    HasLaw (fun w ↦ WithLp.toLp 2 (fun j ↦ Call27.linearMode (v j) (path.state (t j) w)))
      (multivariateGaussian 0 (harmonicModeCovariance T v rate t)) P := by
  classical
  let S := harmonicModeCovariance T v rate t
  let a (j : J) := Real.exp (-rate j * t j) • v j
  let b (m : ℕ) (j : J) := uniformModeCoeff (T := T) hH (v j) (rate j) (ht j) m
  let X (m : ℕ) (w : Ω) (j : J) :=
    a j ⬝ᵥ path.state 0 w + Call28.stepSum path (uniformStopGrid H m) (b m j) w
  let Y (w : Ω) (j : J) := Call27.linearMode (v j) (path.state (t j) w)
  let lift : (J → ℝ) ≃L[ℝ] EuclideanSpace ℝ J :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J ↦ ℝ)).symm
  have hGauss (m : ℕ) : HasGaussianLaw (X m) P :=
    harmonic_grid_rows_hasGaussianLaw K hK hT path hind (uniformStopGrid H m) a (b m)
  have hGaussLift (m : ℕ) : HasGaussianLaw (fun w ↦ WithLp.toLp 2 (X m w)) P :=
    (hGauss m).map_equiv_fun lift
  have hLeft (j i : _) : (∑ l, v j l * K l i) = rate j * v j i := by
    have he := congrFun (hv j) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at he
    rw [← he]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hK.isHermitian.isSymm.apply l i, mul_comm]
  have hAE : ∀ᵐ w ∂P, Tendsto (fun m ↦ WithLp.toLp 2 (X m w)) atTop
      (𝓝 (WithLp.toLp 2 (Y w))) := by
    have hc : ∀ᵐ w ∂P, ∀ j, Tendsto (fun m ↦ X m w j) atTop (𝓝 (Y w j)) :=
      ae_all_iff.mpr fun j ↦ by
        have h := ae_native_harmonic_uniform_mode hH path (v j) (rate j) (hLeft j) (ht j)
        have hA (w : Ω) : a j ⬝ᵥ path.state 0 w =
            Real.exp (-rate j * t j) * Call27.linearMode (v j) (path.state 0 w) := by
          rw [show a j = _ • v j from rfl, smul_dotProduct, smul_eq_mul]
          rfl
        simpa only [X, Y, b, hA] using h
    filter_upwards [hc] with w hw
    exact (lift.continuous.tendsto (Y w)).comp (tendsto_pi_nhds.2 hw)
  have hY : AEMeasurable (fun w ↦ WithLp.toLp 2 (Y w)) P := by
    apply (WithLp.measurable_toLp _ _).comp_aemeasurable
    apply AEMeasurable.of_eval
    intro j
    have hlinear : Measurable (Call27.linearMode (v j)) :=
      Finset.univ.measurable_fun_sum fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
    exact hlinear.comp_aemeasurable (path.state_measurable _ (ht j).1).aemeasurable
  have hCov (p q : J) : Tendsto (fun m ↦ cov[fun w ↦ X m w p, fun w ↦ X m w q; P])
      atTop (𝓝 (S p q)) := by
    have h := uniformMode_pair_covariance_tendsto hH hK hT.le
      (hv p) (hv q) (hr q) (ht p) (ht q)
    have he (m : ℕ) : cov[fun w ↦ X m w p, fun w ↦ X m w q; P] =
        T * (v p ⬝ᵥ (K⁻¹ *ᵥ v q)) * (Real.exp (-rate p * t p) * Real.exp (-rate q * t q)) +
        ∑ j, b m p j * b m q j * uniformStopMesh H m := by
      have hm := harmonic_grid_row_covariance K hK hT path hind
        (uniformStopGrid_strictMono hH m).monotone (a p) (a q) (b m p) (b m q)
      change cov[fun w ↦ X m w p, fun w ↦ X m w q; P] = _ at hm
      rw [hm]
      simp only [a, uniformStopGrid_step, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring
    simp_rw [he]
    exact h
  have hInner (u : EuclideanSpace ℝ J) (m : ℕ) (w : Ω) :
      ⟪u, WithLp.toLp 2 (X m w)⟫ = ∑ j, u j * X m w j := by
    simp [PiLp.inner_apply, mul_comm]
  have hMean (m : ℕ) (u : EuclideanSpace ℝ J) :
      (∫ w, ⟪u, WithLp.toLp 2 (X m w)⟫ ∂P) = 0 := by
    simp_rw [hInner]
    rw [integral_finsetSum _ (fun j _ ↦
      (((hGauss m).eval j).memLp_two.const_mul (u j)).integrable (by norm_num))]
    simp_rw [integral_const_mul]
    have hm (j : J) : (∫ w, X m w j ∂P) = 0 :=
      (harmonic_grid_row_moments K hK hT path hind (uniformStopGrid_strictMono hH m).monotone
        (a j) (b m j)).1
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hm j, mul_zero]
  have hVa (u : EuclideanSpace ℝ J) : Tendsto
      (fun m ↦ Var[fun w ↦ ⟪u, WithLp.toLp 2 (X m w)⟫; P]) atTop
      (𝓝 (dotProduct u.ofLp (S.mulVec u.ofLp))) := by
    have h (p q : J) := ((hCov p q).const_mul (u q)).const_mul (u p)
    have hsum := tendsto_finsetSum Finset.univ (fun p _ ↦
      tendsto_finsetSum Finset.univ (fun q _ ↦ h p q))
    have he (m : ℕ) :
        Var[fun w ↦ ⟪u, WithLp.toLp 2 (X m w)⟫; P] =
          ∑ p, ∑ q, u p * (u q * cov[fun w ↦ X m w p, fun w ↦ X m w q; P]) := by
      simp_rw [hInner]
      rw [variance_fun_sum fun j ↦ ((hGauss m).eval j).memLp_two.const_mul (u j)]
      simp_rw [covariance_const_mul_left, covariance_const_mul_right]
      rfl
    simp_rw [he]
    have hlim : dotProduct u.ofLp (S.mulVec u.ofLp) =
        ∑ p, ∑ q, u p * (u q * S p q) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [mul_comm (S p q)]
    rw [hlim]
    exact hsum
  have hS : S.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.isHermitian_iff_isSymm.mpr
      apply Matrix.IsSymm.ext
      intro p q
      by_cases hr' : rate p = rate q
      · simp only [S, harmonicModeCovariance, hr', abs_sub_comm (t p) (t q),
          dotProduct_comm (v p) (v q)]
      · have h0 := harmonic_modes_orthogonal hK.isHermitian.isSymm (hv p) (hv q) hr'
        simp only [S, harmonicModeCovariance, dotProduct_comm (v q) (v p), h0, mul_zero, zero_mul]
    · intro u
      simpa only [star_trivial, WithLp.ofLp_toLp] using
        (ge_of_tendsto' (hVa (WithLp.toLp 2 u)) fun _ ↦ variance_nonneg _ _)
  exact ⟨hS, gaussian_hasLaw_of_ae_of_directionalVariance hS hGaussLift hY hAE hMean hVa⟩

omit [DecidableEq ι] in
/-- The full indexed native eigenmode law, including repeated times. -/
theorem native_harmonic_mode_law [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (v : J → ι → ℝ) (rate t : J → ℝ)
    (hv : ∀ j, K *ᵥ v j = rate j • v j) (hr : ∀ j, 0 < rate j)
    (ht : ∀ j, t j ∈ Icc 0 (H : ℝ)) :
    HasLaw (fun w ↦ WithLp.toLp 2 (fun j ↦ Call27.linearMode (v j) (path.state (t j) w)))
      (multivariateGaussian 0 (harmonicModeCovariance T v rate t)) P := by
  classical
  exact (native_harmonic_mode_law_and_covariance K hK hT path hind hH v rate t hv hr ht).2

omit [DecidableEq ι] [DecidableEq J] [Fintype J] in
/-- The covariance readback of two exact native modal evaluations. -/
theorem native_harmonic_mode_covariance_eval [Finite J] [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (v : J → ι → ℝ) (rate t : J → ℝ)
    (hv : ∀ j, K *ᵥ v j = rate j • v j) (hr : ∀ j, 0 < rate j)
    (ht : ∀ j, t j ∈ Icc 0 (H : ℝ)) (p q : J) :
    cov[fun w ↦ Call27.linearMode (v p) (path.state (t p) w),
        fun w ↦ Call27.linearMode (v q) (path.state (t q) w); P] =
      harmonicModeCovariance T v rate t p q := by
  classical
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨hS, hLaw⟩ := native_harmonic_mode_law_and_covariance K hK hT path hind hH v rate t
    hv hr ht
  rw [← covariance_eval_multivariateGaussian hS (μ := 0) p q, ← hLaw.map_eq,
    covariance_map_fun (by fun_prop) (by fun_prop) hLaw.aemeasurable]

end
end C173
