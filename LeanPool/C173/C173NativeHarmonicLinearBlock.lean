/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeHarmonicModeLaw
public import Mathlib.Analysis.Matrix.PosDef

/-! # Spatial linear forms of the actual Gaussian path -/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace

namespace C173

noncomputable section

variable {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable [Fintype J] {P : Measure Ω}

omit [DecidableEq ι] in
private theorem physical_linearMode_inner (v x : ι → ℝ) :
    ⟪(WithLp.toLp 2 v : EuclideanSpace ℝ ι), (WithLp.toLp 2 x : EuclideanSpace ℝ ι)⟫ =
      Call27.linearMode v x := by
  simp [Call27.linearMode, PiLp.inner_apply, mul_comm]

omit [DecidableEq ι] in
private theorem physical_linearMode_basis (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (v x : ι → ℝ) :
    Call27.linearMode v x =
      ∑ i, B.repr (WithLp.toLp 2 v) i * Call27.linearMode (WithLp.ofLp (B i)) x := by
  have h := congrArg (fun y : EuclideanSpace ℝ ι ↦
    ⟪y, (WithLp.toLp 2 x : EuclideanSpace ℝ ι)⟫) (B.sum_repr (WithLp.toLp 2 v))
  simp only [sum_inner, real_inner_smul_left, physical_linearMode_inner] at h
  refine h.symm.trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← physical_linearMode_inner, WithLp.toLp_ofLp]

omit [DecidableEq ι] [Fintype J] in
/-- All actual spatial forms at any finite collection of times are jointly
Gaussian. The forms may select native sites, their stiffness transforms,
the unweighted observation, or the dark residual. Repeats are allowed. -/
theorem native_harmonic_linear_block [Finite J] [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (v : J → ι → ℝ) (t : J → ℝ)
    (ht : ∀ j, t j ∈ Icc 0 (H : ℝ)) :
    HasGaussianLaw (fun w j ↦ Call27.linearMode (v j) (path.state (t j) w)) P := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let B := hK.isHermitian.eigenvectorBasis
  let rate := hK.isHermitian.eigenvalues
  let modes (ji : J × ι) := WithLp.ofLp (B ji.2)
  let X (w : Ω) (ji : J × ι) := Call27.linearMode (modes ji) (path.state (t ji.1) w)
  have hG : HasGaussianLaw X P := by
    have hLaw := native_harmonic_mode_law K hK hT path hind hH modes (fun j ↦ rate j.2)
      (fun j ↦ t j.1) (fun j ↦ hK.isHermitian.mulVec_eigenvectorBasis j.2)
      (fun j ↦ hK.eigenvalues_pos j.2) (fun j ↦ ht j.1)
    exact hLaw.hasGaussianLaw.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J × ι ↦ ℝ))
  let L : (J × ι → ℝ) →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun j ↦
    ∑ i, B.repr (WithLp.toLp 2 (v j)) i • ContinuousLinearMap.proj (j,i)
  refine (hG.map_fun L).congr (Eventually.of_forall fun w ↦ ?_)
  ext j
  simp only [L, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    smul_eq_mul, ContinuousLinearMap.proj_apply, X, modes]
  exact (physical_linearMode_basis B (v j) (path.state (t j) w)).symm

omit [DecidableEq ι] in
/-- Cross covariance between a native eigenmode and any spatial linear form.
The rate in the covariance belongs to the eigenmode at the first time. -/
theorem native_harmonic_eigen_linear_covariance [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (v a : ι → ℝ) {rate s t : ℝ} (hr : 0 < rate)
    (hv : K *ᵥ v = rate • v) (hs : s ∈ Icc 0 (H : ℝ)) (ht : t ∈ Icc 0 (H : ℝ)) :
    cov[fun w ↦ Call27.linearMode v (path.state s w),
        fun w ↦ Call27.linearMode a (path.state t w); P] =
      (T / rate) * Real.exp (-rate * |t - s|) * (v ⬝ᵥ a) := by
  classical
  let B := hK.isHermitian.eigenvectorBasis
  let r := hK.isHermitian.eigenvalues
  let z (i : ι) := WithLp.ofLp (B i)
  let m : Unit ⊕ ι → ι → ℝ := Sum.elim (fun _ ↦ v) z
  let rates : Unit ⊕ ι → ℝ := Sum.elim (fun _ ↦ rate) r
  let ts : Unit ⊕ ι → ℝ := Sum.elim (fun _ ↦ s) (fun _ ↦ t)
  have hM (j : Unit ⊕ ι) : K *ᵥ m j = rates j • m j := by
    cases j with
    | inl j => exact hv
    | inr j => exact hK.isHermitian.mulVec_eigenvectorBasis j
  have hR (j : Unit ⊕ ι) : 0 < rates j := by
    cases j with
    | inl j => exact hr
    | inr j => exact hK.eigenvalues_pos j
  have hD (j : Unit ⊕ ι) : ts j ∈ Icc 0 (H : ℝ) := by
    cases j with
    | inl j => exact hs
    | inr j => exact ht
  let X := fun w ↦ Call27.linearMode v (path.state s w)
  let Z := fun i w ↦ Call27.linearMode (z i) (path.state t w)
  let u := fun i ↦ B.repr (WithLp.toLp 2 a) i
  let q := (T / rate) * Real.exp (-rate * |t - s|)
  have hG := native_harmonic_linear_block K hK hT path hind hH m ts hD
  have hLpX : MemLp X 2 P := (hG.eval (Sum.inl ())).memLp_two
  have hLpZ (i : ι) : MemLp (Z i) 2 P := (hG.eval (Sum.inr i)).memLp_two
  have hCov (i : ι) : cov[X, Z i; P] = q * (v ⬝ᵥ z i) := by
    have hi := native_harmonic_mode_covariance_eval K hK hT path hind hH m rates ts hM hR hD
      (Sum.inl ()) (Sum.inr i)
    change cov[X, Z i; P] = (T / r i) * (v ⬝ᵥ z i) * Real.exp (-r i * |t - s|) at hi
    rw [hi]
    by_cases he : rate = r i
    · simp only [q, he]
      ring
    · rw [harmonic_modes_orthogonal hK.isHermitian.isSymm hv
        (hK.isHermitian.mulVec_eigenvectorBasis i) he]
      simp
  have hY : (fun w ↦ Call27.linearMode a (path.state t w)) =
      (fun w ↦ ∑ i, u i * Z i w) := funext fun w ↦ physical_linearMode_basis B a (path.state t w)
  have hdot : (∑ i, u i * (v ⬝ᵥ z i)) = v ⬝ᵥ a := by
    have h := (physical_linearMode_basis B a v).symm
    change (∑ i, u i * (z i ⬝ᵥ v)) = a ⬝ᵥ v at h
    simpa only [dotProduct_comm (z _) v, dotProduct_comm a v] using h
  change cov[X, fun w ↦ Call27.linearMode a (path.state t w); P] = q * (v ⬝ᵥ a)
  rw [hY, covariance_fun_sum_right (fun i ↦ (hLpZ i).const_mul (u i)) hLpX]
  simp_rw [covariance_const_mul_right, hCov, mul_left_comm (u _), ← Finset.mul_sum, hdot]

end
end C173
