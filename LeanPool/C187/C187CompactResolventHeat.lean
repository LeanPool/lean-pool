/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-! The bounded heat multipliers of a compact shifted resolvent on a real Hilbert space. -/

@[expose] public section

noncomputable section

open Filter Module.End
open scoped ENNReal InnerProductSpace NNReal Topology lp

namespace C187.PassB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The full real eigenspace family, including the zero eigenspace. -/
abbrev resolventEigenspace (R : H →L[ℝ] H) (r : ℝ) : Submodule ℝ H :=
  eigenspace (R : H →ₗ[ℝ] H) r

/-- The compact spectral theorem gives an actual Hilbert sum of the closed eigenspaces. -/
theorem compactResolvent_isHilbertSum (R : H →L[ℝ] H)
    (hcompact : IsCompactOperator R) (hsymm : R.IsSymmetric) :
    IsHilbertSum ℝ (fun r : ℝ ↦ resolventEigenspace R r)
      (fun r ↦ (resolventEigenspace R r).subtypeₗᵢ) := by
  let (r : ℝ) : CompleteSpace (resolventEigenspace R r) :=
    (ContinuousLinearMap.isClosed_eigenspace R r).completeSpace_coe
  refine IsHilbertSum.mkInternal (fun r ↦ resolventEigenspace R r)
      hsymm.orthogonalFamily_eigenspaces ?_
  exact (Submodule.topologicalClosure_eq_top_iff.mpr
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcompact hsymm)).ge

section Diagonal

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, NormedSpace ℝ (G i)]

/-- The diagonal linear map on the square-summable Hilbert sum. -/
def diagonalLinear (a : ι → ℝ) (C : ℝ) (ha : ∀ i, ‖a i‖ ≤ C) :
    lp G 2 →ₗ[ℝ] lp G 2 where
  toFun x := ⟨fun i ↦ a i • x i, by
    refine ((lp.memℓp x).norm.const_smul C).mono ?_
    intro i
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _))⟩
  map_add' x y := by
    apply lp.ext
    funext i
    change a i • (x i + y i) = a i • x i + a i • y i
    exact smul_add _ _ _
  map_smul' c x := by
    apply lp.ext
    funext i
    change a i • (c • x i) = c • (a i • x i)
    exact smul_comm _ _ _

/-- The continuous diagonal map associated with a bounded family of multipliers. -/
def boundedDiagonal (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) :
    lp G 2 →L[ℝ] lp G 2 :=
  (diagonalLinear a C ha).mkContinuous C (fun x ↦ by
    have h : ‖diagonalLinear a C ha x‖ ≤ ‖C • x‖ := by
      refine lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) ?_
      intro i
      change ‖a i • x i‖ ≤ ‖C • x i‖
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
      simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (ha i) (norm_nonneg (x i))
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using h)

@[simp]
private theorem boundedDiagonal_apply (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (x : lp G 2) (i : ι) :
    boundedDiagonal a C hC ha x i = a i • x i := rfl

private theorem boundedDiagonal_single [DecidableEq ι] (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (i : ι) (x : G i) :
    boundedDiagonal a C hC ha (lp.single 2 i x) = lp.single 2 i (a i • x) := by
  apply lp.ext
  funext j
  simp only [boundedDiagonal_apply]
  by_cases h : j = i
  · subst j
    simp
  · simp [lp.single_apply, h]

end Diagonal

/-- A positive resolvent eigenvalue r represents the energy r⁻¹ − shift.
The ambient zero eigenspace is assigned zero weight at all times. -/
def resolventHeatWeight (shift t r : ℝ) : ℝ :=
  if 0 < r then Real.exp (-(t * (r⁻¹ - shift))) else 0

theorem norm_resolventHeatWeight_le (shift : ℝ) (t : ℝ≥0) (r : ℝ) :
    ‖resolventHeatWeight shift t r‖ ≤ Real.exp (t * shift) := by
  rw [resolventHeatWeight]
  split_ifs with hr
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg t.coe_nonneg (inv_nonneg.mpr hr.le)])
  · simpa only [norm_zero] using (Real.exp_pos ((t : ℝ) * shift)).le

private theorem resolventHeatWeight_add (shift : ℝ) (t u : ℝ≥0) (r : ℝ) :
    resolventHeatWeight shift (t + u : ℝ≥0) r =
      resolventHeatWeight shift t r * resolventHeatWeight shift u r := by
  by_cases hr : 0 < r
  · simp only [resolventHeatWeight, hr, ite_true, NNReal.coe_add, ← Real.exp_add]
    congr 1
    ring
  · simp [resolventHeatWeight, hr]

/-- The isometric decomposition into the eigenspaces of a compact symmetric resolvent. -/
def resolventRepr (R : H →L[ℝ] H)
    (hcompact : IsCompactOperator R) (hsymm : R.IsSymmetric) :
    H ≃ₗᵢ[ℝ] lp (fun r : ℝ ↦ resolventEigenspace R r) 2 :=
  (compactResolvent_isHilbertSum R hcompact hsymm).linearIsometryEquiv

/-- The ambient heat operator built from the positive eigenspaces of a shifted resolvent.
At zero time it is the projection onto the physical sector when the resolvent kernel
is the orthogonal complement of that sector. -/
def compactResolventHeat (R : H →L[ℝ] H) (hcompact : IsCompactOperator R)
    (hsymm : R.IsSymmetric) (shift : ℝ) (t : ℝ≥0) : H →L[ℝ] H :=
  let e := resolventRepr R hcompact hsymm
  let diagonal := boundedDiagonal (resolventHeatWeight shift t) (Real.exp (t * shift))
    (Real.exp_pos _).le (norm_resolventHeatWeight_le shift t)
  e.symm.toLinearIsometry.toContinuousLinearMap.comp
    (diagonal.comp e.toLinearIsometry.toContinuousLinearMap)

private theorem resolventRepr_heat_apply (R : H →L[ℝ] H) (hcompact : IsCompactOperator R)
    (hsymm : R.IsSymmetric) (shift : ℝ) (t : ℝ≥0) (x : H) (r : ℝ) :
    resolventRepr R hcompact hsymm (compactResolventHeat R hcompact hsymm shift t x) r =
      resolventHeatWeight shift t r • resolventRepr R hcompact hsymm x r := by
  change (resolventRepr R hcompact hsymm)
    ((resolventRepr R hcompact hsymm).symm
      (boundedDiagonal (resolventHeatWeight shift t) (Real.exp (t * shift)) (Real.exp_pos _).le
        (norm_resolventHeatWeight_le shift t) (resolventRepr R hcompact hsymm x))) r = _
  rw [LinearIsometryEquiv.apply_symm_apply, boundedDiagonal_apply]

/-- The heat operator acts by the declared weight on each exact eigenspace. -/
theorem compactResolventHeat_apply_eigenvector (R : H →L[ℝ] H)
    (hcompact : IsCompactOperator R) (hsymm : R.IsSymmetric) (shift : ℝ) (t : ℝ≥0)
    {r : ℝ} {x : H} (hx : R x = r • x) :
    compactResolventHeat R hcompact hsymm shift t x = resolventHeatWeight shift t r • x := by
  classical
  let v : resolventEigenspace R r := ⟨x, mem_eigenspace_iff.mpr hx⟩
  let e := resolventRepr R hcompact hsymm
  have he (y : resolventEigenspace R r) : e.symm (lp.single 2 r y) = (y : H) :=
    (compactResolvent_isHilbertSum R hcompact hsymm).linearIsometryEquiv_symm_apply_single y
  have hv : e x = lp.single 2 r v := e.eq_symm_apply.mp (he v).symm
  change e.symm (boundedDiagonal (resolventHeatWeight shift t) (Real.exp (t * shift))
    (Real.exp_pos _).le (norm_resolventHeatWeight_le shift t) (e x)) = _
  rw [hv, boundedDiagonal_single, he]
  rfl

/-- The exact heat action on a positive resolvent eigenvalue. -/
theorem compactResolventHeat_apply_positive_eigenvector (R : H →L[ℝ] H)
    (hcompact : IsCompactOperator R) (hsymm : R.IsSymmetric) (shift : ℝ) (t : ℝ≥0)
    {r : ℝ} (hr : 0 < r) {x : H} (hx : R x = r • x) :
    compactResolventHeat R hcompact hsymm shift t x =
      Real.exp (-((t : ℝ) * (r⁻¹ - shift))) • x := by
  simpa [resolventHeatWeight, hr] using
    compactResolventHeat_apply_eigenvector R hcompact hsymm shift t hx

/-- The ambient complement killed by the resolvent is also killed by each heat operator. -/
theorem compactResolventHeat_apply_of_kernel (R : H →L[ℝ] H)
    (hcompact : IsCompactOperator R) (hsymm : R.IsSymmetric) (shift : ℝ) (t : ℝ≥0)
    {x : H} (hx : R x = 0) :
    compactResolventHeat R hcompact hsymm shift t x = 0 := by
  have hx' : R x = (0 : ℝ) • x := by simpa only [zero_smul] using hx
  simpa [resolventHeatWeight] using
    compactResolventHeat_apply_eigenvector R hcompact hsymm shift t hx'

/-- The semigroup law on the ambient Hilbert space, with projected action at zero time. -/
theorem compactResolventHeat_add (R : H →L[ℝ] H)
    (hcompact : IsCompactOperator R) (hsymm : R.IsSymmetric) (shift : ℝ) (t u : ℝ≥0) :
    compactResolventHeat R hcompact hsymm shift (t + u) =
      (compactResolventHeat R hcompact hsymm shift t).comp
        (compactResolventHeat R hcompact hsymm shift u) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (resolventRepr R hcompact hsymm).injective
  apply lp.ext
  funext r
  simp only [ContinuousLinearMap.comp_apply, resolventRepr_heat_apply,
    resolventHeatWeight_add, mul_smul]

private theorem continuous_resolventHeatWeight (shift r : ℝ) :
    Continuous (fun t : ℝ≥0 ↦ resolventHeatWeight shift t r) := by
  by_cases hr : 0 < r
  · simp only [resolventHeatWeight, hr, ite_true]
    exact Real.continuous_exp.comp (NNReal.continuous_coe.mul continuous_const).neg
  · simp [resolventHeatWeight, hr, continuous_const]

/-- Strong continuity of the ambient spectral heat family on nonnegative times.
Its value at zero is the projection in the theorem below. -/
theorem continuous_compactResolventHeat_apply (R : H →L[ℝ] H)
    (hcompact : IsCompactOperator R) (hsymm : R.IsSymmetric) (shift : ℝ) (x : H) :
    Continuous (fun t : ℝ≥0 ↦ compactResolventHeat R hcompact hsymm shift t x) := by
  rw [continuous_iff_continuousAt]
  intro a
  let S := compactResolventHeat R hcompact hsymm shift
  let e := resolventRepr R hcompact hsymm
  let F (t : ℝ≥0) := e (S t x - S a x)
  have hF (t : ℝ≥0) (r : ℝ) : F t r =
      resolventHeatWeight shift t r • e x r - resolventHeatWeight shift a r • e x r := by
    simp only [F, S, e, map_sub, FunLike.coe_sub, Pi.sub_apply, resolventRepr_heat_apply]
  let C := Real.exp (((a : ℝ) + 1) * |shift|)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hbound (t : ℝ≥0) (ht : (t : ℝ) < (a : ℝ) + 1) (r : ℝ) :
      ‖resolventHeatWeight shift t r‖ ≤ C := by
    refine (norm_resolventHeatWeight_le shift t r).trans (Real.exp_le_exp.mpr ?_)
    exact (mul_le_mul_of_nonneg_left (le_abs_self shift) t.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _))
  have ha : (a : ℝ) < (a : ℝ) + 1 := by linarith
  have htwo : (2 : ENNReal).toReal = 2 := by norm_num
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hsum : Summable (fun r : ℝ ↦ (2 * C) ^ 2 * ‖e x r‖ ^ 2) := by
    have h := ((lp.memℓp (e x)).summable hp).mul_left ((2 * C) ^ 2)
    simpa only [htwo, Real.rpow_two] using h
  have hpoint (r : ℝ) : Tendsto (fun t ↦ ‖F t r‖ ^ 2) (𝓝 a) (𝓝 (0 : ℝ)) := by
    simp only [hF]
    have hcont : Continuous (fun t : ℝ≥0 ↦
        ‖resolventHeatWeight shift t r • e x r - resolventHeatWeight shift a r • e x r‖ ^ 2) :=
      (((continuous_resolventHeatWeight shift r).smul
        (continuous_const (y := e x r))).sub
        (continuous_const (y := resolventHeatWeight shift a r • e x r))).norm.pow 2
    have h := hcont.continuousAt (x := a)
    change Tendsto _ (𝓝 a)
      (𝓝 (‖resolventHeatWeight shift a r • e x r - resolventHeatWeight shift a r • e x r‖ ^ 2)) at h
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
  have hnear : ∀ᶠ t : ℝ≥0 in 𝓝 a, (t : ℝ) < (a : ℝ) + 1 :=
    NNReal.continuous_coe.continuousAt.eventually (eventually_lt_nhds ha)
  have hdom : ∀ᶠ t : ℝ≥0 in 𝓝 a, ∀ r : ℝ, ‖‖F t r‖ ^ 2‖ ≤ (2 * C) ^ 2 * ‖e x r‖ ^ 2 := by
    filter_upwards [hnear] with t ht r
    have hnorm : ‖F t r‖ ≤ 2 * C * ‖e x r‖ := by
      rw [hF]
      calc
        _ ≤ ‖resolventHeatWeight shift t r • e x r‖ +
              ‖resolventHeatWeight shift a r • e x r‖ := norm_sub_le _ _
        _ ≤ C * ‖e x r‖ + C * ‖e x r‖ := by
          exact add_le_add
            ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hbound t ht r) (norm_nonneg _)))
            ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hbound a ha r) (norm_nonneg _)))
        _ = _ := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have hlim := tendsto_tsum_of_dominated_convergence (g := fun _ : ℝ ↦ (0 : ℝ)) hsum hpoint hdom
  have hnormsum (t : ℝ≥0) : (∑' r, ‖F t r‖ ^ 2) = ‖S t x - S a x‖ ^ 2 := by
    simpa only [htwo, Real.rpow_two, F, e.norm_map] using (lp.hasSum_norm hp (F t)).tsum_eq
  simp only [hnormsum, tsum_zero] at hlim
  change Tendsto (fun t ↦ S t x) (𝓝 a) (𝓝 (S a x))
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [hlim (ε ^ 2) (sq_pos_of_ne_zero hε.ne')] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ht
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ht

private theorem compactResolventHeat_zero_apply_of_mem_orthogonal (R : H →L[ℝ] H)
    (hcompact : IsCompactOperator R) (hsymm : R.IsSymmetric)
    (hpos : ∀ v : H, 0 ≤ ⟪R v, v⟫_ℝ) (shift : ℝ) {x : H}
    (hx : x ∈ (LinearMap.ker (R : H →ₗ[ℝ] H))ᗮ) :
    compactResolventHeat R hcompact hsymm shift 0 x = x := by
  classical
  let e := resolventRepr R hcompact hsymm
  apply e.injective
  apply lp.ext
  funext r
  change resolventRepr R hcompact hsymm (compactResolventHeat R hcompact hsymm shift 0 x) r =
    e x r
  rw [resolventRepr_heat_apply]
  change resolventHeatWeight shift 0 r • e x r = e x r
  by_cases hr : 0 < r
  · simp [resolventHeatWeight, hr]
  have hcoord : e x r = 0 := by
    let v := e x r
    have hEig : R (v : H) = r • (v : H) := mem_eigenspace_iff.mp v.property
    rcases (le_of_not_gt hr).lt_or_eq with hrneg | hrzero
    · apply Subtype.ext
      by_contra hv
      have hf := hpos (v : H)
      rw [hEig, real_inner_smul_left, real_inner_self_eq_norm_sq] at hf
      exact (not_lt_of_ge hf) (mul_neg_of_neg_of_pos hrneg
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)))
    · subst r
      have hvker : (v : H) ∈ LinearMap.ker (R : H →ₗ[ℝ] H) := by
        apply LinearMap.mem_ker.mpr
        change R (v : H) = 0
        simpa only [zero_smul] using hEig
      have hs : e.symm (lp.single 2 0 v) = (v : H) :=
        (compactResolvent_isHilbertSum R hcompact hsymm).linearIsometryEquiv_symm_apply_single v
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      calc
        ⟪v, v⟫_ℝ = ⟪lp.single 2 0 v, e x⟫_ℝ := (lp.inner_single_left 0 v (e x)).symm
        _ = ⟪e.symm (lp.single 2 0 v), x⟫_ℝ := by
          rw [← e.inner_map_map, e.apply_symm_apply]
        _ = 0 := by rw [hs]; exact hx _ hvker
  rw [hcoord, smul_zero]

/-- The zero-time ambient heat is the orthogonal projection off the kernel. -/
theorem compactResolventHeat_zero_eq_starProjection (R : H →L[ℝ] H)
    (hcompact : IsCompactOperator R) (hsymm : R.IsSymmetric)
    (hpos : ∀ v : H, 0 ≤ ⟪R v, v⟫_ℝ) (shift : ℝ) :
    compactResolventHeat R hcompact hsymm shift 0 =
      (LinearMap.ker (R : H →ₗ[ℝ] H))ᗮ.starProjection := by
  let K := LinearMap.ker (R : H →ₗ[ℝ] H)
  let hK : CompleteSpace K := R.isClosed_ker.completeSpace_coe
  apply ContinuousLinearMap.ext
  intro x
  let y := Kᗮ.starProjection x
  have hy : y ∈ Kᗮ := Kᗮ.starProjection_apply_mem x
  have hker : x - y ∈ K := by
    have hz := Kᗮ.sub_starProjection_mem_orthogonal x
    rwa [Submodule.orthogonal_orthogonal] at hz
  have hfix := compactResolventHeat_zero_apply_of_mem_orthogonal R hcompact hsymm hpos shift hy
  have hzero := compactResolventHeat_apply_of_kernel R hcompact hsymm shift (0 : ℝ≥0)
      (LinearMap.mem_ker.mp hker)
  change compactResolventHeat R hcompact hsymm shift 0 x = y
  calc
    _ = compactResolventHeat R hcompact hsymm shift 0 ((x - y) + y) := by
      rw [sub_add_cancel]
    _ = y := by rw [map_add, hzero, hfix, zero_add]

end C187.PassB
