/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.HilbertPositivePartTrace
public import LeanPool.HalflineCapacityBounds.HilbertDensityEigenbasis
public import LeanPool.HalflineCapacityBounds.HilbertResourceCutoffs
public import LeanPool.HalflineCapacityBounds.C112VenueModel

/-! The signed bounded-observable expectation of a finite-mean density,
and its positive-spectrum trace bound. -/

@[expose] public section


noncomputable section
open InnerProductSpace ContinuousLinearMap
open scoped ENNReal ComplexOrder
namespace C112.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The positive square root acts on an eigenvector by the nonnegative square
root of its eigenvalue. Positivity excludes the negative square root. -/
private theorem sqrt_apply_of_eigen {P : H →L[ℂ] H} (hP : P.IsPositive) {x : H}
    {r : ℝ} (hr : 0 ≤ r) (hx : P x = (r : ℂ) • x) :
    CFC.sqrt P x = (Real.sqrt r : ℂ) • x := by
  let S := CFC.sqrt P
  have hS := positive_sqrt_factorization P hP
  have hsq (z : H) : S (S z) = P z := DFunLike.congr_fun hS.2.2 z
  have hsym (u v : H) : ⟪S u, v⟫ = ⟪u, S v⟫ :=
    isSelfAdjoint_iff_isSymmetric.mp hS.2.1 u v
  rcases hr.eq_or_lt with hz | hpos
  · subst r
    change S x = (Real.sqrt 0 : ℂ) • x
    have h : ⟪S x, S x⟫.re = 0 := by
      rw [hsym, hsq, hx]
      simp
    have hnorm : ⟪S x, S x⟫.re = ‖S x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hnorm] at h
    simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  · let c : ℂ := Real.sqrt r
    change S x = c • x
    let y := S x - c • x
    have hh : c * c = (r : ℂ) := by
      dsimp [c]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
    have hy : S y = (-c) • y := by
      dsimp only [y]
      rw [map_sub, map_smul S c x, hsq, hx, neg_smul, smul_sub c, smul_smul c c, hh]
      abel
    have hn := hS.1.re_inner_nonneg_right y
    change 0 ≤ ⟪y, S y⟫.re at hn
    rw [hy, neg_smul, inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at hn
    change 0 ≤ (-(c * (‖y‖ : ℂ) ^ 2)).re at hn
    have hcast : c * (‖y‖ : ℂ) ^ 2 = ((Real.sqrt r * ‖y‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, c]
    rw [hcast, Complex.neg_re, Complex.ofReal_re] at hn
    have hn0 : ‖y‖ = 0 := by
      by_contra hne
      have hnpos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
      have hmul := mul_pos (Real.sqrt_pos.2 hpos) hnpos
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)

omit [CompleteSpace H] in
/-- Occupations in any Hilbert basis obey the actual Pauli constraints. -/
theorem particleDiagonal_pauli_bounds (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive) (hC : (1 - G).IsPositive) (i : ι) :
    0 ≤ particleDiagonal b G i ∧ particleDiagonal b G i ≤ 1 := by
  refine ⟨particleDiagonal_nonneg b hG i, ?_⟩
  have h := hC.re_inner_nonneg_right (b i)
  change 0 ≤ ⟪b i, (1 - G) (b i)⟫.re at h
  have hself : ⟪b i, b i⟫.re = ‖b i‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
    hself, b.orthonormal.norm_eq_one, one_pow] at h
  exact sub_nonneg.mp h

/-- The actual positive sandwich trace in the spectral basis of a positive
finite-trace observable, expressed in the density's occupations. -/
theorem positive_sandwich_trace_eq_weighted_occupation (b : HilbertBasis ι ℂ H)
    {P G : H →L[ℂ] H} (hP : P.IsPositive) (hG : G.IsPositive)
    (hPfinite : positiveParticleTrace b P ≠ ∞) :
    boundedResourceTrace b (CFC.sqrt G) P =
      ∑' i : DensityEigenIndex P, ENNReal.ofReal (densityOccupation P i *
        particleDiagonal (densityEigenBasis b hP hPfinite) G i) := by
  let e := densityEigenBasis b hP hPfinite
  have hbasis : boundedResourceTrace b (CFC.sqrt G) P =
      boundedResourceTrace e (CFC.sqrt G) P :=
    positiveParticleTrace_basis_independent b e (resourceSandwich_positive _ hP)
  rw [hbasis, boundedResourceTrace_eq_tsum_norm e _ _ hP]
  apply tsum_congr
  intro i
  congr 1
  rw [sqrt_apply_of_eigen hP (densityOccupation_nonneg P hP i)
      (densityEigenBasis_eigen b hP hPfinite i), map_smul, norm_smul, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (densityOccupation_nonneg P hP i),
    ← particleDiagonal_eq_norm_sq_sqrt e hG]

/-- A positive bounded observable sandwiched with the actual density square
root has finite positive trace whenever the particle trace is finite. -/
theorem positive_sandwich_trace_ne_top (b : HilbertBasis ι ℂ H)
    {P G : H →L[ℂ] H} (hP : P.IsPositive) (hG : G.IsPositive)
    (hGfinite : positiveParticleTrace b G ≠ ∞) :
    boundedResourceTrace b (CFC.sqrt G) P ≠ ∞ := by
  have hGnorm := summable_norm_sq_sqrt_of_trace_ne_top b hG hGfinite
  have hGadj : (CFC.sqrt G).adjoint = CFC.sqrt G := (positive_sqrt_factorization G hG).2.1
  have hsum : Summable (fun i => ‖CFC.sqrt P (CFC.sqrt G (b i))‖ ^ 2) := by
    apply (hGnorm.mul_left (‖CFC.sqrt P‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro i
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_opNorm _ _) 2
  unfold boundedResourceTrace positiveParticleTrace
  simp_rw [resourceSandwich_diagonal_sqrt b (CFC.sqrt G) P hP, hGadj]
  exact hsum.tsum_ofReal_ne_top


private theorem sandwich_sqrt_diagonal (b : HilbertBasis ι ℂ H) (D : H →L[ℂ] H)
    {G : H →L[ℂ] H} (hG : G.IsPositive) (i : ι) :
    particleDiagonal b (resourceSandwich (CFC.sqrt G) D) i =
      ⟪CFC.sqrt G (b i), D (CFC.sqrt G (b i))⟫.re := by
  have hGadj : (CFC.sqrt G).adjoint = CFC.sqrt G := (positive_sqrt_factorization G hG).2.1
  simp only [particleDiagonal, resourceSandwich, mul_apply_eq_comp, hGadj]
  rw [← adjoint_inner_right, hGadj]

private theorem positive_sandwich_trace_toReal (b : HilbertBasis ι ℂ H)
    {P G : H →L[ℂ] H} (hP : P.IsPositive) (hG : G.IsPositive)
    (hGfinite : positiveParticleTrace b G ≠ ∞) :
    (boundedResourceTrace b (CFC.sqrt G) P).toReal =
      ∑' i, ⟪CFC.sqrt G (b i), P (CFC.sqrt G (b i))⟫.re := by
  have hp := resourceSandwich_positive (CFC.sqrt G) hP
  have hsum := summable_particleDiagonal_of_trace_ne_top b hp
    (positive_sandwich_trace_ne_top b hP hG hGfinite)
  unfold boundedResourceTrace
  rw [positiveParticleTrace_eq_ofReal_tsum b hp hsum,
    ENNReal.toReal_ofReal (tsum_nonneg (particleDiagonal_nonneg b hp))]
  simp_rw [sandwich_sqrt_diagonal b P hG]

/-- The signed trace of a bounded self-adjoint observable is a difference
of actual finite positive traces. This identifies the same intrinsic
expectation in every Hilbert basis. -/
theorem signedObservableTrace_eq_pos_sub_neg (b : HilbertBasis ι ℂ H)
    {D G : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hG : G.IsPositive)
    (hGfinite : positiveParticleTrace b G ≠ ∞) :
    signedObservableTrace b D G = (boundedResourceTrace b (CFC.sqrt G) D⁺).toReal -
      (boundedResourceTrace b (CFC.sqrt G) D⁻).toReal := by
  have hpos := nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)
  have hneg := nonneg_iff_isPositive.mp (CFC.negPart_nonneg D)
  rw [positive_sandwich_trace_toReal b hpos hG hGfinite,
    positive_sandwich_trace_toReal b hneg hG hGfinite]
  have hsum (P : H →L[ℂ] H) (hP : P.IsPositive) :
      Summable (fun i => ⟪CFC.sqrt G (b i), P (CFC.sqrt G (b i))⟫.re) := by
    have hs := summable_particleDiagonal_of_trace_ne_top b
      (resourceSandwich_positive (CFC.sqrt G) hP) (positive_sandwich_trace_ne_top b hP hG hGfinite)
    have heq : particleDiagonal b (resourceSandwich (CFC.sqrt G) P) =
        (fun i => ⟪CFC.sqrt G (b i), P (CFC.sqrt G (b i))⟫.re) :=
      funext (sandwich_sqrt_diagonal b P hG)
    rwa [heq] at hs
  rw [← (hsum D⁺ hpos).tsum_sub (hsum D⁻ hneg)]
  unfold signedObservableTrace
  apply tsum_congr
  intro i
  conv_lhs => rw [← CFC.posPart_sub_negPart D hD]
  rw [sub_apply, inner_sub_right, Complex.sub_re]

/-- The signed expectation has the same value in every Hilbert basis. -/
theorem signedObservableTrace_basis_independent {κ : Type*}
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    {D G : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hG : G.IsPositive)
    (hGfinite : positiveParticleTrace b G ≠ ∞) :
    signedObservableTrace b D G = signedObservableTrace c D G := by
  have hpos := nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)
  have hneg := nonneg_iff_isPositive.mp (CFC.negPart_nonneg D)
  have hcfinite : positiveParticleTrace c G ≠ ∞ := by
    rwa [← positiveParticleTrace_basis_independent b c hG]
  rw [signedObservableTrace_eq_pos_sub_neg b hD hG hGfinite,
    signedObservableTrace_eq_pos_sub_neg c hD hG hcfinite]
  unfold boundedResourceTrace
  rw [positiveParticleTrace_basis_independent b c (resourceSandwich_positive _ hpos),
    positiveParticleTrace_basis_independent b c (resourceSandwich_positive _ hneg)]

/-- The weighted occupation series on the positive spectral basis is
absolutely summable at finite mean. -/
theorem summable_weighted_occupation (b : HilbertBasis ι ℂ H)
    {P G : H →L[ℂ] H} (hP : P.IsPositive) (hG : G.IsPositive)
    (hPfinite : positiveParticleTrace b P ≠ ∞) (hGfinite : positiveParticleTrace b G ≠ ∞) :
    Summable (fun i : DensityEigenIndex P => densityOccupation P i *
      particleDiagonal (densityEigenBasis b hP hPfinite) G i) := by
  have hf := positive_sandwich_trace_ne_top b hP hG hGfinite
  rw [positive_sandwich_trace_eq_weighted_occupation b hP hG hPfinite] at hf
  have heq (i : DensityEigenIndex P) :
      (ENNReal.ofReal (densityOccupation P i *
        particleDiagonal (densityEigenBasis b hP hPfinite) G i)).toReal =
      densityOccupation P i * particleDiagonal (densityEigenBasis b hP hPfinite) G i :=
    ENNReal.toReal_ofReal (mul_nonneg (densityOccupation_nonneg _ hP i)
      (particleDiagonal_nonneg _ hG i))
  simpa only [heq] using ENNReal.summable_toReal hf

/-- The occupation-weighted sum over the strictly positive spectral part
bounds the actual signed expectation of every finite-mean Pauli density.
The included zero modes contribute zero. -/
theorem signedObservableTrace_le_weighted_positive_occupation (b : HilbertBasis ι ℂ H)
    {D G : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hG : G.IsPositive)
    (hGfinite : positiveParticleTrace b G ≠ ∞)
    (hDfinite : positiveParticleTrace b D⁺ ≠ ∞) :
    let hpos := nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)
    let e := densityEigenBasis b hpos hDfinite
    signedObservableTrace b D G ≤ ∑' i : DensityEigenIndex D⁺,
      densityOccupation D⁺ i * particleDiagonal e G i := by
  let hpos := nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)
  let e := densityEigenBasis b hpos hDfinite
  change signedObservableTrace b D G ≤ ∑' i : DensityEigenIndex D⁺,
    densityOccupation D⁺ i * particleDiagonal e G i
  have htrace : (boundedResourceTrace b (CFC.sqrt G) D⁺).toReal =
      ∑' i : DensityEigenIndex D⁺, densityOccupation D⁺ i * particleDiagonal e G i := by
    rw [positive_sandwich_trace_eq_weighted_occupation b hpos hG hDfinite,
      ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro i
    exact ENNReal.toReal_ofReal
      (mul_nonneg (densityOccupation_nonneg _ hpos i) (particleDiagonal_nonneg e hG i))
  rw [signedObservableTrace_eq_pos_sub_neg b hD hG hGfinite, htrace]
  exact sub_le_self _ ENNReal.toReal_nonneg


end C112.Hilbert
