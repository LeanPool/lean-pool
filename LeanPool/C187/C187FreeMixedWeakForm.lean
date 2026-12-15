/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FreeKineticFactor
public import LeanPool.C187.C187ShiftedFourierEnergy

/-! The shifted free weak-gradient form as an exact mixed inverse-factor pairing. -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform InnerProductSpace

namespace C187

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι
local notation "KineticL2" => Lp ℂ 2 (volume : Measure X)

/-- The real shifted free kinetic form on two states with actual weak derivatives. -/
noncomputable def freeMixedWeakForm (rate : ℝ) {u v : X → ℝ} {Du Dv : ι → X → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hDu : ∀ i, MemLp (Du i) 2 volume) (hDv : ∀ i, MemLp (Dv i) 2 volume) : ℝ :=
  rate * ⟪hu.toLp u, hv.toLp v⟫_ℝ +
    (1 / 2) * ∑ i, ⟪(hDu i).toLp (Du i), (hDv i).toLp (Dv i)⟫_ℝ

private theorem hasWeakPartials_add_memLp
    {u v : X → ℝ} {Du Dv : ι → X → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hDu : ∀ i, MemLp (Du i) 2 volume) (hDv : ∀ i, MemLp (Dv i) 2 volume)
    (hWu : HasWeakPartials u Du) (hWv : HasWeakPartials v Dv) :
    HasWeakPartials (u + v) (fun i ↦ Du i + Dv i) := by
  intro i φ hφ hc
  let testDerivative : X → ℝ := fun x ↦ fderiv ℝ φ x (EuclideanSpace.basisFun ι ℝ i)
  have hφ₂ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have ht : MemLp testDerivative 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  change (∫ x, (u x + v x) * testDerivative x) = -(∫ x, (Du i x + Dv i x) * φ x)
  simp only [add_mul]
  have huI : Integrable (fun x : X ↦ u x * testDerivative x) volume := hu.integrable_mul ht
  have hvI : Integrable (fun x : X ↦ v x * testDerivative x) volume := hv.integrable_mul ht
  have hDuI : Integrable (fun x : X ↦ Du i x * φ x) volume := (hDu i).integrable_mul hφ₂
  have hDvI : Integrable (fun x : X ↦ Dv i x * φ x) volume := (hDv i).integrable_mul hφ₂
  rw [integral_add huI hvI, integral_add hDuI hDvI]
  have hu' : (∫ x, u x * testDerivative x) = -(∫ x, Du i x * φ x) := hWu i φ hφ hc
  have hv' : (∫ x, v x * testDerivative x) = -(∫ x, Dv i x * φ x) := hWv i φ hφ hc
  rw [hu', hv']
  ring

private theorem complexifyL2_add_pair {u v : X → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    complexifyL2 (hu.add hv) = complexifyL2 hu + complexifyL2 hv := by
  apply Lp.ext
  filter_upwards [ae_complexifyL2 (hu.add hv), ae_complexifyL2 hu, ae_complexifyL2 hv,
    Lp.coeFn_add (complexifyL2 hu) (complexifyL2 hv)] with x hab ha hb hsum
  change complexifyL2 (hu.add hv) x = (complexifyL2 hu + complexifyL2 hv) x
  rw [hab, hsum]
  change ((u x + v x : ℝ) : ℂ) = complexifyL2 hu x + complexifyL2 hv x
  rw [ha, hb, Complex.ofReal_add]

private theorem freeKineticInvSqrt_injective_euclidean
    {rate : ℝ} (hrate : 0 < rate) :
    Function.Injective (freeKineticInvSqrt (E := X) hrate) := by
  let F := Lp.fourierTransformₗᵢ X ℂ
  let S : KineticL2 →L[ℂ] KineticL2 := freeKineticInvSqrt (E := X) hrate
  intro u v huv
  have huv' : F (S (S u)) = F (S (S v)) := congrArg (fun x ↦ F (S x)) huv
  apply F.injective
  apply Lp.ext
  filter_upwards [fourier_freeKineticInvSqrt_sq hrate u,
    fourier_freeKineticInvSqrt_sq hrate v] with ξ hu hv
  change (F u) ξ = (F v) ξ
  have hpoint := congrArg (fun x : KineticL2 ↦ x ξ) huv'
  change (F (S (S u))) ξ = (F (S (S v))) ξ at hpoint
  rw [hu, hv] at hpoint
  have hpos : 0 < freeKineticSymbol rate ξ := by
    unfold freeKineticSymbol
    positivity
  have hne : ((freeKineticSymbol rate ξ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact mul_left_cancel₀ (inv_ne_zero hne) hpoint

private theorem exists_freeWeakPreimage_norm {rate : ℝ} (hrate : 0 < rate)
    {u : X → ℝ} {Du : ι → X → ℝ} (hu : MemLp u 2 volume)
    (hDu : ∀ i, MemLp (Du i) 2 volume) (hWu : HasWeakPartials u Du) :
    ∃ a : KineticL2, freeKineticInvSqrt (E := X) hrate a = complexifyL2 hu ∧
      ‖a‖ ^ 2 = rate * ‖hu.toLp u‖ ^ 2 + (1 / 2) * ∑ i, ‖(hDu i).toLp (Du i)‖ ^ 2 := by
  obtain ⟨hm, henergy⟩ := hWu.shifted_fourier_energy hu hDu hrate.le
  obtain ⟨a, hae, hnorm⟩ := exists_freeKineticInvSqrt_preimage hrate (complexifyL2 hu) hm
  refine ⟨a, hae, ?_⟩
  change ENNReal.ofReal (‖a‖ ^ 2) =
    ∫⁻ ξ, ENNReal.ofReal (rate + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
      ‖(𝓕 (complexifyL2 hu)) ξ‖ₑ ^ 2 at hnorm
  have hnorm' := hnorm.trans henergy
  have hkin : 0 ≤ rate * ‖hu.toLp u‖ ^ 2 + (1 / 2) * ∑ i, ‖(hDu i).toLp (Du i)‖ ^ 2 :=
    add_nonneg (mul_nonneg hrate.le (sq_nonneg _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hkin] using
    congrArg ENNReal.toReal hnorm'

/-- On actual real weak-gradient inputs, the kinetic mixed form is the real part
of the inner product of their canonical Fourier square-root preimages. -/
theorem freeMixedWeakForm_eq_preimage_inner {rate : ℝ} (hrate : 0 < rate)
    {u v : X → ℝ} {Du Dv : ι → X → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hDu : ∀ i, MemLp (Du i) 2 volume) (hDv : ∀ i, MemLp (Dv i) 2 volume)
    (hWu : HasWeakPartials u Du) (hWv : HasWeakPartials v Dv) :
    ∃ a b : KineticL2,
      freeKineticInvSqrt (E := X) hrate a = complexifyL2 hu ∧
      freeKineticInvSqrt (E := X) hrate b = complexifyL2 hv ∧
      freeMixedWeakForm rate hu hv hDu hDv = RCLike.re ⟪a, b⟫_ℂ := by
  obtain ⟨a, ha, han⟩ := exists_freeWeakPreimage_norm hrate hu hDu hWu
  obtain ⟨b, hb, hbn⟩ := exists_freeWeakPreimage_norm hrate hv hDv hWv
  obtain ⟨ab, hab, habn⟩ := exists_freeWeakPreimage_norm hrate (hu.add hv)
    (fun i ↦ (hDu i).add (hDv i)) (hasWeakPartials_add_memLp hu hv hDu hDv hWu hWv)
  refine ⟨a, b, ha, hb, ?_⟩
  have hsumState : ab = a + b := by
    apply freeKineticInvSqrt_injective_euclidean hrate
    rw [hab, map_add, ha, hb, complexifyL2_add_pair]
  have hsumDeriv :
      (∑ i, ‖(hDu i).toLp (Du i) + (hDv i).toLp (Dv i)‖ ^ 2) =
        (∑ i, ‖(hDu i).toLp (Du i)‖ ^ 2) +
        2 * (∑ i, ⟪(hDu i).toLp (Du i), (hDv i).toLp (Dv i)⟫_ℝ) +
        (∑ i, ‖(hDv i).toLp (Dv i)‖ ^ 2) := by
    simp only [norm_add_sq_real, Finset.sum_add_distrib, Finset.mul_sum]
  change ‖ab‖ ^ 2 = rate * ‖hu.toLp u + hv.toLp v‖ ^ 2 +
    (1 / 2) * ∑ i, ‖(hDu i).toLp (Du i) + (hDv i).toLp (Dv i)‖ ^ 2 at habn
  rw [hsumState, norm_add_sq (𝕜 := ℂ), han, hbn, norm_add_sq_real, hsumDeriv] at habn
  unfold freeMixedWeakForm
  linarith only [habn]

private theorem re_inner_complexifyL2_real {f v : X → ℝ}
    (hf : MemLp f 2 volume) (hv : MemLp v 2 volume) :
    RCLike.re ⟪complexifyL2 hf, complexifyL2 hv⟫_ℂ = ⟪hf.toLp f, hv.toLp v⟫_ℝ := by
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ)
    (complexifyL2 hf) (complexifyL2 hv)), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_complexifyL2 hf, ae_complexifyL2 hv, hf.coeFn_toLp, hv.coeFn_toLp]
    with x hfc hvc hfr hvr
  rw [hfc, hvc, hfr, hvr]
  simp [RCLike.inner_apply]

/-- Once the real squared-multiplier output is represented in the actual weak
derivative domain, the shifted free resolvent identity holds for every such test. -/
theorem freeMixedWeakForm_eq_resolvent_forcing {rate : ℝ} (hrate : 0 < rate)
    {f u v : X → ℝ} {Du Dv : ι → X → ℝ}
    (hf : MemLp f 2 volume) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hDu : ∀ i, MemLp (Du i) 2 volume) (hDv : ∀ i, MemLp (Dv i) 2 volume)
    (hWu : HasWeakPartials u Du) (hWv : HasWeakPartials v Dv)
    (hout : freeKineticInvSqrt (E := X) hrate
      (freeKineticInvSqrt (E := X) hrate (complexifyL2 hf)) = complexifyL2 hu) :
    freeMixedWeakForm rate hu hv hDu hDv = ⟪hf.toLp f, hv.toLp v⟫_ℝ := by
  let S : KineticL2 →L[ℂ] KineticL2 := freeKineticInvSqrt (E := X) hrate
  obtain ⟨a, b, ha, hb, hmixed⟩ := freeMixedWeakForm_eq_preimage_inner hrate
    hu hv hDu hDv hWu hWv
  have ha' : a = S (complexifyL2 hf) :=
    freeKineticInvSqrt_injective_euclidean hrate (ha.trans hout.symm)
  have hs : S.adjoint = S := freeKineticInvSqrt_adjoint hrate
  have hp := S.adjoint_inner_left b (complexifyL2 hf)
  rw [hs] at hp
  change ⟪S (complexifyL2 hf), b⟫_ℂ = ⟪complexifyL2 hf, S b⟫_ℂ at hp
  rw [show S b = complexifyL2 hv from hb] at hp
  rw [hmixed, ha', hp]
  exact re_inner_complexifyL2_real hf hv

end C187
