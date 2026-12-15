/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Physical.Pockets
public import LeanPool.C182DirectionalRank.C182Rank.FourierRepresentative
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Plancherel -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal ComplexConjugate InnerProductSpace FourierTransform
namespace C182TriadOp

open U22V

/-- The unrestricted physical-space field, with the detector removed but
the original positive Fourier phase and square-root dilation factor kept. -/
def fullTaggedWave {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (f : H2 (probeMeasure S Ω)) (R θ : ℝ) (s : Fin 3) (x : Site d) : ℂ :=
  ∫ p, spinApertureAmplitude R θ p (s,x) * f p ∂probeMeasure S Ω

theorem fullTaggedWave_repr {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) (R θ : ℝ) (s : Fin 3) (x : Site d) :
    fullTaggedWave f R θ s x =
      (Real.sqrt ((R/(2*Real.pi))^d):ℂ) *
        (𝓕⁻ (fusedMomentum f θ s)) ((R/(2*Real.pi)) • x) := by
  let a := R/(2*Real.pi)
  let C := (Real.sqrt (a^d):ℂ)
  let u := unitPhaseTag (Complex.exp ((θ:ℂ)*Complex.I))
  let K : Kernel (ProbePoint d S) (ApertureSite d) := taggedKernel S R θ
  let := finite_probeMeasure_of_bounded S Ω bound
  have integr := K.integrable_form f (s,x)
  have hphase (p : Site d) : 2*Real.pi*⟪p,(R/(2*Real.pi)) • x⟫_ℝ = R*⟪x,p⟫_ℝ := by
    change 2*Real.pi*⟪p,a • x⟫_ℝ = _
    rw [real_inner_smul_right, ← mul_assoc,
      show 2*Real.pi*a=R by dsimp [a]; field_simp [Real.pi_ne_zero], real_inner_comm]
  let W (p : Site d) := Complex.exp (((R*⟪x,p⟫_ℝ:ℝ):ℂ)*Complex.I)
  have Wcont : Continuous W := by dsimp [W]; fun_prop
  have Wnorm (p : Site d) : ‖W p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  change Integrable (fun p => spinApertureAmplitude R θ p (s,x)*f p) (probeMeasure S Ω) at integr
  unfold fullTaggedWave
  rw [probe_integral_fibers S Ω meas _ integr, Real.fourierInv_eq']
  simp only [hphase, smul_eq_mul, fusedMomentum, Finset.mul_sum]
  have fi (i : S) : Integrable (fun p => W p * (u i.val s * pocketZero f i p)) := by
    exact ((pocketZero_integrable meas bound f i).const_mul (u i.val s)).bdd_mul
      (c := 1) Wcont.aestronglyMeasurable (Eventually.of_forall fun p => (Wnorm p).le)
  change (∑ i : S, ∫ p in Ω i.val, spinApertureAmplitude R θ (i,p) (s,x) * f (i,p)) =
    C * ∫ p, ∑ i : S, W p * (u i.val s * pocketZero f i p)
  rw [integral_finsetSum _ (fun i _ => fi i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_indicator (meas i.val), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : p ∈ Ω i.val
  · simp only [pocketZero, indicator_of_mem h, spinApertureAmplitude]
    change C * u i.val s * W p * f (i,p) = C * (W p * (u i.val s * f (i,p)))
    ring
  · simp [pocketZero,h]

theorem fourier_inverse_energy {d : ℕ} {g : Site d → ℂ}
    (hg : Integrable g) (h2 : MemLp g 2) :
    (∫ x, ‖𝓕⁻ g x‖ ^ 2) = ∫ x, ‖g x‖ ^ 2 := by
  let U := (Lp.fourierTransformₗᵢ (Site d) ℂ).symm
  let f := h2.toLp g
  have h₁ : (∫ x, ‖𝓕⁻ g x‖ ^ 2) = ‖U f‖ ^ 2 := by
    rw [energy_L2]
    exact integral_congr_ae
      ((C182Rank.unitary_eq_classical_inverse_ae hg h2).symm.mono
        (fun x h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h))
  rw [h₁,U.norm_map,energy_L2]
  exact integral_congr_ae (h2.coeFn_toLp.mono (fun x h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h))

/-- Pointwise normalization is exactly the Jacobian needed for the
Lebesgue L² identity, rather than a requested bound on an unknown norm. -/
theorem fullTaggedWave_row_energy {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) {R : ℝ} (hR : 0 < R) (θ : ℝ) (s : Fin 3) :
    (∫ x, ‖fullTaggedWave f R θ s x‖ ^ 2) = ∫ p, ‖fusedMomentum f θ s p‖ ^ 2 := by
  let a := R/(2*Real.pi)
  let C := Real.sqrt (a^d)
  have a0 : 0 < a := div_pos hR (by positivity)
  have j : 0 < a^d := pow_pos a0 _
  have c2 : C^2 = a^d := Real.sq_sqrt j.le
  let G := fun x : Site d => ‖𝓕⁻ (fusedMomentum f θ s) x‖ ^ 2
  have h (x : Site d) : ‖fullTaggedWave f R θ s x‖ ^ 2 = (a^d) * G (a • x) := by
    rw [fullTaggedWave_repr meas bound, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),c2]
  simp_rw [h]
  rw [integral_const_mul]
  have jac := Measure.integral_comp_smul_of_nonneg (volume : Measure (Site d)) G a (hR := a0.le)
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at jac
  rw [jac, ← mul_assoc,mul_inv_cancel₀ j.ne',one_mul]
  exact fourier_inverse_energy (fusedMomentum_integrable meas bound f θ s)
    (fusedMomentum_memLp meas bound f θ s)

theorem fullTaggedWave_row_energy_int {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) {R : ℝ} (hR : 0 < R) (θ : ℝ) (s : Fin 3) :
    Integrable (fun x => ‖fullTaggedWave f R θ s x‖ ^ 2) := by
  let a := R/(2*Real.pi)
  have a0 : 0 < a := div_pos hR (by positivity)
  have h := C182Rank.inverse_memLp_of_L1_L2 (fusedMomentum_integrable meas bound f θ s)
    (fusedMomentum_memLp meas bound f θ s)
  have hi := (h.integrable_norm_pow (p := 2) (by decide)).comp_smul a0.ne'
  apply (hi.const_mul (a^d)).congr
  filter_upwards with x
  rw [fullTaggedWave_repr meas bound, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (pow_nonneg a0.le _)]

/-- The true Fourier-spin synthesis preserves the total full-space
energy before aperture restriction, even when the three tags are not
mutually orthogonal. Disjointness is used on their physical pockets. -/
theorem fullTaggedWave_energy {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (f : H2 (probeMeasure S Ω)) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    (∑ s : Fin 3, ∫ x, ‖fullTaggedWave f R θ s x‖ ^ 2) = ‖f‖^2 := by
  have sInt (s : Fin 3) : Integrable (fun x => ‖fusedMomentum f θ s x‖ ^ 2) :=
    (fusedMomentum_memLp meas bound f θ s).integrable_norm_pow (p := 2) (by decide)
  have fInt (i : S) : Integrable (fun x => ‖pocketZero f i x‖ ^ 2) :=
    (pocketZero_memLp meas bound f i).integrable_norm_pow (p := 2) (by decide)
  simp_rw [fullTaggedWave_row_energy meas bound f hR θ]
  rw [← integral_finsetSum _ (fun s _ => sInt s),pocketZero_energy meas,
      ← integral_finsetSum _ (fun i _ => fInt i)]
  exact integral_congr_ae (Eventually.of_forall (fusedMomentum_point_energy sep f θ))

end C182TriadOp
