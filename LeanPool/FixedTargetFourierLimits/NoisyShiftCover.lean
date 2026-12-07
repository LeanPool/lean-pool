/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.LocalAnalyticIdentity
public import LeanPool.FixedTargetFourierLimits.GenericSpecialization
public import LeanPool.FixedTargetFourierLimits.WindingPolyObstruction
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic

/-! Noisy Shift Cover for the selected C153 scope. -/

@[expose] public section

noncomputable section

open Filter Set Polynomial
open scoped Topology LaurentPolynomial

namespace C153.NoisyShiftCover
open C153.NormalizedCompactness C153.AnalyticComposition C153.LocalTargetLog
open C153.FiniteSampleCH C153.LaurentSupport

/-- The noisy-shift logarithm lifted along `z = exp t` using the chosen logarithmic coordinate
`t`. -/
def coverArg (D : ℝ) (t : ℂ) : ℂ :=
  t + (D : ℂ) * (Complex.exp t + (Complex.exp t) ^ (-1 : ℤ) - 2)

/-- Evaluation of the finite Laurent relation on the lifted noisy-shift branch. -/
def coverEval {q R : ℕ} (a : Coord q R → ℂ) (D : ℝ) (t : ℂ) : ℂ :=
  finiteEvalComplex a (Complex.exp t) (coverArg D t)

private theorem coverArg_analyticAt (D : ℝ) (t : ℂ) :
    AnalyticAt ℂ (coverArg D) t := by
  have he : AnalyticAt ℂ (fun w : ℂ => Complex.exp w) t := by
    simpa only [Function.comp_id] using
      (analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) t).cexp
  have hi : AnalyticAt ℂ (fun w : ℂ => (Complex.exp w) ^ (-1 : ℤ)) t :=
    he.zpow (Complex.exp_ne_zero t)
  have ha : AnalyticAt ℂ
      (fun w : ℂ => Complex.exp w + (Complex.exp w) ^ (-1 : ℤ) - 2) t :=
    (he.add hi).sub analyticAt_const
  have hb : AnalyticAt ℂ
      (fun w : ℂ => (D : ℂ) * (Complex.exp w + (Complex.exp w) ^ (-1 : ℤ) - 2)) t :=
    analyticAt_const.mul ha
  have hc := (analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) t).add hb
  have heq : (id : ℂ → ℂ) +
      (fun w : ℂ => (D : ℂ) * (Complex.exp w + (Complex.exp w) ^ (-1 : ℤ) - 2)) =
      coverArg D := by
    funext w
    simp only [Pi.add_apply, coverArg, id_eq]
  rw [heq] at hc
  exact hc

private theorem coverEval_analyticAt {q R : ℕ} (a : Coord q R → ℂ)
    (D : ℝ) (t : ℂ) : AnalyticAt ℂ (coverEval a D) t := by
  have he : AnalyticAt ℂ (fun w : ℂ => Complex.exp w) t := by
    simpa only [Function.comp_id] using
      (analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) t).cexp
  have hu : AnalyticAt ℂ (coverArg D) t := coverArg_analyticAt D t
  have hs : AnalyticAt ℂ
      (∑ s : Fin (q + 1), fun w : ℂ =>
        ∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
          a ⟨s, r⟩ * (Complex.exp w) ^ r.val * (coverArg D w) ^ s.val) t := by
    apply Finset.analyticAt_sum
    intro s hs
    have hr : AnalyticAt ℂ
        (∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
          fun w : ℂ => a ⟨s, r⟩ * (Complex.exp w) ^ r.val * (coverArg D w) ^ s.val) t := by
      apply Finset.analyticAt_sum
      intro r hr
      exact ((analyticAt_const.mul (he.zpow (Complex.exp_ne_zero t))).mul
        (hu.pow s.val))
    convert hr using 1
    ext w
    simp
  have hf : (fun w : ℂ => coverEval a D w) =
      (∑ s : Fin (q + 1), fun w : ℂ =>
        ∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
          a ⟨s, r⟩ * (Complex.exp w) ^ r.val * (coverArg D w) ^ s.val) := by
    funext w
    simp [coverEval, finiteEvalComplex]
  change AnalyticAt ℂ (fun w => coverEval a D w) t
  rw [hf]
  exact hs

private theorem coverEval_entire {q R : ℕ} (a : Coord q R → ℂ) (D : ℝ) :
    AnalyticOnNhd ℂ (coverEval a D) Set.univ := by
  intro t ht
  exact coverEval_analyticAt a D t

/-- The local noisy-shift relation propagates to its explicit entire exponential cover. -/
theorem coverEval_eq_zero_of_local_identity {q R : ℕ}
    (a : Coord q R → ℂ) (D : ℝ)
    (hlocal : EqOn (fun z : ℂ => finiteEvalComplex a z (noisyShiftBranch D z)) 0
      {z : ℂ | 0 < z.re}) :
    ∀ t : ℂ, coverEval a D t = 0 := by
  have hright : ∀ᶠ t : ℂ in 𝓝 0, 0 < (Complex.exp t).re := by
    have hset : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
      (Complex.continuous_re.tendsto 1) (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have ht : Tendsto Complex.exp (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := by
      simpa only [Complex.exp_zero] using Complex.continuous_exp.tendsto 0
    exact ht.eventually hset
  have hlow : ∀ᶠ t : ℂ in 𝓝 0, -Real.pi < t.im := by
    have hp : -Real.pi < (0 : ℝ) := by linarith [Real.pi_pos]
    exact (Complex.continuous_im.tendsto 0) (lt_mem_nhds hp)
  have hhigh : ∀ᶠ t : ℂ in 𝓝 0, t.im < Real.pi := by
    exact (Complex.continuous_im.tendsto 0) (gt_mem_nhds Real.pi_pos)
  have hnear : (coverEval a D) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [hright, hlow, hhigh] with t hrt hlo hhi
    have hbranch : noisyShiftBranch D (Complex.exp t) = coverArg D t := by
      simp only [noisyShiftBranch, coverArg, Complex.log_exp hlo (le_of_lt hhi)]
    simpa only [coverEval, hbranch, Pi.zero_apply] using hlocal hrt
  have hglobal : EqOn (coverEval a D) 0 Set.univ :=
    (coverEval_entire a D).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (0 : ℂ)) hnear
  intro t
  exact hglobal (Set.mem_univ t)


/-- One deck translation of the exponential cover, `2πi`. -/
def step : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem exp_periodic_step (t : ℂ) (b : ℤ) :
    Complex.exp (t + b • step) = Complex.exp t := by
  simpa only [step, zsmul_eq_mul] using (Complex.exp_periodic.int_mul b) t

private theorem coverArg_periodic (D : ℝ) (t : ℂ) (b : ℤ) :
    coverArg D (t + b • step) = coverArg D t + b • step := by
  unfold coverArg
  rw [exp_periodic_step]
  abel


/-- No nonzero finite Laurent polynomial can satisfy the exact noisy-shift
local logarithm relation. The specialization point is chosen after `F`, so
leading spectral degree loss and factors of `z-1` are allowed. -/
theorem impossible_noisy_shift_local_polynomial {q R : ℕ}
    (a : Coord q R → ℂ) (ha : polyOfCoords a ≠ 0) (D : ℝ)
    (hlocal : EqOn (fun z : ℂ => finiteEvalComplex a z (noisyShiftBranch D z)) 0
      {z : ℂ | 0 < z.re}) : False := by
  obtain ⟨z, hz⟩ :=
    C153.GenericSpecialization.exists_polynomial_specialization_ne_zero
      (polyOfCoords a) ha
  let t : ℂ := Complex.log (z : ℂ)
  have hzet : Complex.exp t = (z : ℂ) :=
    Complex.exp_log (Units.ne_zero z)
  let p : ℂ[X] :=
    (polyOfCoords a).map (LaurentPolynomial.eval₂ (RingHom.id ℂ) z)
  have hp : p ≠ 0 := hz
  have hall := coverEval_eq_zero_of_local_identity a D hlocal
  have hroot (b : ℤ) : p.IsRoot (coverArg D t + b • step) := by
    have hzero := hall (t + b • step)
    rw [coverEval, exp_periodic_step, coverArg_periodic] at hzero
    have heval := C153.AnalyticComposition.polyOfCoords_eval_finiteEvalComplex_units
      a z (coverArg D t + b • step)
    change p.eval (coverArg D t + b • step) = 0
    rw [Polynomial.eval_map]
    rw [heval]
    simpa only [hzet] using hzero
  have hzero : p = 0 :=
    C153.WindingPolyObstruction.polynomial_eq_zero_of_integer_translate_roots
      p (coverArg D t) step (by exact Complex.two_pi_I_ne_zero) hroot
  exact hp hzero


/-- The exact DRE1 noisy-shift fixed-target approximation sequence is
impossible for fixed finite hidden dimension and spatial range. This retains
the physical first-`q` one-time endpoint samples, preparation and observation.
It does not assert the arbitrary-target theorem or a quantitative floor. -/
theorem noisy_shift_physical_approx_sequence_impossible {q R : ℕ} (hq : 0 < q)
    (D : ℝ) (hD : 0 < D) (m : ℕ → Model q R)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (he0 : Tendsto e atTop (𝓝 0))
    (happrox : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(noisyShiftTarget D z)^k - (m j).endpoint z k‖ ≤ e j) : False := by
  obtain ⟨a, F, φ, ha, hF, hFne, hφ, hcoeff, hlocal⟩ :=
    C153.LocalAnalyticIdentity.noisyShift_local_analytic_identity
      hq D hD m e he he0 happrox
  have hane : polyOfCoords a ≠ 0 := by simpa only [hF] using hFne
  exact impossible_noisy_shift_local_polynomial a hane D hlocal


/-- For the exact noisy-shift target, every fixed positive hidden dimension
and finite spatial range has some strictly positive first-`q` Fourier error
floor, with the physical endpoint observation retained. This is a qualitative
floor, not an explicit numerical bound or a general arbitrary-target theorem. -/
theorem noisy_shift_positive_fourier_floor {q R : ℕ} (hq : 0 < q)
    (D : ℝ) (hD : 0 < D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : Model q R,
      ∃ k ∈ Finset.range (q + 1), k ≠ 0 ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧
          δ < ‖(noisyShiftTarget D z)^k - m.endpoint z k‖ := by
  classical
  by_contra h
  push Not at h
  let e : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have he : ∀ j, 0 ≤ e j := by intro j; dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let m : ℕ → Model q R := fun j => Classical.choose (h (e j) (by dsimp [e]; positivity))
  have happrox : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(noisyShiftTarget D z)^k - (m j).endpoint z k‖ ≤ e j := by
    intro j k hk hk0 z hz
    exact Classical.choose_spec (h (e j) (by dsimp [e]; positivity)) k hk hk0 z hz
  exact noisy_shift_physical_approx_sequence_impossible hq D hD m e he he0 happrox


end C153.NoisyShiftCover
