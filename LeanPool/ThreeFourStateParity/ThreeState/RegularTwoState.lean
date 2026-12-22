/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.AnalyticParityWinding

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Original C153 C.2: two-state recurrence and entrance normalization -/

@[expose] public section

noncomputable section
open Matrix Polynomial Set Finset Filter
open scoped Topology BigOperators Matrix.Norms.Operator

namespace C153.RegularTwoState
open C153.AnnularLogLift

/-- The complex vector space of the two slow coordinates. -/
abbrev Vec := Fin 2 → ℂ
/-- The two-by-two complex matrix ring for the effective generator. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- The unnormalized scalar observation c A w. Neither row nor entrance is
assumed to be a probability vector. -/
def observe (c w : Vec) (A : Mat) : ℂ := c ⬝ᵥ (A *ᵥ w)

/-- The actual regular effective samples are c exp(nG) w. -/
def sample (c w : Vec) (G : Mat) (n : ℕ) : ℂ :=
  observe c w (NormedSpace.exp (n • G))

theorem observe_add (c w : Vec) (A B : Mat) :
    observe c w (A + B) = observe c w A + observe c w B := by
  simp [observe, Matrix.add_mulVec, dotProduct_add]

theorem observe_sub (c w : Vec) (A B : Mat) :
    observe c w (A - B) = observe c w A - observe c w B := by
  simp [observe, Matrix.sub_mulVec, dotProduct_sub]

theorem observe_smul (c w : Vec) (a : ℂ) (A : Mat) :
    observe c w (a • A) = a * observe c w A := by
  simp [observe, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

@[simp] theorem observe_zero (c w : Vec) : observe c w 0 = 0 := by simp [observe]

@[simp] theorem sample_zero (c w : Vec) (G : Mat) : sample c w G 0 = c ⬝ᵥ w := by
  simp [sample, observe]

theorem sample_eq_power (c w : Vec) (G : Mat) (n : ℕ) :
    sample c w G n = observe c w ((NormedSpace.exp G) ^ n) := by
  rw [sample, Matrix.exp_nsmul]

theorem sample_one (c w : Vec) (G : Mat) :
    sample c w G 1 = observe c w (NormedSpace.exp G) := by simp [sample]

theorem quadratic_cayley_hamilton (M : Mat) :
    M^2 - M.trace • M + M.det • (1 : Mat) = 0 := by
  have h := Matrix.aeval_self_charpoly M
  rw [Matrix.charpoly_fin_two] at h
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul] at h
  exact h

/-- The literal degree-two recurrence is valid even for repeated roots,
and for arbitrary observation and entrance. -/
theorem observed_sample_recurrence (c w : Vec) (G : Mat) (n : ℕ) :
    sample c w G (n+2) - (NormedSpace.exp G).trace * sample c w G (n+1) +
      (NormedSpace.exp G).det * sample c w G n = 0 := by
  let M : Mat := NormedSpace.exp G
  have h := congrArg (fun A : Mat => A * M ^ n) (quadratic_cayley_hamilton M)
  simp only [add_mul, sub_mul, Algebra.smul_mul_assoc, one_mul, zero_mul] at h
  have hc := congrArg (observe c w) h
  simp only [observe_add, observe_sub, observe_smul, observe_zero] at hc
  simp only [sample_eq_power, ← show M = NormedSpace.exp G from rfl]
  rw [← pow_add M 2 n, ← pow_succ' M n] at hc
  simpa only [Nat.add_comm] using hc

theorem determinant_scalar_minus (M : Mat) (p : ℂ) :
    (Matrix.scalar (Fin 2) p - M).det = p ^ 2 - M.trace * p + M.det := by
  rw [← Matrix.eval_charpoly, Matrix.charpoly_fin_two]
  simp

/-- From the n=1 recurrence, before assuming cw=1 or p≠0, retain
the exact factor p in the manuscript's determinant residual. -/
theorem sample_determinant_product (c w : Vec) (G : Mat)
    (h₂ : sample c w G 2 = sample c w G 1 ^ 2)
    (h₃ : sample c w G 3 = sample c w G 1 ^ 3) :
    sample c w G 1 * (Matrix.scalar (Fin 2) (sample c w G 1) - NormedSpace.exp G).det = 0 := by
  have h := observed_sample_recurrence c w G 1
  change sample c w G 3 - (NormedSpace.exp G).trace * sample c w G 2 +
    (NormedSpace.exp G).det * sample c w G 1 = 0 at h
  rw [h₂, h₃] at h
  rw [determinant_scalar_minus]
  linear_combination h

/-- After the determinant vanishes, the n=0 recurrence and invertibility
of exp(G) force the actual observation/entrance product to be one. -/
theorem observation_entrance_one_of_determinant (c w : Vec) (G : Mat)
    (h₂ : sample c w G 2 = sample c w G 1 ^ 2)
    (hdet : (Matrix.scalar (Fin 2) (sample c w G 1) - NormedSpace.exp G).det = 0) :
    c ⬝ᵥ w = 1 := by
  have h := observed_sample_recurrence c w G 0
  change sample c w G 2 - (NormedSpace.exp G).trace * sample c w G 1 +
    (NormedSpace.exp G).det * sample c w G 0 = 0 at h
  rw [h₂, sample_zero] at h
  rw [determinant_scalar_minus] at hdet
  have hdiff : (NormedSpace.exp G).det * (c ⬝ᵥ w - 1) = 0 := by
    linear_combination h - hdet
  have hunit := (Matrix.isUnit_iff_isUnit_det (NormedSpace.exp G)).mp (Matrix.isUnit_exp G)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hunit.ne_zero)

/-- Select one matrix entry as a continuous complex-linear functional. -/
def entry (i j : Fin 2) : Mat →L[ℂ] ℂ :=
  ({ toFun := fun M => M i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Mat →ₗ[ℂ] ℂ).toContinuousLinearMap

@[simp] theorem entry_apply (i j : Fin 2) (M : Mat) : entry i j M = M i j := rfl

theorem analyticAt_matrix_of_entries (A : ℂ → Mat) (z : ℂ)
    (h : ∀ i j, AnalyticAt ℂ (fun v => A v i j) z) : AnalyticAt ℂ A z := by
  have hA : A = fun v => ∑ i : Fin 2, ∑ j : Fin 2, A v i j • Matrix.single i j (1 : ℂ) := by
    funext v
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single (A v)
  rw [hA]
  exact Finset.analyticAt_fun_sum _ (fun i _ => Finset.analyticAt_fun_sum _
    (fun j _ => (h i j).smul analyticAt_const))

theorem exp_scaled_analyticAt (G : ℂ → Mat) (z : ℂ)
    (h : ∀ i j, AnalyticAt ℂ (fun v => G v i j) z) (n : ℕ) :
    AnalyticAt ℂ (fun v => NormedSpace.exp (n • G v)) z := by
  have hG := analyticAt_matrix_of_entries G z h
  have hscale : AnalyticAt ℂ (fun v => n • G v) z := by
    simp only [← Nat.cast_smul_eq_nsmul ℂ]
    exact (analyticAt_const (v := (n : ℂ))).fun_smul hG
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) (n • G z)).comp (f := fun v => n • G v) hscale

theorem exp_scaled_entry_analyticAt (G : ℂ → Mat) (z : ℂ)
    (h : ∀ i j, AnalyticAt ℂ (fun v => G v i j) z) (n : ℕ) (i j : Fin 2) :
    AnalyticAt ℂ (fun v => NormedSpace.exp (n • G v) i j) z := by
  have hE := exp_scaled_analyticAt G z h n
  have he : AnalyticAt ℂ (fun v => entry i j (NormedSpace.exp (n • G v))) z :=
    ((entry i j).analyticAt _).comp hE
  simpa only [entry_apply] using he

theorem effective_sample_analyticAt (G : ℂ → Mat) (c w : ℂ → Vec) (z : ℂ)
    (hG : ∀ i j, AnalyticAt ℂ (fun v => G v i j) z)
    (hc : ∀ i, AnalyticAt ℂ (fun v => c v i) z)
    (hw : ∀ j, AnalyticAt ℂ (fun v => w v j) z) (n : ℕ) :
    AnalyticAt ℂ (fun v => sample (c v) (w v) (G v) n) z := by
  unfold sample observe
  simp only [dotProduct, Matrix.mulVec_apply, dotProduct]
  apply Finset.analyticAt_fun_sum
  intro i _
  apply AnalyticAt.mul (hc i)
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (exp_scaled_entry_analyticAt G z hG n i j).mul (hw j)

theorem effective_determinant_analyticAt (G : ℂ → Mat) (p : ℂ → ℂ) (z : ℂ)
    (hG : ∀ i j, AnalyticAt ℂ (fun v => G v i j) z)
    (hp : AnalyticAt ℂ p z) :
    AnalyticAt ℂ (fun v => (Matrix.scalar (Fin 2) (p v) - NormedSpace.exp (G v)).det) z := by
  have hE (i j : Fin 2) : AnalyticAt ℂ (fun v => NormedSpace.exp (G v) i j) z := by
    simpa only [one_nsmul] using exp_scaled_entry_analyticAt G z hG 1 i j
  have hM (i j : Fin 2) : AnalyticAt ℂ (fun v =>
      (Matrix.scalar (Fin 2) (p v) - NormedSpace.exp (G v)) i j) z := by
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq] using
        hp.fun_sub (hE i i)
    · simpa only [Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ hij, zero_sub] using
        (hE i j).fun_neg
  simp only [Matrix.det_fin_two]
  exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))

theorem circle_mem_annulus {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ = 1) :
    z ∈ annulus ρ := by
  change Real.exp (-ρ) < ‖z‖ ∧ ‖z‖ < Real.exp ρ
  rw [hz, ← Real.exp_zero]
  exact ⟨Real.exp_lt_exp.mpr (neg_lt_zero.mpr hρ), Real.exp_lt_exp.mpr hρ⟩

theorem annulus_preconnected (ρ : ℝ) : IsPreconnected (annulus ρ) := by
  have heq : Complex.exp '' strip ρ = annulus ρ := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact exp_mem_annulus ht
    · intro hz
      have hz0 : z ≠ 0 := by
        intro h
        subst z
        exact (not_lt_of_ge (Real.exp_pos (-ρ)).le) (by simpa using hz.1)
      have hnorm := norm_pos_iff.mpr hz0
      refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
      change -ρ < (Complex.log z).re ∧ (Complex.log z).re < ρ
      rw [Complex.log_re]
      exact ⟨(Real.lt_log_iff_exp_lt hnorm).mpr hz.1, (Real.log_lt_iff_lt_exp hnorm).mpr hz.2⟩
  rw [← heq]
  exact (strip_convex ρ).isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn

/-- C.2's annular conclusion: exact n=2,3 sample powers and one nonzero
parity value imply that p is a nonvanishing, actual exponential eigenvalue
on the whole annulus, and the reconstructed scalar normalization is cw=1. -/
theorem regular_two_state_normalization {ρ : ℝ} (hρ : 0 < ρ)
    (G : ℂ → Mat) (c w : ℂ → Vec)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (annulus ρ))
    (hc : ∀ i, AnalyticOnNhd ℂ (fun z => c z i) (annulus ρ))
    (hw : ∀ i, AnalyticOnNhd ℂ (fun z => w z i) (annulus ρ))
    (h₂ : ∀ z ∈ annulus ρ, sample (c z) (w z) (G z) 2 = sample (c z) (w z) (G z) 1 ^ 2)
    (h₃ : ∀ z ∈ annulus ρ, sample (c z) (w z) (G z) 3 = sample (c z) (w z) (G z) 1 ^ 3)
    (hpar : sample (c (-1)) (w (-1)) (G (-1)) 1 ≠ 0) :
    ∀ z ∈ annulus ρ,
      (Matrix.scalar (Fin 2) (sample (c z) (w z) (G z) 1) - NormedSpace.exp (G z)).det = 0 ∧
      sample (c z) (w z) (G z) 1 ≠ 0 ∧ c z ⬝ᵥ w z = 1 := by
  let p : ℂ → ℂ := fun z => sample (c z) (w z) (G z) 1
  let D : ℂ → ℂ := fun z => (Matrix.scalar (Fin 2) (p z) - NormedSpace.exp (G z)).det
  have hp : AnalyticOnNhd ℂ p (annulus ρ) :=
    fun z hz => effective_sample_analyticAt G c w z (fun i j => hG i j z hz)
      (fun i => hc i z hz) (fun i => hw i z hz) 1
  have hD : AnalyticOnNhd ℂ D (annulus ρ) :=
    fun z hz => effective_determinant_analyticAt G p z (fun i j => hG i j z hz) (hp z hz)
  have hprod (z : ℂ) (hz : z ∈ annulus ρ) : p z * D z = 0 :=
    sample_determinant_product (c z) (w z) (G z) (h₂ z hz) (h₃ z hz)
  have hD0 : ∀ z ∈ annulus ρ, D z = 0 := by
    rcases hp.eq_zero_or_eq_zero_of_mul_eq_zero hD hprod (annulus_preconnected ρ) with h | h
    · exact False.elim (hpar (h (-1) (circle_mem_annulus hρ (by norm_num))))
    · exact h
  intro z hz
  have hd := hD0 z hz
  exact ⟨hd, C153.C4.exponential_eigenvalue_ne_zero (G z) (p z) hd,
    observation_entrance_one_of_determinant (c z) (w z) (G z) (h₂ z hz) hd⟩

/-- The downstream regular-case contradiction under its exact analytic
hypotheses. In particular it needs no assumption of mass 1 at z=1. -/
theorem regular_two_state_negative_parity_impossible {ρ : ℝ} (hρ : 0 < ρ)
    (G : ℂ → Mat) (c w : ℂ → Vec)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (annulus ρ))
    (hc : ∀ i, AnalyticOnNhd ℂ (fun z => c z i) (annulus ρ))
    (hw : ∀ i, AnalyticOnNhd ℂ (fun z => w z i) (annulus ρ))
    (h₂ : ∀ z ∈ annulus ρ, sample (c z) (w z) (G z) 2 = sample (c z) (w z) (G z) 1 ^ 2)
    (h₃ : ∀ z ∈ annulus ρ, sample (c z) (w z) (G z) 3 = sample (c z) (w z) (G z) 1 ^ 3)
    (hconj : ∀ z : ℂ, ‖z‖ = 1 →
      sample (c (star z)) (w (star z)) (G (star z)) 1 = star (sample (c z) (w z) (G z) 1))
    (hpos : 0 ≤ (sample (c 1) (w 1) (G 1) 1).re)
    (hneg : (sample (c (-1)) (w (-1)) (G (-1)) 1).re < 0) : False := by
  let p : ℂ → ℂ := fun z => sample (c z) (w z) (G z) 1
  have hp : AnalyticOnNhd ℂ p (annulus ρ) :=
    fun z hz => effective_sample_analyticAt G c w z (fun i j => hG i j z hz)
      (fun i => hc i z hz) (fun i => hw i z hz) 1
  have hne : p (-1) ≠ 0 := by
    intro e
    have he := congrArg Complex.re e
    exact (ne_of_lt hneg) he
  have hn := regular_two_state_normalization hρ G c w hG hc hw h₂ h₃ hne
  exact C153.C4.analytic_exp_eigenvalue_negative_parity_impossible hρ G p hG hp
    (fun z hz => (hn z hz).1) hconj hpos hneg

end C153.RegularTwoState

namespace C153.MovingC3

open C153.RegularTwoState

/-- The matrix unit occupying the first slow diagonal. -/
def axis00 : Mat := Matrix.single 0 0 (1:ℂ)

end C153.MovingC3
