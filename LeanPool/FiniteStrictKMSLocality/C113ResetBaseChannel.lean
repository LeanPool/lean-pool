/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113GKSLChannel

/-! Literal source base K and reset-added G are genuine CPTP evolutions.
Trace norm, contraction, uniqueness and mixing are not concluded here. -/

@[expose] public section

noncomputable section
open Matrix
open scoped C113 ComplexOrder MatrixOrder BigOperators Matrix.Norms.Elementwise
namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

omit [DecidableEq n] in
theorem generator_sum_jumps {j : Type*} [Fintype j]
    (B D : Matrix n n ℂ) (L : k → Matrix n n ℂ) (J : j → Matrix n n ℂ)
    (X : Matrix n n ℂ) :
    generator (B + D) (Sum.elim L J) X = generator B L X + generator D J X := by
  simp only [generator, noiseMap, jumpIntensity, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Matrix.add_mul, Matrix.mul_add]
  module

omit [DecidableEq n] in
theorem generator_sqrt_scale (B : Matrix n n ℂ) (L : k → Matrix n n ℂ)
    {a : ℝ} (ha : 0 ≤ a) (X : Matrix n n ℂ) :
    generator ((a : ℂ) • B) (fun j => (Real.sqrt a : ℂ) • L j) X =
      (a : ℂ) • generator B L X := by
  have hs : (Real.sqrt a : ℂ)^2 = (a : ℂ) := by exact_mod_cast Real.sq_sqrt ha
  simp only [generator, noiseMap, jumpIntensity, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← pow_two, hs, ← Finset.smul_sum]
  module

/-- The base jump family combined with the scaled reset jumps. -/
def resetBaseJumps (d : n → ℝ) (L : k → Matrix n n ℂ) (a : ℝ) :
    Unit ⊕ k → Matrix n n ℂ :=
  Sum.elim (fun _ => diagonalHamiltonian d) (fun j => (Real.sqrt a : ℂ) • L j)

theorem gibbsResetBase_actual_gksl (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ) {a : ℝ} (ha : 0 ≤ a) :
    gibbsResetBase β E d L a = gkslOperator
      ((a : ℂ) • thermalCompletion (gibbsMass β E) (jumpIntensity L))
      (resetBaseJumps d L a) := by
  apply ContinuousLinearMap.ext
  intro X
  rw [gkslOperator_apply, resetBaseJumps,
    ← zero_add ((a : ℂ) • thermalCompletion (gibbsMass β E) (jumpIntensity L)),
    generator_sum_jumps, generator_sqrt_scale _ _ ha]
  rfl

theorem gibbsResetBase_exponential_amplification_cptp [Nonempty n] {m : Type*}
    [Fintype m] (β : ℝ) (E d : n → ℝ) (L : k → Matrix n n ℂ)
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    (matrixAmplification
      (NormedSpace.exp ((t : ℂ) • gibbsResetBase β E d L a) :
        Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X).PosSemidef ∧
      Matrix.trace (matrixAmplification
        (NormedSpace.exp ((t : ℂ) • gibbsResetBase β E d L a) :
          Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X) = Matrix.trace X := by
  rw [gibbsResetBase_actual_gksl β E d L ha]
  exact gksl_exponential_amplification_cptp
    ((thermalCompletion_hermitian _ (jumpIntensity_hermitian L)).smul
      (by change star (a : ℂ) = (a : ℂ); exact Complex.conj_ofReal a)) _ ht hX

theorem gibbsResetGenerator_exponential_amplification_cptp [Nonempty n] {m : Type*}
    [Fintype m] (β : ℝ) (E d : n → ℝ) (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    (matrixAmplification
      (NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) :
        Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X).PosSemidef ∧
      Matrix.trace (matrixAmplification
        (NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) :
          Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X) = Matrix.trace X := by
  rw [gibbs_reset_semigroup_identity β E d L hL t a]
  let F : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := NormedSpace.exp ((t : ℂ) • gibbsResetBase β E d L a)
  have he : 0 ≤ (Real.exp (-a * t) : ℂ) := by exact_mod_cast (Real.exp_pos (-a*t)).le
  have he1 : 0 ≤ 1 - (Real.exp (-a * t) : ℂ) := by
    exact_mod_cast sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith : -a*t ≤ 0))
  have hbase := gibbsResetBase_exponential_amplification_cptp β E d L ht ha hX
  have hreset := gibbs_reset_amplification_cptp β E hX
  have hm : matrixAmplification
      ((Real.exp (-a*t) : ℂ) • F + (1-(Real.exp (-a*t) : ℂ)) •
        resetProjection (diagonalGibbs β E) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X =
      (Real.exp (-a*t) : ℂ) • matrixAmplification F X +
        (1 - (Real.exp (-a * t) : ℂ)) •
          matrixAmplification (resetProjection (diagonalGibbs β E)) X := by
    ext b c
    rfl
  rw [hm]
  constructor
  · exact (hbase.1.smul he).add (hreset.1.smul he1)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hbase.2, hreset.2]
    simp only [smul_eq_mul]
    ring

/-- The source's actual centered positive-square-root lift discharges its own
modular hypotheses. No CP or desired semigroup assumption is supplied. -/
theorem positive_intensity_reset_exponential_cptp [Nonempty n] {m : Type*}
    [Fintype m] (β : ℝ) (E d : n → ℝ)
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    let L := fun _ : Unit => centeredLift (modularDiagonal (gibbsMass β E)) Q
    (matrixAmplification
      (NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) :
        Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X).PosSemidef ∧
      Matrix.trace (matrixAmplification
        (NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) :
          Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X) = Matrix.trace X := by
  exact gibbsResetGenerator_exponential_amplification_cptp β E d _
    (fun _ => centeredLift_modular
      (modularDiagonal_posDef (gibbsMass β E) (fun i => Real.exp_pos _)) hQ.posSemidef)
    ht ha hX

end C113
