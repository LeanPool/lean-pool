/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113KMSCompletion

/-!
The faithful-stationary fixed-algebra interface used in DRE20/BR12 §4.
This is a theorem about the actual finite GKSL expressions in C113KMSCompletion.
It assumes neither sector primitivity, a proposed fixed algebra, nor a spectral gap.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace C113

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- One summand of the actual Heisenberg GKSL dissipator. -/
noncomputable def gkslDissipator (J X : Matrix n n ℂ) : Matrix n n ℂ :=
  Jᴴ * X * J - (1 / 2 : ℂ) • (Jᴴ * J * X + X * (Jᴴ * J))

omit [DecidableEq n] in
lemma generatorAdjoint_eq_hamiltonian_add_sum (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    generatorAdjoint B L X =
      Complex.I • (B * X - X * B) + ∑ a, gkslDissipator (L a) X := by
  unfold generatorAdjoint noiseAdjoint jumpIntensity gkslDissipator
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib]
  simp only [Matrix.sum_mul, Matrix.mul_sum]
  abel

omit [DecidableEq n] in
/-- The GKSL adjoint preserves adjoints when its Hamiltonian is Hermitian. -/
lemma generatorAdjoint_conjTranspose {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    generatorAdjoint B L Xᴴ = (generatorAdjoint B L X)ᴴ := by
  rw [generatorAdjoint_drift hB, generatorAdjoint_drift hB]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, noiseAdjoint, Matrix.conjTranspose_sum,
    Matrix.mul_assoc]
  abel

omit [DecidableEq n] in
/-- The carré-du-champ identity for one jump, proved by expansion. -/
lemma gkslDissipator_carre (J X : Matrix n n ℂ) :
    gkslDissipator J (Xᴴ * X) - gkslDissipator J Xᴴ * X -
        Xᴴ * gkslDissipator J X =
      (J * X - X * J)ᴴ * (J * X - X * J) := by
  simp only [gkslDissipator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    mul_sub, sub_mul, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, Matrix.mul_assoc]
  module

omit [DecidableEq n] in
/-- Actual finite GKSL carré-du-champ identity; no fixed-algebra hypothesis. -/
theorem generatorAdjoint_carre (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    generatorAdjoint B L (Xᴴ * X) - generatorAdjoint B L Xᴴ * X -
        Xᴴ * generatorAdjoint B L X =
      ∑ a, (L a * X - X * L a)ᴴ * (L a * X - X * L a) := by
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun a _ ↦ gkslDissipator_carre (L a) X)
  simp only [Finset.sum_sub_distrib] at hsum
  rw [← hsum]
  simp only [generatorAdjoint_eq_hamiltonian_add_sum, add_mul, mul_add,
    Matrix.sum_mul, Matrix.mul_sum, smul_mul_assoc, mul_smul_comm,
    mul_sub, sub_mul, Matrix.mul_assoc, smul_sub]
  module

omit [DecidableEq n] in
/-- Faithful-state weighted Gram traces are nonnegative. -/
lemma faithful_trace_gram_nonneg {ρ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (A : Matrix n n ℂ) : 0 ≤ Matrix.trace (ρ * (Aᴴ * A)) := by
  have h := (hρ.posSemidef.mul_mul_conjTranspose_same A).trace_nonneg
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact h

omit [DecidableEq n] in
/-- Faithfulness: a weighted Gram trace vanishes only for the zero matrix. -/
lemma faithful_trace_gram_eq_zero_iff {ρ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (A : Matrix n n ℂ) : Matrix.trace (ρ * (Aᴴ * A)) = 0 ↔ A = 0 := by
  classical
  constructor
  · intro ht
    let S : Matrix n n ℂ := CFC.sqrt ρ
    have hS₀ : S.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
    have hS : S.PosDef := hS₀.posDef_iff_isUnit.mpr <|
      (CFC.isUnit_sqrt_iff _ hρ.posSemidef.nonneg).mpr hρ.isUnit
    have hSS : S * S = ρ := CFC.sqrt_mul_sqrt_self _ hρ.posSemidef.nonneg
    have ht' : Matrix.trace ((A * S)ᴴ * (A * S)) = 0 := by
      calc
        Matrix.trace ((A * S)ᴴ * (A * S)) = Matrix.trace (S * (Aᴴ * A) * S) := by
          simp only [Matrix.conjTranspose_mul, hS.isHermitian.eq, Matrix.mul_assoc]
        _ = Matrix.trace ((Aᴴ * A) * (S * S)) := by
          exact (Matrix.trace_mul_cycle S (Aᴴ * A) S).trans (Matrix.trace_mul_comm _ _)
        _ = Matrix.trace (ρ * (Aᴴ * A)) := by rw [hSS, Matrix.trace_mul_comm]
        _ = 0 := ht
    have hAS : A * S = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ht'
    let _ := hS.isUnit.invertible
    have hh := congrArg (fun Z : Matrix n n ℂ ↦ Z * S⁻¹) hAS
    simpa [Matrix.mul_assoc] using hh
  · rintro rfl
    simp

omit [DecidableEq n] in
/-- Actual forward stationarity implies vanishing of every Heisenberg expectation. -/
lemma stationary_trace_generatorAdjoint {B ρ : Matrix n n ℂ}
    (hB : B.IsHermitian) (L : k → Matrix n n ℂ)
    (hstat : generator B L ρ = 0) (Y : Matrix n n ℂ) :
    Matrix.trace (ρ * generatorAdjoint B L Y) = 0 := by
  have h := generator_hilbertSchmidt hB L ρ Yᴴ
  rw [hstat, mul_zero, Matrix.trace_zero,
    generatorAdjoint_conjTranspose hB, Matrix.conjTranspose_conjTranspose] at h
  rw [Matrix.trace_mul_comm]
  exact h.symm

omit [DecidableEq n] in
/-- A fixed observable commutes with each jump, derived from carré-du-champ and faithfulness. -/
theorem fixed_commutes_jumps {B ρ : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (hρ : ρ.PosDef) (hstat : generator B L ρ = 0)
    {X : Matrix n n ℂ} (hX : generatorAdjoint B L X = 0) :
    ∀ a, L a * X = X * L a := by
  have hXstar : generatorAdjoint B L Xᴴ = 0 := by
    rw [generatorAdjoint_conjTranspose hB, hX, Matrix.conjTranspose_zero]
  have hc := generatorAdjoint_carre B L X
  rw [hX, hXstar, zero_mul, mul_zero, sub_zero, sub_zero] at hc
  have hs : (∑ a, Matrix.trace (ρ *
      ((L a * X - X * L a)ᴴ * (L a * X - X * L a)))) = 0 := by
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← hc]
    exact stationary_trace_generatorAdjoint hB L hstat _
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a (_ : a ∈ Finset.univ) ↦ faithful_trace_gram_nonneg hρ
      (L a * X - X * L a))).mp hs
  intro a
  exact sub_eq_zero.mp <| (faithful_trace_gram_eq_zero_iff hρ _).mp (hz a (Finset.mem_univ a))

omit [DecidableEq n] in
lemma gkslDissipator_eq_zero_of_commutes (J X : Matrix n n ℂ)
    (hJ : J * X = X * J) (hJstar : Jᴴ * X = X * Jᴴ) :
    gkslDissipator J X = 0 := by
  have hQ : Jᴴ * J * X = X * (Jᴴ * J) := by
    calc
      Jᴴ * J * X = Jᴴ * (J * X) := Matrix.mul_assoc _ _ _
      _ = Jᴴ * (X * J) := by rw [hJ]
      _ = (Jᴴ * X) * J := (Matrix.mul_assoc _ _ _).symm
      _ = (X * Jᴴ) * J := by rw [hJstar]
      _ = X * (Jᴴ * J) := Matrix.mul_assoc _ _ _
  have hN : Jᴴ * X * J = X * (Jᴴ * J) := by rw [hJstar, Matrix.mul_assoc]
  rw [gkslDissipator, hQ, hN]
  module

omit [DecidableEq n] in
/-- On the commutant of the jumps and their adjoints, only the Hamiltonian remains. -/
lemma generatorAdjoint_eq_hamiltonian_of_commutes (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (X : Matrix n n ℂ)
    (hL : ∀ a, L a * X = X * L a) (hLstar : ∀ a, (L a)ᴴ * X = X * (L a)ᴴ) :
    generatorAdjoint B L X = Complex.I • (B * X - X * B) := by
  rw [generatorAdjoint_eq_hamiltonian_add_sum]
  simp only [gkslDissipator_eq_zero_of_commutes _ _ (hL _) (hLstar _),
    Finset.sum_const_zero, add_zero]

omit [DecidableEq n] in
/-- Faithful finite GKSL fixed-algebra characterization used by DRE20 §4.
The stationary state is an actual positive-definite matrix satisfying the actual
forward GKSL equation. No desired fixed algebra, gap, or sector conclusion is assumed. -/
theorem generatorAdjoint_fixed_iff_commutes {B ρ : Matrix n n ℂ}
    (hB : B.IsHermitian) (L : k → Matrix n n ℂ) (hρ : ρ.PosDef)
    (hstat : generator B L ρ = 0) (X : Matrix n n ℂ) :
    generatorAdjoint B L X = 0 ↔
      B * X = X * B ∧ (∀ a, L a * X = X * L a) ∧
        (∀ a, (L a)ᴴ * X = X * (L a)ᴴ) := by
  constructor
  · intro hX
    have hL := fixed_commutes_jumps hB L hρ hstat hX
    have hXstar : generatorAdjoint B L Xᴴ = 0 := by
      rw [generatorAdjoint_conjTranspose hB, hX, Matrix.conjTranspose_zero]
    have hLs := fixed_commutes_jumps hB L hρ hstat hXstar
    have hLstar : ∀ a, (L a)ᴴ * X = X * (L a)ᴴ := by
      intro a
      have h := congrArg Matrix.conjTranspose (hLs a)
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h.symm
    rw [generatorAdjoint_eq_hamiltonian_of_commutes B L X hL hLstar] at hX
    have hcomm : B * X - X * B = 0 := by
      exact (smul_eq_zero.mp hX).resolve_left Complex.I_ne_zero
    exact ⟨sub_eq_zero.mp hcomm, hL, hLstar⟩
  · rintro ⟨hBX, hL, hLstar⟩
    rw [generatorAdjoint_eq_hamiltonian_of_commutes B L X hL hLstar, hBX,
      sub_self, smul_zero]


end C113
