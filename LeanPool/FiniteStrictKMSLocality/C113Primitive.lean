/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113AllModeSpan
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NoncommRing

/-! The one-jump fixed algebra in C113 Appendix B.3. The KMS sandwich
intertwining transports the fixed algebra under the inverse sandwich's
similarity; no classification of finite-dimensional fixed algebras is needed. -/

@[expose] public section

open Matrix Function
open scoped Matrix ComplexOrder

namespace C113

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Heisenberg form with a single jump and left drift (C=iB-L^*L/2). -/
def oneJumpHeisenberg (C L X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  C * X + X * Cᴴ + Lᴴ * X * L

/-- Schrödinger form with the same jump and drift. -/
def oneJumpSchrodinger (C L X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Cᴴ * X + X * C + L * X * Lᴴ

omit [DecidableEq ι] in
theorem oneJumpHeisenberg_adjoint (C L X : Matrix ι ι ℂ) :
    oneJumpHeisenberg C L Xᴴ = (oneJumpHeisenberg C L X)ᴴ := by
  simp only [oneJumpHeisenberg, conjTranspose_add, conjTranspose_mul,
    conjTranspose_conjTranspose]
  noncomm_ring

theorem oneJumpHeisenberg_one (C L : Matrix ι ι ℂ)
    (hu : C + Cᴴ + Lᴴ * L = 0) : oneJumpHeisenberg C L 1 = 0 := by
  simpa [oneJumpHeisenberg] using hu

omit [DecidableEq ι] in
theorem trace_oneJumpSchrodinger (C L Y : Matrix ι ι ℂ)
    (hu : C + Cᴴ + Lᴴ * L = 0) : (oneJumpSchrodinger C L Y).trace = 0 := by
  calc
    (oneJumpSchrodinger C L Y).trace = ((C + Cᴴ + Lᴴ * L) * Y).trace := by
      simp only [oneJumpSchrodinger, add_mul, trace_add]
      rw [trace_mul_comm Y C, trace_mul_cycle L Y Lᴴ]
      abel
    _ = 0 := by simp [hu]

omit [DecidableEq ι] in
/-- The one-jump dissipation identity (B.6). -/
theorem oneJump_dissipation (C L X : Matrix ι ι ℂ)
    (hu : C + Cᴴ + Lᴴ * L = 0) :
    oneJumpHeisenberg C L (Xᴴ * X) -
      oneJumpHeisenberg C L Xᴴ * X - Xᴴ * oneJumpHeisenberg C L X =
      (L * X - X * L)ᴴ * (L * X - X * L) := by
  calc
    _ = (L * X - X * L)ᴴ * (L * X - X * L) -
        Xᴴ * (C + Cᴴ + Lᴴ * L) * X := by
      simp only [oneJumpHeisenberg, conjTranspose_sub, conjTranspose_mul]
      noncomm_ring
    _ = _ := by simp [hu]

private theorem fixed_commutes_jump (C L M N X : Matrix ι ι ℂ)
    (hM : Mᴴ = M) (hMN : M * N = 1)
    (hu : C + Cᴴ + Lᴴ * L = 0)
    (hK : ∀ Y, oneJumpSchrodinger C L (M * Y * M) = M * oneJumpHeisenberg C L Y * M)
    (hX : oneJumpHeisenberg C L X = 0) : Commute X L := by
  have hXd : oneJumpHeisenberg C L Xᴴ = 0 := by
    rw [oneJumpHeisenberg_adjoint, hX, conjTranspose_zero]
  have hd : oneJumpHeisenberg C L (Xᴴ * X) =
      (L * X - X * L)ᴴ * (L * X - X * L) := by
    simpa [hX, hXd] using oneJump_dissipation C L X hu
  have ht := trace_oneJumpSchrodinger C L (M * (Xᴴ * X) * M) hu
  rw [hK, hd] at ht
  have ht' : (((L * X - X * L) * M)ᴴ * ((L * X - X * L) * M)).trace = 0 := by
    simpa only [conjTranspose_mul, hM, Matrix.mul_assoc] using ht
  have hzero := trace_conjTranspose_mul_self_eq_zero_iff.mp ht'
  have hcomm : L * X - X * L = 0 := by
    simpa only [Matrix.mul_assoc, hMN, mul_one, zero_mul] using
      congrArg (fun Z : Matrix ι ι ℂ => Z * N) hzero
  exact (sub_eq_zero.mp hcomm).symm

omit [DecidableEq ι] in
private theorem fixed_commutes_drift_adjoint (C L X : Matrix ι ι ℂ)
    (hu : C + Cᴴ + Lᴴ * L = 0) (hX : oneJumpHeisenberg C L X = 0)
    (hL : Commute X L) : Commute X Cᴴ := by
  have he :
      oneJumpHeisenberg C L X - (C + Cᴴ + Lᴴ * L) * X = X * Cᴴ - Cᴴ * X := by
    simp only [oneJumpHeisenberg, Matrix.mul_assoc]
    rw [hL.eq]
    noncomm_ring
  rw [hX, hu, zero_mul, sub_zero] at he
  exact sub_eq_zero.mp he.symm

/-- Faithfulness, unitality and strict KMS symmetry force any fixed matrix to
commute with both jump factors and both drift factors. -/
theorem oneJump_fixed_commutes (C L M N X : Matrix ι ι ℂ)
    (hM : Mᴴ = M) (hMN : M * N = 1)
    (hu : C + Cᴴ + Lᴴ * L = 0)
    (hK : ∀ Y, oneJumpSchrodinger C L (M * Y * M) = M * oneJumpHeisenberg C L Y * M)
    (hX : oneJumpHeisenberg C L X = 0) :
    Commute X L ∧ Commute X Lᴴ ∧ Commute X C ∧ Commute X Cᴴ := by
  have hXd : oneJumpHeisenberg C L Xᴴ = 0 := by
    rw [oneJumpHeisenberg_adjoint, hX, conjTranspose_zero]
  have hL := fixed_commutes_jump C L M N X hM hMN hu hK hX
  have hLd := fixed_commutes_jump C L M N Xᴴ hM hMN hu hK hXd
  have hC := fixed_commutes_drift_adjoint C L X hu hX hL
  have hCd := fixed_commutes_drift_adjoint C L Xᴴ hu hXd hLd
  refine ⟨hL, ?_, ?_, hC⟩
  · simpa [commute_iff_eq, conjTranspose_mul] using
      congrArg Matrix.conjTranspose hLd.eq.symm
  · simpa [commute_iff_eq, conjTranspose_mul] using
      congrArg Matrix.conjTranspose hCd.eq.symm

/-- Inverse imaginary-time similarity preserves the fixed algebra. -/
theorem oneJump_fixed_similarity (C L M N X : Matrix ι ι ℂ)
    (hM : Mᴴ = M) (hMN : M * N = 1) (hNM : N * M = 1)
    (hu : C + Cᴴ + Lᴴ * L = 0)
    (hK : ∀ Y, oneJumpSchrodinger C L (M * Y * M) = M * oneJumpHeisenberg C L Y * M)
    (hX : oneJumpHeisenberg C L X = 0) : oneJumpHeisenberg C L (N * X * M) = 0 := by
  obtain ⟨hL, _, _, hCd⟩ := oneJump_fixed_commutes C L M N X hM hMN hu hK hX
  have hmodule (Y : Matrix ι ι ℂ) :
      oneJumpSchrodinger C L (X * Y) = X * oneJumpSchrodinger C L Y := by
    simp only [oneJumpSchrodinger, Matrix.mul_add, ← Matrix.mul_assoc]
    rw [hCd.eq, hL.eq]
  have hs : oneJumpSchrodinger C L (M * M) = 0 := by
    simpa [oneJumpHeisenberg_one C L hu] using hK (1 : Matrix ι ι ℂ)
  have h := hK (N * X * M)
  rw [show M * (N * X * M) * M = X * (M * M) by
      simp only [← Matrix.mul_assoc, hMN, one_mul],
    hmodule, hs, mul_zero] at h
  have hzero := congrArg (fun Z : Matrix ι ι ℂ => N * Z * N) h.symm
  simp only [← Matrix.mul_assoc, hNM, one_mul, mul_zero, zero_mul] at hzero
  simpa only [Matrix.mul_assoc, hMN, mul_one] using hzero

/-- Every observable fixed by the Heisenberg generator commutes with every
forward similarity iterate of the jump. -/
theorem oneJump_fixed_commutes_iterate (C L M N : Matrix ι ι ℂ)
    (hM : Mᴴ = M) (hMN : M * N = 1) (hNM : N * M = 1)
    (hu : C + Cᴴ + Lᴴ * L = 0)
    (hK : ∀ Y, oneJumpSchrodinger C L (M * Y * M) = M * oneJumpHeisenberg C L Y * M)
    (k : ℕ) (X : Matrix ι ι ℂ) (hX : oneJumpHeisenberg C L X = 0) :
    Commute X ((fun Y : Matrix ι ι ℂ => M * Y * N)^[k] L) := by
  induction k generalizing X with
  | zero =>
      simpa using (oneJump_fixed_commutes C L M N X hM hMN hu hK hX).1
  | succ k ih =>
      have h := ih (N * X * M) (oneJump_fixed_similarity C L M N X hM hMN hNM hu hK hX)
      rw [Function.iterate_succ_apply']
      rw [commute_iff_eq] at h ⊢
      have h' := congrArg (fun Z : Matrix ι ι ℂ => M * Z * N) h
      simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc M N, hMN, one_mul,
        ← Matrix.mul_assoc M N, mul_one] using h'

private noncomputable def modalSum {d : ℕ} (v : Fin d → Matrix ι ι ℂ) :
    (Fin d → ℂ) →ₗ[ℂ] Matrix ι ι ℂ where
  toFun z := ∑ j, z j • v j
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [mul_smul, Finset.smul_sum]

omit [DecidableEq ι] in
private theorem similarity_iterate_eq {d : ℕ} (M N : Matrix ι ι ℂ)
    (freq a : Fin d → ℂ) (v : Fin d → Matrix ι ι ℂ)
    (hv : ∀ j, M * v j * N = freq j • v j) (k : ℕ) :
    (fun Y : Matrix ι ι ℂ => M * Y * N)^[k] (∑ j, a j • v j) =
      ∑ j, (freq j ^ k * a j) • v j := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_smul, Matrix.smul_mul, hv, smul_smul, pow_succ, mul_right_comm]

/-- If a jump contains all distinct Gibbs-similarity modes, the commutant of
its similarity iterates is scalar whenever the modes generate the matrix algebra. -/
theorem scalar_of_commutes_similarity_iterates {d : ℕ} (L M N X : Matrix ι ι ℂ)
    (freq a : Fin d → ℂ) (v : Fin d → Matrix ι ι ℂ)
    (hf : Function.Injective freq) (ha : ∀ j, a j ≠ 0)
    (hv : ∀ j, M * v j * N = freq j • v j) (hL : L = ∑ j, a j • v j)
    (hgen : Algebra.adjoin ℂ (Set.range v) = ⊤)
    (hiter : ∀ k : ℕ, Commute X ((fun Y : Matrix ι ι ℂ => M * Y * N)^[k] L)) :
    X ∈ Set.range (Matrix.scalar ι) := by
  let A := Subalgebra.centralizer ℂ ({X} : Set (Matrix ι ι ℂ))
  let K := Submodule.comap (modalSum v) A.toSubmodule
  have htop : (⊤ : Submodule ℂ (Fin d → ℂ)) ≤ K := by
    rw [← all_modes_span freq a hf ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have h := hiter j.val
    rw [hL, similarity_iterate_eq M N freq a v hv] at h
    change modalSum v (fun i ↦ freq i ^ j.val * a i) ∈ A
    exact (Subalgebra.mem_centralizer_iff _).mpr
      (fun Y hY => (Set.mem_singleton_iff.mp hY).symm ▸ h.eq)
  have hmode (j : Fin d) : v j ∈ A := by
    classical
    let e : Fin d → ℂ := Pi.single j 1
    have h := htop (show e ∈ (⊤ : Submodule ℂ (Fin d → ℂ)) from trivial)
    change (∑ i, e i • v i) ∈ A at h
    have he : (∑ i, e i • v i) = v j := by
      rw [Finset.sum_eq_single j]
      · simp [e]
      · intro i _ hij
        simp [e, Pi.single_eq_of_ne hij]
      · simp
    rwa [he] at h
  have hA : (⊤ : Subalgebra ℂ (Matrix ι ι ℂ)) ≤ A := by
    rw [← hgen]
    exact Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hmode j)
  apply Matrix.mem_range_scalar_iff_commute_single'.mpr
  intro i j
  have h := hA (show Matrix.single i j 1 ∈ (⊤ : Subalgebra ℂ (Matrix ι ι ℂ)) from trivial)
  exact ((Subalgebra.mem_centralizer_iff _).mp h X (Set.mem_singleton X)).symm

/-- A one-jump strict-KMS generator has only scalar fixed observables if its
Gibbs similarity modes have distinct frequencies, every jump coefficient is
nonzero, and those modes generate the full matrix algebra. -/
theorem oneJump_fixed_scalar_of_all_modes {d : ℕ} (C L M N : Matrix ι ι ℂ)
    (hM : Mᴴ = M) (hMN : M * N = 1) (hNM : N * M = 1)
    (hu : C + Cᴴ + Lᴴ * L = 0)
    (hK : ∀ Y, oneJumpSchrodinger C L (M * Y * M) = M * oneJumpHeisenberg C L Y * M)
    (freq a : Fin d → ℂ) (v : Fin d → Matrix ι ι ℂ)
    (hf : Function.Injective freq) (ha : ∀ j, a j ≠ 0)
    (hv : ∀ j, M * v j * N = freq j • v j) (hL : L = ∑ j, a j • v j)
    (hgen : Algebra.adjoin ℂ (Set.range v) = ⊤)
    {X : Matrix ι ι ℂ} (hX : oneJumpHeisenberg C L X = 0) :
    X ∈ Set.range (Matrix.scalar ι) := by
  exact scalar_of_commutes_similarity_iterates L M N X freq a v hf ha hv hL hgen
    (fun k => oneJump_fixed_commutes_iterate C L M N hM hMN hNM hu hK k X hX)

end C113

end
