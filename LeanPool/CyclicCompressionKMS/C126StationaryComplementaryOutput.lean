/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic

/-!
C126 / Original section 3 / DRE1 section 3.4.

The algebra is over arbitrary finite, possibly differently sized, blocks.
The existence of the stationary/noiseless normal form is an upstream theorem;
it is not established or silently assumed as a conclusion here.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace C126StationaryComplementaryOutput

section ActualComplement

variable {H E : Type*} [Fintype H]

/-- The ordinary Kraus complementary-output matrix, with row alpha/column beta. -/
def krausComplement (K : E → Matrix H H ℂ) (x : Matrix H H ℂ) : Matrix E E ℂ :=
  Matrix.of fun α β => Matrix.trace (K α * x * (K β)ᴴ)

/-- Matrix of V : H → H ⊗ E, in output basis (system, environment). -/
def krausDilation (K : E → Matrix H H ℂ) : Matrix (H × E) H ℂ :=
  Matrix.of fun ji i => K ji.2 ji.1 i

/-- Partial trace over the output system, leaving the environment indices. -/
def traceSystem (z : Matrix (H × E) (H × E) ℂ) : Matrix E E ℂ :=
  Matrix.of fun α β => ∑ j, z (j, α) (j, β)

/-- This identifies the actual dilation partial trace; it is not an assumed
equality of the two stationary outputs of interest. Kraus normalization is
unneeded for this algebraic identity; it makes V an isometry in a channel model. -/
theorem traceSystem_dilation_eq_krausComplement
    (K : E → Matrix H H ℂ) (x : Matrix H H ℂ) :
    traceSystem (krausDilation K * x * (krausDilation K)ᴴ) =
      krausComplement K x := by
  ext α β
  rfl

end ActualComplement

section ActualTargetPostprocessing

variable {H T F : Type*} [Fintype H] [Fintype F]

/-- Fixed partial trace over an ancillary factor of the actual environment. -/
def traceAncilla (z : Matrix (T × F) (T × F) ℂ) : Matrix T T ℂ :=
  Matrix.of fun t u => ∑ f, z (t, f) (u, f)

/-- Actual target marginal of a dilation with output factors H, T, F.
For a mixed consumed source, F may include its purifier as well as discarded
Stinespring degrees of freedom. -/
def targetOutput
    (W : Matrix (H × (T × F)) H ℂ) (x : Matrix H H ℂ) : Matrix T T ℂ :=
  Matrix.of fun t u => ∑ h, ∑ f,
    (W * x * Wᴴ) (h, (t, f)) (h, (u, f))

/-- The actual target/complement factorization is a finite partial-trace
identity. Only interchange of two finite sums is used. -/
theorem targetOutput_eq_traceAncilla_traceSystem
    (W : Matrix (H × (T × F)) H ℂ) (x : Matrix H H ℂ) :
    targetOutput W x = traceAncilla (traceSystem (W * x * Wᴴ)) := by
  ext t u
  change (∑ h, ∑ f, (W * x * Wᴴ) (h, (t, f)) (h, (u, f))) =
    ∑ f, ∑ h, (W * x * Wᴴ) (h, (t, f)) (h, (u, f))
  exact Finset.sum_comm

theorem targetOutput_krausDilation_eq_postprocessing
    (K : (T × F) → Matrix H H ℂ) (x : Matrix H H ℂ) :
    targetOutput (krausDilation K) x = traceAncilla (krausComplement K x) := by
  rw [targetOutput_eq_traceAncilla_traceSystem,
    traceSystem_dilation_eq_krausComplement]

end ActualTargetPostprocessing

/-- The recurrent index set decomposed into blocks with a left and a right coordinate. -/
abbrev RecurrentIndex {A : Type*} (L R : A → Type*) := Σ a, L a × R a

section Blocks

variable {A E : Type*} {L R : A → Type*}
variable [Fintype A] [DecidableEq A] [Fintype E]
variable [∀ a, Fintype (L a)] [∀ a, Fintype (R a)]
variable [∀ a, DecidableEq (L a)] [∀ a, DecidableEq (R a)]

/-- Explicit block input. Stationarity is supplied by the upstream normal form. -/
def stationaryInput
    (X : ∀ a, Matrix (L a) (L a) ℂ)
    (ξ : ∀ a, Matrix (R a) (R a) ℂ) :
    Matrix (RecurrentIndex L R) (RecurrentIndex L R) ℂ :=
  Matrix.blockDiagonal' fun a => X a ⊗ₖ ξ a

variable (L) in
/-- Explicit noiseless Kraus family, retaining a common environment index. -/
def noiselessKraus
    (k : E → ∀ a, Matrix (R a) (R a) ℂ) :
    E → Matrix (RecurrentIndex L R) (RecurrentIndex L R) ℂ :=
  fun α => Matrix.blockDiagonal' fun a => (1 : Matrix (L a) (L a) ℂ) ⊗ₖ k α a

/-- The environment output for the blockwise stationary input and the specified noiseless Kraus
family. -/
def stationaryComplement
    (k : E → ∀ a, Matrix (R a) (R a) ℂ)
    (X : ∀ a, Matrix (L a) (L a) ℂ)
    (ξ : ∀ a, Matrix (R a) (R a) ℂ) : Matrix E E ℂ :=
  krausComplement (noiselessKraus L k) (stationaryInput X ξ)

/-- The environment matrix contributed by one residual block. -/
def sectorOutput
    (k : E → ∀ a, Matrix (R a) (R a) ℂ)
    (ξ : ∀ a, Matrix (R a) (R a) ℂ) (a : A) : Matrix E E ℂ :=
  Matrix.of fun α β => Matrix.trace (k α a * ξ a * (k β a)ᴴ)

theorem tensor_sandwich
    {L₀ R₀ : Type*} [Fintype L₀] [Fintype R₀]
    [DecidableEq L₀]
    (k₁ k₂ : Matrix R₀ R₀ ℂ) (X : Matrix L₀ L₀ ℂ) (ξ : Matrix R₀ R₀ ℂ) :
    ((1 : Matrix L₀ L₀ ℂ) ⊗ₖ k₁) * (X ⊗ₖ ξ) *
        ((1 : Matrix L₀ L₀ ℂ) ⊗ₖ k₂)ᴴ =
      X ⊗ₖ (k₁ * ξ * k₂ᴴ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

omit [Fintype E] [∀ a, DecidableEq (R a)] in
/-- The actual finite complementary matrix entry. Neither positivity nor
trace normalization nor a pre-assumed output equality is used in this formula. -/
theorem stationaryComplement_entry
    (k : E → ∀ a, Matrix (R a) (R a) ℂ)
    (X : ∀ a, Matrix (L a) (L a) ℂ)
    (ξ : ∀ a, Matrix (R a) (R a) ℂ) (α β : E) :
    stationaryComplement k X ξ α β =
      ∑ a, Matrix.trace (X a) * Matrix.trace (k α a * ξ a * (k β a)ᴴ) := by
  unfold stationaryComplement krausComplement noiselessKraus stationaryInput
  simp only [Matrix.of_apply]
  rw [Matrix.blockDiagonal'_conjTranspose,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul,
    Matrix.trace_blockDiagonal']
  apply Finset.sum_congr rfl
  intro a _
  rw [tensor_sandwich, Matrix.trace_kronecker]

omit [Fintype E] [∀ a, DecidableEq (R a)] in
/-- A matrix equality, rather than only an entrywise statement. -/
theorem stationaryComplement_eq_mixture
    (k : E → ∀ a, Matrix (R a) (R a) ℂ)
    (X : ∀ a, Matrix (L a) (L a) ℂ)
    (ξ : ∀ a, Matrix (R a) (R a) ℂ) :
    stationaryComplement k X ξ =
      ∑ a, Matrix.trace (X a) • sectorOutput k ξ a := by
  ext α β
  rw [stationaryComplement_entry]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sectorOutput, Matrix.of_apply]

omit [Fintype E] [∀ a, DecidableEq (R a)] in
theorem stationaryComplement_eq_of_block_traces_eq
    (k : E → ∀ a, Matrix (R a) (R a) ℂ)
    (X Y : ∀ a, Matrix (L a) (L a) ℂ)
    (ξ : ∀ a, Matrix (R a) (R a) ℂ)
    (hweight : ∀ a, Matrix.trace (X a) = Matrix.trace (Y a)) :
    stationaryComplement k X ξ = stationaryComplement k Y ξ := by
  ext α β
  rw [stationaryComplement_entry, stationaryComplement_entry]
  apply Finset.sum_congr rfl
  intro a _
  rw [hweight a]

variable (L R) in
/-- The central block projection on the complete recurrent coordinate space. -/
def centralProjection (a : A) :
    Matrix (RecurrentIndex L R) (RecurrentIndex L R) ℂ :=
  Matrix.blockDiagonal' fun b =>
    if b = a then (1 : Matrix (L b × R b) (L b × R b) ℂ) else 0

/-- Tr(P_a x) = Tr(X_a) requires the ordinary normalization Tr(xi_a)=1. -/
theorem centralWeight_eq_block_trace
    (X : ∀ a, Matrix (L a) (L a) ℂ)
    (ξ : ∀ a, Matrix (R a) (R a) ℂ)
    (hξ : ∀ a, Matrix.trace (ξ a) = 1) (a : A) :
    Matrix.trace (centralProjection L R a * stationaryInput X ξ) =
      Matrix.trace (X a) := by
  unfold centralProjection stationaryInput
  rw [← Matrix.blockDiagonal'_mul, Matrix.trace_blockDiagonal']
  calc
    (∑ b, Matrix.trace
      ((if b = a then (1 : Matrix (L b × R b) (L b × R b) ℂ) else 0) *
        (X b ⊗ₖ ξ b))) =
        ∑ b, if b = a then Matrix.trace (X b) * Matrix.trace (ξ b) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b = a
      · simp [hb, Matrix.trace_kronecker]
      · simp [hb]
    _ = Matrix.trace (X a) := by simp [hξ]

omit [∀ a, DecidableEq (L a)] [∀ a, DecidableEq (R a)] in
theorem trace_stationaryInput_of_normalized_residuals
    (X : ∀ a, Matrix (L a) (L a) ℂ)
    (ξ : ∀ a, Matrix (R a) (R a) ℂ)
    (hξ : ∀ a, Matrix.trace (ξ a) = 1) :
    Matrix.trace (stationaryInput X ξ) = ∑ a, Matrix.trace (X a) := by
  unfold stationaryInput
  rw [Matrix.trace_blockDiagonal']
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.trace_kronecker, hξ a, mul_one]

omit [Fintype E] in
/-- Equal physical central weights give equal actual complement outputs. -/
theorem stationaryComplement_eq_of_central_weights_eq
    (k : E → ∀ a, Matrix (R a) (R a) ℂ)
    (X Y : ∀ a, Matrix (L a) (L a) ℂ)
    (ξ : ∀ a, Matrix (R a) (R a) ℂ)
    (hξ : ∀ a, Matrix.trace (ξ a) = 1)
    (hweight : ∀ a,
      Matrix.trace (centralProjection L R a * stationaryInput X ξ) =
      Matrix.trace (centralProjection L R a * stationaryInput Y ξ)) :
    stationaryComplement k X ξ = stationaryComplement k Y ξ := by
  apply stationaryComplement_eq_of_block_traces_eq
  intro a
  rw [← centralWeight_eq_block_trace X ξ hξ a,
    ← centralWeight_eq_block_trace Y ξ hξ a]
  exact hweight a

/-- Concrete physical target-marginal corollary for an environment T × F.
The actual map identity is proved above, rather than inferred from the desired
stationary-output equality. -/
theorem targetOutputs_eq_of_central_weights_eq
    {T F : Type*} [Fintype F]
    (k : (T × F) → ∀ a, Matrix (R a) (R a) ℂ)
    (X Y : ∀ a, Matrix (L a) (L a) ℂ)
    (ξ : ∀ a, Matrix (R a) (R a) ℂ)
    (hξ : ∀ a, Matrix.trace (ξ a) = 1)
    (hweight : ∀ a,
      Matrix.trace (centralProjection L R a * stationaryInput X ξ) =
      Matrix.trace (centralProjection L R a * stationaryInput Y ξ)) :
    targetOutput (krausDilation (noiselessKraus L k)) (stationaryInput X ξ) =
      targetOutput (krausDilation (noiselessKraus L k)) (stationaryInput Y ξ) := by
  rw [targetOutput_krausDilation_eq_postprocessing,
    targetOutput_krausDilation_eq_postprocessing]
  exact congrArg traceAncilla
    (stationaryComplement_eq_of_central_weights_eq k X Y ξ hξ hweight)

section Postprocessing

variable {W : Type*} [AddCommMonoid W] [Module ℂ W]

omit [Fintype E] [∀ a, DecidableEq (R a)] in
/-- Explicit actual-map factorization is required. A fixed CPTP postprocessing
is a special case after supplying its complex-linear map and this identity. -/
theorem postprocessed_output_eq_mixture
    (k : E → ∀ a, Matrix (R a) (R a) ℂ)
    (X : ∀ a, Matrix (L a) (L a) ℂ)
    (ξ : ∀ a, Matrix (R a) (R a) ℂ)
    (D : Matrix E E ℂ →ₗ[ℂ] W)
    (Ω : Matrix (RecurrentIndex L R) (RecurrentIndex L R) ℂ → W)
    (hΩ : ∀ x, Ω x = D (krausComplement (noiselessKraus L k) x)) :
    Ω (stationaryInput X ξ) =
      ∑ a, Matrix.trace (X a) • D (sectorOutput k ξ a) := by
  calc
    Ω (stationaryInput X ξ) = D (stationaryComplement k X ξ) := hΩ _
    _ = D (∑ a, Matrix.trace (X a) • sectorOutput k ξ a) :=
      congrArg D (stationaryComplement_eq_mixture k X ξ)
    _ = ∑ a, Matrix.trace (X a) • D (sectorOutput k ξ a) := by
      simp only [map_sum, map_smul]

omit [Fintype E] in
theorem postprocessed_outputs_eq_of_central_weights_eq
    (k : E → ∀ a, Matrix (R a) (R a) ℂ)
    (X Y : ∀ a, Matrix (L a) (L a) ℂ)
    (ξ : ∀ a, Matrix (R a) (R a) ℂ)
    (hξ : ∀ a, Matrix.trace (ξ a) = 1)
    (hweight : ∀ a,
      Matrix.trace (centralProjection L R a * stationaryInput X ξ) =
      Matrix.trace (centralProjection L R a * stationaryInput Y ξ))
    (D : Matrix E E ℂ →ₗ[ℂ] W)
    (Ω : Matrix (RecurrentIndex L R) (RecurrentIndex L R) ℂ → W)
    (hΩ : ∀ x, Ω x = D (krausComplement (noiselessKraus L k) x)) :
    Ω (stationaryInput X ξ) = Ω (stationaryInput Y ξ) := by
  calc
    Ω (stationaryInput X ξ) = D (stationaryComplement k X ξ) := hΩ _
    _ = D (stationaryComplement k Y ξ) :=
      congrArg D (stationaryComplement_eq_of_central_weights_eq k X Y ξ hξ hweight)
    _ = Ω (stationaryInput Y ξ) := (hΩ _).symm

end Postprocessing
end Blocks

end C126StationaryComplementaryOutput

-- Fully rooted exact-name audits of every owned theorem body.
