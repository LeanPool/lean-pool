/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BlockSeparation.DirectSumGroundSpace
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.GroundSpace.UniqueGroundState

/-!
# Direct-sum uniqueness input

The equal-size branch of the two-block direct-sum argument from
David--Perez-Garcia--Schuch--Wolf, Lemma `lem:direct-sum`, uses uniqueness of
injective parent ground states to rule out equality of local image spaces for
distinct injective block states.

The preceding direct-sum files prove the trace-dual and finite-dimensional
steps: a homogeneous three-block relation forces equality of bond dimensions
and equality of the length-`L` local image spaces.  The remaining equal-size
contradiction in the source uses the uniqueness of injective parent ground
spaces: if the local image spaces are equal, then the periodic ground-state
line is the same.  Therefore distinct injective block states rule out the
equal-size collapse.

## References

* [David--Perez-Garcia--Schuch--Wolf 2006, Lemma `lem:direct-sum`]

## Tags

matrix product states, canonical form, direct sum, parent Hamiltonian
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

variable {d D₁ D₂ L N : ℕ}

/-- Non-proportional MPV states have distinct MPV lines. -/
theorem mpvSubmodule_ne_of_not_exists_mpv_eq_smul
    {A : MPSTensor d D₁} {B : MPSTensor d D₂}
    (hDistinct :
      ¬ ∃ c : ℂ, (mpv A : NSiteSpace (Fin d) N) = c • (mpv B : NSiteSpace (Fin d) N)) :
    mpvSubmodule A N ≠ mpvSubmodule B N := by
  intro hEq
  apply hDistinct
  have hmem : (mpv A : NSiteSpace (Fin d) N) ∈ mpvSubmodule B N := by
    rw [← hEq, mpvSubmodule, Submodule.mem_span_singleton]
    exact ⟨1, by simp⟩
  rw [mpvSubmodule, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, hc.symm⟩

/-- Pointwise non-proportionality implies non-proportionality of the bundled
MPV states. -/
theorem not_exists_mpv_eq_smul_of_not_exists_forall_mpv_eq_mul
    {A : MPSTensor d D₁} {B : MPSTensor d D₂}
    (hDistinct :
      ¬ ∃ c : ℂ, ∀ σ : Fin N → Fin d, mpv A σ = c * mpv B σ) :
    ¬ ∃ c : ℂ, (mpv A : NSiteSpace (Fin d) N) = c • (mpv B : NSiteSpace (Fin d) N) := by
  rintro ⟨c, hc⟩
  apply hDistinct
  refine ⟨c, ?_⟩
  intro σ
  simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc σ

/-- Distinct periodic MPV lines rule out the equal-size local-image collapse.

This is the parent-Hamiltonian uniqueness input used in the equal-size branch
of the two-block direct-sum proof.  It is intentionally stated with the
external distinctness hypothesis on the MPV lines: later BNT-level arguments
must supply that hypothesis from the paper's pairwise-different block states. -/
theorem not_bondDim_eq_and_groundSpace_eq_of_mpvSubmodule_ne
    {A : MPSTensor d D₁} {B : MPSTensor d D₂} [NeZero D₂]
    (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    (hN : 2 ≤ N) (hL : 1 < L) (hLN : L ≤ N)
    (hDistinct : mpvSubmodule A N ≠ mpvSubmodule B N) :
    ¬ (D₁ = D₂ ∧ groundSpace A L = groundSpace B L) := by
  rintro ⟨hD, hG⟩
  subst hD
  have hChain : chainGroundSpace A L N = chainGroundSpace B L N :=
    chainGroundSpace_eq_of_groundSpace_eq hG
  have hAeq : chainGroundSpace A L N = mpvSubmodule A N :=
    chainGroundSpace_eq_mpvSubmodule hA hN hL hLN
  have hBeq : chainGroundSpace B L N = mpvSubmodule B N :=
    chainGroundSpace_eq_mpvSubmodule hB hN hL hLN
  apply hDistinct
  calc
    mpvSubmodule A N = chainGroundSpace A L N := hAeq.symm
    _ = chainGroundSpace B L N := hChain
    _ = mpvSubmodule B N := hBeq

/-- Finite-C1 form of the equal-size parent-Hamiltonian contradiction.

PGVWC07, Lemma `lem:direct-sum`, uses Condition C1 at a length \(L_0\) and
then compares the parent Hamiltonian whose local image space is
\(\mathcal G_{L_0+1}\). This version uses the normal parent-Hamiltonian
uniqueness theorem at range \(L_0+1\) in the nondegenerate range
\(L_0+1<N\), rather than assuming the one-site span condition. -/
theorem not_bondDim_eq_and_groundSpace_succ_eq_of_mpvSubmodule_ne
    {A : MPSTensor d D₁} {B : MPSTensor d D₂} [NeZero D₂]
    {L₀ : ℕ} (hA : Kraus.IsNBlkInjective A L₀) (hB : Kraus.IsNBlkInjective B L₀)
    (hL₀ : 0 < L₀) (hN : 2 ≤ N) (hNlarge : L₀ + 1 < N)
    (hDistinct : mpvSubmodule A N ≠ mpvSubmodule B N) :
    ¬ (D₁ = D₂ ∧ groundSpace A (L₀ + 1) = groundSpace B (L₀ + 1)) := by
  rintro ⟨hD, hG⟩
  subst hD
  have hChain : chainGroundSpace A (L₀ + 1) N = chainGroundSpace B (L₀ + 1) N :=
    chainGroundSpace_eq_of_groundSpace_eq hG
  have hAeq : chainGroundSpace A (L₀ + 1) N = mpvSubmodule A N :=
    chainGroundSpace_eq_mpvSubmodule_normal ⟨L₀, hL₀, hA⟩ hA hL₀ hN (by omega)
      (le_of_lt hNlarge) (le_of_lt hNlarge)
  have hBeq : chainGroundSpace B (L₀ + 1) N = mpvSubmodule B N :=
    chainGroundSpace_eq_mpvSubmodule_normal ⟨L₀, hL₀, hB⟩ hB hL₀ hN (by omega)
      (le_of_lt hNlarge) (le_of_lt hNlarge)
  apply hDistinct
  calc
    mpvSubmodule A N = chainGroundSpace A (L₀ + 1) N := hAeq.symm
    _ = chainGroundSpace B (L₀ + 1) N := hChain
    _ = mpvSubmodule B N := hBeq

/-- Two-block directness from a sufficiently long pointwise non-proportional
MPV state. -/
theorem groundSpace_inf_eq_bot_of_exists_not_forall_mpv_eq_mul_of_dim_ge
    {A : MPSTensor d D₁} {B : MPSTensor d D₂} [NeZero D₂]
    (hAblk : Kraus.IsNBlkInjective A L) (hBblk : Kraus.IsNBlkInjective B L)
    (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B) (hD : D₂ ≤ D₁) (hL : 1 < L)
    (hDistinct :
      ∃ N : ℕ, 2 ≤ N ∧ L ≤ N ∧
        ¬ ∃ c : ℂ, ∀ σ : Fin N → Fin d, mpv A σ = c * mpv B σ) :
    groundSpace A (L + (L + L)) ⊓ groundSpace B (L + (L + L)) = ⊥ := by
  rcases hDistinct with ⟨N, hN, hLN, hSep⟩
  exact groundSpace_inf_eq_bot_of_not_bondDim_eq_and_groundSpace_eq_of_dim_ge
    hAblk hBblk hD
    (not_bondDim_eq_and_groundSpace_eq_of_mpvSubmodule_ne hA hB hN hL hLN
      (mpvSubmodule_ne_of_not_exists_mpv_eq_smul
        (not_exists_mpv_eq_smul_of_not_exists_forall_mpv_eq_mul hSep)))

/-- Finite-C1 form of the same two-block directness statement.

The source length is \(L_0+1\), where \(L_0\) is the Condition C1 length. The
distinguishing periodic chain is assumed to satisfy \(L_0+1<N\), matching the
nondegenerate boundary-closing range used by the normal uniqueness theorem. -/
theorem groundSpace_inf_eq_bot_of_exists_not_forall_mpv_eq_mul_of_dim_ge_succ
    {A : MPSTensor d D₁} {B : MPSTensor d D₂} [NeZero D₂]
    {L₀ : ℕ}
    (hA0 : Kraus.IsNBlkInjective A L₀) (hB0 : Kraus.IsNBlkInjective B L₀)
    (hAblk : Kraus.IsNBlkInjective A (L₀ + 1)) (hBblk : Kraus.IsNBlkInjective B (L₀ + 1))
    (hD : D₂ ≤ D₁) (hL₀ : 0 < L₀)
    (hDistinct :
      ∃ N : ℕ, 2 ≤ N ∧ L₀ + 1 < N ∧
        ¬ ∃ c : ℂ, ∀ σ : Fin N → Fin d, mpv A σ = c * mpv B σ) :
    groundSpace A ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ⊓
        groundSpace B ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) = ⊥ := by
  rcases hDistinct with ⟨N, hN, hNlarge, hSep⟩
  exact groundSpace_inf_eq_bot_of_not_bondDim_eq_and_groundSpace_eq_of_dim_ge
    hAblk hBblk hD
    (not_bondDim_eq_and_groundSpace_succ_eq_of_mpvSubmodule_ne
      hA0 hB0 hL₀ hN hNlarge
      (mpvSubmodule_ne_of_not_exists_mpv_eq_smul
        (not_exists_mpv_eq_smul_of_not_exists_forall_mpv_eq_mul hSep)))

/-- Homogeneous pair trace separation at the three-block length from a
sufficiently long pointwise non-proportional MPV state.

The length-`L` block-injectivity hypotheses are the direct-sum dimension-step
input.  The additional block-injectivity hypotheses at `L + (L + L)` are only
used to identify zero image vectors with zero boundary matrices. -/
theorem pairTraceSeparatingAt_threeBlock_of_exists_not_forall_mpv_eq_mul_of_dim_ge
    {A : MPSTensor d D₁} {B : MPSTensor d D₂} [NeZero D₂]
    (hAblk : Kraus.IsNBlkInjective A L) (hBblk : Kraus.IsNBlkInjective B L)
    (hAblk3 : Kraus.IsNBlkInjective A (L + (L + L)))
    (hBblk3 : Kraus.IsNBlkInjective B (L + (L + L)))
    (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B) (hD : D₂ ≤ D₁) (hL : 1 < L)
    (hDistinct :
      ∃ N : ℕ, 2 ≤ N ∧ L ≤ N ∧
        ¬ ∃ c : ℂ, ∀ σ : Fin N → Fin d, mpv A σ = c * mpv B σ) :
    PairTraceSeparatingAt A B (L + (L + L)) := by
  exact pairTraceSeparatingAt_of_groundSpace_inf_eq_bot_of_isNBlkInjective
    (groundSpace_inf_eq_bot_of_exists_not_forall_mpv_eq_mul_of_dim_ge
      hAblk hBblk hA hB hD hL hDistinct)
    hAblk3 hBblk3

end MPSTensor
