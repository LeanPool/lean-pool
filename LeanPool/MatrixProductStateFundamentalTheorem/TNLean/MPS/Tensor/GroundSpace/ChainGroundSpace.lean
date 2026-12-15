/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.GroundSpace.CyclicWindow

/-!
# Periodic chain ground spaces for parent Hamiltonians

For a tensor \(A\) on a periodic chain of \(N\) sites, the length-\(L\) chain
ground space is the intersection of all cyclic \(L\)-site local constraints.
This file contains the generic definitions and elementary consequences that do
not use injectivity or uniqueness.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-! ### The MPS submodule -/

/-- The submodule spanned by the MPS vector.
On the periodic chain, the MPS vector is
\(\sigma \mapsto \operatorname{tr}(A^{\sigma_0} \cdots A^{\sigma_{N-1}})\),
which corresponds to the ground-space map applied to the identity:
\(V^{(N)}(A)=Γ_N(1)\). -/
noncomputable def mpvSubmodule (A : MPTensor α (Fin D)) (N : ℕ) :
    Submodule ℂ (NSiteSpace α N) :=
  Submodule.span ℂ {mpv A}

omit [DecidableEq α] [Fintype α] in
/-- The BNT span of component MPS vectors is the supremum of the corresponding
one-vector submodules. -/
theorem iSup_mpvSubmodule_eq_bntMPSVectorSpan
    {r : ℕ} {dim : Fin r → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (N : ℕ) :
    (⨆ j : Fin r, mpvSubmodule (A j) N) = bntMPSVectorSpan A N := by
  simpa [bntMPSVectorSpan, mpvSubmodule] using
    (Submodule.span_range_eq_iSup (R := ℂ)
      (v := fun j : Fin r => (mpv (A j) : NSiteSpace α N))).symm

omit [DecidableEq α] [Fintype α] in
/-- The MPS vector is the ground-space map applied to the identity matrix. -/
theorem mpv_eq_groundSpaceMap_one (A : MPTensor α (Fin D)) (N : ℕ) :
    (mpv A : NSiteSpace α N) = groundSpaceMap A N 1 := by
  ext σ
  simp [mpv, coeff, groundSpaceMap_apply]

omit [DecidableEq α] [Fintype α] in
/-- The MPS vector lies in the ground space \(G_N(A)\) for any \(N\). -/
theorem mpv_mem_groundSpace (A : MPTensor α (Fin D)) (N : ℕ) :
    (mpv A : NSiteSpace α N) ∈ groundSpace A N := by
  rw [groundSpace, LinearMap.mem_range]
  exact ⟨1, by ext σ; simp [groundSpaceMap_apply, mpv, coeff]⟩

/-! ### Periodic chain ground space

On a periodic chain of \(N\) sites, the ground space of the parent Hamiltonian
is the set of states whose restriction to every cyclic window of \(L\) consecutive
sites lies in \(G_L(A)\).

For the nondegenerate regime used below, this is the intersection of all cyclic
window constraints. The subsequent theorems state their nondegeneracy assumptions
explicitly. -/

/-- The periodic chain ground space: the set of states \(ψ\) on \(N\) sites such
that every cyclic window of \(L\) consecutive sites restricts into \(G_L(A)\).

When \(N = 0\) or \(L > N\), we return \(\top\) as a degenerate convention. -/
noncomputable def chainGroundSpace {α : Type*} (A : MPTensor α (Fin D)) (L N : ℕ) :
    Submodule ℂ (NSiteSpace α N) :=
  if hN : 0 < N ∧ L ≤ N then
    ⨅ (i : Fin N) (τ : Fin N → α),
      (groundSpace A L).comap (cyclicRestrictₗ hN.1 L i τ)
  else ⊤

/-- Equal local MPS spaces impose the same periodic-chain constraints.

This is a derived congruence for the local-space construction used in
arXiv:1606.00608, Definition 3.9, lines 511--525; it is not separately stated
in the paper. -/
theorem chainGroundSpace_eq_of_groundSpace_eq {α : Type*}
    {D₁ D₂ L N : ℕ} {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hG : groundSpace A L = groundSpace B L) :
    chainGroundSpace A L N = chainGroundSpace B L N := by
  rw [chainGroundSpace, chainGroundSpace]
  by_cases h : 0 < N ∧ L ≤ N
  · simp [h, hG]
  · simp [h]

omit [DecidableEq α] [Fintype α] in
/-- If \(GA^i=c\,A^iG\) for every letter, the twisted periodic vector
\(\sigma\mapsto\operatorname{tr}(A^{\sigma_0}\cdots A^{\sigma_{N-1}}G)\) lies in the
periodic chain ground space of every window length \(L\le N\). -/
theorem twistedMPV_mem_chainGroundSpace (A : MPTensor α (Fin D))
    (G : Matrix (Fin D) (Fin D) ℂ) (c : ℂ) (hG : ∀ i, G * A i = c • (A i * G))
    (L N : ℕ) (hN : 0 < N) (hLN : L ≤ N) :
    (fun σ : (Fin N → α) => Matrix.trace (Kraus.evalWord A (List.ofFn σ) * G))
      ∈ chainGroundSpace A L N := by
  rw [chainGroundSpace, dite_eq_left ⟨hN, hLN⟩]
  simp only [Submodule.mem_iInf, Submodule.mem_comap]
  intro i τ
  exact twistedMPV_window_mem_groundSpace A G c hG L N hLN i τ

omit [DecidableEq α] [Fintype α] in
/-- The MPS vector is in the chain ground space: the case \(G=1\), \(c=1\) of
`twistedMPV_mem_chainGroundSpace`. -/
theorem mpv_mem_chainGroundSpace [Finite α] (A : MPTensor α (Fin D)) (L N : ℕ)
    (hN : 0 < N) (hLN : L ≤ N) :
    (mpv A : NSiteSpace α N) ∈ chainGroundSpace A L N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have h := twistedMPV_mem_chainGroundSpace A 1 1 (fun _ => by simp) L N hN hLN
  simp only [Matrix.mul_one] at h
  exact h

/-- A vector in the periodic chain ground space lies in the zero space of the parent
interaction on the ring: every translated parent interaction annihilates it.

This is the local constraint direction in the parent-Hamiltonian construction:
membership in every cyclic \(L\)-site ground-space window implies the
frustration-free equations for the translated parent interactions. -/
theorem toLp_mem_zeroSpace_parentRingInteraction_of_mem_chainGroundSpace (A : MPTensor α (Fin D))
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    {ψ : NSiteSpace α N} (hψ : ψ ∈ chainGroundSpace A L N) :
    haveI : NeZero N := ⟨by omega⟩;
    WithLp.toLp 2 ψ ∈ (parentRingInteraction A L N).zeroSpace := by
  have : NeZero N := ⟨by omega⟩
  rw [chainGroundSpace, dite_eq_left ⟨hN, hLN⟩] at hψ
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψ
  rw [ManyBody.Interaction.mem_zeroSpace_iff]
  intro i
  change (parentRingInteraction A L N).term i *ᵥ ψ = 0
  ext σ
  rw [parentRingInteraction_term_mulVec_apply_of_le A L N hLN i]
  have hrestrict :
      (fun τ => ψ (replaceWindow L hLN i σ τ)) =
        cyclicRestrictₗ hN L i σ ψ := by
    ext τ
    rw [cyclicRestrictₗ_apply]
    have hcfg : replaceWindow L hLN i σ τ = cyclicCfg hN L i τ σ := rfl
    rw [hcfg]
  have hmem : (fun τ => ψ (replaceWindow L hLN i σ τ)) ∈ groundSpace A L := by
    rw [hrestrict]
    exact hψ i σ
  have hkill := parentInteraction_apply_mem_groundSpace A L _ hmem
  change (parentInteraction A L (fun τ => ψ (replaceWindow L hLN i σ τ)))
    (extractWindow L i σ) = 0
  rw [hkill]
  rfl

omit [DecidableEq α] [Fintype α] in
/-- Every constrained cyclic window of a chain-ground-space vector has a boundary
matrix representation in the local MPS ground space. -/
theorem chainGroundSpace_window_witnesses (A : MPTensor α (Fin D))
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    {ψ : NSiteSpace α N} (hψ : ψ ∈ chainGroundSpace A L N) :
    ∃ YAt : (i : Fin N) → (Fin N → α) → Matrix (Fin D) (Fin D) ℂ,
      ∀ (i : Fin N) (τ : Fin N → α),
        cyclicRestrictₗ hN L i τ ψ = groundSpaceMap A L (YAt i τ) := by
  rw [chainGroundSpace, dite_eq_left ⟨hN, hLN⟩] at hψ
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψ
  have hLocal : ∀ (i : Fin N) (τ : Fin N → α),
      ∃ Y : Matrix (Fin D) (Fin D) ℂ,
        cyclicRestrictₗ hN L i τ ψ = groundSpaceMap A L Y := by
    intro i τ
    have hmem := hψ i τ
    rw [groundSpace, LinearMap.mem_range] at hmem
    obtain ⟨Y, hY⟩ := hmem
    exact ⟨Y, hY.symm⟩
  choose YAt hYAt using hLocal
  exact ⟨YAt, hYAt⟩

omit [DecidableEq α] [Fintype α] in
/-- Peeling the last site of every cyclic window shows that a larger interaction
range imposes at least the constraints of the preceding range. -/
theorem chainGroundSpace_le_chainGroundSpace_succ [Finite α] (A : MPTensor α (Fin D))
    {L N : ℕ} (hN : 0 < N) (hLN : L + 1 ≤ N) :
    chainGroundSpace A (L + 1) N ≤ chainGroundSpace A L N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro ψ hψ
  rw [chainGroundSpace, dite_eq_left ⟨hN, hLN⟩] at hψ
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψ
  rw [chainGroundSpace, dite_eq_left ⟨hN, show L ≤ N from by omega⟩]
  simp only [Submodule.mem_iInf, Submodule.mem_comap]
  intro i τ
  let peeled : Fin N := ⟨(i.val + L) % N, Nat.mod_lt _ hN⟩
  let τ' : Fin N → α :=
    fun k => if (k.val + N - i.val) % N = L then τ peeled else τ k
  have hτ' : cyclicRestrictₗ hN L i τ' ψ = cyclicRestrictₗ hN L i τ ψ := by
    ext σ
    simp only [cyclicRestrictₗ_apply]
    congr 1
    ext k
    simp only [cyclicCfg]
    by_cases hsmall : (k.val + N - i.val) % N < L
    · rw [dite_eq_left hsmall, dite_eq_left hsmall]
    · rw [dite_eq_right hsmall, dite_eq_right hsmall]
      by_cases hlast : (k.val + N - i.val) % N = L
      · have hk : k = peeled :=
          eq_cyclic_site_of_offset_eq hN hlast
        simp [τ', hk]
      · simp [τ', hlast]
  have hbig := hψ i τ
  have hleft := groundSpace_inLeftGround A L hbig (τ peeled)
  rw [cyclicRestrictₗ_restrictLast hN i τ ψ (τ peeled)] at hleft
  exact hτ' ▸ hleft

omit [DecidableEq α] [Fintype α] in
/-- The periodic chain ground space is antitone in the interaction range: longer
cyclic windows imply all shorter cyclic-window constraints. -/
theorem chainGroundSpace_le_chainGroundSpace_of_le [Finite α] (A : MPTensor α (Fin D))
    {L' L N : ℕ} (hN : 0 < N) (hL'L : L' ≤ L) (hLN : L ≤ N) :
    chainGroundSpace A L N ≤ chainGroundSpace A L' N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have claim : ∀ m : ℕ, L' + m ≤ N →
      chainGroundSpace A (L' + m) N ≤ chainGroundSpace A L' N := by
    intro m
    induction m with
    | zero =>
        intro _ ψ hψ
        simpa using hψ
    | succ m ih =>
        intro hmN
        exact le_trans
          (by
            simpa [Nat.add_assoc] using
              chainGroundSpace_le_chainGroundSpace_succ (A := A) hN
                (L := L' + m) (by omega : L' + m + 1 ≤ N))
          (ih (by omega))
  have hEq : L' + (L - L') = L := Nat.add_sub_of_le hL'L
  simpa [hEq] using claim (L - L') (by omega : L' + (L - L') ≤ N)

end MPSTensor
