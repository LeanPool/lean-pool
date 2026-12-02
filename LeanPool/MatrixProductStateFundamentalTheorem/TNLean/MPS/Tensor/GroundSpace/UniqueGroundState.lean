/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.GroundSpace.RingBoundaryCommutation
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.GroundSpace.BoundaryClosingStripping

/-!
# Unique ground state for injective MPS parent Hamiltonians

For an injective MPS tensor \(A\) on a periodic chain, the parent-Hamiltonian
ground space is expected to be spanned by the MPS vector
\(\sigma \mapsto \operatorname{tr}(A^{\sigma_0} \cdots A^{\sigma_{N-1}})\).

## Proof outline

The periodic-chain ground space is the intersection of cyclic-window local
constraints. The open-chain intersection property first gives
\(\psi(\sigma)=\operatorname{tr}(A^\sigma X)\) for some boundary matrix \(X\).
Closing the chain then imposes the periodic-boundary comparison
\[
  A^\mu A^j X=Y^+_{\tau^+_\eta(\mu)}A^j,\qquad
  X A^j A^\mu=A^jY^-_{\tau^-_\eta(\mu)}
\]
and hence
\[
  Y^+_{\tau^+_\eta(\mu)}=Y^-_{\tau^-_\eta(\mu)}
\]
for the same complementary-site word. If \(A\) is injective, the resulting
commutation relation forces \(X\) to be scalar. The normal case uses the
Wielandt span-growth theorem to reach the same fixed-length word-span
conclusion after blocking.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:2011.12127, Section IV.C,
  lines 1976--2094.
* [FNW92] Sections 3–4.
* [PGVWC07] arXiv:quant-ph/0608197, Sections 5–6.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- Right-products with all one-site tensors determine the compared boundary
conditions.  If
\(Y^+_{\tau^+_\eta(\mu)}A^j=Y^-_{\tau^-_\eta(\mu)}A^j\) for every \(j\), then
block-injectivity gives
\(Y^+_{\tau^+_\eta(\mu)}=Y^-_{\tau^-_\eta(\mu)}\). -/
theorem wrapped_mirror_witness_agree_of_right_products [Finite α]
    {A : MPTensor α (Fin D)} {L₀ N : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    (Ywrap Ymirror : (Fin N → α) → Matrix (Fin D) (Fin D) ℂ)
    (η : α) (μ : Fin (N - (L₀ + 1)) → α)
    (hProd : ∀ j : α,
      Ywrap (wrappedMiddleBackground L₀ N η μ) * A j =
        Ymirror (mirrorMiddleBackground L₀ N η μ) * A j) :
    Ywrap (wrappedMiddleBackground L₀ N η μ) =
      Ymirror (mirrorMiddleBackground L₀ N η μ) := by
  have : Fintype α := Fintype.ofFinite α
  exact right_witness_unique_of_isNBlkInjective (A := A) hInj hL₀ hProd

/-- The full equality of the two boundary-crossing restrictions follows from
equality after fixing each first physical index:
\((\forall j,\ R_jB^+_{\eta,\mu}=R_jB^-_{\eta,\mu})
\Rightarrow B^+_{\eta,\mu}=B^-_{\eta,\mu}\).  This is a coordinate form of
the comparison described in arXiv:2011.12127, Section IV.C, lines 2078--2079. -/
theorem closure_property_boundary_restriction_eq_of_fixed_boundary_letters
    {L₀ M : ℕ} (hL₀ : 0 < L₀) (hM : L₀ ≤ M)
    {ψ : NSiteSpace α (M + 1)}
    (η : α) (μ : Fin (M + 1 - (L₀ + 1)) → α)
    (hfixed : ∀ j : α,
      cyclicRestrictₗ (show 0 < M + 1 by omega) L₀
          (cyclicForwardSite (⟨M, by omega⟩ : Fin (M + 1)) 1)
          (fun k => if (k.val + (M + 1) - (⟨M, by omega⟩ : Fin (M + 1)).val) %
                (M + 1) = 0 then j else wrappedMiddleBackground L₀ (M + 1) η μ k) ψ =
        cyclicRestrictₗ (show 0 < M + 1 by omega) L₀
          (cyclicForwardSite (⟨M + 1 - L₀, by omega⟩ : Fin (M + 1)) 1)
          (fun k => if (k.val + (M + 1) -
                (⟨M + 1 - L₀, by omega⟩ : Fin (M + 1)).val) % (M + 1) = 0 then j
              else mirrorMiddleBackground L₀ (M + 1) η μ k) ψ) :
    cyclicRestrictₗ (show 0 < M + 1 by omega) (L₀ + 1)
        ⟨M, by omega⟩
        (wrappedMiddleBackground L₀ (M + 1) η μ) ψ =
      cyclicRestrictₗ (show 0 < M + 1 by omega) (L₀ + 1)
        ⟨M + 1 - L₀, by omega⟩
        (mirrorMiddleBackground L₀ (M + 1) η μ) ψ := by
  apply eq_of_forall_restrictFirst_eq
  intro j
  rw [cyclicRestrictₗ_restrictFirst
      (show 0 < M + 1 by omega) (show L₀ + 1 ≤ M + 1 by omega)
      (⟨M, by omega⟩ : Fin (M + 1))
      (wrappedMiddleBackground L₀ (M + 1) η μ) ψ j]
  rw [cyclicRestrictₗ_restrictFirst
      (show 0 < M + 1 by omega) (show L₀ + 1 ≤ M + 1 by omega)
      (⟨M + 1 - L₀, by omega⟩ : Fin (M + 1))
      (mirrorMiddleBackground L₀ (M + 1) η μ) ψ j]
  exact hfixed j

/-- Product equality needed in the periodic-boundary closure-property step,
\(Y_M(\tau^+_\eta(\mu))A^jA^\sigma =
Y_{M+1-L_0}(\tau^-_\eta(\mu))A^jA^\sigma\).
This is the product form of the periodic-boundary comparison in
arXiv:2011.12127, Section IV.C, lines 2078--2079. -/
theorem closure_property_boundary_closing_product_eq_of_chainGroundSpace [Finite α]
    {A : MPTensor α (Fin D)} {L₀ M : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hM : L₀ < M)
    {ψ : NSiteSpace α (M + 1)} {X : Matrix (Fin D) (Fin D) ℂ}
    (_hψ : ψ ∈ chainGroundSpace A (L₀ + 1) (M + 1))
    (hψX : ψ = groundSpaceMap A (M + 1) X)
    (YAt : (i : Fin (M + 1)) → (Fin (M + 1) → α) →
      Matrix (Fin D) (Fin D) ℂ)
    (hYAt : ∀ (i : Fin (M + 1)) (τ : Fin (M + 1) → α),
      cyclicRestrictₗ (show 0 < M + 1 by omega) (L₀ + 1) i τ ψ =
        groundSpaceMap A (L₀ + 1) (YAt i τ))
    (η : α) (μ : Fin (M + 1 - (L₀ + 1)) → α) :
    ∀ (j : α) (σ : Fin L₀ → α),
      YAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ) * A j *
          Kraus.evalWord A (List.ofFn σ) =
        YAt ⟨M + 1 - L₀, by omega⟩
            (mirrorMiddleBackground L₀ (M + 1) η μ) * A j *
          Kraus.evalWord A (List.ofFn σ) := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨ρPlus, ρMinus, hρPlus, hρMinus, hProductEq⟩ :=
    closure_property_auxiliary_boundary_product_eq_of_groundSpaceMap
      (A := A) hInj hL₀ hM hψX YAt hYAt μ
  exact boundary_closing_product_eq_of_pointwise_compatible_boundary_assignments
    (A := A) hInj hL₀ (le_of_lt hM) YAt hYAt η μ ρPlus ρMinus hρPlus hρMinus
    hProductEq

/-- Matrix equality obtained from the product equality and block injectivity:
\(Y_M(\tau^+_\eta(\mu))A^j = Y_{M+1-L_0}(\tau^-_\eta(\mu))A^j\).
This is the first-letter product form of the periodic-boundary comparison in
arXiv:2011.12127, Section IV.C, lines 2078--2079. -/
theorem closure_property_boundary_right_products_eq_of_chainGroundSpace [Finite α]
    {A : MPTensor α (Fin D)} {L₀ M : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hM : L₀ < M)
    {ψ : NSiteSpace α (M + 1)} {X : Matrix (Fin D) (Fin D) ℂ}
    (hψ : ψ ∈ chainGroundSpace A (L₀ + 1) (M + 1))
    (hψX : ψ = groundSpaceMap A (M + 1) X)
    (YAt : (i : Fin (M + 1)) → (Fin (M + 1) → α) →
      Matrix (Fin D) (Fin D) ℂ)
    (hYAt : ∀ (i : Fin (M + 1)) (τ : Fin (M + 1) → α),
      cyclicRestrictₗ (show 0 < M + 1 by omega) (L₀ + 1) i τ ψ =
        groundSpaceMap A (L₀ + 1) (YAt i τ))
    (η : α) (μ : Fin (M + 1 - (L₀ + 1)) → α) :
    ∀ j : α,
      YAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ) * A j =
        YAt ⟨M + 1 - L₀, by omega⟩
          (mirrorMiddleBackground L₀ (M + 1) η μ) * A j := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro j
  have hzero : ∀ σ : Fin L₀ → α,
      (YAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ) * A j -
          YAt ⟨M + 1 - L₀, by omega⟩
            (mirrorMiddleBackground L₀ (M + 1) η μ) * A j) *
        Kraus.evalWord A (List.ofFn σ) = 0 :=
    fun σ => by
      have hprod := closure_property_boundary_closing_product_eq_of_chainGroundSpace
        (A := A) hInj hL₀ hM hψ hψX YAt hYAt η μ j σ
      simpa [sub_mul, sub_eq_zero] using hprod
  have hsub :
      YAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ) * A j -
          YAt ⟨M + 1 - L₀, by omega⟩
            (mirrorMiddleBackground L₀ (M + 1) η μ) * A j = 0 :=
    eq_zero_of_mul_evalWord_eq_zero_of_isNBlkInjective_of_le_mul
      (A := A) (L₀ := L₀) (k := L₀) (q := 1) hInj (by omega) (by omega) hzero
  exact sub_eq_zero.mp hsub

/-- First-letter restriction equality \(R_jB^+_{\eta,\mu}=R_jB^-_{\eta,\mu}\),
obtained by restricting the displayed matrix equation at the first physical index.
This is the first-letter restriction form of the periodic-boundary comparison in
arXiv:2011.12127, Section IV.C, lines 2078--2079. -/
theorem closure_property_fixed_boundary_letter_eq_of_chainGroundSpace [Finite α]
    {A : MPTensor α (Fin D)} {L₀ M : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hM : L₀ < M)
    {ψ : NSiteSpace α (M + 1)} {X : Matrix (Fin D) (Fin D) ℂ}
    (hψ : ψ ∈ chainGroundSpace A (L₀ + 1) (M + 1))
    (hψX : ψ = groundSpaceMap A (M + 1) X)
    (η : α) (μ : Fin (M + 1 - (L₀ + 1)) → α) (j : α) :
    cyclicRestrictₗ (show 0 < M + 1 by omega) L₀
        (cyclicForwardSite ⟨M, by omega⟩ 1)
        (fun k => if (k.val + (M + 1) - (⟨M, by omega⟩ : Fin (M + 1)).val) %
              (M + 1) = 0 then j else wrappedMiddleBackground L₀ (M + 1) η μ k) ψ =
      cyclicRestrictₗ (show 0 < M + 1 by omega) L₀
        (cyclicForwardSite ⟨M + 1 - L₀, by omega⟩ 1)
        (fun k => if (k.val + (M + 1) -
              (⟨M + 1 - L₀, by omega⟩ : Fin (M + 1)).val) % (M + 1) = 0 then j
            else mirrorMiddleBackground L₀ (M + 1) η μ k) ψ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨YAt, hYAt⟩ :=
    chainGroundSpace_window_witnesses A (show 0 < M + 1 by omega)
      (show L₀ + 1 ≤ M + 1 by omega) hψ
  have hLeft := cyclicRestrictₗ_restrictFirst_groundSpaceMap
    (A := A) (show 0 < M + 1 by omega) (show L₀ + 1 ≤ M + 1 by omega)
    (⟨M, by omega⟩ : Fin (M + 1))
    (wrappedMiddleBackground L₀ (M + 1) η μ) ψ
    (hYAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ)) j
  have hRight := cyclicRestrictₗ_restrictFirst_groundSpaceMap
    (A := A) (show 0 < M + 1 by omega) (show L₀ + 1 ≤ M + 1 by omega)
    (⟨M + 1 - L₀, by omega⟩ : Fin (M + 1))
    (mirrorMiddleBackground L₀ (M + 1) η μ) ψ
    (hYAt ⟨M + 1 - L₀, by omega⟩ (mirrorMiddleBackground L₀ (M + 1) η μ)) j
  have hProd := closure_property_boundary_right_products_eq_of_chainGroundSpace
    (A := A) hInj hL₀ hM hψ hψX YAt hYAt η μ j
  exact hLeft.trans ((congrArg (fun Y => groundSpaceMap A L₀ Y) hProd).trans hRight.symm)

/-- Restriction equality \(B^+_{\eta,\mu}=B^-_{\eta,\mu}\) for the two
boundary-crossing restrictions, obtained from the first-letter family.
This is the restriction form of the periodic-boundary comparison in
arXiv:2011.12127, Section IV.C, lines 2078--2079. -/
theorem closure_property_boundary_restriction_eq_of_chainGroundSpace [Finite α]
    {A : MPTensor α (Fin D)} {L₀ M : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hM : L₀ < M)
    {ψ : NSiteSpace α (M + 1)} {X : Matrix (Fin D) (Fin D) ℂ}
    (hψ : ψ ∈ chainGroundSpace A (L₀ + 1) (M + 1))
    (hψX : ψ = groundSpaceMap A (M + 1) X)
    (η : α) (μ : Fin (M + 1 - (L₀ + 1)) → α) :
    cyclicRestrictₗ (show 0 < M + 1 by omega) (L₀ + 1)
        ⟨M, by omega⟩
        (wrappedMiddleBackground L₀ (M + 1) η μ) ψ =
      cyclicRestrictₗ (show 0 < M + 1 by omega) (L₀ + 1)
        ⟨M + 1 - L₀, by omega⟩
        (mirrorMiddleBackground L₀ (M + 1) η μ) ψ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨YAt, hYAt⟩ :=
    chainGroundSpace_window_witnesses A (show 0 < M + 1 by omega)
      (show L₀ + 1 ≤ M + 1 by omega) hψ
  refine closure_property_boundary_restriction_eq_of_first_products
    (A := A) hL₀ (le_of_lt hM) η μ
    (YAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ))
    (YAt ⟨M + 1 - L₀, by omega⟩ (mirrorMiddleBackground L₀ (M + 1) η μ))
    (hYAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ))
    (hYAt ⟨M + 1 - L₀, by omega⟩
      (mirrorMiddleBackground L₀ (M + 1) η μ)) ?_
  exact closure_property_boundary_right_products_eq_of_chainGroundSpace
    (A := A) hInj hL₀ hM hψ hψX YAt hYAt η μ

/-- Boundary matrices agree once their right-products with every \(A^j\) agree:
\(Y^+_{\tau^+_\eta(\mu)}A^j=Y^-_{\tau^-_\eta(\mu)}A^j\Rightarrow
Y^+_{\tau^+_\eta(\mu)}=Y^-_{\tau^-_\eta(\mu)}\).
The two witness families \(Y^+\), \(Y^-\), indexed by full ring
configurations and compared through the fixed background letter \(\eta\),
record the shifted-cut matrix \(Y\) of the periodic uniqueness proof of
[PGVWC07] arXiv:quant-ph/0608197, lines 1277--1291, at the two
boundary-crossing windows, and their equality is that proof's comparison of
the boundary matrices at two cuts, read at those windows.

The printed proof reaches its comparison by moving a length-\(L₀\) word
through the cut and using injectivity of the complementary word of length
\(N-L₀\); its hypothesis is \(N\ge 2L₀\), lines 1267--1268. The proof here moves a
single letter through the cut instead, transports the shifted-cut matrix
along adjacent windows of length \(L₀+1\), and cancels the right-products by
the length-\(L₀\) words inside one window. It uses no word of length
\(N-L₀\) and is uniform in \(N\). For \(N\ge 2L₀\) it is an alternative
derivation of the printed comparison on the printed range. For the short
rings \(L₀+1<N<2L₀\) the complementary word is shorter than \(L₀\), the
printed derivation does not apply, and the single-letter route is a TNLean
reconstruction, recorded in the provenance section of
`docs/paper-gaps/cpgsv21_normal_range_reduction.tex`.
**Scope restriction:** \(L₀+1<N\) excludes the minimal ring \(N=L₀+1\);
see `docs/paper-gaps/cpgsv21_normal_range_reduction.tex`. -/
theorem wrapped_mirror_witness_agree_of_chainGroundSpace [Finite α]
    {A : MPTensor α (Fin D)} {L₀ L N : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    (hN : 2 ≤ N) (hL : L₀ < L) (hLN : L ≤ N) (hNlarge : L₀ + 1 < N)
    {ψ : NSiteSpace α N} {X : Matrix (Fin D) (Fin D) ℂ}
    (hψ : ψ ∈ chainGroundSpace A L N) (hψX : ψ = groundSpaceMap A N X)
    (Ywrap Ymirror : (Fin N → α) → Matrix (Fin D) (Fin D) ℂ)
    (hWrap : ∀ (j : α) (τ : Fin N → α),
      Kraus.evalWord A (List.ofFn (fun k : Fin (N - (L₀ + 1)) =>
        τ ⟨k.val + L₀, by omega⟩)) * A j * X = Ywrap τ * A j)
    (hMirror : ∀ (j : α) (τ : Fin N → α),
      X * A j * Kraus.evalWord A (List.ofFn (fun k : Fin (N - (L₀ + 1)) =>
        τ ⟨k.val + 1, by omega⟩)) = A j * Ymirror τ)
    (η : α) (μ : Fin (N - (L₀ + 1)) → α) :
    Ywrap (wrappedMiddleBackground L₀ N η μ) =
      Ymirror (mirrorMiddleBackground L₀ N η μ) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine wrapped_mirror_witness_agree_of_right_products (A := A) hInj hL₀
    Ywrap Ymirror η μ ?_
  intro j
  have hψred : ψ ∈ chainGroundSpace A (L₀ + 1) (M + 1) :=
    chainGroundSpace_le_chainGroundSpace_of_le (A := A) (by omega) (by omega) hLN hψ
  obtain ⟨YAt, hYAt⟩ := chainGroundSpace_window_witnesses A (by omega) (by omega) hψred
  let wrapPos : Fin (M + 1) := ⟨M, by omega⟩
  let mirrorPos : Fin (M + 1) := ⟨M + 1 - L₀, by omega⟩
  let τp := wrappedMiddleBackground L₀ (M + 1) η μ
  let τm := mirrorMiddleBackground L₀ (M + 1) η μ
  obtain ⟨hWrapAt, hMirrorAt⟩ :=
    closure_property_wrapped_mirror_compatibilities_of_groundSpaceMap
      (A := A) hInj hL₀ (by omega : L₀ ≤ M) hψX YAt hYAt
  have hYwrap_eq : Ywrap τp = YAt wrapPos τp :=
    right_witness_unique_of_isNBlkInjective (A := A) hInj hL₀
      (fun a => (hWrap a τp).symm.trans (hWrapAt a τp))
  have hYmirror_eq : Ymirror τm = YAt mirrorPos τm :=
    left_witness_unique_of_isNBlkInjective (A := A) hInj hL₀
      (fun a => (hMirror a τm).symm.trans (hMirrorAt a τm))
  rw [hYwrap_eq, hYmirror_eq]
  exact closure_property_boundary_right_products_eq_of_chainGroundSpace
    (A := A) hInj hL₀ (by omega : L₀ < M) hψred hψX YAt hYAt η μ j

/-- At the source-minimal length \(N=L₀+1\), the full-ring cyclic
change-of-cut argument proves the containment of the chain ground space in
the MPS line; the reverse inclusion is `mpv_mem_chainGroundSpace`.

This is the minimal-ring endpoint of the range-\((L₀+1)\) uniqueness theorem
stated in arXiv:2011.12127, Section IV.C, lines 2087--2090. The source prints
no proof of this endpoint: its closure-property sentence, lines 2078--2079,
only says that once the iterated range reaches \(2L₀\) one may resort to the
range-\(2L₀\) theorem or apply a similar argument when closing the
boundaries. The full-ring cyclic change of cut is a TNLean reconstruction,
because the printed periodic argument, [PGVWC07] arXiv:quant-ph/0608197,
Theorem `uniqueGS`, lines 1267--1291, moves a length-\(L₀\) word through the
cut and needs an injective complementary word, hence \(N\ge 2L₀\). For
\(L₀=1\) the minimal ring \(N=2=2L₀\) lies inside that hypothesis and the
complementary word has the injectivity length, so the printed route covers
it; the reconstruction below is needed for \(L₀\ge 2\), where \(N=L₀+1<2L₀\).
At \(N=L₀+1\) the word moved through the cut is a single letter, one move gives
only the intertwining \(XA^a=A^aY\), and the commutation is recovered by
comparing the boundary matrices at all \(L₀+1\) cyclic cuts. The route is
recorded in the minimal-ring section of
`docs/paper-gaps/cpgsv21_normal_range_reduction.tex`. -/
theorem chainGroundSpace_le_mpvSubmodule_of_isNBlkInjective_full_ring [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D] {L₀ : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) :
    chainGroundSpace A (L₀ + 1) (L₀ + 1) ≤ mpvSubmodule A (L₀ + 1) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro ψ hψ
  have hψGS : ψ ∈ groundSpace A (L₀ + 1) :=
    chainGroundSpace_le_groundSpace_of_isNBlkInjective
      hInj hL₀ (by omega) (by omega) (le_refl _) hψ
  obtain ⟨X, hX⟩ := hψGS
  have hLetters : ∀ a : α, X * A a = A a * X :=
    full_ring_boundary_intertwines_of_chainGroundSpace hInj hL₀ hψ hX.symm
  have hWords : ∀ ω : Fin L₀ → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X := fun ω ↦
    Kraus.commutes_evalWord_of_commutes_letters X A hLetters (List.ofFn ω)
  rw [← hX]
  exact groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_long_word_commutes
    hInj hL₀ (le_refl _) hWords

/-- Closure-property containment
\(\mathcal G_{N,L}(A) \subseteq \mathbb C\,V^{(N)}(A)\) for \(L>L₀\) and
\(L₀+1\le N\), following arXiv:2011.12127, Section IV.C, lines 2078--2090.
The equality case uses the full-ring cyclic change-of-cut argument above. -/
theorem chainGroundSpace_le_mpvSubmodule_of_normal_range_reduction [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D]
    (_hA : Kraus.IsNormal A) {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {L N : ℕ} (hN : 2 ≤ N) (hL : L₀ < L) (hLN : L ≤ N)
    (hNlarge : L₀ + 1 ≤ N) :
    chainGroundSpace A L N ≤ mpvSubmodule A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rcases hNlarge.eq_or_lt with rfl | hNstrict
  · have hLe : chainGroundSpace A L (L₀ + 1) ≤
        chainGroundSpace A (L₀ + 1) (L₀ + 1) :=
      chainGroundSpace_le_chainGroundSpace_of_le
        (A := A) (by omega) (by omega) hLN
    exact hLe.trans
      (chainGroundSpace_le_mpvSubmodule_of_isNBlkInjective_full_ring hInj hL₀)
  exact chainGroundSpace_le_mpvSubmodule_of_isNBlkInjective_of_wrapped_witness_comparison
    hInj hL₀ hN hL hLN fun η hψ hψX Ywrap Ymirror hWrap hMirror μ =>
      wrapped_mirror_witness_agree_of_chainGroundSpace (A := A) hInj hL₀ hN hL hLN
        hNstrict hψ hψX Ywrap Ymirror hWrap hMirror η μ

/-- On a periodic chain, \(\mathcal G_{N,L}(A)=\mathbb C\,V^{(N)}(A)\) for
\(L>L₀\) and \(L₀+1\le N\), by arXiv:2011.12127, Section IV.C,
lines 2078--2090. -/
theorem chainGroundSpace_eq_mpvSubmodule_normal [Finite α] {A : MPTensor α (Fin D)} [NeZero D]
    (hA : Kraus.IsNormal A) {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {L N : ℕ} (hN : 2 ≤ N) (hL : L₀ < L) (hLN : L ≤ N)
    (hNlarge : L₀ + 1 ≤ N) :
    chainGroundSpace A L N = mpvSubmodule A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  apply le_antisymm
  · exact chainGroundSpace_le_mpvSubmodule_of_normal_range_reduction
      hA hInj hL₀ hN hL hLN hNlarge
  · intro ψ hψ
    rw [mpvSubmodule, Submodule.mem_span_singleton] at hψ
    obtain ⟨c, rfl⟩ := hψ
    exact Submodule.smul_mem _ c (mpv_mem_chainGroundSpace A L N (by omega) hLN)

end MPSTensor
