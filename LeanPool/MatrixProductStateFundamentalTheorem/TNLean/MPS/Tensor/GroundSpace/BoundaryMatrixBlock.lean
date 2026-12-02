/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.GroundSpace.WrappingWindow

/-!
# Block-injective boundary-matrix commutation

For a block-injective MPS tensor (injective after blocking \(L_0\) sites), a boundary
matrix `X` whose length-\(L_0\) windowed products satisfy a single matrix equation
commutes with every one-site matrix `A j`. This is the block-injective analogue of
`boundary_matrix_commutes`, with the single-site spanning replaced by the
length-\(L_0\) block span and the complement cancellation handled by the block
annihilation lemma `eq_zero_of_mul_evalWord_eq_zero_of_isNBlkInjective_of_le_mul`.

For the normal range-reduction argument of arXiv:2011.12127, Section IV.C, this
reduces the one-site commutation relation to the displayed boundary matrix
identity, which is not yet proved. See
`docs/paper-gaps/cpgsv21_normal_range_reduction.tex`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- **Block-injective boundary-matrix commutation.**

Let `A` be block injective with injectivity length \(L_0 > 0\). Suppose a boundary
matrix `X` and a family `Y` of matrices indexed by length-`K` complement words
satisfy the boundary matrix identity
\[
  X \cdot A^{\sigma_{\mathrm{tail}}} \cdot A^{\sigma_{\mathrm{comp}}}
  = A^{\sigma_{\mathrm{tail}}} \cdot Y_{\sigma_{\mathrm{comp}}}
\]
for every length-\(L_0\) head word `σ_tail` and every length-`K` complement word
`σ_comp`. Then `X` commutes with every one-site matrix `A j`.

The length-\(L_0\) head span exhausts the full matrix algebra, promoting the equation
to all matrices \(M_1\), and the block annihilation lemma cancels the length-`K`
complement.
Thus the displayed identity implies the commutation relation \(XA^j=A^jX\). -/
theorem boundary_matrix_commutes_of_isNBlkInjective_of_block_matEq [Finite α]
    {A : MPTensor α (Fin D)} {L₀ K : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (Y : (Fin K → α) → Matrix (Fin D) (Fin D) ℂ)
    (hMatEq : ∀ (σ_tail : Fin L₀ → α) (σ_comp : Fin K → α),
      X * Kraus.evalWord A (List.ofFn σ_tail) * Kraus.evalWord A (List.ofFn σ_comp)
        = Kraus.evalWord A (List.ofFn σ_tail) * Y σ_comp) :
    ∀ j : α, X * A j = A j * X := by
  classical
  have : Fintype α := Fintype.ofFinite α
  -- Step 1: span the length-\(L_0\) head to promote the equation to all matrices \(M_1\).
  have hStep1 : ∀ (M₁ : Matrix (Fin D) (Fin D) ℂ) (σ_comp : Fin K → α),
      X * M₁ * Kraus.evalWord A (List.ofFn σ_comp) = M₁ * Y σ_comp := by
    intro M₁ σ_comp
    have hfg : (LinearMap.mulLeft ℂ X).comp
        (LinearMap.mulRight ℂ (Kraus.evalWord A (List.ofFn σ_comp)))
        = LinearMap.mulRight ℂ (Y σ_comp) := by
      apply LinearMap.ext_on_range
        (v := fun σ : Fin L₀ → α => Kraus.evalWord A (List.ofFn σ))
      · simpa [Kraus.wordSpan] using (show Kraus.wordSpan A L₀ = ⊤ from hInj)
      · intro σ_tail
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply]
        rw [← Matrix.mul_assoc]
        exact hMatEq σ_tail σ_comp
    have hcong := congrArg (· M₁) hfg
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply] at hcong
    rw [← Matrix.mul_assoc] at hcong
    exact hcong
  -- Step 2: take \(M_1 = 1\) to identify \(Y_{\sigma} = X \cdot A^{\sigma}\) on the complement.
  have hY : ∀ σ_comp : Fin K → α,
      Y σ_comp = X * Kraus.evalWord A (List.ofFn σ_comp) := by
    intro σ_comp
    have h := hStep1 1 σ_comp
    simp only [mul_one, one_mul] at h
    exact h.symm
  -- Step 3: the commutator annihilates every length-`K` complement word.
  intro j
  have hB : ∀ σ_comp : Fin K → α,
      (X * A j - A j * X) * Kraus.evalWord A (List.ofFn σ_comp) = 0 := by
    intro σ_comp
    have h1 := hStep1 (A j) σ_comp
    rw [hY σ_comp, ← Matrix.mul_assoc] at h1
    rw [sub_mul, sub_eq_zero]
    exact h1
  -- Step 4: block injectivity turns annihilation at length \(K \le (K+1)\cdot L_0\) into \(0\).
  have hzero : X * A j - A j * X = 0 :=
    eq_zero_of_mul_evalWord_eq_zero_of_isNBlkInjective_of_le_mul hInj
      (q := K + 1) (Nat.succ_le_succ (Nat.zero_le K))
      (le_trans (Nat.le_succ K) (Nat.le_mul_of_pos_right (K + 1) hL₀)) hB
  exact sub_eq_zero.mp hzero

/-- **Boundary-restriction equality from commutation and the one-sided products.**

Suppose \(X\) commutes with every one-site matrix \(A^j\), as obtained from the
boundary matrix identity, and the two boundary-crossing supports give the
one-sided product equations
\[
  W_\eta \, A^j = A^\mu \, A^j \, X,
  \qquad
  X \, A^j \, A^\mu = A^j \, V_\eta,
\]
for the boundary-restriction matrices \(W_\eta\) and \(V_\eta\). Then the two
matrices agree after right multiplication by each one-site matrix:
\(W_\eta \, A^j = V_\eta \, A^j\).

The second one-sided equation and the commutation relations give, for every \(k\),
\[
  A^k V_\eta
  =
  X A^k A^\mu
  =
  A^k X A^\mu
  =
  A^k A^\mu X .
\]
The left-sided uniqueness lemma therefore forces \(V_\eta=A^\mu X\). The first
one-sided equation then yields
\[
  W_\eta A^j
  =
  A^\mu A^jX
  =
  A^\mu X A^j
  =
  V_\eta A^j .
\]
This is the comparison of the two boundary-crossing restrictions after the
one-site commutation relation has been obtained; see
`docs/paper-gaps/cpgsv21_normal_range_reduction.tex`. -/
theorem boundary_restrictions_eq_of_commutes_and_one_sided [Finite α]
    {A : MPTensor α (Fin D)} {L₀ m : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (W V : α → Matrix (Fin D) (Fin D) ℂ) (μ : Fin m → α)
    (hComm : ∀ j : α, X * A j = A j * X)
    (hWrap : ∀ η j : α,
      W η * A j = Kraus.evalWord A (List.ofFn μ) * A j * X)
    (hMirror : ∀ η j : α,
      X * A j * Kraus.evalWord A (List.ofFn μ) = A j * V η) :
    ∀ η j : α, W η * A j = V η * A j := by
  classical
  have : Fintype α := Fintype.ofFinite α
  -- Single-site commutation extends to commutation with every word.
  have hCommWord : ∀ w : List α,
      X * Kraus.evalWord A w = Kraus.evalWord A w * X := by
    intro w
    induction w with
    | nil => simp [Kraus.evalWord_nil]
    | cons a rest ih =>
      rw [Kraus.evalWord_cons, ← Matrix.mul_assoc, hComm a, Matrix.mul_assoc, ih,
        ← Matrix.mul_assoc]
  intro η j
  have hV : V η = Kraus.evalWord A (List.ofFn μ) * X := by
    apply left_witness_unique_of_isNBlkInjective hInj hL₀
    intro k
    have h := hMirror η k
    rw [← h, hComm k, Matrix.mul_assoc, hCommWord (List.ofFn μ)]
  rw [hWrap η j, hV, Matrix.mul_assoc, ← hComm j, ← Matrix.mul_assoc]

end MPSTensor
