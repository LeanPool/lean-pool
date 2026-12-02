/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Algebra.Word.OrderedProduct
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.GroundSpace.GroundSpace
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.NormalCommutant
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius

/-!
# Intersection property of MPS ground spaces

For an injective MPS tensor \(A\), we establish:

1. **Injectivity of the ground-space map**: `groundSpaceMap A L` is injective for
   \(L \geq 1\), yielding \(\dim G_L(A) = D^2\).

2. **Restriction to ground spaces**: An element of \(G_{L+1}(A)\) restricts to
   elements of \(G_L(A)\) on both the left \(L\)-site window (fixing the last
   index) and the right \(L\)-site window (fixing the first index).

3. **Intersection property** (the "inverting and growing back" step): conversely,
   a state on \(L+1\) sites whose left and right restrictions both lie in
   \(G_L(A)\) is itself in \(G_{L+1}(A)\).

The intersection property is the inductive step used in `UniqueGroundState.lean`
to characterize \(G_{L+1}(A)\) and prove uniqueness of the periodic-chain ground
state of the parent Hamiltonian.

## Main results

* `MPSTensor.groundSpace_inLeftGround` — forward direction, left window
* `MPSTensor.groundSpace_inRightGround` — forward direction, right window
* `MPSTensor.groundSpaceMap_injective` — injectivity for injective tensors
* `MPSTensor.groundSpaceMap_injective_of_wordSpan_eq_top` — injectivity from exact
  word-span fullness
* `MPSTensor.groundSpaceMap_injective_of_isNBlkInjective` — injectivity at a
  block-injective length
* `MPSTensor.groundSpace_finrank_eq_of_isNBlkInjective` — \(\dim G_L(A) = D^2\) at a
  block-injective length
* `MPSTensor.groundSpace_finrank_eq` — dimension equals \(D^2\)
* `MPSTensor.groundSpace_intersection` — the intersection property

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2021] arXiv:2011.12127,
  Section IV.C (see in particular lines 1976--2000 for the parent Hamiltonian
  definition, lines 2013--2078 for the intersection property)
* [MPGSC18] arXiv:1804.04964, Section 3 (one-sided inverse)
* [FNW92] Sections 3–4

## External input: cumulative and exact word spans

This file imports `TNLean.Wielandt.SpanGrowth.CumulativeToWordSpan`, which supplies
the connection from the cumulative Wielandt bound to a concrete word-span theorem:

> **Cumulative-to-word-span connection (Wielandt chain, Lemma 2(b) of arXiv:0909.5347).**
> The cumulative span \(S_n(A)\) is the linear span of all word products of length
> \(≤ n\).  `CumulativeToWordSpan` converts the statement "\(S_n(A)\) reaches the
> full matrix algebra" into exact-length fullness, namely that the
> word products of exactly length \(n\) (not just up to \(n\)) span \(M_D(ℂ)\).

In the intersection property proof: the injectivity of `groundSpaceMap A L`
(for \(L ≥ 1\)) requires the products \(A^\sigma\), with \(|\sigma| = L\), to
span the full matrix algebra.  The Wielandt machinery
supplies this conclusion from the injectivity hypothesis `Kraus.IsInjective A`:
injectivity at length 1 implies word-span fullness at all positive lengths
via the cumulative span chain, and `CumulativeToWordSpan` upgrades the
cumulative conclusion to an exact-length word-span theorem.

Under the aperiodicity hypothesis
\[
  I\in\operatorname{span}\{A^i: i\in[d]\},
\]
which follows here from injectivity at length one, the equivalence
\[
  S_n(A)=M_D(\mathbb C)
  \quad\Longleftrightarrow\quad
  \operatorname{span}\{A^w: |w|=n\}=M_D(\mathbb C)
\]
for \(n\ge 1\) is the cumulative-to-exact-length equivalence used to prove
injectivity of the ground-space map.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-! ### Auxiliary lemmas for `List.ofFn` with `Fin.snoc` and `Fin.cons` -/

omit [DecidableEq α] [Fintype α] in
/-- Evaluating a word obtained by snoc: peel off the last letter. -/
theorem evalWord_ofFn_snoc (A : MPTensor α (Fin D)) {L : ℕ}
    (σ : Fin L → α) (j : α) :
    Kraus.evalWord A (List.ofFn (Fin.snoc σ j)) =
      Kraus.evalWord A (List.ofFn σ) * A j := by
  rw [List.ofFn_snoc, Kraus.evalWord_append]
  simp [Kraus.evalWord]

omit [DecidableEq α] [Fintype α] in
/-- Evaluating a word obtained by cons: peel off the first letter. -/
theorem evalWord_ofFn_cons (A : MPTensor α (Fin D)) {L : ℕ}
    (i : α) (σ : Fin L → α) :
    Kraus.evalWord A (List.ofFn (Fin.cons i σ)) =
      A i * Kraus.evalWord A (List.ofFn σ) := by
  rw [List.ofFn_cons]
  simp [Kraus.evalWord]

/-! ### Restriction maps between site spaces -/

/-- Restrict an \((L+1)\)-site state to the first \(L\) sites by fixing the last
physical index to \(j\) (using `Fin.snoc`). -/
def restrictLastₗ {L : ℕ} (j : α) : NSiteSpace α (L + 1) →ₗ[ℂ] NSiteSpace α L where
  toFun ψ := fun σ => ψ (Fin.snoc σ j)
  map_add' ψ₁ ψ₂ := by
    ext σ
    simp
  map_smul' c ψ := by
    ext σ
    simp

/-- Restrict an \((L+1)\)-site state to the first \(L\) sites by fixing the last
physical index to \(j\) (using `Fin.snoc`). -/
noncomputable def restrictLast {L : ℕ} (ψ : NSiteSpace α (L + 1)) (j : α) :
    NSiteSpace α L :=
  restrictLastₗ j ψ

/-- Restrict an \((L+1)\)-site state to the last \(L\) sites by fixing the first
physical index to \(i\) (using `Fin.cons`). -/
def restrictFirstₗ {L : ℕ} (i : α) : NSiteSpace α (L + 1) →ₗ[ℂ] NSiteSpace α L where
  toFun ψ := fun σ => ψ (Fin.cons i σ)
  map_add' ψ₁ ψ₂ := by
    ext σ
    simp
  map_smul' c ψ := by
    ext σ
    simp

/-- Restrict an \((L+1)\)-site state to the last \(L\) sites by fixing the first
physical index to \(i\) (using `Fin.cons`). -/
noncomputable def restrictFirst {L : ℕ} (ψ : NSiteSpace α (L + 1)) (i : α) :
    NSiteSpace α L :=
  restrictFirstₗ i ψ

omit [DecidableEq α] [Fintype α] in
@[simp] theorem restrictLast_apply {L : ℕ} (ψ : NSiteSpace α (L + 1))
    (j : α) (σ : Fin L → α) :
    restrictLast ψ j σ = ψ (Fin.snoc σ j) := rfl

omit [DecidableEq α] [Fintype α] in
@[simp] theorem restrictFirst_apply {L : ℕ} (ψ : NSiteSpace α (L + 1))
    (i : α) (σ : Fin L → α) :
    restrictFirst ψ i σ = ψ (Fin.cons i σ) := rfl

omit [DecidableEq α] [Fintype α] in
/-- A vector on \(L + 1\) sites is determined by all restrictions obtained by
fixing its first physical index. -/
theorem eq_of_forall_restrictFirst_eq {L : ℕ} {ψ φ : NSiteSpace α (L + 1)}
    (h : ∀ i : α, restrictFirst ψ i = restrictFirst φ i) :
    ψ = φ := by
  ext σ
  have hσ := congr_fun (h (σ 0)) (Fin.tail σ)
  simpa [restrictFirst_apply, Fin.cons_self_tail σ] using hσ

/-! ### Ground space membership via restrictions -/

/-- A state on \(L+1\) sites has its left restriction in \(G_L(A)\): for each value of the
last physical index, the resulting \(L\)-site state lies in the ground space. -/
def InLeftGround (A : MPTensor α (Fin D)) (L : ℕ) (ψ : NSiteSpace α (L + 1)) : Prop :=
  ∀ j : α, restrictLast ψ j ∈ groundSpace A L

/-- A state on \(L+1\) sites has its right restriction in \(G_L(A)\): for each value of the
first physical index, the resulting \(L\)-site state lies in the ground space. -/
def InRightGround (A : MPTensor α (Fin D)) (L : ℕ) (ψ : NSiteSpace α (L + 1)) : Prop :=
  ∀ i : α, restrictFirst ψ i ∈ groundSpace A L

/-! ### Forward direction: ground-space elements restrict to ground-space elements

If \(\psi \in G_{L+1}(A)\), i.e. \(\psi(\sigma)=\tr(A^\sigma X)\) for some
boundary matrix \(X\), then fixing the last index \(j\) gives
\(\psi(\sigma,j)=\tr(A^\sigma A^jX)\), which lies in \(G_L(A)\) with boundary
matrix \(A^jX\). Similarly, fixing the first index \(i\) gives
\(\psi(i,\sigma)=\tr(A^\sigma XA^i)\) by trace cyclicity. -/

omit [DecidableEq α] [Fintype α] in
/-- An element of \(G_{L+1}(A)\) restricts to \(G_L(A)\) on the first \(L\) sites
(left window, fixing the last index). -/
theorem groundSpace_inLeftGround [Finite α] (A : MPTensor α (Fin D)) (L : ℕ)
    {ψ : NSiteSpace α (L + 1)} (hψ : ψ ∈ groundSpace A (L + 1)) :
    InLeftGround A L ψ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro j
  rw [groundSpace, LinearMap.mem_range] at hψ ⊢
  obtain ⟨X, rfl⟩ := hψ
  refine ⟨A j * X, ?_⟩
  ext σ
  simp only [restrictLast_apply, groundSpaceMap_apply, evalWord_ofFn_snoc, Matrix.mul_assoc]

omit [DecidableEq α] [Fintype α] in
/-- An element of \(G_{L+1}(A)\) restricts to \(G_L(A)\) on the last \(L\) sites
(right window, fixing the first index). -/
theorem groundSpace_inRightGround [Finite α] (A : MPTensor α (Fin D)) (L : ℕ)
    {ψ : NSiteSpace α (L + 1)} (hψ : ψ ∈ groundSpace A (L + 1)) :
    InRightGround A L ψ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro i
  rw [groundSpace, LinearMap.mem_range] at hψ ⊢
  obtain ⟨X, rfl⟩ := hψ
  refine ⟨X * A i, ?_⟩
  ext σ
  simp only [restrictFirst_apply, groundSpaceMap_apply, evalWord_ofFn_cons, Matrix.mul_assoc]
  -- Cycle the leading `A i` to the end of the product under the trace.
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]

/-! ### Injectivity of the ground-space map -/

omit [DecidableEq α] [Fintype α] in
/-- If words of length \(L\) span the full matrix algebra, then `groundSpaceMap A L`
has trivial kernel. -/
theorem groundSpaceMap_injective_of_wordSpan_eq_top {A : MPTensor α (Fin D)}
    {L : ℕ} (hWord : Kraus.wordSpan A L = ⊤) :
    Function.Injective (groundSpaceMap A L) := by
  have hker : (groundSpaceMap A L).ker = ⊥ := by
    apply (LinearMap.ker_eq_bot').2
    intro X hX
    have hφ :
        (Matrix.traceLinearMap (Fin D) ℂ ℂ).comp (LinearMap.mulRight ℂ X) = 0 := by
      apply LinearMap.ext_on_range
        (v := fun σ : Fin L → α => Kraus.evalWord A (List.ofFn σ))
      · simpa [Kraus.wordSpan, Kraus.wordSpan] using hWord
      · intro σ
        simpa [groundSpaceMap_apply, Matrix.traceLinearMap_apply] using
          congrArg (fun ψ => ψ σ) hX
    exact (Matrix.ext_iff_trace_mul_right (A := X) (B := 0)).2 fun N => by
      have hNX : Matrix.trace (N * X) = 0 := by
        simpa [Matrix.traceLinearMap_apply] using congrArg (fun f => f N) hφ
      rw [Matrix.trace_mul_comm, hNX, Matrix.zero_mul, Matrix.trace_zero]
  exact LinearMap.ker_eq_bot.mp hker

omit [DecidableEq α] [Fintype α] in
/-- For an injective tensor, the ground-space map is injective for any \(L ≥ 1\).

**Proof sketch**: It suffices to show \(Γ_L(X)=0 → X=0\).
If \(\operatorname{tr}(A^σ X) = 0\) for all words \(σ\) of length \(L\), and the set
\(\{A^σ\}\) spans \(M_D(ℂ)\) (which holds for \(L ≥ 1\) by the injectivity hypothesis),
then nondegeneracy of the trace pairing gives \(X = 0\). -/
theorem groundSpaceMap_injective [Finite α] {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    {L : ℕ} (hL : 0 < L) :
    Function.Injective (groundSpaceMap A L) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hword1 : Kraus.wordSpan A 1 = ⊤ := by
    have hRange :
        Set.range (fun σ : Fin 1 → α => Kraus.evalWord A (List.ofFn σ)) =
          Set.range A := by
      ext M
      constructor
      · rintro ⟨σ, rfl⟩
        exact ⟨σ 0, by simp [Kraus.evalWord]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨fun _ => i, by simp [Kraus.evalWord]⟩
    change Submodule.span ℂ
      (Set.range fun σ : Fin 1 → α => Kraus.evalWord A (List.ofFn σ)) = ⊤
    rw [hRange]
    exact hA
  have hwordL : Kraus.wordSpan A L = ⊤ := by
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    clear hL
    induction k with
    | zero => simpa using hword1
    | succ k ih =>
        rw [Kraus.wordSpan_add, ih, hword1]
        refine eq_top_iff.mpr fun M _ => ?_
        simpa using Submodule.mul_mem_mul (Submodule.mem_top (x := M))
          (Submodule.mem_top (x := (1 : Matrix (Fin D) (Fin D) ℂ)))
  exact groundSpaceMap_injective_of_wordSpan_eq_top hwordL

omit [DecidableEq α] [Fintype α] in
/-- Block injectivity at length \(L₀\) makes the map \(Γ_{L₀}\) injective. -/
theorem groundSpaceMap_injective_of_isNBlkInjective [Finite α] {A : MPTensor α (Fin D)}
    {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) :
    Function.Injective (groundSpaceMap A L₀) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  apply groundSpaceMap_injective_of_wordSpan_eq_top
  exact hInj

omit [DecidableEq α] [Fintype α] in
/-- Under block injectivity at length \(L\), the ground space \(G_L(A)\) has
dimension \(D^2\): the map \(Γ_L\) is injective on \(M_D(ℂ)\). -/
theorem groundSpace_finrank_eq_of_isNBlkInjective [Finite α] {A : MPTensor α (Fin D)} {L : ℕ}
    (hInj : Kraus.IsNBlkInjective A L) :
    Module.finrank ℂ (groundSpace A L) = D ^ 2 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [groundSpace, LinearMap.finrank_range_of_inj
    (groundSpaceMap_injective_of_isNBlkInjective hInj), Module.finrank_matrix]
  simp [pow_two]

omit [DecidableEq α] [Fintype α] in
/-- For an injective tensor, the ground space has dimension exactly \(D^2\) for
\(L \geq 1\).

This follows from injectivity of `groundSpaceMap` (which has domain \(M_D(ℂ)\) of
dimension \(D^2\)) together with the dimension upper bound
\(\dim G_L(A) \leq D^2\). -/
theorem groundSpace_finrank_eq [Finite α] {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    {L : ℕ} (hL : 0 < L) :
    Module.finrank ℂ ↥(groundSpace A L) = D ^ 2 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let e : Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] groundSpace A L :=
    LinearEquiv.ofInjective (groundSpaceMap A L) (groundSpaceMap_injective hA hL)
  calc
    Module.finrank ℂ ↥(groundSpace A L)
        = Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) := by
            simpa [groundSpace] using (LinearEquiv.finrank_eq e).symm
    _ = (Fintype.card (Fin D) * Fintype.card (Fin D)) * Module.finrank ℂ ℂ := by
          simpa using (Module.finrank_matrix ℂ ℂ (Fin D) (Fin D))
    _ = D * D := by simp
    _ = D ^ 2 := by simp [pow_two]

/-! ### The intersection property -/

omit [DecidableEq α] [Fintype α] in
/-- The open-boundary matrices of the one-site restrictions of a state on
\(K+2\) sites agree on the common \(K\)-site interior: if fixing the first
letter to \(i\) gives \(\Gamma_{K+1}(Y_i)\) and fixing the last letter to
\(j\) gives \(\Gamma_{K+1}(Z_j)\), then
\(\Gamma_K(A^jY_i)=\Gamma_K(Z_jA^i)\).

This is the overlap comparison in the "inverting and growing back" step of
arXiv:2011.12127, Section IV.C, lines 2013--2078. -/
theorem groundSpaceMap_mul_eq_of_restrict [Finite α] {A : MPTensor α (Fin D)} {K : ℕ}
    {ψ : NSiteSpace α (K + 2)} {Y Z : α → Matrix (Fin D) (Fin D) ℂ}
    (hY : ∀ i, restrictFirst ψ i = groundSpaceMap A (K + 1) (Y i))
    (hZ : ∀ j, restrictLast ψ j = groundSpaceMap A (K + 1) (Z j)) (i j : α) :
    groundSpaceMap A K (A j * Y i) = groundSpaceMap A K (Z j * A i) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext σ
  have hYi :
      groundSpaceMap A K (A j * Y i) σ = ψ (Fin.cons i (Fin.snoc σ j)) := by
    calc
      groundSpaceMap A K (A j * Y i) σ
          = Matrix.trace (Kraus.evalWord A (List.ofFn σ) * (A j * Y i)) := by
              simp [groundSpaceMap_apply]
      _ = Matrix.trace (Kraus.evalWord A (List.ofFn (Fin.snoc σ j)) * Y i) := by
            rw [evalWord_ofFn_snoc]
            simp [Matrix.mul_assoc]
      _ = ψ (Fin.cons i (Fin.snoc σ j)) := by
            simpa [restrictFirst_apply, groundSpaceMap_apply] using
              (congrArg (fun φ => φ (Fin.snoc σ j)) (hY i)).symm
  have hZj :
      groundSpaceMap A K (Z j * A i) σ = ψ (Fin.snoc (Fin.cons i σ) j) := by
    calc
      groundSpaceMap A K (Z j * A i) σ
          = Matrix.trace (Kraus.evalWord A (List.ofFn σ) * (Z j * A i)) := by
              simp [groundSpaceMap_apply]
      _ = Matrix.trace (Kraus.evalWord A (List.ofFn (Fin.cons i σ)) * Z j) := by
            simpa [evalWord_ofFn_cons, Matrix.mul_assoc] using
              Matrix.trace_mul_cycle' (Kraus.evalWord A (List.ofFn σ)) (Z j) (A i)
      _ = ψ (Fin.snoc (Fin.cons i σ) j) := by
            simpa [restrictLast_apply, groundSpaceMap_apply] using
              (congrArg (fun φ => φ (Fin.cons i σ)) (hZ j)).symm
  rw [hYi, hZj, Fin.cons_snoc_eq_snoc_cons]

omit [DecidableEq α] in
/-- Growing back from intertwined boundary matrices. Let \(\psi\) be a state on
\(K+1\) sites whose restriction with first letter \(i\) is
\(\Gamma_K(Y_i)\), and suppose \(A^jY_i=Z_jA^i\) for all \(i,j\). If some
matrices \(R_j\) satisfy \(\sum_jR_jA^j=1\), then
\(\psi=\Gamma_{K+1}(X)\) with \(X=\sum_jR_jZ_j\).

For an injective tensor the \(R_j\) are the scalar decomposition coefficients of
the identity; for a left-canonical tensor they are the adjoints
\((A^j)^\dagger\). This is the final step of the "inverting and growing back"
argument of arXiv:2011.12127, Section IV.C, lines 2013--2078. -/
theorem mem_groundSpace_succ_of_intertwine {A : MPTensor α (Fin D)} {K : ℕ}
    {ψ : NSiteSpace α (K + 1)} {Y Z : α → Matrix (Fin D) (Fin D) ℂ}
    (R : α → Matrix (Fin D) (Fin D) ℂ) (hR : ∑ j, R j * A j = 1)
    (hY : ∀ i, restrictFirst ψ i = groundSpaceMap A K (Y i))
    (hCompat : ∀ i j, A j * Y i = Z j * A i) :
    ψ ∈ groundSpace A (K + 1) := by
  classical
  let X : Matrix (Fin D) (Fin D) ℂ := ∑ j, R j * Z j
  have hY_eq : ∀ i, Y i = X * A i := by
    intro i
    calc
      Y i = (∑ j, R j * A j) * Y i := by rw [hR, Matrix.one_mul]
      _ = ∑ j, R j * (Z j * A i) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_assoc, hCompat i j]
      _ = X * A i := by
            simp only [X, Finset.sum_mul, Matrix.mul_assoc]
  rw [groundSpace, LinearMap.mem_range]
  refine ⟨X, ?_⟩
  ext τ
  have hτ :
      ψ (Fin.cons (τ 0) (Fin.tail τ)) =
        Matrix.trace (Kraus.evalWord A (List.ofFn (Fin.tail τ)) * Y (τ 0)) := by
    simpa [restrictFirst_apply, groundSpaceMap_apply] using
      congrArg (fun φ => φ (Fin.tail τ)) (hY (τ 0))
  calc
    groundSpaceMap A (K + 1) X τ
        = Matrix.trace (Kraus.evalWord A (List.ofFn (Fin.cons (τ 0) (Fin.tail τ))) * X) := by
            rw [← Fin.cons_self_tail τ]
            simp [groundSpaceMap_apply]
    _ = Matrix.trace (A (τ 0) * Kraus.evalWord A (List.ofFn (Fin.tail τ)) * X) := by
          rw [evalWord_ofFn_cons, Matrix.mul_assoc]
    _ = Matrix.trace (Kraus.evalWord A (List.ofFn (Fin.tail τ)) * (X * A (τ 0))) := by
          simpa [Matrix.mul_assoc] using
            (Matrix.trace_mul_cycle' (Kraus.evalWord A (List.ofFn (Fin.tail τ))) X (A (τ 0))).symm
    _ = ψ (Fin.cons (τ 0) (Fin.tail τ)) := by rw [← hY_eq (τ 0), hτ]
    _ = ψ τ := by rw [Fin.cons_self_tail τ]

omit [DecidableEq α] [Fintype α] in
/-- Nontrivial direction of the intersection property for injective MPS: a state
on \(L+1\) sites that restricts to ground-space elements on both the left and right
\(L\)-site windows is itself in \(G_{L+1}(A)\).

This is the "inverting and growing back" step. The proof proceeds as follows:

1. From `InRightGround`: for each \(i\), ∃ unique \(Y_i\) with
   \(ψ(i, σ) = \operatorname{tr}(A^σ · Y_i)\).
2. From `InLeftGround`: for each \(j\), ∃ unique \(Z_j\) with
   \(ψ(σ, j) = \operatorname{tr}(A^σ · Z_j)\).
3. Matching on the overlap and using trace-pairing nondegeneracy:
   \(A^j · Y_i = Z_j · A^i\) for all \(i, j\).
4. Apply the decomposition map (one-sided inverse from `OneSidedInverse.lean`):
   sum over \(i\) with decomposition coefficients of the identity to get
   \(Y_i = X' · A^i\) for a single matrix \(X' = ∑ⱼ (Ψ(I))ⱼ · Z_j\).
5. By trace cyclicity, \(ψ(σ) = \operatorname{tr}(A^σ · X')\), so \(ψ ∈ G_{L+1}(A)\).

The formal overlap argument uses the \((L - 1)\)-site intersection, so we state
the theorem with the exact hypothesis \(1 < L\). -/
theorem groundSpace_intersection [Finite α] {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    {L : ℕ} (hL : 1 < L) {ψ : NSiteSpace α (L + 1)}
    (hLeft : InLeftGround A L ψ) (hRight : InRightGround A L ψ) :
    ψ ∈ groundSpace A (L + 1) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  have hK : 0 < K := by omega
  choose Y hY using fun i => LinearMap.mem_range.mp (hRight i)
  choose Z hZ using fun j => LinearMap.mem_range.mp (hLeft j)
  refine mem_groundSpace_succ_of_intertwine (Z := Z)
    (fun j => Kraus.decompositionMap hA 1 j • (1 : Matrix (Fin D) (Fin D) ℂ)) ?_
    (fun i => (hY i).symm) fun i j => groundSpaceMap_injective hA hK
      (groundSpaceMap_mul_eq_of_restrict (fun i => (hY i).symm) (fun j => (hZ j).symm) i j)
  simp only [smul_mul_assoc, Matrix.one_mul]
  exact Kraus.decompositionMap_sum hA 1

omit [DecidableEq α] [Fintype α] in
/-- The ground space on \(L+1\) sites is characterized by the intersection property:
\(ψ ∈ G_{L+1}(A)\) iff both the left and right \(L\)-site restrictions lie in \(G_L(A)\). -/
theorem groundSpace_iff_left_right [Finite α] {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    {L : ℕ} (hL : 1 < L) {ψ : NSiteSpace α (L + 1)} :
    ψ ∈ groundSpace A (L + 1) ↔ InLeftGround A L ψ ∧ InRightGround A L ψ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact ⟨fun h => ⟨groundSpace_inLeftGround A L h, groundSpace_inRightGround A L h⟩,
     fun ⟨hL', hR'⟩ => groundSpace_intersection hA hL hL' hR'⟩

end MPSTensor
