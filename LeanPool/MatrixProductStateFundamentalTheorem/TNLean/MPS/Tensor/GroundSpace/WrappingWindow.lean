/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.GroundSpace.WrappingWindowLastSiteFactorization
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.Wielandt.SpanGrowth.VectorToMatrixSpan
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.Gauge.FiniteLength
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.GroundSpace.BlockStrip

/-!
# Periodic boundary closure for MPS chains

This file proves that the boundary matrix \(X\) arising from the open-chain
intersection property commutes with all one-site matrices \(A_j\) of an
injective MPS tensor on a periodic chain.

## Proof strategy

On a periodic chain of \(N\) sites with window size \(L\), the boundary-crossing
cyclic window starts at position \(N-1\) and contains the first \(L-1\) sites. The proof
proceeds as follows:

1. At the boundary-crossing position \(N-1\), the cyclic configuration separates into
   the \(L\) sites of the boundary-crossing support and the complementary
   sites labelled by \(\tau\).

2. The corresponding word product factors as
   \(A^{\mathrm{tail}}A^{\mathrm{comp}}A^{\sigma_0}\), so trace cyclicity
   rotates the tensor at the periodic boundary.

3. The rotation gives an identity of the form
   \(X A^{\mathrm{tail}}A^{\mathrm{comp}}
     = A^{\mathrm{tail}}Y_\tau\)
   for every boundary tail and every condition on the complementary sites.

4. Block injectivity extends the identity from word products to the full
   matrix algebra. Applying the same spanning argument to the complementary
   words gives \(XM=MX\) for every matrix \(M\), hence \(XA_j=A_jX\).

## Main results

The main statements show that the two identities
\[
  A^\mu A^j X = Y_\mu A^j,
  \qquad
  X A^j A^\mu = A^jY_\mu
\]
imply commutation with fixed-length word products; that fixed-length
commutation propagates to long words; and that block injectivity then gives
\(XA_j=A_jX\) for every one-site matrix. They also record the one-sided
uniqueness consequences of block injectivity used in the periodic-boundary
comparison.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2021] arXiv:2011.12127,
  Section IV.C, lines 1976--2094
* [FNW92] Sections 3–4

## External input — Quantum Wielandt vector-to-matrix span

This file imports `TNLean.Wielandt.SpanGrowth.VectorToMatrixSpan`, which supplies
the spanning step used in the periodic boundary-closure argument:

> **Vector-to-matrix spanning step (arXiv:0909.5347, Lemma 2(a) / Wolf Chapter 6).**
> If the vector-valued images of Kraus word products span the full vector space
> \(ℂ^D\), then the matrix-valued word products span the full matrix
> algebra \(M_D(ℂ)\).  Concretely: \(\operatorname{span}\{A_w v\} = \mathbb C^D\)
> for all \(v \ne 0\) implies \(\operatorname{span}\{A_w\} = M_D(\mathbb C)\).

In MPS notation after blocking: for an injective tensor \(A\), the Kraus word
products of length \(L-1\) span \(M_D(\mathbb C)\).
This spanning conclusion is what allows the proof to extend the word-compatibility
identity from word products to arbitrary matrices \(M\), yielding \(XM=MX\)
for all matrices \(M\), hence \(XA_j=A_jX\) for each one-site matrix.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [DecidableEq α] [Fintype α] in
private theorem fin_cons_mk_succ {L : ℕ} (i : α) (σ : Fin L → α)
    (k : Fin L) (h : k.val + 1 < L + 1) :
    (Fin.cons (n := L) (α := fun _ => α) i σ) ⟨k.val + 1, h⟩ = σ k := by
  have hidx : (⟨k.val + 1, h⟩ : Fin (L + 1)) = k.succ := by
    ext
    rfl
  rw [hidx, Fin.cons_succ]

/-! ### Factorization at the second boundary-crossing position

At the second boundary-crossing position \(N - L + 1\), the cyclic word starts
with the last window site, then runs through the complement, then finishes with
the remaining \(L - 1\) window sites.  This yields the factorization needed for
the second block-injective extraction. -/

omit [DecidableEq α] [Fintype α] in
/-- At the second boundary-crossing position \(N - L + 1\), site \(0\) carries
the final window entry \(\sigma_w(L-1)\). -/
private theorem cyclicCfg_mirror_zero_eq {N L : ℕ} (hN : 2 ≤ N) (hLN : L ≤ N) (hL : 1 < L)
    (σ_w : Fin L → α) (τ : Fin N → α) :
    cyclicCfg (by omega : 0 < N) L ⟨N - L + 1, by omega⟩ σ_w τ ⟨0, by omega⟩ =
      σ_w ⟨L - 1, by omega⟩ := by
  simp only [cyclicCfg]
  have hoffset : (0 + N - (N - L + 1)) % N = L - 1 := by
    have : 0 + N - (N - L + 1) = L - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hoffset_lt : (0 + N - (N - L + 1)) % N < L := by
    rw [hoffset]
    omega
  rw [dite_eq_left hoffset_lt]
  apply congrArg σ_w
  ext
  exact hoffset

omit [DecidableEq α] [Fintype α] in
/-- At the second boundary-crossing position \(N - L + 1\), the complement sites
\(1,\ldots,N-L\) keep their \(\tau\) values. -/
private theorem cyclicCfg_mirror_complement_site {N L : ℕ}
    (hN : 2 ≤ N) (_hLN : L ≤ N) (hL : 1 < L)
    (σ_w : Fin L → α) (τ : Fin N → α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < N - L + 1) :
    cyclicCfg (by omega : 0 < N) L ⟨N - L + 1, by omega⟩ σ_w τ ⟨k, by omega⟩ =
      τ ⟨k, by omega⟩ := by
  simp only [cyclicCfg]
  have hoffset : (k + N - (N - L + 1)) % N = k + L - 1 := by
    have : k + N - (N - L + 1) = k + L - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [dite_eq_right (show ¬((k + N - (N - L + 1)) % N < L) by rw [hoffset]; omega)]

omit [DecidableEq α] [Fintype α] in
/-- At the second boundary-crossing position \(N - L + 1\), the final \(L - 1\)
physical sites carry the first \(L - 1\) entries of the window. -/
private theorem cyclicCfg_mirror_window_site {N L : ℕ}
    (hN : 2 ≤ N) (_hLN : L ≤ N) (hL : 1 < L)
    (σ_w : Fin L → α) (τ : Fin N → α)
    {k : ℕ} (hk : k < L - 1) :
    cyclicCfg (by omega : 0 < N) L ⟨N - L + 1, by omega⟩ σ_w τ
        ⟨N - L + 1 + k, by omega⟩ =
      σ_w ⟨k, by omega⟩ := by
  simp only [cyclicCfg]
  have hoffset : (N - L + 1 + k + N - (N - L + 1)) % N = k := by
    have : N - L + 1 + k + N - (N - L + 1) = N + k := by omega
    rw [this, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [dite_eq_left (show (N - L + 1 + k + N - (N - L + 1)) % N < L by rw [hoffset]; omega)]
  congr 1; ext; simp [hoffset]

omit [DecidableEq α] [Fintype α] in
/-- At the second boundary-crossing position \(N - L + 1\), the cyclic word factors as
the final window letter, then the complement word, then the remaining
\((L - 1)\)-site window head. -/
private theorem evalWord_cyclicCfg_cons [Finite α] {A : MPTensor α (Fin D)}
    {M L : ℕ} (hM : 1 ≤ M) (hLN : L ≤ M + 1) (hL : 1 < L)
    (σ_w : Fin L → α) (τ : Fin (M + 1) → α) :
    Kraus.evalWord A (List.ofFn (cyclicCfg (by omega : 0 < M + 1) L
      ⟨M + 1 - L + 1, by omega⟩ σ_w τ)) =
    A (σ_w ⟨L - 1, by omega⟩) *
      Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - L) => τ ⟨k.val + 1, by omega⟩)) *
      Kraus.evalWord A (List.ofFn (fun k : Fin (L - 1) =>
        σ_w ⟨k.val, Nat.lt_trans k.isLt (by omega)⟩)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let cfg : Fin (M + 1) → α :=
    cyclicCfg (by omega : 0 < M + 1) L ⟨M + 1 - L + 1, by omega⟩ σ_w τ
  let comp : Fin (M + 1 - L) → α := fun k => τ ⟨k.val + 1, by omega⟩
  let head : Fin (L - 1) → α := fun k => σ_w ⟨k.val, Nat.lt_trans k.isLt (by omega)⟩
  let tail : Fin M → α := fun k =>
    if h : k.val < M + 1 - L
    then comp ⟨k.val, h⟩
    else head ⟨k.val - (M + 1 - L), by omega⟩
  have hcons : cfg = Fin.cons (σ_w ⟨L - 1, by omega⟩) tail := by
    funext x
    refine Fin.cases ?_ ?_ x
    · simpa [cfg] using cyclicCfg_mirror_zero_eq (by omega : 2 ≤ M + 1) hLN hL σ_w τ
    · intro k
      rw [Fin.cons_succ]
      by_cases hkC : k.val < M + 1 - L
      · have hcomp := cyclicCfg_mirror_complement_site (by omega : 2 ≤ M + 1) hLN hL σ_w τ
          (show 1 ≤ k.val + 1 from by omega) (show k.val + 1 < M + 1 - L + 1 from by omega)
        have hsucc : (Fin.succ k : Fin (M + 1)) = ⟨k.val + 1, by omega⟩ := by
          ext
          simp [Fin.succ]
        simpa [cfg, tail, comp, hkC, hsucc] using hcomp
      · have hwin := cyclicCfg_mirror_window_site (by omega : 2 ≤ M + 1) hLN hL σ_w τ
          (k := k.val - (M + 1 - L)) (show k.val - (M + 1 - L) < L - 1 from by omega)
        have hsucc : (Fin.succ k : Fin (M + 1)) =
            ⟨M + 1 - L + 1 + (k.val - (M + 1 - L)), by omega⟩ := by
          ext
          simp [Fin.succ]
          omega
        simpa [cfg, tail, head, comp, hkC, hsucc] using hwin
  have htail : List.ofFn tail = List.ofFn comp ++ List.ofFn head := by
    rw [List.ofFn_congr (show M = (M + 1 - L) + (L - 1) by omega), List.ofFn_add]
    refine congrArg₂ (· ++ ·) (List.ofFn_inj.mpr (funext fun k => ?_))
      (List.ofFn_inj.mpr (funext fun k => ?_)) <;> simp [tail, comp, head]
  rw [show List.ofFn cfg = List.ofFn (Fin.cons (σ_w ⟨L - 1, by omega⟩) tail) by rw [hcons]]
  rw [evalWord_ofFn_cons, htail, Kraus.evalWord_append]
  simp [comp, head, Matrix.mul_assoc]

/-! ### Trace rotation and matrix equation extraction

Use \(\operatorname{tr}(P \cdot Q) = \operatorname{tr}(Q \cdot P)\) to rotate
across the periodic boundary,
then extract a matrix equation via `groundSpaceMap_injective`. -/

omit [DecidableEq α] [Fintype α] in
private theorem wrapping_window_matEq [Finite α] {A : MPTensor α (Fin D)}
    (hA : Kraus.IsInjective A) {L : ℕ} (hL : 1 < L) {M : ℕ} (hM : 1 ≤ M) (hLN : L ≤ M + 1)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (Y : (Fin (M + 1) → α) → Matrix (Fin D) (Fin D) ℂ)
    (hY : ∀ τ σ_w, Matrix.trace (Kraus.evalWord A (List.ofFn
          (cyclicCfg (by omega : 0 < M + 1) L ⟨M, by omega⟩ σ_w τ)) * X) =
        Matrix.trace (Kraus.evalWord A (List.ofFn σ_w) * Y τ)) :
    ∀ (σ_tail : Fin (L - 1) → α) (τ : Fin (M + 1) → α),
      X * Kraus.evalWord A (List.ofFn σ_tail) *
        Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - L) =>
          τ ⟨k.val + L - 1, by omega⟩)) =
      Kraus.evalWord A (List.ofFn σ_tail) * Y τ := by
  have : Fintype α := Fintype.ofFinite α
  -- Trace rotation FIRST (before mkσ to avoid whnf blowup)
  have hTraceRot : ∀ (σ_w : Fin L → α) (τ : Fin (M + 1) → α),
      Matrix.trace (A (σ_w ⟨0, by omega⟩) * X *
        Kraus.evalWord A (List.ofFn (fun k : Fin M =>
          cyclicCfg (by omega : 0 < M + 1) L ⟨M, by omega⟩ σ_w τ (Fin.castSucc k)))) =
      Matrix.trace (Kraus.evalWord A (List.ofFn σ_w) * Y τ) := by
    intro σ_w τ
    set P := Kraus.evalWord A (List.ofFn (fun k : Fin M =>
      cyclicCfg (by omega : 0 < M + 1) L ⟨M, by omega⟩ σ_w τ (Fin.castSucc k)))
    set Aj := A (σ_w ⟨0, by omega⟩)
    calc Matrix.trace (Aj * X * P)
        = Matrix.trace (P * (Aj * X)) := Matrix.trace_mul_comm (Aj * X) P
      _ = Matrix.trace (P * Aj * X) := by rw [← Matrix.mul_assoc]
      _ = Matrix.trace (Kraus.evalWord A (List.ofFn
            (cyclicCfg (by omega : 0 < M + 1) L ⟨M, by omega⟩ σ_w τ)) * X) := by
          rw [← evalWord_cyclicCfg_snoc hM (by omega) hL σ_w τ]
      _ = Matrix.trace (Kraus.evalWord A (List.ofFn σ_w) * Y τ) := hY τ σ_w
  -- Build σ_w from j and σ_tail
  let mkσ (j : α) (σ_tail : Fin (L - 1) → α) : Fin L → α :=
    fun k => if h : k.val = 0 then j else σ_tail ⟨k.val - 1, by omega⟩
  -- Properties of mkσ
  have mkσ_zero : ∀ j σ_tail, mkσ j σ_tail ⟨0, by omega⟩ = j := by
    intro j σ_tail; simp [mkσ]
  have mkσ_tail_eq : ∀ j σ_tail,
      (fun k : Fin (L - 1) => (mkσ j σ_tail) ⟨k.val + 1, by omega⟩) = σ_tail := by
    intro j σ_tail; ext ⟨k, hk⟩
    simp [mkσ]
  have mkσ_evalWord : ∀ j σ_tail,
      Kraus.evalWord A (List.ofFn (mkσ j σ_tail)) =
      A j * Kraus.evalWord A (List.ofFn σ_tail) := by
    intro j σ_tail
    have hlist : List.ofFn (mkσ j σ_tail) = [j] ++ List.ofFn σ_tail := by
      apply List.ext_getElem
      · simp [List.length_ofFn]; omega
      · intro k hk1 hk2
        simp only [List.length_ofFn] at hk1
        simp only [List.getElem_ofFn]
        by_cases hk0 : k = 0
        · subst hk0; simp [mkσ]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_cons, List.length_nil]
          rw [List.getElem_ofFn]
          simp [mkσ, show k ≠ 0 from hk0]
    rw [hlist, Kraus.evalWord_append]; simp [Kraus.evalWord_cons, Kraus.evalWord_nil]
  -- Matrix equation via groundSpaceMap_injective on 1 site
  intro σ_tail τ
  apply groundSpaceMap_injective hA (show 0 < 1 from by omega)
  ext σ₁
  simp only [groundSpaceMap_apply]
  rw [show List.ofFn σ₁ = [σ₁ 0] from by
    apply List.ext_getElem <;> simp]
  simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, mul_one]
  have key := hTraceRot (mkσ (σ₁ 0) σ_tail) τ
  rw [mkσ_zero] at key
  rw [init_evalWord_split hM (by omega) hL (mkσ (σ₁ 0) σ_tail) τ] at key
  rw [mkσ_tail_eq] at key
  rw [mkσ_evalWord] at key
  rw [Matrix.mul_assoc (A (σ₁ 0)) X, ← Matrix.mul_assoc X,
      Matrix.mul_assoc (A (σ₁ 0))] at key
  exact key

omit [DecidableEq α] [Fintype α] in
/-- Block injectivity strips the cyclic-window tail block at the boundary and
yields the one-sided compatibility \(C_τ A_j X = Y_τ A_j\). The
complementary second cyclic-window comparison is the remaining local step
needed for the two-sided relation. -/
theorem wrapping_window_compatibility_of_isNBlkInjective [Finite α]
    {A : MPTensor α (Fin D)} {L₀ M : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hM : L₀ ≤ M)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (Y : (Fin (M + 1) → α) → Matrix (Fin D) (Fin D) ℂ)
    (hY : ∀ τ σ_w, Matrix.trace (Kraus.evalWord A (List.ofFn
          (cyclicCfg (by omega : 0 < M + 1) (L₀ + 1) ⟨M, by omega⟩ σ_w τ)) * X) =
        Matrix.trace (Kraus.evalWord A (List.ofFn σ_w) * Y τ)) :
    ∀ (j : α) (τ : Fin (M + 1) → α),
      Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - (L₀ + 1)) =>
        τ ⟨k.val + L₀, by omega⟩)) * A j * X =
      Y τ * A j := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hM1 : 1 ≤ M := by omega
  have hL : 1 < L₀ + 1 := by omega
  intro j τ
  apply groundSpaceMap_injective_of_isNBlkInjective hInj
  ext σ_tail
  have key := hY τ (Fin.cons j σ_tail)
  rw [evalWord_cyclicCfg_snoc hM1 (by omega) hL (Fin.cons j σ_tail) τ] at key
  rw [init_evalWord_split hM1 (by omega) hL (Fin.cons j σ_tail) τ] at key
  rw [evalWord_ofFn_cons] at key
  simp only [fin_cons_mk_succ] at key
  have key' :
      Matrix.trace
          (Kraus.evalWord A (List.ofFn σ_tail) *
            (Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - (L₀ + 1)) =>
              τ ⟨k.val + L₀, by omega⟩)) *
              A j * X)) =
        Matrix.trace (A j * Kraus.evalWord A (List.ofFn σ_tail) * Y τ) := by
    simpa [Matrix.mul_assoc] using key
  simp only [groundSpaceMap_apply] at *
  calc
    Matrix.trace
        (Kraus.evalWord A (List.ofFn σ_tail) *
          (Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - (L₀ + 1)) =>
            τ ⟨k.val + L₀, by omega⟩)) *
            A j * X))
      = Matrix.trace (A j * Kraus.evalWord A (List.ofFn σ_tail) * Y τ) := key'
    _ = Matrix.trace ((Kraus.evalWord A (List.ofFn σ_tail) * Y τ) * A j) := by
          simpa [Matrix.mul_assoc] using
            (Matrix.trace_mul_comm (A j) (Kraus.evalWord A (List.ofFn σ_tail) * Y τ))
    _ = Matrix.trace
        (Kraus.evalWord A (List.ofFn σ_tail) * (Y τ * A j)) := by
          simp [Matrix.mul_assoc]

omit [DecidableEq α] [Fintype α] in
/-- The second cyclic position used in the closure property exposes the
compatibility \(X A_j C_τ = A_j Y_τ\) after block-injective cancellation of the
trailing \(L₀\)-site block. -/
theorem wrapping_window_mirror_compatibility_of_isNBlkInjective [Finite α]
    {A : MPTensor α (Fin D)} {L₀ M : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hM : L₀ ≤ M)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (Y : (Fin (M + 1) → α) → Matrix (Fin D) (Fin D) ℂ)
    (hY : ∀ τ σ_w, Matrix.trace (Kraus.evalWord A (List.ofFn
          (cyclicCfg (by omega : 0 < M + 1) (L₀ + 1) ⟨M + 1 - L₀, by omega⟩ σ_w τ)) * X) =
        Matrix.trace (Kraus.evalWord A (List.ofFn σ_w) * Y τ)) :
    ∀ (j : α) (τ : Fin (M + 1) → α),
      X * A j * Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - (L₀ + 1)) =>
        τ ⟨k.val + 1, by omega⟩)) =
      A j * Y τ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro j τ
  apply groundSpaceMap_injective_of_isNBlkInjective hInj
  ext σ_head
  simp only [groundSpaceMap_apply]
  have key := hY τ (Fin.snoc σ_head j)
  have hfactor := evalWord_cyclicCfg_cons (A := A) (show 1 ≤ M by omega) (by omega) (by omega)
    (Fin.snoc σ_head j) τ
  have hfactor' :
      Kraus.evalWord A (List.ofFn (cyclicCfg (by omega : 0 < M + 1) (L₀ + 1)
          ⟨M + 1 - L₀, by omega⟩ (Fin.snoc σ_head j) τ)) =
        A j *
          Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - (L₀ + 1)) =>
            τ ⟨k.val + 1, by omega⟩)) *
          Kraus.evalWord A (List.ofFn σ_head) := by
    convert hfactor using 2
    · have hstart : (⟨M + 1 - L₀, by omega⟩ : Fin (M + 1)) =
          ⟨M - L₀ + 1, by omega⟩ := by
            ext
            simp
            omega
      simpa using congrArg List.ofFn
        (congrArg
          (fun s => cyclicCfg (by omega : 0 < M + 1) (L₀ + 1) s (Fin.snoc σ_head j) τ)
          hstart)
    · congr 1
      change A j = A ((@Fin.snoc L₀ (fun _ => α) σ_head j) (Fin.last L₀))
      rw [Fin.snoc_last]
    · exact congrArg _ (List.ofFn_inj.mpr (funext fun k =>
        (Fin.snoc_castSucc (α := fun _ => α) (p := σ_head) (x := j) k).symm))
  rw [hfactor'] at key
  rw [evalWord_ofFn_snoc] at key
  have key' :
      Matrix.trace
          ((A j *
              Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - (L₀ + 1)) =>
                τ ⟨k.val + 1, by omega⟩)) *
              Kraus.evalWord A (List.ofFn σ_head)) * X) =
        Matrix.trace (Kraus.evalWord A (List.ofFn σ_head) * (A j * Y τ)) := by
    simpa [Fin.init, Fin.init_snoc, Matrix.mul_assoc] using key
  calc
    Matrix.trace
        (Kraus.evalWord A (List.ofFn σ_head) *
          (X * A j * Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - (L₀ + 1)) =>
            τ ⟨k.val + 1, by omega⟩))))
      = Matrix.trace
          ((A j *
              Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - (L₀ + 1)) =>
                τ ⟨k.val + 1, by omega⟩)) *
              Kraus.evalWord A (List.ofFn σ_head)) * X) := by
            simpa [Matrix.mul_assoc] using
              (Matrix.trace_mul_cycle'
                (Kraus.evalWord A (List.ofFn σ_head))
                X
                (A j * Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - (L₀ + 1)) =>
                  τ ⟨k.val + 1, by omega⟩))))
    _ = Matrix.trace (Kraus.evalWord A (List.ofFn σ_head) * (A j * Y τ)) := by
          simpa [Matrix.mul_assoc] using key'

/-! ### Complement-word algebraic closure

The two one-sided cyclic-window identities close the boundary matrix once they
take the form
\[
  A^\mu A^j X = Y_\mu A^j,
  \qquad
  X A^j A^\mu = A^jY_\mu
\]
with the same word \(\mu\) on complementary sites and the same matrix
\(Y_\mu\). -/

/-- A boundary condition whose cyclic-window complement is the prescribed
word on the complementary sites.

For the boundary-crossing window beginning at the last site, the complement
occupies physical sites \(L₀, \ldots, N - 2\).  This construction fills exactly
those sites with \(\mu\); the remaining sites receive the letter \(\eta\) and do
not affect the complement word extracted by the last-site boundary-crossing
identity. -/
def wrappedMiddleBackground (L₀ N : ℕ) (η : α)
    (μ : Fin (N - (L₀ + 1)) → α) : Fin N → α :=
  fun i =>
    if h : L₀ ≤ i.val ∧ i.val < N - 1 then
      μ ⟨i.val - L₀, by omega⟩
    else
      η

/-- A boundary condition whose second boundary-crossing window complement is the
prescribed word on the complementary sites.

For the second boundary-crossing window, the complement occupies physical sites
\(1, \ldots, N - L₀ - 1\).  This construction fills exactly those sites with
\(\mu\); all other sites receive the letter \(\eta\). -/
def mirrorMiddleBackground (L₀ N : ℕ) (η : α)
    (μ : Fin (N - (L₀ + 1)) → α) : Fin N → α :=
  fun i =>
    if h : 1 ≤ i.val ∧ i.val < N - L₀ then
      μ ⟨i.val - 1, by omega⟩
    else
      η

omit [DecidableEq α] [Fintype α] in
/-- Extracting the wrapped complement from `wrappedMiddleBackground` returns the
prescribed word on the complementary sites. -/
theorem wrappedMiddleBackground_complement (L₀ N : ℕ) (η : α)
    (μ : Fin (N - (L₀ + 1)) → α) :
    (fun k : Fin (N - (L₀ + 1)) =>
      wrappedMiddleBackground L₀ N η μ ⟨k.val + L₀, by omega⟩) = μ := by
  ext k
  simp only [wrappedMiddleBackground]
  rw [dite_eq_left]
  · congr 1
    ext
    simp
  · constructor <;> omega

omit [DecidableEq α] [Fintype α] in
/-- Extracting the mirror complement from `mirrorMiddleBackground` returns the
prescribed word on the complementary sites. -/
theorem mirrorMiddleBackground_complement (L₀ N : ℕ) (η : α)
    (μ : Fin (N - (L₀ + 1)) → α) :
    (fun k : Fin (N - (L₀ + 1)) =>
      mirrorMiddleBackground L₀ N η μ ⟨k.val + 1, by omega⟩) = μ := by
  ext k
  simp only [mirrorMiddleBackground]
  rw [dite_eq_left]
  · congr 1
  · constructor <;> omega

omit [DecidableEq α] [Fintype α] in
/-- Reindexed cyclic-window identities give the two equations with one matrix
\(Y_\mu\).

The one-sided inputs have the form
\[
  A^\mu A^j X = Y^+_{\tau^+_\eta(\mu)}A^j,
  \qquad
  X A^j A^\mu = A^jY^-_{\tau^-_\eta(\mu)}.
\]
The boundary-crossing comparison
\[
  Y^+_{\tau^+_\eta(\mu)} = Y^-_{\tau^-_\eta(\mu)}
\]
therefore gives the two identities with the same matrix \(Y_\mu\). -/
theorem two_sided_middle_compatibility_of_wrapped_witness_comparison [Finite α]
    {A : MPTensor α (Fin D)} {L₀ N : ℕ} (η : α)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (Ywrap Ymirror : (Fin N → α) → Matrix (Fin D) (Fin D) ℂ)
    (hWrap : ∀ (j : α) (τ : Fin N → α),
      Kraus.evalWord A (List.ofFn (fun k : Fin (N - (L₀ + 1)) =>
        τ ⟨k.val + L₀, by omega⟩)) * A j * X = Ywrap τ * A j)
    (hMirror : ∀ (j : α) (τ : Fin N → α),
      X * A j * Kraus.evalWord A (List.ofFn (fun k : Fin (N - (L₀ + 1)) =>
        τ ⟨k.val + 1, by omega⟩)) = A j * Ymirror τ)
    (hCompare : ∀ μ : Fin (N - (L₀ + 1)) → α,
      Ywrap (wrappedMiddleBackground L₀ N η μ) =
        Ymirror (mirrorMiddleBackground L₀ N η μ)) :
    ∃ Y : (Fin (N - (L₀ + 1)) → α) → Matrix (Fin D) (Fin D) ℂ,
      (∀ (j : α) (μ : Fin (N - (L₀ + 1)) → α),
        Kraus.evalWord A (List.ofFn μ) * A j * X = Y μ * A j) ∧
      (∀ (j : α) (μ : Fin (N - (L₀ + 1)) → α),
        X * A j * Kraus.evalWord A (List.ofFn μ) = A j * Y μ) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  refine ⟨fun μ => Ywrap (wrappedMiddleBackground L₀ N η μ), ?_, ?_⟩
  · intro j μ
    have h := hWrap j (wrappedMiddleBackground L₀ N η μ)
    simpa [wrappedMiddleBackground_complement] using h
  · intro j μ
    have h := hMirror j (mirrorMiddleBackground L₀ N η μ)
    have hCmp := hCompare μ
    simpa [mirrorMiddleBackground_complement, hCmp.symm] using h

omit [DecidableEq α] [Fintype α] in
/-- Two one-sided identities with the same matrix \(Y_\mu\) force \(X\) to commute
with every word obtained by adjoining one physical letter on each side.

This is the algebraic core of the remaining normal parent-Hamiltonian closure
property: after the two cyclic windows have been compared so that their matrices
agree on a shared complement \(\mu\), the identities \(A^μ A^b X = Y_μ A^b\) and
\(X A^a A^μ = A^a Y_μ\) imply
\(X A^a A^μ A^b = A^a A^μ A^b X\). -/
theorem commutes_words_of_two_sided_middle_compatibility
    {A : MPTensor α (Fin D)} {m : ℕ} {X : Matrix (Fin D) (Fin D) ℂ}
    (Y : (Fin m → α) → Matrix (Fin D) (Fin D) ℂ)
    (hLeft : ∀ (j : α) (μ : Fin m → α),
      Kraus.evalWord A (List.ofFn μ) * A j * X = Y μ * A j)
    (hRight : ∀ (j : α) (μ : Fin m → α),
      X * A j * Kraus.evalWord A (List.ofFn μ) = A j * Y μ) :
    ∀ ω : Fin (m + 2) → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X := by
  intro ω
  let a : α := ω ⟨0, by omega⟩
  let tail : Fin (m + 1) → α := Fin.tail ω
  let μ : Fin m → α := Fin.init tail
  let b : α := tail (Fin.last m)
  have htail : Fin.tail ω = Fin.snoc μ b := by
    dsimp only [tail, μ, b]
    exact (Fin.snoc_init_self (Fin.tail ω)).symm
  have hω : ω = Fin.cons a (Fin.snoc μ b) := by
    rw [← Fin.cons_self_tail ω, htail]
    simp [a]
  rw [hω, evalWord_ofFn_cons, evalWord_ofFn_snoc]
  calc
    X * (A a * (Kraus.evalWord A (List.ofFn μ) * A b))
        = (X * A a * Kraus.evalWord A (List.ofFn μ)) * A b := by
            simp [Matrix.mul_assoc]
    _ = (A a * Y μ) * A b := by rw [hRight a μ]
    _ = A a * (Y μ * A b) := by simp [Matrix.mul_assoc]
    _ = A a * (Kraus.evalWord A (List.ofFn μ) * A b * X) := by rw [← hLeft b μ]
    _ = (A a * (Kraus.evalWord A (List.ofFn μ) * A b)) * X := by
            simp [Matrix.mul_assoc]

omit [DecidableEq α] [Fintype α] in
/-- If \(X\) commutes with all words of a fixed length \(m\), then it commutes
with all words whose length is any multiple of \(m\).

The proof chunks a list of length \(q * m\) into a length-\(m\) prefix and a shorter
multiple-length suffix. This formalizes the amplification step that promotes
fixed-length commutation to the long-word commutation hypothesis required by
the block-injective boundary-contraction theorem. -/
theorem commutes_words_mul_of_commutes_words {A : MPTensor α (Fin D)}
    {m q : ℕ} {X : Matrix (Fin D) (Fin D) ℂ}
    (hComm : ∀ ω : Fin m → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X) :
    ∀ ω : Fin (q * m) → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X := by
  suffices hList : ∀ q : ℕ, ∀ w : List α, w.length = q * m →
      X * Kraus.evalWord A w = Kraus.evalWord A w * X by
    intro ω
    exact hList q (List.ofFn ω) (by simp)
  intro q
  induction q with
  | zero =>
      intro w hw
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
      simp [hw0]
  | succ q ih =>
      intro w hw
      have htake_len : (w.take m).length = m := by
        have hm_le : m ≤ w.length := by
          rw [hw, Nat.succ_mul]
          omega
        rw [List.length_take, Nat.min_eq_left hm_le]
      let μ : Fin m → α := fun i => (w.take m).get ⟨i.val, by simp [htake_len]⟩
      have hμ : List.ofFn μ = w.take m := by
        simpa [μ, htake_len] using (List.ofFn_get (w.take m))
      have hdrop_len : (w.drop m).length = q * m := by
        rw [List.length_drop, hw, Nat.succ_mul]
        omega
      have hdrop_comm := ih (w.drop m) hdrop_len
      calc
        X * Kraus.evalWord A w
            = X * Kraus.evalWord A (w.take m ++ w.drop m) := by
                rw [List.take_append_drop m w]
        _ = X * (Kraus.evalWord A (w.take m) * Kraus.evalWord A (w.drop m)) := by
                rw [Kraus.evalWord_append]
        _ = (X * Kraus.evalWord A (w.take m)) * Kraus.evalWord A (w.drop m) := by
                rw [Matrix.mul_assoc]
        _ = (Kraus.evalWord A (w.take m) * X) * Kraus.evalWord A (w.drop m) := by
                rw [← hμ, hComm μ]
        _ = Kraus.evalWord A (w.take m) * (X * Kraus.evalWord A (w.drop m)) := by
                simp [Matrix.mul_assoc]
        _ = Kraus.evalWord A (w.take m) * (Kraus.evalWord A (w.drop m) * X) := by
                rw [hdrop_comm]
        _ = (Kraus.evalWord A (w.take m) * Kraus.evalWord A (w.drop m)) * X := by
                simp [Matrix.mul_assoc]
        _ = Kraus.evalWord A (w.take m ++ w.drop m) * X := by
                rw [Kraus.evalWord_append]
        _ = Kraus.evalWord A w * X := by
                rw [List.take_append_drop m w]

/-! ### Main commutation result

Extend from the boundary-crossing equation to full commutation via spanning. -/

omit [DecidableEq α] [Fintype α] in
/-- If a boundary matrix commutes with all words of some length \(m ≥ L₀\), then
block injectivity forces it to commute with every generator. -/
theorem boundary_matrix_commutes_of_isNBlkInjective_of_long_word_commutes [Finite α]
    {A : MPTensor α (Fin D)} {L₀ m : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    (hm : L₀ ≤ m) {X : Matrix (Fin D) (Fin D) ℂ}
    (hComm : ∀ ω : Fin m → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X) :
    ∀ j : α, X * A j = A j * X := by
  have : Fintype α := Fintype.ofFinite α
  intro j
  exact commutes_all_of_commutes_long_words_of_isNBlkInjective
    (A := A) hInj hL₀ hm hComm (A j)

omit [DecidableEq α] [Fintype α] in
/-- If left multiplication by \(Z\) annihilates every word product of length \(k\),
and words of some longer length \(n\) span the full matrix algebra, then \(Z = 0\).

This is the padding form needed in the normal periodic-boundary argument: a
zero-product relation obtained for a short complement word can be multiplied by
all padding words up to any length whose exact word span is \(\top\). -/
theorem eq_zero_of_mul_evalWord_eq_zero_of_wordSpan_eq_top
    {A : MPTensor α (Fin D)} {k n : ℕ} {Z : Matrix (Fin D) (Fin D) ℂ}
    (htop : Kraus.wordSpan A n = ⊤) (hkn : k ≤ n)
    (hzero : ∀ σ : Fin k → α, Z * Kraus.evalWord A (List.ofFn σ) = 0) :
    Z = 0 := by
  have hzero_span : ∀ M ∈ Kraus.wordSpan A n, Z * M = 0 := by
    apply Submodule.span_induction
    · intro M hM
      rcases hM with ⟨σ, rfl⟩
      let w := List.ofFn σ
      have htake_len : (w.take k).length = k := by
        rw [List.length_take]
        have hwlen : w.length = n := by simp [w]
        omega
      let σk : Fin k → α := fun i =>
        (w.take k).get ⟨i.val, by simp [htake_len]⟩
      have hσk : List.ofFn σk = w.take k := by
        simpa [σk, htake_len] using (List.ofFn_get (w.take k))
      have hprefix : Z * Kraus.evalWord A (w.take k) = 0 := by
        simpa [hσk] using hzero σk
      calc
        Z * Kraus.evalWord A w = Z * Kraus.evalWord A (w.take k ++ w.drop k) := by
          rw [List.take_append_drop k w]
        _ = Z * (Kraus.evalWord A (w.take k) * Kraus.evalWord A (w.drop k)) := by
          rw [Kraus.evalWord_append]
        _ = (Z * Kraus.evalWord A (w.take k)) * Kraus.evalWord A (w.drop k) := by
          rw [Matrix.mul_assoc]
        _ = 0 := by rw [hprefix, zero_mul]
    · simp
    · intro M₁ M₂ _ _ h₁ h₂
      simp [Matrix.mul_add, h₁, h₂]
    · intro c M _ hM
      simp [hM]
  have h1 : Z * (1 : Matrix (Fin D) (Fin D) ℂ) = 0 :=
    hzero_span 1 (htop ▸ Submodule.mem_top)
  simpa using h1

omit [DecidableEq α] [Fintype α] in
/-- Block-injective padding variant of
`eq_zero_of_mul_evalWord_eq_zero_of_wordSpan_eq_top`.

If \(A\) is \(L₀\)-block-injective, then every positive multiple of \(L₀\) has full
word span. Hence a zero-product relation at length \(k\) already forces \(Z = 0\)
as soon as \(k\) is bounded by such a multiple. -/
theorem eq_zero_of_mul_evalWord_eq_zero_of_isNBlkInjective_of_le_mul [Finite α]
    {A : MPTensor α (Fin D)} {L₀ k q : ℕ} (hInj : Kraus.IsNBlkInjective A L₀)
    (hq : 1 ≤ q) (hkq : k ≤ q * L₀) {Z : Matrix (Fin D) (Fin D) ℂ}
    (hzero : ∀ σ : Fin k → α, Z * Kraus.evalWord A (List.ofFn σ) = 0) :
    Z = 0 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact eq_zero_of_mul_evalWord_eq_zero_of_wordSpan_eq_top
      (A := A) (k := k) (n := q * L₀)
      (Kraus.wordSpan_top_of_mul A hInj q hq)
      hkq hzero

omit [DecidableEq α] [Fintype α] in
/-- A right boundary witness is unique once its products with all one-site
tensors are fixed.

This is the one-sided uniqueness consequence of block injectivity used in the
periodic-boundary comparison: a positive block-injective word span turns
equality after multiplying by each one-site tensor into equality of the
boundary matrices. -/
theorem right_witness_unique_of_isNBlkInjective [Finite α]
    {A : MPTensor α (Fin D)} {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {Y₁ Y₂ : Matrix (Fin D) (Fin D) ℂ}
    (hY : ∀ j : α, Y₁ * A j = Y₂ * A j) :
    Y₁ = Y₂ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hzero : ∀ σ : Fin 1 → α, (Y₁ - Y₂) * Kraus.evalWord A (List.ofFn σ) = 0 := by
    intro σ
    have heval : Kraus.evalWord A (List.ofFn σ) = A (σ 0) := by
      simp [Kraus.evalWord]
    rw [heval, sub_mul, hY (σ 0), sub_self]
  have hsub : Y₁ - Y₂ = 0 :=
    eq_zero_of_mul_evalWord_eq_zero_of_isNBlkInjective_of_le_mul
      (A := A) (L₀ := L₀) (k := 1) (q := 1) hInj (by omega) (by omega) hzero
  exact sub_eq_zero.mp hsub

omit [DecidableEq α] [Fintype α] in
/-- A left boundary witness is unique once all one-site tensors have the same
products with it. -/
theorem left_witness_unique_of_isNBlkInjective
    {A : MPTensor α (Fin D)} {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {Y₁ Y₂ : Matrix (Fin D) (Fin D) ℂ}
    (hY : ∀ j : α, A j * Y₁ = A j * Y₂) :
    Y₁ = Y₂ := by
  have hlist : ∀ w : List α, w ≠ [] →
      Kraus.evalWord A w * Y₁ = Kraus.evalWord A w * Y₂ := by
    intro w hw
    induction w with
    | nil => cases hw rfl
    | cons j rest ih =>
        cases rest with
        | nil =>
            simpa [Kraus.evalWord] using hY j
        | cons k rest =>
            have htail : Kraus.evalWord A (k :: rest) * Y₁ =
                Kraus.evalWord A (k :: rest) * Y₂ :=
              ih (by simp)
            calc
              Kraus.evalWord A (j :: k :: rest) * Y₁
                  = A j * (Kraus.evalWord A (k :: rest) * Y₁) := by
                      simp [Kraus.evalWord, Matrix.mul_assoc]
              _ = A j * (Kraus.evalWord A (k :: rest) * Y₂) := by rw [htail]
              _ = Kraus.evalWord A (j :: k :: rest) * Y₂ := by
                      simp [Kraus.evalWord, Matrix.mul_assoc]
  have hword : ∀ σ : Fin L₀ → α,
      Kraus.evalWord A (List.ofFn σ) * Y₁ = Kraus.evalWord A (List.ofFn σ) * Y₂ := by
    intro σ
    apply hlist
    intro hnil
    have hlen : L₀ = 0 := by
      simpa [List.length_ofFn] using congrArg List.length hnil
    omega
  have hmul : LinearMap.mulRight ℂ Y₁ = LinearMap.mulRight ℂ Y₂ := by
    apply LinearMap.ext_on_range
      (v := fun σ : Fin L₀ → α => Kraus.evalWord A (List.ofFn σ))
    · simpa [Kraus.wordSpan] using
        (show Kraus.wordSpan A L₀ = ⊤ from hInj)
    · intro σ
      simpa [LinearMap.mulRight_apply] using hword σ
  have h1 : (1 : Matrix (Fin D) (Fin D) ℂ) * Y₁ =
      (1 : Matrix (Fin D) (Fin D) ℂ) * Y₂ := by
    simpa [LinearMap.mulRight_apply] using
      congrArg (fun f : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ =>
        f (1 : Matrix (Fin D) (Fin D) ℂ)) hmul
  simpa using h1

omit [DecidableEq α] [Fintype α] in
/-- If `groundSpaceMap A N X` lies in every cyclic window's ground space,
then \(X\) commutes with all generators \(A_j\).

The boundary-crossing local condition forces the boundary matrix into the center
of the algebra generated by \(\{A_j\}\), giving the periodic-chain uniqueness
step. -/
theorem boundary_matrix_commutes [Finite α] {A : MPTensor α (Fin D)} [NeZero D]
    (hA : Kraus.IsInjective A) {L N : ℕ} (hN : 2 ≤ N) (hL : 1 < L) (hLN : L ≤ N)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (hψ : ∀ (i : Fin N) (τ : Fin N → α),
      cyclicRestrictₗ (by omega : 0 < N) L i τ (groundSpaceMap A N X) ∈
        groundSpace A L) :
    ∀ j : α, X * A j = A j * X := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  have hN0 : 0 < M + 1 := by omega
  -- Extract Y_τ from boundary-crossing ground-space membership.
  have hGS : ∀ τ : Fin (M + 1) → α, ∃ Y : Matrix (Fin D) (Fin D) ℂ,
      ∀ σ_w : Fin L → α,
        Matrix.trace (Kraus.evalWord A (List.ofFn
          (cyclicCfg hN0 L ⟨M, by omega⟩ σ_w τ)) * X) =
        Matrix.trace (Kraus.evalWord A (List.ofFn σ_w) * Y) := by
    intro τ
    have hmem := hψ ⟨M, by omega⟩ τ
    rw [groundSpace, LinearMap.mem_range] at hmem
    obtain ⟨Y, hY⟩ := hmem
    refine ⟨Y, fun σ_w => ?_⟩
    have : cyclicRestrictₗ hN0 L ⟨M, by omega⟩ τ (groundSpaceMap A (M + 1) X) σ_w =
        groundSpaceMap A L Y σ_w := by rw [← hY]
    simp only [cyclicRestrictₗ_apply, groundSpaceMap_apply] at this
    exact this
  choose Y hY using hGS
  -- Matrix equation from wrapping_window_matEq
  have hMatEq := wrapping_window_matEq hA hL hM (by omega) Y (fun τ σ_w => hY τ σ_w)
  -- Extend to all M₁ via spanning in σ_tail (Kraus.wordSpan(L-1) = ⊤)
  have hMatEq2 : ∀ (M₁ : Matrix (Fin D) (Fin D) ℂ) (τ : Fin (M + 1) → α),
      X * M₁ * Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - L) =>
        τ ⟨k.val + L - 1, by omega⟩)) = M₁ * Y τ := by
    intro M₁ τ
    have hfg : (LinearMap.mulLeft ℂ X).comp
        (LinearMap.mulRight ℂ (Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - L) =>
          τ ⟨k.val + L - 1, by omega⟩)))) =
        LinearMap.mulRight ℂ (Y τ) := by
      apply LinearMap.ext_on_range
        (v := fun σ : Fin (L - 1) → α => Kraus.evalWord A (List.ofFn σ))
      · simpa [Kraus.wordSpan] using
          wordSpan_eq_top_of_isInjective hA (by omega : 0 < L - 1)
      · intro σ_tail
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
                    LinearMap.mulRight_apply]
        rw [← Matrix.mul_assoc]; exact hMatEq σ_tail τ
    have := congrArg (· M₁) hfg
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
               LinearMap.mulRight_apply] at this
    rw [← Matrix.mul_assoc] at this; exact this
  -- Y τ = X * compProd(τ) (take M₁ = 1)
  have hYeq : ∀ τ : Fin (M + 1) → α,
      Y τ = X * Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - L) =>
        τ ⟨k.val + L - 1, by omega⟩)) := by
    intro τ; have := hMatEq2 1 τ; rw [mul_one, one_mul] at this; exact this.symm
  -- (X * M₁ - M₁ * X) * compProd(τ) = 0 for all M₁, τ
  have hCommComp : ∀ (M₁ : Matrix (Fin D) (Fin D) ℂ) (τ : Fin (M + 1) → α),
      (X * M₁ - M₁ * X) * Kraus.evalWord A (List.ofFn (fun k : Fin (M + 1 - L) =>
        τ ⟨k.val + L - 1, by omega⟩)) = 0 := by
    intro M₁ τ
    have h1 := hMatEq2 M₁ τ
    rw [hYeq τ, ← Matrix.mul_assoc] at h1
    rw [sub_mul, sub_eq_zero]; exact h1
  -- Conclude: X * M₁ = M₁ * X
  have : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hA' := hA
    rw [Kraus.IsInjective, Set.range_eq_empty A, Submodule.span_empty] at hA'
    exact bot_ne_top hA'
  have hComm : ∀ M₁ : Matrix (Fin D) (Fin D) ℂ, X * M₁ = M₁ * X := by
    intro M₁
    by_cases hML : M + 1 = L
    · have h0 : M + 1 - L = 0 := by omega
      have := hCommComp M₁ (fun _ => Classical.arbitrary α)
      simp only [h0, List.ofFn_zero, Kraus.evalWord_nil, mul_one] at this
      exact sub_eq_zero.mp this
    · have hML' : 0 < M + 1 - L := by omega
      have hφ : LinearMap.mulLeft ℂ (X * M₁ - M₁ * X) = 0 := by
        apply LinearMap.ext_on_range
          (v := fun f : Fin (M + 1 - L) → α => Kraus.evalWord A (List.ofFn f))
        · simpa [Kraus.wordSpan] using wordSpan_eq_top_of_isInjective hA hML'
        · intro f
          simp only [LinearMap.mulLeft_apply, LinearMap.zero_apply]
          let τ₀ : Fin (M + 1) → α := fun k =>
            if h : L - 1 ≤ k.val ∧ k.val < M
            then f ⟨k.val - (L - 1), by omega⟩
            else Classical.arbitrary α
          have hτ₀ : (fun k : Fin (M + 1 - L) => τ₀ ⟨k.val + L - 1, by omega⟩) = f := by
            ext ⟨k, hk⟩; simp only [τ₀]
            rw [dite_eq_left ⟨by omega, by omega⟩]
            exact congrArg f (Fin.ext (by simp only; omega))
          rw [← hτ₀]; exact hCommComp M₁ τ₀
      have := congrArg (· 1) hφ
      simp only [LinearMap.mulLeft_apply, mul_one, LinearMap.zero_apply] at this
      exact sub_eq_zero.mp this
  intro j; exact hComm (A j)

end MPSTensor
