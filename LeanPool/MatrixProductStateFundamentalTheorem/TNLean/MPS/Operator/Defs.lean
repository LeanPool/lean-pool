/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Algebra.Word.OrderedProduct
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.Transfer
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor

/-!
# MPO and MPDO — basic definitions

This file introduces the core tensor types and predicates for mixed-state
tensor networks, following arXiv:1606.00608 Sections 4.1–4.2 (Cirac–Pérez-García–Schuch–
Verstraete):

* **MPO** (Matrix Product Operator): a 4-index tensor `MPOTensor d D` with
  physical ket/bra indices and virtual left/right indices.
* **MPDO** (Matrix Product Density Operator): an MPO whose operator family
  `mpo M N` is positive semidefinite for every nonempty chain.
## Main definitions

* `MPOTensor d D`: the type of 4-index tensors (ket, bra, left-virtual,
  right-virtual).
* `MPOTensor.evalWord`: word evaluation for MPO tensors (product of 4-index
  matrices along a pair of ket/bra words).
* `MPOTensor.mpo`: the MPO operator family for system size `N`.
* `MPOTensor.reindexPhysical`: relabel both physical indices by an equivalence.
* `MPOTensor.reindexPhysicalConfigEquiv`: the induced sitewise equivalence on
  physical configurations.
* `MPOTensor.normalizedMPO`: the operator family divided by its trace.
* `MPOTensor.transferMap`: the MPO transfer map
  `E_M(X) = ∑_{i,j} M^{ij} X (M^{ij})†`.
* `MPOTensor.IsHermitian`: local hermiticity predicate on the tensor.
* `MPOTensor.adjointTensor`: the adjoint tensor `(M†)^{ij} = (M^{ji})†`, which
  generates the adjoint operator family up to spatial reflection.
* `MPOTensor.IsMPDO`: global positivity predicate.
* `MPOTensor.physicalSlice`: the physical matrix at fixed virtual indices.

## Main results

* `MPOTensor.evalWord_reindexPhysical`: word evaluation commutes with physical
  reindexing.
* `MPOTensor.mpo_reindexPhysical`: finite-size MPOs are related by simultaneous
  row and column reindexing.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Sections 4.1–4.2
* [VGRC04] Verstraete, Garcia-Ripoll, Cirac, PRL 93, 207204 (2004)
* [ZV04] Zwolak, Vidal, PRL 93, 207205 (2004)

## The identity matrix product operator tensor

The tensor with trivial bond whose letters are the Kronecker deltas `δ_{ij}` generates the
identity operator at every system size. It is the empty vertical stack of
`TNLean/MPS/MPDO/StackedLayers.lean`, and worked examples identify their own identity tensors
with it.

### Main definitions

* `MPOTensor.idTensor`: the trivial-bond tensor with letters `δ_{ij}`.

### Main results

* `MPOTensor.mpo_idTensor`: its periodic operator is the identity at every length.
-/

@[expose] public section

section

open scoped Matrix ComplexOrder BigOperators
open Matrix Finset

/-- A **Matrix Product Operator** tensor:
a family of `D × D` matrices `M^{ij}` indexed by a pair of a ket index `i` and a
bra index `j`, both in `Fin d`, following the notation of arXiv:1606.00608,
Section 4.

It is the tensor of `MPTensor` whose physical basis is the product
`Fin d × Fin d`, so the letter `M^{ij}` is `M (i, j)`. -/
abbrev MPOTensor (d D : ℕ) := MPTensor (Fin d × Fin d) (Fin D)

namespace MPSTensor

/-- The first factor of a product index encoded by `finProdFinEquiv`. -/
@[simp] theorem finProdFinEquiv_divNat {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j) : Fin (m * n)).divNat = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))

/-- The second factor of a product index encoded by `finProdFinEquiv`. -/
@[simp] theorem finProdFinEquiv_modNat {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j) : Fin (m * n)).modNat = j :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))

end MPSTensor

namespace MPOTensor

variable {α : Type*} {D : ℕ}

/-- Reindex both physical legs of an MPO tensor by the same equivalence. -/
def reindexPhysical {α' : Type*} (e : α' ≃ α)
    (U : MPTensor (α × α) (Fin D)) : MPTensor (α' × α') (Fin D) :=
  fun (i, j) ↦ U (e i, e j)

/-- Apply a physical-index equivalence sitewise to a finite configuration.

Source: arXiv:1703.09188, proof of Theorem `IndexTh` (ii), lines 824--847. -/
def reindexPhysicalConfigEquiv {α' : Type*} (N : ℕ) (e : α' ≃ α) :
    (Fin N → α') ≃ (Fin N → α) :=
  Equiv.arrowCongr (Equiv.refl (Fin N)) e

/-- The physical matrix obtained from a fixed pair of virtual indices of an
MPO tensor.

Source: arXiv:1606.00608, Appendix C.2, lines 1424--1438 and equation `formK`. -/
def physicalSlice (K : MPTensor (α × α) (Fin D)) (b a : Fin D) :
    Matrix α α ℂ :=
  fun i j ↦ K (i, j) b a

/-! ### Word evaluation -/

/-- Evaluate a pair of ket/bra words by multiplying the corresponding
4-index matrices: `M^{i₁ j₁} * M^{i₂ j₂} * ⋯ * M^{iₙ jₙ}`.
Returns `1` for the empty word pair, and `0` for mismatched lengths. -/
noncomputable def evalWord (M : MPTensor (α × α) (Fin D)) :
    List α → List α → Matrix (Fin D) (Fin D) ℂ
  | [], [] => 1
  | i :: is, j :: js => M (i, j) * evalWord M is js
  | _, _ => 0

@[simp] lemma evalWord_nil (M : MPTensor (α × α) (Fin D)) : evalWord M [] [] = 1 := rfl

@[simp] lemma evalWord_cons (M : MPTensor (α × α) (Fin D))
    (i j : α) (is js : List α) :
    evalWord M (i :: is) (j :: js) = M (i, j) * evalWord M is js := rfl

/-- Word evaluation after physical reindexing is word evaluation on the two
mapped words.

Source: arXiv:1703.09188, proof of Theorem `IndexTh` (ii), lines 824--847. -/
theorem evalWord_reindexPhysical {α' : Type*} (e : α' ≃ α)
    (U : MPTensor (α × α) (Fin D)) (is js : List α') :
    evalWord (reindexPhysical e U) is js =
      evalWord U (is.map e) (js.map e) := by
  induction is generalizing js with
  | nil => cases js <;> simp [evalWord]
  | cons i is ih =>
      cases js with
      | nil => simp [evalWord]
      | cons j js => simp [evalWord, reindexPhysical, ih]

/-- Word evaluation on `List.ofFn` equals a non-commutative product:
`evalWord M (ofFn σ) (ofFn τ) = (ofFn (fun i => M (σ i) (τ i))).prod`. -/
lemma evalWord_ofFn (M : MPTensor (α × α) (Fin D)) {N : ℕ} (σ τ : Fin N → α) :
    evalWord M (List.ofFn σ) (List.ofFn τ) =
      (List.ofFn fun i : Fin N => M (σ i, τ i)).prod := by
  induction N with
  | zero =>
      simp only [List.ofFn_zero, evalWord_nil, List.prod_nil]
  | succ n ih =>
      simp only [List.ofFn_succ, evalWord_cons, List.prod_cons]
      congr 1
      exact ih (σ ∘ Fin.succ) (τ ∘ Fin.succ)

/-- If every off-diagonal physical entry of an MPO tensor vanishes, then its
evaluation on two distinct physical configurations is zero. -/
theorem evalWord_ofFn_eq_zero_of_ne (M : MPTensor (α × α) (Fin D))
    (hM : ∀ i j, i ≠ j → M (i, j) = 0) {N : ℕ} {σ τ : Fin N → α}
    (hστ : σ ≠ τ) :
    evalWord M (List.ofFn σ) (List.ofFn τ) = 0 := by
  rw [evalWord_ofFn]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hστ
  apply List.prod_eq_zero
  exact List.mem_ofFn.mpr ⟨k, hM (σ k) (τ k) hk⟩

/-- Word evaluation of an operator tensor, read as a tensor with the pair alphabet, on the word
of paired letters is the evaluation on the ket and bra words. -/
theorem kraus_evalWord_ofFn_pair (M : MPTensor (α × α) (Fin D)) {N : ℕ} (σ τ : Fin N → α) :
    Kraus.evalWord M (List.ofFn fun k ↦ (σ k, τ k)) =
      evalWord M (List.ofFn σ) (List.ofFn τ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      simp only [List.ofFn_succ, Kraus.evalWord_cons, evalWord_cons]
      rw [ih]

/-- `evalWord` is multiplicative under concatenation of equal-length bra/ket
prefixes: splitting both words at the same position factors the matrix product.
-/
theorem evalWord_append (M : MPTensor (α × α) (Fin D)) :
    ∀ (l₁ k₁ l₂ k₂ : List α), l₁.length = k₁.length →
      evalWord M (l₁ ++ l₂) (k₁ ++ k₂) = evalWord M l₁ k₁ * evalWord M l₂ k₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro k₁ l₂ k₂ h
      rw [List.length_nil, eq_comm, List.length_eq_zero_iff] at h
      subst h
      simp [evalWord]
  | cons i is ih =>
      intro k₁ l₂ k₂ h
      cases k₁ with
      | nil => simp at h
      | cons j js =>
          simp only [List.cons_append, evalWord_cons]
          rw [ih js l₂ k₂ (by simpa using h), Matrix.mul_assoc]

/-- Evaluation of a word with one retained letter at each endpoint separates
those letters from the interior word. -/
theorem evalWord_ofFn_cons_snoc (M : MPTensor (α × α) (Fin D)) {K : ℕ}
    (i₁ i₂ j₁ j₂ : α) (σ τ : Fin K → α) :
    evalWord M
        (List.ofFn (Fin.cons i₁ (Fin.snoc σ i₂)))
        (List.ofFn (Fin.cons j₁ (Fin.snoc τ j₂))) =
      M (i₁, j₁) * evalWord M (List.ofFn σ) (List.ofFn τ) * M (i₂, j₂) := by
  rw [List.ofFn_cons, List.ofFn_cons, evalWord_cons,
    List.ofFn_snoc, List.ofFn_snoc,
    evalWord_append M (List.ofFn σ) (List.ofFn τ) [i₂] [j₂] (by simp)]
  simp [evalWord, Matrix.mul_assoc]

/-- **Cyclicity of the closed MPO word trace.** Moving the first bra/ket letter
to the end of both words leaves the trace of the matrix product unchanged, since
`tr(M^{ab} \, P) = tr(P \, M^{ab})`. This is the translation invariance of the
periodic MPDO at the level of a single shift. -/
theorem trace_evalWord_cons_eq_append (M : MPTensor (α × α) (Fin D))
    (a b : α) (l k : List α) (h : l.length = k.length) :
    Matrix.trace (evalWord M (a :: l) (b :: k))
      = Matrix.trace (evalWord M (l ++ [a]) (k ++ [b])) := by
  rw [evalWord_cons, evalWord_append M l k [a] [b] h, evalWord_cons, evalWord_nil,
    mul_one, Matrix.trace_mul_comm]

/-! ### The MPO operator family -/

/-- The `(σ, τ)` matrix entry of the MPO density operator for system size `N`:
`tr(M^{σ₀ τ₀} * M^{σ₁ τ₁} * ⋯ * M^{σ_{N-1} τ_{N-1}})`. -/
noncomputable def mpoMatrixEntry (M : MPTensor (α × α) (Fin D)) {N : ℕ}
    (σ τ : Fin N → α) : ℂ :=
  Matrix.trace (evalWord M (List.ofFn σ) (List.ofFn τ))

/-- The **MPO operator family** for system size `N`: the operator
`ρ^{(N)}(M)` on `(ℂ^α)^{⊗N}` with matrix elements
`⟨σ|ρ^{(N)}|τ⟩ = tr(M^{σ₀ τ₀} ⋯ M^{σ_{N-1} τ_{N-1}})`.

This is the matrix indexed by `Fin N → α`. -/
noncomputable def mpo (M : MPTensor (α × α) (Fin D)) (N : ℕ) :
    Matrix (Fin N → α) (Fin N → α) ℂ :=
  Matrix.of fun σ τ => mpoMatrixEntry M σ τ

@[simp] lemma mpo_apply (M : MPTensor (α × α) (Fin D)) (N : ℕ)
    (σ τ : Fin N → α) :
    mpo M N σ τ = mpoMatrixEntry M σ τ := rfl

/-- Physical reindexing of a tensor simultaneously reindexes the row and column
configurations of every finite-size MPO.

Source: arXiv:1703.09188, proof of Theorem `IndexTh` (ii), lines 824--847. -/
theorem mpo_reindexPhysical {α' : Type*} (e : α' ≃ α)
    (U : MPTensor (α × α) (Fin D)) (N : ℕ) :
    mpo (reindexPhysical e U) N =
      Matrix.reindex (reindexPhysicalConfigEquiv N e).symm
        (reindexPhysicalConfigEquiv N e).symm (mpo U N) := by
  ext σ τ
  simp [mpoMatrixEntry, evalWord_reindexPhysical, reindexPhysicalConfigEquiv,
    Equiv.arrowCongr, List.map_ofFn, Function.comp_def]

/-- The **normalized density operator** of the MPO for system size `N`:

  `σ^{(N)}(M) = ρ^{(N)}(M) / tr[ρ^{(N)}(M)]`.

This is the convention of arXiv:1606.00608, line 792. -/
noncomputable def normalizedMPO [Fintype α] (M : MPTensor (α × α) (Fin D)) (N : ℕ) :
    Matrix (Fin N → α) (Fin N → α) ℂ :=
  (Matrix.trace (mpo M N))⁻¹ • mpo M N

/-! ### Hermiticity -/

/-- An MPO tensor is **Hermitian** if `M^{ij} = (M^{ji})†` for all `i, j`. -/
def IsHermitian (M : MPTensor (α × α) (Fin D)) : Prop :=
  ∀ i j : α, M (i, j) = (M (j, i))ᴴ

/-! ### The adjoint tensor -/

/-- The **adjoint tensor** $M^\dagger$: exchange the ket and bra physical
indices and take the conjugate transpose of each virtual matrix,
$(M^\dagger)^{ij} = (M^{ji})^\dagger$.  Site by site this is the dagger of
the generated operator family; the $\dagger$-marked tensors in the first
displayed diagram of the proof of Proposition 4.13 of arXiv:1606.00608,
lines 1909--1913, are of this form. -/
def adjointTensor (M : MPTensor (α × α) (Fin D)) : MPTensor (α × α) (Fin D) :=
  fun (i, j) => (M (j, i))ᴴ

@[simp] lemma adjointTensor_apply (M : MPTensor (α × α) (Fin D)) (i j : α) :
    adjointTensor M (i, j) = (M (j, i))ᴴ := rfl

/-- A tensor equals its adjoint tensor precisely when it is Hermitian. -/
lemma adjointTensor_eq_iff_isHermitian (M : MPTensor (α × α) (Fin D)) :
    adjointTensor M = M ↔ IsHermitian M := by
  constructor
  · intro h i j
    exact (congrFun h (i, j)).symm
  · intro h
    funext ⟨i, j⟩
    exact (h i j).symm

/-- Word evaluation of the adjoint tensor: for equal-length words it is the
conjugate transpose of the original word evaluation on the reversed words
with ket and bra exchanged. -/
theorem evalWord_adjointTensor (M : MPTensor (α × α) (Fin D)) :
    ∀ σs τs : List α, σs.length = τs.length →
      evalWord (adjointTensor M) σs τs = (evalWord M τs.reverse σs.reverse)ᴴ := by
  intro σs
  induction σs with
  | nil =>
      intro τs h
      rw [List.length_nil, eq_comm, List.length_eq_zero_iff] at h
      subst h
      simp only [List.reverse_nil, evalWord_nil, Matrix.conjTranspose_one]
  | cons i is ih =>
      intro τs h
      cases τs with
      | nil => simp at h
      | cons j js =>
          have hlen : is.length = js.length := by simpa using h
          simp only [evalWord_cons, adjointTensor_apply, List.reverse_cons]
          rw [ih js hlen,
            evalWord_append M js.reverse is.reverse [j] [i]
              (by simp only [List.length_reverse]; exact hlen.symm),
            evalWord_cons, evalWord_nil, Matrix.mul_one, Matrix.conjTranspose_mul]

/-- The adjoint tensor generates the adjoint operator family up to spatial
reflection: entrywise,
$H^{(N)}(M^\dagger)_{\sigma\tau}
= \overline{H^{(N)}(M)_{\tau\circ\mathrm{rev},\,\sigma\circ\mathrm{rev}}}$,
where $\mathrm{rev}$ reverses the site order.  This identifies the
$\dagger$-marked chain in the first displayed diagram of the proof of
Proposition 4.13 of arXiv:1606.00608, lines 1909--1913. -/
theorem mpo_adjointTensor (M : MPTensor (α × α) (Fin D)) {N : ℕ} (σ τ : Fin N → α) :
    mpo (adjointTensor M) N σ τ =
      star (mpo M N (fun k => τ (Fin.rev k)) (fun k => σ (Fin.rev k))) := by
  simp only [mpo_apply, mpoMatrixEntry]
  rw [evalWord_adjointTensor M _ _ (by simp), ← Matrix.trace_conjTranspose,
    List.ofFn_reverse τ, List.ofFn_reverse σ]
  rfl

/-! ### Transfer map -/

/-- The **MPO transfer map** associated to an MPO tensor `M`:
$$E_M(X) = \sum_{i,j} M^{ij} \, X \, (M^{ij})^\dagger.$$ -/
noncomputable def transferMap [Fintype α] (M : MPTensor (α × α) (Fin D)) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
  ∑ i : α, ∑ j : α,
    (LinearMap.mulLeft ℂ (M (i, j))).comp (LinearMap.mulRight ℂ (M (i, j))ᴴ)

lemma transferMap_apply [Fintype α] (M : MPTensor (α × α) (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    transferMap M X = ∑ i : α, ∑ j : α, M (i, j) * X * (M (i, j))ᴴ := by
  simp only [transferMap, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.mul_assoc]

/-- The transfer map of an operator tensor is the transfer map of the tensor on the pair
alphabet. -/
theorem transferMap_eq_kraus_transferMap [Fintype α] (M : MPTensor (α × α) (Fin D)) :
    transferMap M = Kraus.transferMap M := by
  refine LinearMap.ext fun X => ?_
  rw [transferMap_apply, Kraus.transferMap_apply]
  exact (Fintype.sum_prod_type' fun i j ↦ M (i, j) * X * (M (i, j))ᴴ).symm

/-- The transfer map of an MPO preserves positive semidefiniteness. -/
theorem transferMap_pos [Fintype α] (M : MPTensor (α × α) (Fin D))
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : X.PosSemidef) :
    (transferMap M X).PosSemidef := by
  rw [transferMap_eq_kraus_transferMap]
  exact Kraus.transferMap_pos M hX

/-! ### MPDO: global positivity -/

/-- An MPO tensor `M` is an **MPDO** (Matrix Product Density Operator) if
it generates a positive semidefinite operator on every nonempty chain:
`ρ^{(N)}(M) ≥ 0` for all `N > 0`.

Source: arXiv:1606.00608, Section 4, equation `eq:III_MPDOform`, lines 623--630. -/
def IsMPDO (M : MPTensor (α × α) (Fin D)) : Prop :=
  ∀ N : ℕ, 0 < N → (mpo M N).PosSemidef

/-- For an MPDO, Hermiticity of the density operators removes the conjugation:
the adjoint tensor generates the spatially reflected density operators. -/
theorem IsMPDO.mpo_adjointTensor_eq [Finite α] {M : MPTensor (α × α) (Fin D)} (hM : IsMPDO M)
    {N : ℕ} (hN : 0 < N) (σ τ : Fin N → α) :
    mpo (adjointTensor M) N σ τ =
      mpo M N (fun k => σ (Fin.rev k)) (fun k => τ (Fin.rev k)) := by
  classical
  let := Fintype.ofFinite α
  rw [mpo_adjointTensor]
  exact (hM N hN).isHermitian.apply _ _

/-- The adjoint tensor of an MPDO is again an MPDO: its density operators are
spatial reflections of positive semidefinite operators. -/
theorem IsMPDO.adjointTensor [Finite α] {M : MPTensor (α × α) (Fin D)} (hM : IsMPDO M) :
    IsMPDO (MPOTensor.adjointTensor M) := by
  classical
  let := Fintype.ofFinite α
  intro N hN
  have href : mpo (MPOTensor.adjointTensor M) N =
      (mpo M N).submatrix (fun σ k => σ (Fin.rev k)) (fun τ k => τ (Fin.rev k)) := by
    ext σ τ
    rw [hM.mpo_adjointTensor_eq hN]
    rfl
  rw [href]
  exact (hM N hN).submatrix _

end MPOTensor

end

section

namespace MPOTensor

/-- The MPO tensor with trivial bond whose letters are $\delta_{ij}$.  It
generates the identity operator at every system size (`mpo_idTensor`) and
serves as the empty vertical stack in `MPOTensor.stackedTensor`. -/
noncomputable def idTensor (d : ℕ) : MPOTensor d 1 :=
  fun (i, j) => if i = j then 1 else 0

/-- The identity tensor generates the identity operator at every system
size. -/
theorem mpo_idTensor (d N : ℕ) : mpo (idTensor d) N = 1 := by
  refine Matrix.ext fun σ τ => ?_
  simp only [mpo_apply, mpoMatrixEntry, evalWord_ofFn, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    rw [ite_eq_left rfl, List.prod_eq_one, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_one]
    intro X hX
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hX
    simp [idTensor]
  · rw [ite_eq_right h]
    obtain ⟨l, hl⟩ : ∃ l, σ l ≠ τ l := Function.ne_iff.mp h
    have hzero : (0 : Matrix (Fin 1) (Fin 1) ℂ) ∈
        List.ofFn fun l => idTensor d (σ l, τ l) :=
      List.mem_ofFn.mpr ⟨l, by simp [idTensor, hl]⟩
    rw [List.prod_eq_zero hzero, Matrix.trace_zero]

end MPOTensor

end
