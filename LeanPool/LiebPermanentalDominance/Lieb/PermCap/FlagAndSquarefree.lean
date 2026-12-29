/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurWeyl
public import LeanPool.LiebPermanentalDominance.Lieb.Rep.Naruse
public import LeanPool.LiebPermanentalDominance.Lieb.PermCap.SraTheorem
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.CardEmbedding

import all LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurPoly
import all LeanPool.LiebPermanentalDominance.Lieb.Rep.Naruse

/-!
# The Frobenius character formula on tensor space

For a Hermitian `M` with eigenvalues `α` and `p ⊢ n`, the central Young projector `Z_p` on
`(ℂ^d)^{⊗ n}` satisfies `Tr(Z_p M^{⊗ n}) = f^p s_p(α)`, where `s_p` is the Schur polynomial
defined by semistandard tableaux (`Lieb.schurPoly`). This is the Frobenius character formula
`(1 / n!) ∑_σ χ^p(σ) p_σ(α) = s_p(α)` written on tensor space.

## Proof

Conjugating by a unitary reduces to `M = diag(β)`, and `Z_p = (f^p / n!)² ∑_g g c_p g⁻¹` reduces
`Tr(Z_p ·)` to `f^p Tr(p_p ·)` with `p_p = (f^p / n!) c_p` the Young idempotent. The trace of
`p_p diag(β)^{⊗ n}` splits over weight spaces: `∑_w β^w r_{p,w}` with `r_{p,w}` the rank of `p_p`
on the weight space of weight `w` (trace of an idempotent). Then:

* **Independence** (`card_labelCount_le_rank`): the vectors `c_p e_T`, for `T` semistandard of
  shape `p` and weight `w`, are independent, since the matrix `⟨e_T', c_p e_T⟩` is triangular for
  the potential `fillPot` (a column permutation of a semistandard filling lowers it, a row
  permutation keeps it, with equality only for the filling itself). So `r_{p,w} ≥ K_{p,w}`.
* **Counting squeeze** (`rank_youngWeightMat_eq`): `∑_p f^p ∑_w r_{p,w} = Tr(1) = d^n`, while the
  Pieri rule for `h₁` gives `d^n = ∑_p f^p_SYT ∑_w K_{p,w}` (`pow_eq_sum_sytCount_mul_card`), and
  `f^p ≥ f^p_SYT` because `f^p = r_{p,(1,…,1)} ≥ K_{p,(1,…,1)} = f^p_SYT`
  (`sytCount_le_finrank`, using the branching rule `schurPoly_succ_eq_sum_interlacing` to count
  standard tableaux). Hence `r_{p,w} = K_{p,w}` for all `p, w`, and
  `Tr(p_p diag(β)^{⊗ n}) = s_p(β)`.

No Lie theory, Cauchy identity or RSK is used.

## Main results

* `Lieb.trace_centralProj_mul_tensorMat_eq_schurPoly`: `Tr(Z_p M^{⊗ n}) = f^p s_p(α)`.
* `Lieb.trace_youngIdempotent_mul_tensorMat_eq_schurPoly`: `Tr(p_p M^{⊗ n}) = s_p(α)`.
* `Lieb.trace_tensorAction_youngIdempotent`: `dim p_p (ℂ^d)^{⊗ n} = s_p(1^d)`.
* `Lieb.rank_youngWeightMat_eq`: Young's rule on tensor space, `r_{p,w} = K_{p,w}`.
* `Lieb.card_labelCount_one_eq_sytCount`: standard tableaux are the semistandard tableaux of weight
  `(1, …, 1)`.

This file leaves the unitary flag integral and the sharp squarefree fraction bound
of `paper/paper.tex` to later modules.
-/

public section

namespace Lieb

open Equiv MonoidAlgebra Matrix Finset

/-! ### Tensor powers -/

section TensorPower

variable {n d : ℕ}

theorem tensorMat_mul (X Y : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    tensorMat X * tensorMat Y = tensorMat fun i => X i * Y i := by
  ext f h
  simp only [tensorMat, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun i r => X i (f i) r * Y i r (h i))]
  exact Finset.sum_congr rfl fun g _ => Finset.prod_mul_distrib.symm

theorem tensorMat_one : tensorMat (fun _ : Fin n => (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  ext f g
  simp only [tensorMat, Matrix.one_apply]
  by_cases h : f = g
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [ite_eq_right_iff.2 fun h' => absurd h' h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.2 fun h' => absurd h' hi)

theorem permTensorMat_mul_tensorMat (σ : Perm (Fin n)) (A : Matrix (Fin d) (Fin d) ℂ) :
    permTensorMat σ * tensorMat (fun _ : Fin n => A) =
      tensorMat (fun _ : Fin n => A) * permTensorMat σ := by
  ext f g
  rw [permTensorMat_mul_apply, Matrix.mul_apply]
  have hiff : ∀ j : Fin n → Fin d, (g = j ∘ ⇑σ) ↔ (j = g ∘ ⇑σ⁻¹) := fun j => by
    constructor
    · rintro rfl
      ext i
      simp
    · rintro rfl
      ext i
      simp
  simp only [permTensorMat_apply, mul_ite, mul_one, mul_zero, hiff]
  rw [Finset.sum_ite_eq' Finset.univ (g ∘ ⇑σ⁻¹), ite_eq_left (Finset.mem_univ _)]
  simp only [tensorMat, Function.comp_apply]
  rw [← Equiv.prod_comp σ (fun i => A (f i) (g (σ⁻¹ i)))]
  simp

theorem tensorAction_mul_tensorMat (x : MonoidAlgebra ℂ (Perm (Fin n)))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    tensorAction x * tensorMat (fun _ : Fin n => A) =
      tensorMat (fun _ : Fin n => A) * tensorAction x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | single σ r =>
    rw [tensorAction_single, smul_mul_assoc, mul_smul_comm, permTensorMat_mul_tensorMat]

/-- Conjugating by a tensor power of a unitary does not change `Tr(T(x) M^{⊗ n})`. -/
theorem trace_tensorAction_mul_tensorMat_conj (x : MonoidAlgebra ℂ (Perm (Fin n)))
    (U : Matrix.unitaryGroup (Fin d) ℂ) (D : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (tensorAction x *
        tensorMat (fun _ : Fin n => (U : Matrix (Fin d) (Fin d) ℂ) * D * star (U : Matrix _ _ ℂ))) =
      Matrix.trace (tensorAction x * tensorMat (fun _ : Fin n => D)) := by
  set TU := tensorMat (fun _ : Fin n => (U : Matrix (Fin d) (Fin d) ℂ))
  set TV := tensorMat (fun _ : Fin n => star (U : Matrix (Fin d) (Fin d) ℂ))
  have hsplit : tensorMat (fun _ : Fin n => (U : Matrix (Fin d) (Fin d) ℂ) * D *
      star (U : Matrix _ _ ℂ)) = TU * tensorMat (fun _ : Fin n => D) * TV := by
    rw [tensorMat_mul, tensorMat_mul]
  have hVU : TV * TU = 1 := by
    rw [tensorMat_mul, ← tensorMat_one]
    congr 1
    funext _
    exact Matrix.UnitaryGroup.star_mul_self U
  rw [hsplit, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_assoc TV, tensorAction_mul_tensorMat, ← Matrix.mul_assoc, hVU,
    Matrix.one_mul, Matrix.trace_mul_comm]

/-- `Tr(T(x) M^{⊗ n})` only depends on the eigenvalues of a Hermitian `M`. -/
theorem trace_tensorAction_mul_tensorMat_hermitian (x : MonoidAlgebra ℂ (Perm (Fin n)))
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) :
    Matrix.trace (tensorAction x * tensorMat (fun _ : Fin n => M)) =
      Matrix.trace (tensorAction x *
        tensorMat (fun _ : Fin n => diagonal fun i => (hM.eigenvalues i : ℂ))) := by
  conv_lhs => rw [hM.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact trace_tensorAction_mul_tensorMat_conj x _ _

/-- The trace against the central projector is `f^p` times the trace against the Young
idempotent. -/
theorem trace_centralProj_mul_tensorMat_eq (p : Nat.Partition n) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (centralProj (d := d) p * tensorMat (fun _ : Fin n => A)) =
      spechtChar p 1 *
        Matrix.trace (tensorAction (youngIdempotent p) * tensorMat (fun _ : Fin n => A)) := by
  have hcomm := permTensorMat_mul_tensorMat (n := n) (d := d)
  have hconj : ∀ g : Perm (Fin n),
      Matrix.trace (tensorAction (d := d) (single g (1 : ℂ) * youngSymmetrizer p * single g⁻¹ 1) *
        tensorMat (fun _ : Fin n => A)) =
        Matrix.trace (tensorAction (youngSymmetrizer p) * tensorMat (fun _ : Fin n => A)) := by
    intro g
    rw [map_mul, map_mul, tensorAction_single, tensorAction_single, one_smul, one_smul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcomm,
      Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← permTensorMat_mul,
      inv_mul_cancel, permTensorMat_one, Matrix.one_mul, Matrix.trace_mul_comm]
  rw [centralProj, centralIdempotent_eq_sum_conj, map_smul, map_sum, Matrix.smul_mul,
    Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
  simp_rw [hconj]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, youngIdempotent,
    map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp

end TensorPower

/-! ### Fillings of tensor positions by semistandard tableaux -/

section Fillings

open YoungTab

variable {n d : ℕ} {μ : YoungDiagram} (cell : Fin n ≃ μ.cells)

/-- The filling of the tensor positions by the labels of a bounded tableau. -/
@[expose] def tabFill (T : ssytBounded μ d) : Fin n → Fin d := fun i => T.label (cell i)

theorem tabFill_val (T : ssytBounded μ d) (i : Fin n) :
    (tabFill cell T i : ℕ) = T.val (rowOf cell i) (colOf cell i) := by
  simp only [tabFill, ssytBounded.label, rowOf, colOf]

theorem mem_of_cell (i : Fin n) : (rowOf cell i, colOf cell i) ∈ μ :=
  (μ.mem_cells _).1 (cell i).property

theorem card_eq_of_cell (e : Fin n ≃ μ.cells) : μ.card = n := by
  have := Fintype.card_congr e
  simpa using this.symm

theorem rowOf_lt (i : Fin n) : rowOf cell i < n := by
  have hc := mem_of_cell cell i
  have hsub : (range (rowOf cell i + 1)).image (fun t => (t, 0)) ⊆ μ.cells := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    rw [YoungDiagram.mem_cells]
    exact μ.up_left_mem (Nat.lt_succ_iff.1 (mem_range.1 ht)) (Nat.zero_le _) hc
  have := card_le_card hsub
  rw [card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1, card_range] at this
  have h2 := card_eq_of_cell cell
  simp only [YoungDiagram.card] at h2
  omega

theorem colOf_lt (i : Fin n) : colOf cell i < n := by
  have hc := mem_of_cell cell i
  have hsub : (range (colOf cell i + 1)).image (fun t => (0, t)) ⊆ μ.cells := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    rw [YoungDiagram.mem_cells]
    exact μ.up_left_mem (Nat.zero_le _) (Nat.lt_succ_iff.1 (mem_range.1 ht)) hc
  have := card_le_card hsub
  rw [card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2, card_range] at this
  have h2 := card_eq_of_cell cell
  simp only [YoungDiagram.card] at h2
  omega

/-- Labels weakly increase down a column of the filling. -/
theorem tabFill_col_mono (T : ssytBounded μ d) {i j : Fin n} (hc : colOf cell i = colOf cell j)
    (hr : rowOf cell i ≤ rowOf cell j) : tabFill cell T i ≤ tabFill cell T j := by
  rw [Fin.le_def, tabFill_val, tabFill_val, hc]
  exact T.val.col_weak hr (hc ▸ mem_of_cell cell j)

/-- Labels strictly increase down a column of the filling. -/
theorem tabFill_col_strict (T : ssytBounded μ d) {i j : Fin n} (hc : colOf cell i = colOf cell j)
    (hr : rowOf cell i < rowOf cell j) : tabFill cell T i < tabFill cell T j := by
  rw [Fin.lt_def, tabFill_val, tabFill_val, hc]
  exact T.val.col_strict hr (hc ▸ mem_of_cell cell j)

/-- The number of positions in column `κ`, row at least `m`, with label above `k`. -/
@[expose] def colCnt (f : Fin n → Fin d) (κ m k : ℕ) : ℕ :=
  #{i | colOf cell i = κ ∧ m ≤ rowOf cell i ∧ k < (f i : ℕ)}

/-- The number of positions in rows at least `m` with label above `k`. -/
@[expose] def upCnt (f : Fin n → Fin d) (m k : ℕ) : ℕ :=
  #{i | m ≤ rowOf cell i ∧ k < (f i : ℕ)}

/-- The potential `Φ(f) = ∑_{m ≤ n} ∑_{k < d} #{i : m ≤ row i, k < f i}`. -/
@[expose] def fillPot (f : Fin n → Fin d) : ℕ :=
  ∑ m ∈ range (n + 1), ∑ k ∈ range d, upCnt cell f m k

theorem upCnt_eq_sum_colCnt (f : Fin n → Fin d) (m k : ℕ) :
    upCnt cell f m k = ∑ κ ∈ range n, colCnt cell f κ m k := by
  unfold upCnt colCnt
  rw [card_eq_sum_card_fiberwise (f := colOf cell) (t := range n)]
  · refine sum_congr rfl fun κ _ => ?_
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    tauto
  · intro i _
    exact mem_range.2 (colOf_lt cell i)

theorem upCnt_comp_rowStab (f : Fin n → Fin d) {r : Perm (Fin n)} (hr : r ∈ rowStab cell)
    (m k : ℕ) : upCnt cell (f ∘ r) m k = upCnt cell f m k := by
  unfold upCnt
  refine card_equiv r fun i => ?_
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply, (mem_rowStab cell).1 hr i]

theorem fillPot_comp_rowStab (f : Fin n → Fin d) {r : Perm (Fin n)} (hr : r ∈ rowStab cell) :
    fillPot cell (f ∘ r) = fillPot cell f := by
  unfold fillPot
  simp only [upCnt_comp_rowStab cell f hr]

/-- In one column, a column permutation of a semistandard filling can only lower the count. -/
theorem colCnt_comp_colStab_le (T : ssytBounded μ d) {q : Perm (Fin n)} (hq : q ∈ colStab cell)
    (κ m k : ℕ) : colCnt cell (tabFill cell T ∘ q) κ m k ≤ colCnt cell (tabFill cell T) κ m k := by
  classical
  set g := tabFill cell T
  set X : Finset (Fin n) := {i | colOf cell i = κ ∧ m ≤ rowOf cell i}
  set Y : Finset (Fin n) := {i | colOf cell i = κ ∧ k < (g i : ℕ)}
  set Y' : Finset (Fin n) := {i | colOf cell i = κ ∧ k < (g (q i) : ℕ)}
  have hq' := (mem_colStab cell).1 hq
  have e1 : colCnt cell (g ∘ q) κ m k = #(X ∩ Y') := by
    unfold colCnt
    congr 1
    ext i
    simp only [X, Y', mem_filter, mem_inter, mem_univ, true_and, Function.comp_apply]
    tauto
  have e2 : colCnt cell g κ m k = #(X ∩ Y) := by
    unfold colCnt
    congr 1
    ext i
    simp only [X, Y, mem_filter, mem_inter, mem_univ, true_and]
    tauto
  have hY : #Y' = #Y := by
    refine card_equiv q fun i => ?_
    simp only [Y, Y', mem_filter, mem_univ, true_and, hq' i]
  -- `X` and `Y` are both up-sets of column `κ`, hence comparable.
  have hcomp : X ⊆ Y ∨ Y ⊆ X := by
    by_contra h
    push Not at h
    obtain ⟨⟨a, haX, haY⟩, ⟨b, hbY, hbX⟩⟩ := And.intro (not_subset.1 h.1) (not_subset.1 h.2)
    simp only [X, Y, mem_filter, mem_univ, true_and, not_and, not_le] at haX haY hbY hbX
    have hrow : rowOf cell b ≤ rowOf cell a := (hbX hbY.1).le.trans haX.2
    have := tabFill_col_mono cell T (hbY.1.trans haX.1.symm) hrow
    exact (haY haX.1) (lt_of_lt_of_le hbY.2 this)
  rw [e1, e2]
  rcases hcomp with h | h
  · rw [inter_eq_left.2 h]
    exact (card_le_card inter_subset_left)
  · rw [inter_eq_right.2 h, ← hY]
    exact card_le_card inter_subset_right

theorem fillPot_comp_colStab_le (T : ssytBounded μ d) {q : Perm (Fin n)} (hq : q ∈ colStab cell) :
    fillPot cell (tabFill cell T ∘ q) ≤ fillPot cell (tabFill cell T) := by
  unfold fillPot
  refine sum_le_sum fun m _ => sum_le_sum fun k _ => ?_
  rw [upCnt_eq_sum_colCnt, upCnt_eq_sum_colCnt]
  exact sum_le_sum fun κ _ => colCnt_comp_colStab_le cell T hq κ m k

theorem colCnt_eq_add (f : Fin n → Fin d) (i₀ : Fin n) (k : ℕ) :
    colCnt cell f (colOf cell i₀) (rowOf cell i₀) k =
      colCnt cell f (colOf cell i₀) (rowOf cell i₀ + 1) k + if k < (f i₀ : ℕ) then 1 else 0 := by
  classical
  unfold colCnt
  set B : Finset (Fin n) :=
    {i | colOf cell i = colOf cell i₀ ∧ rowOf cell i₀ + 1 ≤ rowOf cell i ∧ k < (f i : ℕ)}
  set C : Finset (Fin n) := if k < (f i₀ : ℕ) then {i₀} else ∅
  have hsplit : ({i | colOf cell i = colOf cell i₀ ∧ rowOf cell i₀ ≤ rowOf cell i ∧
      k < (f i : ℕ)} : Finset (Fin n)) = B ∪ C := by
    ext i
    simp only [B, C, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases h2.lt_or_eq with h2 | h2
      · exact Or.inl ⟨h1, h2, h3⟩
      · have : i = i₀ := eq_of_rowOf_colOf cell h2.symm h1
        subst this
        right
        rw [ite_eq_left h3]
        exact mem_singleton_self _
    · rintro (⟨h1, h2, h3⟩ | h)
      · exact ⟨h1, by omega, h3⟩
      · split_ifs at h with hk
        · rw [mem_singleton] at h
          subst h
          exact ⟨rfl, le_rfl, hk⟩
        · exact absurd h (notMem_empty _)
  have hdisj : Disjoint B C := by
    rw [disjoint_left]
    intro i hiB hiC
    simp only [B, mem_filter, mem_univ, true_and] at hiB
    simp only [C] at hiC
    split_ifs at hiC
    · rw [mem_singleton] at hiC
      subst hiC
      omega
    · exact notMem_empty _ hiC
  rw [hsplit, card_union_of_disjoint hdisj]
  congr 1
  simp only [C]
  split_ifs <;> simp

theorem eq_of_fillPot_comp_colStab_eq (T : ssytBounded μ d) {q : Perm (Fin n)}
    (hq : q ∈ colStab cell)
    (h : fillPot cell (tabFill cell T ∘ q) = fillPot cell (tabFill cell T)) :
    tabFill cell T ∘ q = tabFill cell T := by
  set g := tabFill cell T
  have hle : ∀ m k κ, colCnt cell (g ∘ q) κ m k ≤ colCnt cell g κ m k :=
    fun m k κ => colCnt_comp_colStab_le cell T hq κ m k
  have hcol : ∀ m ∈ range (n + 1), ∀ k ∈ range d, ∀ κ ∈ range n,
      colCnt cell (g ∘ q) κ m k = colCnt cell g κ m k := by
    unfold fillPot at h
    intro m hm k hk κ hκ
    have h1 := (sum_eq_sum_iff_of_le fun m _ => sum_le_sum fun k _ => (by
      rw [upCnt_eq_sum_colCnt, upCnt_eq_sum_colCnt]
      exact sum_le_sum fun κ _ => hle m k κ :
        upCnt cell (g ∘ q) m k ≤ upCnt cell g m k)).1 h m hm
    have h2 := (sum_eq_sum_iff_of_le fun k _ => (by
      rw [upCnt_eq_sum_colCnt, upCnt_eq_sum_colCnt]
      exact sum_le_sum fun κ _ => hle m k κ :
        upCnt cell (g ∘ q) m k ≤ upCnt cell g m k)).1 h1 k hk
    rw [upCnt_eq_sum_colCnt, upCnt_eq_sum_colCnt] at h2
    exact (sum_eq_sum_iff_of_le fun κ _ => hle m k κ).1 h2 κ hκ
  funext i₀
  have hind : ∀ k < d, (k < (g (q i₀) : ℕ)) ↔ (k < (g i₀ : ℕ)) := by
    intro k hk
    have hρ := rowOf_lt cell i₀
    have e1 := hcol (rowOf cell i₀) (mem_range.2 (by omega)) k (mem_range.2 hk) (colOf cell i₀)
      (mem_range.2 (colOf_lt cell i₀))
    have e2 := hcol (rowOf cell i₀ + 1) (mem_range.2 (by omega)) k (mem_range.2 hk)
      (colOf cell i₀) (mem_range.2 (colOf_lt cell i₀))
    rw [colCnt_eq_add cell (g ∘ q) i₀ k, colCnt_eq_add cell g i₀ k, e2] at e1
    simp only [Function.comp_apply] at e1
    constructor
    · intro hlt
      by_contra hn
      rw [ite_eq_left hlt, ite_eq_right hn] at e1
      omega
    · intro hlt
      by_contra hn
      rw [ite_eq_left hlt, ite_eq_right hn] at e1
      omega
  apply Fin.ext
  rcases lt_trichotomy (g (q i₀) : ℕ) (g i₀ : ℕ) with hlt | heq | hgt
  · exact absurd ((hind _ (g (q i₀)).isLt).2 hlt) (lt_irrefl _)
  · exact heq
  · exact absurd ((hind _ (g i₀).isLt).1 hgt) (lt_irrefl _)

/-- A column permutation fixing a semistandard filling is trivial. -/
theorem eq_one_of_tabFill_comp_colStab (T : ssytBounded μ d) {q : Perm (Fin n)}
    (hq : q ∈ colStab cell) (h : tabFill cell T ∘ q = tabFill cell T) : q = 1 := by
  ext i
  have hc := (mem_colStab cell).1 hq i
  have hv := congrFun h i
  simp only [Function.comp_apply] at hv
  have hr : rowOf cell (q i) = rowOf cell i := by
    rcases lt_trichotomy (rowOf cell (q i)) (rowOf cell i) with hlt | heq | hgt
    · exact absurd hv (tabFill_col_strict cell T hc hlt).ne
    · exact heq
    · exact absurd hv (tabFill_col_strict cell T hc.symm hgt).ne'
  rw [eq_of_rowOf_colOf cell hr hc, Perm.coe_one, id]

theorem card_row_lt_eq_cntLt (T : ssytBounded μ d) (ρ v : ℕ) :
    #{i | rowOf cell i = ρ ∧ (tabFill cell T i : ℕ) < v} = BenderKnuth.cntLt T.val ρ v := by
  unfold BenderKnuth.cntLt
  refine card_bij (fun i _ => colOf cell i) (fun i hi => ?_) (fun i hi j hj h => ?_)
    fun c hc => ?_
  · simp only [mem_filter, mem_univ, true_and] at hi
    rw [mem_filter, mem_range, ← hi.1]
    refine ⟨μ.mem_iff_lt_rowLen.1 (mem_of_cell cell i), ?_⟩
    rw [← tabFill_val]
    exact hi.2
  · simp only [mem_filter, mem_univ, true_and] at hi hj
    exact eq_of_rowOf_colOf cell (hi.1.trans hj.1.symm) h
  · rw [mem_filter, mem_range] at hc
    have hmem : (ρ, c) ∈ μ.cells := (μ.mem_cells _).2 (μ.mem_iff_lt_rowLen.2 hc.1)
    refine ⟨cell.symm ⟨(ρ, c), hmem⟩, ?_, ?_⟩
    · have hr : rowOf cell (cell.symm ⟨(ρ, c), hmem⟩) = ρ := by simp [rowOf]
      have hcol : colOf cell (cell.symm ⟨(ρ, c), hmem⟩) = c := by simp [colOf]
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨hr, ?_⟩
      rw [tabFill_val, hr, hcol]
      exact hc.2
    · simp [colOf]

/-- Two semistandard fillings differing by a row permutation coincide. -/
theorem eq_of_tabFill_eq_comp_rowStab {T T' : ssytBounded μ d} {r : Perm (Fin n)}
    (hr : r ∈ rowStab cell) (h : tabFill cell T' = tabFill cell T ∘ r) : T' = T := by
  have hcnt : ∀ ρ v, BenderKnuth.cntLt T'.val ρ v = BenderKnuth.cntLt T.val ρ v := by
    intro ρ v
    rw [← card_row_lt_eq_cntLt cell, ← card_row_lt_eq_cntLt cell, h]
    refine card_equiv r fun i => ?_
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply, (mem_rowStab cell).1 hr i]
  have hfill : ∀ i, tabFill cell T' i = tabFill cell T i := by
    intro i
    have hlt : ∀ v, (tabFill cell T' i : ℕ) < v ↔ (tabFill cell T i : ℕ) < v := by
      intro v
      have hj := μ.mem_iff_lt_rowLen.1 (mem_of_cell cell i)
      rw [tabFill_val, tabFill_val, BenderKnuth.lt_iff_lt_cntLt _ hj,
        BenderKnuth.lt_iff_lt_cntLt _ hj, hcnt]
    apply Fin.ext
    exact le_antisymm (not_lt.1 fun h' => lt_irrefl _ ((hlt _).2 h'))
      (not_lt.1 fun h' => lt_irrefl _ ((hlt _).1 h'))
  apply ssytBounded.label_injective
  funext c
  have := hfill (cell.symm c)
  simpa [tabFill] using this

end Fillings

/-! ### Linear algebra: triangular matrices and idempotents -/

section LinearAlgebra

theorem det_ne_zero_of_triangular {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (φ : ι → ℕ) (htri : ∀ i j, i ≠ j → B i j ≠ 0 → φ j < φ i) (hdiag : ∀ i, B i i ≠ 0) :
    B.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hS : (univ.filter fun j => v j ≠ 0).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ φ hS
  have hi' : v i ≠ 0 := (mem_filter.1 hi).2
  have h0 := congrFun hBv i
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, sum_eq_single i] at h0
  · exact mul_ne_zero (hdiag i) hi' h0
  · intro j _ hji
    by_cases hvj : v j = 0
    · rw [hvj, mul_zero]
    · have hB : B i j = 0 := by
        by_contra hB
        have h1 := htri i j (Ne.symm hji) hB
        have h2 := hmin j (mem_filter.2 ⟨mem_univ _, hvj⟩)
        omega
      rw [hB, zero_mul]
  · simp

theorem card_le_rank_of_det_submatrix_ne_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] (A : Matrix κ κ ℂ) (g : ι → κ) (hdet : (A.submatrix g g).det ≠ 0) :
    Fintype.card ι ≤ A.rank := by
  have h1 := Matrix.rank_submatrix_le A g g
  have h2 : (A.submatrix g g).rank = Fintype.card ι :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hdet))
  omega

theorem trace_eq_rank_of_mul_self {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (hA : A * A = A) : A.trace = (A.rank : ℂ) := by
  classical
  have hid : IsIdempotentElem A.mulVecLin := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hA]
  rw [← Matrix.trace_mulVecLin_eq, (LinearMap.IsIdempotentElem.isProj_range _ hid).trace,
    ← Matrix.finrank_range_mulVecLin]

end LinearAlgebra

/-! ### Triangularity of the Young symmetrizer on semistandard fillings -/

section Triangular

open YoungTab

variable {n d : ℕ} {μ : YoungDiagram} (cell : Fin n ≃ μ.cells)

theorem tensorAction_ysym_apply (f g : Fin n → Fin d) :
    tensorAction (ysym cell) f g = ∑ q ∈ colStab cell, ∑ r ∈ rowStab cell,
      if g = f ∘ ⇑(q * r) then ((Perm.sign q : ℤ) : ℂ) else 0 := by
  rw [tensorAction_apply]
  simp_rw [coeff_ysym, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_ite_eq univ (q * r), ite_eq_left (mem_univ _), mul_ite, mul_one, mul_zero]

theorem exists_of_tensorAction_ysym_ne_zero {T T' : ssytBounded μ d}
    (h : tensorAction (ysym cell) (tabFill cell T) (tabFill cell T') ≠ 0) :
    ∃ q ∈ colStab cell, ∃ r ∈ rowStab cell, tabFill cell T' = (tabFill cell T ∘ q) ∘ r := by
  rw [tensorAction_ysym_apply] at h
  obtain ⟨q, hq, hq'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨r, hr, hr'⟩ := exists_ne_zero_of_sum_ne_zero hq'
  refine ⟨q, hq, r, hr, ?_⟩
  by_contra hne
  exact hr' (ite_eq_right (by rw [Perm.coe_mul]; exact hne))

theorem fillPot_lt_of_tensorAction_ysym_ne_zero {T T' : ssytBounded μ d}
    (h : tensorAction (ysym cell) (tabFill cell T) (tabFill cell T') ≠ 0) (hne : T ≠ T') :
    fillPot cell (tabFill cell T') < fillPot cell (tabFill cell T) := by
  obtain ⟨q, hq, r, hr, he⟩ := exists_of_tensorAction_ysym_ne_zero cell h
  have h1 : fillPot cell (tabFill cell T') = fillPot cell (tabFill cell T ∘ q) := by
    rw [he]
    exact fillPot_comp_rowStab cell _ hr
  rw [h1]
  refine lt_of_le_of_ne (fillPot_comp_colStab_le cell T hq) fun heq => hne ?_
  rw [eq_of_fillPot_comp_colStab_eq cell T hq heq] at he
  exact (eq_of_tabFill_eq_comp_rowStab cell hr he).symm

theorem tensorAction_ysym_tabFill_self_ne_zero (T : ssytBounded μ d) :
    tensorAction (ysym cell) (tabFill cell T) (tabFill cell T) ≠ 0 := by
  have hq : ∀ q ∈ colStab cell, q ≠ 1 → ∑ r ∈ rowStab cell,
      (if tabFill cell T = tabFill cell T ∘ ⇑(q * r) then ((Perm.sign q : ℤ) : ℂ) else 0) = 0 := by
    intro q hq hq1
    refine sum_eq_zero fun r hr => ite_eq_right fun he => hq1 ?_
    rw [Perm.coe_mul] at he
    have hpot : fillPot cell (tabFill cell T ∘ q) = fillPot cell (tabFill cell T) := by
      have := fillPot_comp_rowStab cell (tabFill cell T ∘ q) hr
      rw [← this]
      exact congrArg (fillPot cell) he.symm
    exact eq_one_of_tabFill_comp_colStab cell T hq (eq_of_fillPot_comp_colStab_eq cell T hq hpot)
  rw [tensorAction_ysym_apply, sum_eq_single_of_mem 1 (one_mem_colStab cell) hq]
  simp only [Perm.sign_one, Units.val_one, Int.cast_one]
  rw [sum_boole]
  refine Nat.cast_ne_zero.2 (card_ne_zero_of_mem (a := 1) ?_)
  simp [one_mem_rowStab cell]

end Triangular

/-! ### Weight spaces -/

section Weights

open YoungTab

variable {n d : ℕ}

/-- The content (weight) of a filling: how many positions carry each label. -/
@[expose] def fillContent (f : Fin n → Fin d) : Fin d → ℕ := fun j => #{i | f i = j}

theorem fillContent_comp_perm (f : Fin n → Fin d) (π : Perm (Fin n)) :
    fillContent (f ∘ π) = fillContent f := by
  funext j
  unfold fillContent
  exact card_equiv π fun i => by simp

theorem tabFill_fillContent {μ : YoungDiagram} (cell : Fin n ≃ μ.cells) (T : ssytBounded μ d) :
    fillContent (tabFill cell T) = T.labelCount := by
  funext j
  unfold fillContent ssytBounded.labelCount
  exact card_equiv cell fun i => by
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, tabFill]

/-- The diagonal projection onto the weight space of weight `w`. -/
@[expose] noncomputable def weightProj (w : Fin d → ℕ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  diagonal fun f => if fillContent f = w then 1 else 0

theorem tensorAction_mul_diagonal_comm (x : MonoidAlgebra ℂ (Perm (Fin n)))
    (v : (Fin n → Fin d) → ℂ) (hv : ∀ f (π : Perm (Fin n)), v (f ∘ π) = v f) :
    tensorAction x * diagonal v = diagonal v * tensorAction x := by
  ext f g
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, tensorAction_apply, sum_mul, mul_sum]
  refine sum_congr rfl fun π _ => ?_
  by_cases h : g = f ∘ π
  · rw [h, hv]
    ring
  · simp [h]

theorem tensorAction_mul_weightProj_comm (x : MonoidAlgebra ℂ (Perm (Fin n))) (w : Fin d → ℕ) :
    tensorAction x * weightProj w = weightProj w * tensorAction x :=
  tensorAction_mul_diagonal_comm x _ fun f π => by rw [fillContent_comp_perm]

theorem weightProj_mul_self (w : Fin d → ℕ) :
    weightProj (n := n) w * weightProj w = weightProj w := by
  rw [weightProj, diagonal_mul_diagonal]
  congr 1
  funext f
  split_ifs <;> simp

theorem trace_mul_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (v : ι → ℂ) : (A * diagonal v).trace = ∑ f, A f f * v f := by
  simp [Matrix.trace, Matrix.mul_diagonal]

theorem tensorMat_diagonal (β : Fin d → ℂ) :
    tensorMat (fun _ : Fin n => diagonal β) = diagonal fun f => ∏ i, β (f i) := by
  ext f g
  simp only [tensorMat, diagonal_apply]
  by_cases h : f = g
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem prod_eq_prod_pow_fillContent {R : Type*} [CommMonoid R] (β : Fin d → R)
    (f : Fin n → Fin d) : ∏ i, β (f i) = ∏ j, β j ^ fillContent f j := by
  rw [← prod_fiberwise' univ f β]
  exact prod_congr rfl fun j _ => prod_const _

/-- The weights of all fillings of `n` positions by `d` labels. -/
@[expose] noncomputable def fillWeights (n d : ℕ) : Finset (Fin d → ℕ) :=
  univ.image (fillContent (n := n) (d := d))

theorem fillContent_mem_fillWeights (f : Fin n → Fin d) : fillContent f ∈ fillWeights n d :=
  mem_image_of_mem _ (mem_univ f)

variable (p : Nat.Partition n)

/-- The Young idempotent cut down to the weight space of weight `w`. -/
@[expose] noncomputable def youngWeightMat (w : Fin d → ℕ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  tensorAction (youngIdempotent p) * weightProj w

theorem youngWeightMat_mul_self (w : Fin d → ℕ) :
    youngWeightMat p w * youngWeightMat p w = youngWeightMat p w := by
  unfold youngWeightMat
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (weightProj w), ← tensorAction_mul_weightProj_comm,
    Matrix.mul_assoc, weightProj_mul_self, ← Matrix.mul_assoc, ← map_mul,
    youngIdempotent_mul_self]

theorem trace_youngWeightMat (w : Fin d → ℕ) :
    (youngWeightMat p w).trace = ((youngWeightMat p w).rank : ℂ) :=
  trace_eq_rank_of_mul_self _ (youngWeightMat_mul_self p w)

/-- **Independence of semistandard vectors**: the Young idempotent has rank at least the number
of semistandard tableaux of shape `p` and weight `w` on the weight space of weight `w`. -/
theorem card_labelCount_le_rank (w : Fin d → ℕ) :
    #{T : ssytBounded (YoungDiagram.ofPartition p) d | T.labelCount = w} ≤
      (youngWeightMat p w).rank := by
  classical
  set cell := tabCell p
  rw [← Fintype.card_subtype]
  refine card_le_rank_of_det_submatrix_ne_zero _
    (fun T : {T : ssytBounded (YoungDiagram.ofPartition p) d // T.labelCount = w} =>
      tabFill cell T.val) ?_
  have hc : (spechtChar p 1 / (n.factorial : ℂ)) ≠ 0 :=
    div_ne_zero (spechtChar_one_ne_zero' p) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
  have hentry : ∀ T T' : {T : ssytBounded (YoungDiagram.ofPartition p) d // T.labelCount = w},
      (youngWeightMat p w).submatrix (fun T => tabFill cell T.val) (fun T => tabFill cell T.val) T
          T' =
        (spechtChar p 1 / (n.factorial : ℂ)) *
          tensorAction (ysym cell) (tabFill cell T.val) (tabFill cell T'.val) := by
    intro T T'
    simp only [Matrix.submatrix_apply, youngWeightMat, weightProj, Matrix.mul_diagonal,
      tabFill_fillContent, T'.property, ↓reduceIte, mul_one, youngIdempotent, map_smul,
          Matrix.smul_apply,
      smul_eq_mul, youngSymmetrizer_eq_ysym, cell]
  refine det_ne_zero_of_triangular _ (fun T => fillPot cell (tabFill cell T.val))
    (fun T T' hne h => ?_) fun T => ?_
  · rw [hentry] at h
    exact fillPot_lt_of_tensorAction_ysym_ne_zero cell (right_ne_zero_of_mul h)
      fun he => hne (Subtype.ext he)
  · rw [hentry]
    exact mul_ne_zero hc (tensorAction_ysym_tabFill_self_ne_zero cell T.val)

/-- Weight expansion of the trace of the Young idempotent against a diagonal tensor power. -/
theorem trace_youngIdempotent_mul_diagonal (β : Fin d → ℂ) :
    (tensorAction (youngIdempotent p) * tensorMat (fun _ : Fin n => diagonal β)).trace =
      ∑ w ∈ fillWeights n d, (∏ j, β j ^ w j) * ((youngWeightMat p w).rank : ℂ) := by
  simp_rw [← trace_youngWeightMat]
  rw [tensorMat_diagonal, trace_mul_diagonal_eq]
  simp_rw [prod_eq_prod_pow_fillContent β]
  rw [← sum_fiberwise_of_maps_to (g := fillContent) (t := fillWeights n d)
    fun f _ => fillContent_mem_fillWeights f]
  refine sum_congr rfl fun w _ => ?_
  rw [youngWeightMat, weightProj, trace_mul_diagonal_eq, mul_sum, sum_filter]
  refine sum_congr rfl fun f _ => ?_
  split_ifs with h
  · rw [h]
    ring
  · simp

/-- Weight expansion of a Schur polynomial: `s_p(β) = ∑_w β^w K_{p,w}`. -/
theorem schurPoly_eq_sum_fillWeights (β : Fin d → ℂ) :
    schurPoly (YoungDiagram.ofPartition p) β = ∑ w ∈ fillWeights n d, (∏ j, β j ^ w j) *
      (#{T : ssytBounded (YoungDiagram.ofPartition p) d | T.labelCount = w} : ℂ) := by
  unfold schurPoly
  simp_rw [ssytBounded.prod_label_eq_prod_pow]
  rw [← sum_fiberwise_of_maps_to (g := ssytBounded.labelCount) (t := fillWeights n d)
    fun T _ => by
      rw [← tabFill_fillContent (tabCell p)]
      exact fillContent_mem_fillWeights _]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl fun T hT => by rw [(mem_filter.1 hT).2], sum_const, nsmul_eq_mul, mul_comm]

theorem sum_card_labelCount :
    ∑ w ∈ fillWeights n d, #{T : ssytBounded (YoungDiagram.ofPartition p) d | T.labelCount = w} =
      Fintype.card (ssytBounded (YoungDiagram.ofPartition p) d) := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := ssytBounded.labelCount)
    (t := fillWeights n d) fun T _ => by
      rw [← tabFill_fillContent (tabCell p)]
      exact fillContent_mem_fillWeights _]

end Weights

/-! ### Young diagrams of a given size and the Pieri rule for `h₁` -/

section Pieri

theorem interlaces_of_mem_removableSubdiagrams {ν μ : YoungDiagram}
    (h : μ ∈ removableSubdiagrams ν) : Interlaces μ ν := by
  classical
  unfold removableSubdiagrams at h
  obtain ⟨r, hr, rfl⟩ := mem_image.1 (by convert h)
  have hrem := (mem_filter.1 hr).2
  refine ⟨removeCorner_le ν r, fun i => ?_⟩
  rw [rowLen_removeCorner ν hrem]
  unfold IsRemovableRow at hrem
  split_ifs with h
  · subst h
    omega
  · exact ν.rowLen_anti i (i + 1) (Nat.le_succ i)

theorem ofPartition_injective (n : ℕ) :
    Function.Injective (YoungDiagram.ofPartition (n := n)) := fun _ _ h =>
  YoungDiagram.equivPartition.symm.injective (Subtype.ext h)

/-- The Young diagrams with `n` cells. -/
@[expose] noncomputable def diagramsOfCard (n : ℕ) : Finset YoungDiagram :=
  univ.map ⟨YoungDiagram.ofPartition (n := n), ofPartition_injective n⟩

theorem mem_diagramsOfCard {n : ℕ} {ν : YoungDiagram} : ν ∈ diagramsOfCard n ↔ ν.card = n := by
  constructor
  · intro h
    obtain ⟨p, -, rfl⟩ := mem_map.1 h
    exact YoungDiagram.card_ofPartition p
  · intro h
    exact mem_map.2 ⟨ν.toPartition h, mem_univ _, YoungDiagram.ofPartition_toPartition h⟩

theorem sum_diagramsOfCard {M : Type*} [AddCommMonoid M] (n : ℕ) (F : YoungDiagram → M) :
    ∑ ν ∈ diagramsOfCard n, F ν = ∑ p : Nat.Partition n, F (YoungDiagram.ofPartition p) :=
  sum_map _ _ _

/-- Iterating the Pieri rule for `h₁`: `d^n = ∑_{|ν| = n} f^ν s_ν(1^d)`. -/
theorem pow_eq_sum_sytCount_mul_schurPoly_one (d : ℕ) : ∀ n : ℕ,
    (d : ℝ) ^ n = ∑ ν ∈ diagramsOfCard n,
      (sytCount ν : ℝ) * schurPoly ν (fun _ : Fin d => (1 : ℝ))
  | 0 => by
    have h0 : diagramsOfCard 0 = {⊥} := by
      ext ν
      rw [mem_diagramsOfCard, mem_singleton]
      exact ⟨eq_bot_of_card_eq_zero, by rintro rfl; rfl⟩
    rw [h0, sum_singleton, sytCount_bot, schurPoly_empty]
    simp
  | n + 1 => by
    have hh : MvPolynomial.aeval (fun _ : Fin d => (1 : ℝ)) (MvPolynomial.hsymm (Fin d) ℝ 1) =
        d := by
      rw [MvPolynomial.hsymm_one]
      simp
    have hstep : ∀ μ : YoungDiagram, schurPoly μ (fun _ : Fin d => (1 : ℝ)) * d =
        ∑ ν ∈ horizStrips μ d 1, schurPoly ν (fun _ : Fin d => (1 : ℝ)) := by
      intro μ
      by_cases hμ : μ.colLen 0 ≤ d
      · rw [← hh]
        exact schurPoly_mul_hsymm μ hμ 1 _
      · rw [schurPoly_zero_of_lt_colLen (not_le.1 hμ), zero_mul, eq_comm]
        refine sum_eq_zero fun ν hν => ?_
        obtain ⟨hd, -, hint⟩ := mem_horizStrips.1 hν
        exact absurd ((colLen_le_of_le hint.1).trans hd) hμ
    rw [pow_succ, pow_eq_sum_sytCount_mul_schurPoly_one d n, sum_mul]
    simp_rw [mul_assoc, hstep, mul_sum]
    rw [sum_comm' (t' := (diagramsOfCard (n + 1)).filter fun ν => ν.colLen 0 ≤ d)
      (s' := removableSubdiagrams) ?_]
    · rw [sum_filter]
      refine sum_congr rfl fun ν hν => ?_
      have hcard := mem_diagramsOfCard.1 hν
      split_ifs with hd
      · have hne : ν ≠ ⊥ := by
          rintro rfl
          rw [YoungDiagram.card, YoungDiagram.cells_bot, card_empty] at hcard
          omega
        rw [← sum_mul, ← Nat.cast_sum, ← sytCount_eq_sum hne]
      · rw [schurPoly_zero_of_lt_colLen (not_le.1 hd), mul_zero]
    · intro μ ν
      rw [mem_diagramsOfCard, mem_horizStrips, mem_filter, mem_diagramsOfCard]
      constructor
      · rintro ⟨hμ, hd, hcard, hint⟩
        exact ⟨mem_removableSubdiagrams.2 ⟨hint.1, by omega⟩, by omega, hd⟩
      · rintro ⟨hrem, hcard, hd⟩
        have := mem_removableSubdiagrams.1 hrem
        exact ⟨by omega, hd, by omega, interlaces_of_mem_removableSubdiagrams hrem⟩

/-- `d^n = ∑_p f^p #SSYT_d(p)`, with `f^p` counted by standard Young tableaux. -/
theorem pow_eq_sum_sytCount_mul_card (d n : ℕ) :
    d ^ n = ∑ p : Nat.Partition n, sytCount (YoungDiagram.ofPartition p) *
      Fintype.card (ssytBounded (YoungDiagram.ofPartition p) d) := by
  have h := pow_eq_sum_sytCount_mul_schurPoly_one d n
  rw [sum_diagramsOfCard] at h
  have h1 : ∀ μ : YoungDiagram, schurPoly μ (fun _ : Fin d => (1 : ℝ)) =
      Fintype.card (ssytBounded μ d) := fun μ => schurPoly_one μ
  simp_rw [h1] at h
  exact_mod_cast h

end Pieri

/-! ### Standard tableaux as semistandard tableaux of weight `(1, …, 1)` -/

section Standard

open MvPolynomial

/-- The weight of a bounded tableau as a finitely supported function. -/
@[expose] noncomputable def tabWeight {μ : YoungDiagram} {d : ℕ} (T : ssytBounded μ d) :
    Fin d →₀ ℕ :=
  ∑ c : μ.cells, Finsupp.single (T.label c) 1

theorem tabWeight_apply {μ : YoungDiagram} {d : ℕ} (T : ssytBounded μ d) (j : Fin d) :
    tabWeight T j = T.labelCount j := by
  rw [tabWeight, _root_.sum_apply, ssytBounded.labelCount]
  simp only [Finsupp.single_apply, eq_comm (a := j)]
  rw [sum_boole]
  simp

theorem coeff_schurPoly_X {μ : YoungDiagram} {d : ℕ} (m : Fin d →₀ ℕ) :
    (schurPoly μ (X : Fin d → MvPolynomial (Fin d) ℕ)).coeff m =
      #{T : ssytBounded μ d | tabWeight T = m} := by
  have h : schurPoly μ (X : Fin d → MvPolynomial (Fin d) ℕ) =
      ∑ T : ssytBounded μ d, monomial (tabWeight T) 1 := by
    unfold schurPoly tabWeight
    refine sum_congr rfl fun T _ => ?_
    rw [monomial_sum_one]
    rfl
  rw [h, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, eq_comm (a := m)]
  rw [sum_boole]
  rfl

/-- The all-ones weight. -/
@[expose] noncomputable def onesWeight (d : ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => 1

theorem onesWeight_apply (d : ℕ) (j : Fin d) : onesWeight d j = 1 := rfl

theorem tabWeight_eq_onesWeight_iff {μ : YoungDiagram} {d : ℕ} (T : ssytBounded μ d) :
    tabWeight T = onesWeight d ↔ T.labelCount = fun _ => 1 := by
  rw [Finsupp.ext_iff, funext_iff]
  simp only [tabWeight_apply, onesWeight_apply]

theorem coeff_onesWeight_X_pow_mul_rename (d k : ℕ) (Q : MvPolynomial (Fin d) ℕ) :
    (X (Fin.last d) ^ k * rename Fin.castSucc Q).coeff (onesWeight (d + 1)) =
      if k = 1 then Q.coeff (onesWeight d) else 0 := by
  classical
  rw [X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', one_mul]
  have hle : Finsupp.single (Fin.last d) k ≤ onesWeight (d + 1) ↔ k ≤ 1 := by
    rw [Finsupp.single_le_iff, onesWeight_apply]
  rcases Nat.lt_or_ge k 1 with hk | hk
  · obtain rfl : k = 0 := by omega
    rw [ite_eq_left (by simp), ite_eq_right (by omega), Finsupp.single_zero, tsub_zero]
    refine MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => ?_
    have := congrArg (fun v => v (Fin.last d)) hu
    simp only [onesWeight_apply] at this
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at this
    exact absurd this (by norm_num)
  · rcases hk.lt_or_eq with hk | rfl
    · rw [ite_eq_right (fun h => by have := hle.1 h; omega), ite_eq_right (by omega)]
    · rw [ite_eq_left (hle.2 le_rfl), ite_eq_left rfl]
      have hmap : onesWeight (d + 1) - Finsupp.single (Fin.last d) 1 =
          (onesWeight d).mapDomain Fin.castSucc := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Finsupp.tsub_apply, onesWeight_apply, Finsupp.single_eq_same,
            Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
          rfl
        · rw [Finsupp.tsub_apply, onesWeight_apply, Finsupp.single_eq_of_ne
            (Fin.castSucc_ne_last j), Finsupp.mapDomain_apply_of_injective
              (Fin.castSucc_injective d), onesWeight_apply]
          rfl
      rw [hmap, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective d)]

/-- The number of semistandard tableaux of shape `μ` and weight `(1, …, 1)` is `f^μ`. -/
theorem card_labelCount_one_eq_sytCount : ∀ (d : ℕ) (μ : YoungDiagram), μ.card = d →
    #{T : ssytBounded μ d | T.labelCount = fun _ => 1} = sytCount μ
  | 0, μ, hμ => by
    obtain rfl := eq_bot_of_card_eq_zero hμ
    rw [sytCount_bot, filter_true_of_mem fun T _ => funext fun j => j.elim0, card_univ]
    have := schurPoly_one (R := ℕ) (d := 0) ⊥
    rw [schurPoly_empty] at this
    exact_mod_cast this.symm
  | d + 1, μ, hμ => by
    classical
    have hne : μ ≠ ⊥ := by
      rintro rfl
      rw [YoungDiagram.card, YoungDiagram.cells_bot, card_empty] at hμ
      omega
    have hcoeff := coeff_schurPoly_X (μ := μ) (onesWeight (d + 1))
    simp_rw [tabWeight_eq_onesWeight_iff] at hcoeff
    rw [← hcoeff, schurPoly_succ_eq_sum_interlacing, MvPolynomial.coeff_sum, sytCount_eq_sum hne]
    have hren : ∀ ν : YoungDiagram,
        schurPoly ν ((X : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℕ) ∘ Fin.castSucc) =
          rename Fin.castSucc (schurPoly ν (X : Fin d → MvPolynomial (Fin d) ℕ)) := by
      intro ν
      have := map_schurPoly (rename Fin.castSucc :
        MvPolynomial (Fin d) ℕ →ₐ[ℕ] MvPolynomial (Fin (d + 1)) ℕ).toRingHom ν X
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X] at this
      exact this.symm
    simp_rw [hren, coeff_onesWeight_X_pow_mul_rename, coeff_schurPoly_X,
      tabWeight_eq_onesWeight_iff]
    rw [← sum_filter]
    refine sum_bij (fun ν _ => ν.val) (fun ν hν => ?_) (fun ν _ ν' _ h => Subtype.ext h)
      (fun ν hν => ?_) (fun ν hν => ?_)
    · rw [mem_filter] at hν
      have hle := YoungAux.rowLen_le_of_le ν.property.1
      have hc : ν.val.card ≤ μ.card := card_le_card (YoungDiagram.cells_subset_iff.2 ν.property.1)
      exact mem_removableSubdiagrams.2 ⟨ν.property.1, by omega⟩
    · refine ⟨⟨ν, interlaces_of_mem_removableSubdiagrams hν⟩, ?_, rfl⟩
      rw [mem_filter]
      have := (mem_removableSubdiagrams.1 hν).2
      exact ⟨mem_univ _, show μ.card - ν.card = 1 by omega⟩
    · rw [mem_filter] at hν
      have hc : ν.val.card ≤ μ.card := card_le_card (YoungDiagram.cells_subset_iff.2 ν.property.1)
      exact card_labelCount_one_eq_sytCount d ν.val (by omega)

end Standard

/-! ### The counting squeeze and the Frobenius character formula -/

section Frobenius

variable {n : ℕ}

theorem fillContent_eq_one_iff (f : Fin n → Fin n) :
    fillContent f = (fun _ => 1) ↔ Function.Injective f := by
  constructor
  · intro h i j hij
    have hc : #{k | f k = f i} = 1 := congrFun h (f i)
    obtain ⟨a, ha⟩ := card_eq_one.1 hc
    have hi : i ∈ ({k | f k = f i} : Finset (Fin n)) := by simp
    have hj : j ∈ ({k | f k = f i} : Finset (Fin n)) := by simp [hij]
    rw [ha, mem_singleton] at hi hj
    rw [hi, hj]
  · intro hf
    funext j
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 hf) j
    unfold fillContent
    rw [card_eq_one]
    refine ⟨i, ?_⟩
    ext k
    simp [hf.eq_iff]

theorem card_injective_fin : #{f : Fin n → Fin n | Function.Injective f} = n.factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_self]

/-- On the weight space of weight `(1, …, 1)` (with `d = n`), the Young idempotent has rank
`f^p`. -/
theorem rank_youngWeightMat_one (p : Nat.Partition n) :
    (youngWeightMat (d := n) p (fun _ => 1)).rank = Module.finrank ℂ (spechtSpace p) := by
  have h := trace_youngWeightMat (d := n) p (fun _ => 1)
  have hdiag : ∀ f : Fin n → Fin n, Function.Injective f →
      tensorAction (youngIdempotent p) f f = spechtChar p 1 / (n.factorial : ℂ) := by
    intro f hf
    rw [tensorAction_apply, sum_eq_single 1]
    · rw [youngIdempotent, coeff_smul, _root_.smul_apply, smul_eq_mul,
        youngSymmetrizer_coeff_one']
      simp
    · intro π _ hπ
      refine (mul_eq_zero_of_right _ (ite_eq_right fun he => hπ ?_))
      exact Equiv.ext fun i => (hf (congrFun he i)).symm
    · simp
  have ht : (youngWeightMat (d := n) p (fun _ => 1)).trace =
      (n.factorial : ℂ) * (spechtChar p 1 / (n.factorial : ℂ)) := by
    rw [youngWeightMat, weightProj, trace_mul_diagonal_eq]
    simp_rw [mul_ite, mul_one, mul_zero, fillContent_eq_one_iff]
    rw [← sum_filter, sum_congr rfl fun f hf => hdiag f (mem_filter.1 hf).2, sum_const,
      card_injective_fin, nsmul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have h' : ((youngWeightMat (d := n) p (fun _ => 1)).rank : ℂ) =
      (Module.finrank ℂ (spechtSpace p) : ℂ) := by
    rw [← h, ht, spechtChar_one_eq_finrank']
    field_simp
  exact_mod_cast h'

/-- `f^p ≥ #SYT(p)`, from the independence of standard vectors. -/
theorem sytCount_le_finrank (p : Nat.Partition n) :
    sytCount (YoungDiagram.ofPartition p) ≤ Module.finrank ℂ (spechtSpace p) := by
  rw [← rank_youngWeightMat_one p,
    ← card_labelCount_one_eq_sytCount n _ (YoungDiagram.card_ofPartition p)]
  exact card_labelCount_le_rank p _

theorem finrank_spechtSpace_pos (p : Nat.Partition n) :
    0 < Module.finrank ℂ (spechtSpace p) := by
  have h := spechtChar_one_ne_zero' p
  rw [spechtChar_one_eq_finrank'] at h
  exact Nat.pos_of_ne_zero (by exact_mod_cast h)

theorem sum_finrank_mul_sum_rank (d : ℕ) :
    ∑ p : Nat.Partition n, Module.finrank ℂ (spechtSpace p) *
      ∑ w ∈ fillWeights n d, (youngWeightMat (d := d) p w).rank = d ^ n := by
  have h : ∀ p : Nat.Partition n, Matrix.trace (centralProj (d := d) p *
      tensorMat (fun _ : Fin n => diagonal fun _ : Fin d => (1 : ℂ))) =
        (Module.finrank ℂ (spechtSpace p) : ℂ) *
          ∑ w ∈ fillWeights n d, ((youngWeightMat (d := d) p w).rank : ℂ) := by
    intro p
    rw [trace_centralProj_mul_tensorMat_eq, trace_youngIdempotent_mul_diagonal,
      spechtChar_one_eq_finrank']
    simp
  have hsum : ∑ p : Nat.Partition n, Matrix.trace (centralProj (d := d) p *
      tensorMat (fun _ : Fin n => diagonal fun _ : Fin d => (1 : ℂ))) = (d ^ n : ℂ) := by
    rw [← Matrix.trace_sum, ← sum_mul, sum_centralProj, Matrix.one_mul, Matrix.diagonal_one,
      tensorMat_one, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  simp_rw [h] at hsum
  exact_mod_cast hsum

/-- **Young's rule on tensor space**: on the weight space of weight `w`, the Young idempotent has
rank equal to the Kostka number `K_{p,w}`, the number of semistandard tableaux of shape `p` and
weight `w`. -/
theorem rank_youngWeightMat_eq (d : ℕ) (p : Nat.Partition n) {w : Fin d → ℕ}
    (hw : w ∈ fillWeights n d) :
    (youngWeightMat (d := d) p w).rank =
      #{T : ssytBounded (YoungDiagram.ofPartition p) d | T.labelCount = w} := by
  set a : Nat.Partition n → ℕ := fun p => Module.finrank ℂ (spechtSpace p)
  set r : Nat.Partition n → (Fin d → ℕ) → ℕ := fun p w => (youngWeightMat (d := d) p w).rank
  set K : Nat.Partition n → (Fin d → ℕ) → ℕ :=
    fun p w => #{T : ssytBounded (YoungDiagram.ofPartition p) d | T.labelCount = w}
  have hKr : ∀ p w, K p w ≤ r p w := fun p w => card_labelCount_le_rank p w
  have hr : ∑ p, a p * ∑ w ∈ fillWeights n d, r p w = d ^ n := sum_finrank_mul_sum_rank d
  have hK : d ^ n ≤ ∑ p, a p * ∑ w ∈ fillWeights n d, K p w := by
    rw [pow_eq_sum_sytCount_mul_card d n]
    refine sum_le_sum fun p _ => ?_
    simp only [K]
    rw [sum_card_labelCount p]
    exact Nat.mul_le_mul_right _ (sytCount_le_finrank p)
  have hle : ∀ p ∈ (univ : Finset (Nat.Partition n)),
      a p * ∑ w ∈ fillWeights n d, K p w ≤ a p * ∑ w ∈ fillWeights n d, r p w :=
    fun p _ => Nat.mul_le_mul_left _ (sum_le_sum fun w _ => hKr p w)
  have heq := (sum_eq_sum_iff_of_le hle).1 (le_antisymm (sum_le_sum hle) (hr ▸ hK)) p
    (mem_univ p)
  have heq' := Nat.eq_of_mul_eq_mul_left (finrank_spechtSpace_pos p) heq
  exact ((sum_eq_sum_iff_of_le fun w _ => hKr p w).1 heq' w hw).symm

/-- The trace of the Young idempotent against a diagonal tensor power is a Schur polynomial. -/
theorem trace_youngIdempotent_mul_tensorMat_diagonal (d : ℕ) (p : Nat.Partition n)
    (β : Fin d → ℂ) :
    (tensorAction (youngIdempotent p) * tensorMat (fun _ : Fin n => diagonal β)).trace =
      schurPoly (YoungDiagram.ofPartition p) β := by
  rw [trace_youngIdempotent_mul_diagonal, schurPoly_eq_sum_fillWeights]
  exact sum_congr rfl fun w hw => by rw [rank_youngWeightMat_eq d p hw]

/-- **Frobenius character formula on tensor space**: for a Hermitian `M` with eigenvalues `α`,
`Tr(Z_p M^{⊗ n}) = f^p s_p(α)`. -/
theorem trace_centralProj_mul_tensorMat_eq_schurPoly {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (p : Nat.Partition n) :
    Matrix.trace (centralProj (d := d) p * tensorMat (fun _ : Fin n => M)) =
      spechtChar p 1 * ((schurPoly (YoungDiagram.ofPartition p) hM.eigenvalues : ℝ) : ℂ) := by
  rw [trace_centralProj_mul_tensorMat_eq, trace_tensorAction_mul_tensorMat_hermitian _ hM,
    trace_youngIdempotent_mul_tensorMat_diagonal]
  congr 1
  exact (map_schurPoly Complex.ofRealHom _ hM.eigenvalues).symm

/-- The Young idempotent version: `Tr(p_p M^{⊗ n}) = s_p(α)` for a Hermitian `M`. -/
theorem trace_youngIdempotent_mul_tensorMat_eq_schurPoly {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) (p : Nat.Partition n) :
    Matrix.trace (tensorAction (youngIdempotent p) * tensorMat (fun _ : Fin n => M)) =
      ((schurPoly (YoungDiagram.ofPartition p) hM.eigenvalues : ℝ) : ℂ) := by
  rw [trace_tensorAction_mul_tensorMat_hermitian _ hM,
    trace_youngIdempotent_mul_tensorMat_diagonal]
  exact (map_schurPoly Complex.ofRealHom _ hM.eigenvalues).symm

/-- The Schur module `p_p (ℂ^d)^{⊗ n}` has dimension `s_p(1, …, 1)`. -/
theorem trace_tensorAction_youngIdempotent (d : ℕ) (p : Nat.Partition n) :
    Matrix.trace (tensorAction (d := d) (youngIdempotent p)) =
      ((schurPoly (YoungDiagram.ofPartition p) (fun _ : Fin d => (1 : ℝ)) : ℝ) : ℂ) := by
  have h := trace_youngIdempotent_mul_tensorMat_diagonal d p (fun _ => 1)
  rw [Matrix.diagonal_one, tensorMat_one, Matrix.mul_one] at h
  rw [h]
  exact (map_schurPoly Complex.ofRealHom _ _).symm.trans (by simp)

end Frobenius

end Lieb
