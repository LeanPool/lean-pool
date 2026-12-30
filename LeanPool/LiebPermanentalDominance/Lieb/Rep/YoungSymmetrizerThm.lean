/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.SpechtChar
public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.ElementaryFS
public import Mathlib.RepresentationTheory.Irreducible

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.PID
import Mathlib.RepresentationTheory.Maschke

/-!
# The Young symmetrizer theorem and the elementary Féray–Śniady character bound

This file proves the Young symmetrizer theorem for the frozen `Lieb.youngSymmetrizer`
(`c_p = b_p * a_p`) and `Lieb.spechtChar`, and the self-contained Féray–Śniady character bound
used in Section 3.3 of `paper/paper.tex`.

## Main results

* `Lieb.YoungTab.exists_swap_of_not_decomp`: the pigeonhole swap lemma.
* `Lieb.YoungTab.eq_smul_ysym_of_invariant`, `Lieb.eq_smul_youngSymmetrizer_of_invariant`:
  uniqueness of the Young symmetrizer up to a scalar (Fulton–Harris, Lemma 4.21(3)).
* `Lieb.youngSymmetrizer_mul_mul_youngSymmetrizer`, `Lieb.youngSymmetrizer_sq`,
  `Lieb.youngIdempotent_mul_self`: `c_p x c_p ∈ ℂ c_p`, `c_p² = (n! / f^p) c_p`, and the Young
  idempotent.
* `Lieb.youngKappa_mul_spechtChar`: the trace formula `κ_p χ^p(π) = ∑_μ c_p(μ⁻¹ π⁻¹ μ)`.
* `Lieb.spechtChar_conj`, `Lieb.spechtChar_inv`: `χ^p` is a real class function.
* `Lieb.spechtRep_isIrreducible`, `Lieb.spechtRep_equiv_isEmpty`, `Lieb.spechtChar_orthonormal`:
  irreducibility, pairwise non-isomorphism, and orthonormality of the Specht representations.
* `Lieb.exists_eq_sum_spechtChar`, `Lieb.sum_spechtDim_sq`: completeness.
* `Lieb.centralIdempotent_mul_comm`, `Lieb.centralIdempotent_mul_self`,
  `Lieb.centralIdempotent_mul_of_ne`, `Lieb.sum_centralIdempotent`: central orthogonal idempotents.
* `Lieb.descFactorial_mul_spechtChar_div_eq_sum_injCompatCount`: trace formula on `S_l`.
* `Lieb.descFactorial_mul_spechtChar_div_eq_sum_compatCount`: Stanley's character formula via
  the sign-reversing involution.
* `Lieb.spechtChar_div_dim_le`: the explicit Féray–Śniady character bound.
-/

public section

namespace Lieb

open Equiv

/-! ### Tableau combinatorics for an arbitrary numbering of a Young diagram -/

namespace YoungTab

variable {α : Type*} {μ : YoungDiagram} (cell : α ≃ μ.cells)

/-- The row of the cell occupied by `a` in the numbering `cell`. -/
@[expose] def rowOf (a : α) : ℕ := (cell a).val.1

/-- The column of the cell occupied by `a` in the numbering `cell`. -/
@[expose] def colOf (a : α) : ℕ := (cell a).val.2

theorem eq_of_rowOf_colOf {a b : α} (hr : rowOf cell a = rowOf cell b)
    (hc : colOf cell a = colOf cell b) : a = b :=
  cell.injective (Subtype.ext (Prod.ext hr hc))

theorem card_filter_cell [Fintype α] (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun a => P (cell a).val).card = (μ.cells.filter P).card := by
  refine Finset.card_bij' (fun a _ => (cell a).val)
    (fun x hx => cell.symm ⟨x, (Finset.mem_filter.1 hx).1⟩) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.2 ⟨(cell a).property, (Finset.mem_filter.1 ha).2⟩
  · intro x hx
    simpa using (Finset.mem_filter.1 hx).2
  · intro a _
    simp
  · intro x _
    simp

/-- Pigeonhole step of the von Neumann lemma: if no two entries in a common column of the numbering
`cell` lie in a common row after applying `σ`, then the row of `σ a` lies inside the column of
`a`. -/
theorem rowOf_lt_colLen (σ : Perm α)
    (H : ∀ a b, colOf cell a = colOf cell b → rowOf cell (σ a) = rowOf cell (σ b) → a = b)
    (a : α) : rowOf cell (σ a) < μ.colLen (colOf cell a) := by
  let _ := Fintype.ofEquiv μ.cells cell.symm
  set K := μ.colLen (colOf cell a) with hK
  set T : Finset ℕ := Finset.univ.image (colOf cell) with hT
  let F : ℕ → Finset α := fun c => Finset.univ.filter fun j => colOf cell j = c
  have hF : ∀ c, (F c).card = μ.colLen c := by
    intro c
    rw [YoungDiagram.colLen_eq_card]
    exact card_filter_cell cell (fun x => x.2 = c)
  let N : ℕ → ℕ := fun c => ((F c).filter fun j => rowOf cell (σ j) < K).card
  let M : ℕ → ℕ := fun c => ((F c).filter fun j => rowOf cell j < K).card
  have hM : ∀ c, M c = min (μ.colLen c) K := by
    intro c
    have h1 : M c = (μ.cells.filter fun x => x.2 = c ∧ x.1 < K).card := by
      rw [← card_filter_cell cell]
      simp only [M, F, Finset.filter_filter]
      rfl
    have hset : (μ.cells.filter fun x => x.2 = c ∧ x.1 < K) =
        Finset.range (min (μ.colLen c) K) ×ˢ {c} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
      have := @YoungDiagram.mem_iff_lt_colLen μ i j
      change (i, j) ∈ μ ↔ _ at this
      constructor
      · rintro ⟨hi1, rfl, hi2⟩
        exact ⟨lt_min (this.1 hi1) hi2, rfl⟩
      · rintro ⟨hi1, rfl⟩
        exact ⟨this.2 (lt_of_lt_of_le hi1 (min_le_left _ _)), rfl,
          lt_of_lt_of_le hi1 (min_le_right _ _)⟩
    rw [h1, hset, Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one]
  have hNle : ∀ c ∈ T, N c ≤ M c := by
    intro c _
    rw [hM]
    refine le_min ((Finset.card_filter_le _ _).trans (hF c).le) ?_
    have := Finset.card_le_card_of_injOn (fun j => rowOf cell (σ j))
      (s := (F c).filter fun j => rowOf cell (σ j) < K) (t := Finset.range K) ?_ ?_
    · simpa using this
    · intro j hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, F, Finset.mem_filter, Finset.mem_univ,
        true_and] at hj
      simpa using hj.2
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, F, Finset.mem_filter, Finset.mem_univ,
        true_and] at hj₁ hj₂
      exact H _ _ (hj₁.1.trans hj₂.1.symm) h
  have hsumN : ∑ c ∈ T, N c = (Finset.univ.filter fun j => rowOf cell (σ j) < K).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := colOf cell) (t := T)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp only [N, F, Finset.filter_filter]
      congr 1
      ext j
      simp [and_comm]
    · intro j _
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hsumM : ∑ c ∈ T, M c = (Finset.univ.filter fun j => rowOf cell j < K).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := colOf cell) (t := T)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp only [M, F, Finset.filter_filter]
      congr 1
      ext j
      simp [and_comm]
    · intro j _
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hσ : (Finset.univ.filter fun j => rowOf cell (σ j) < K).card =
      (Finset.univ.filter fun j => rowOf cell j < K).card :=
    Finset.card_equiv σ (by simp)
  have hmemT : colOf cell a ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have heq := (Finset.sum_eq_sum_iff_of_le hNle).1 (by rw [hsumN, hsumM, hσ]) _ hmemT
  have hfull : ((F (colOf cell a)).filter fun j => rowOf cell (σ j) < K) = F (colOf cell a) := by
    refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
    change (F (colOf cell a)).card ≤ N (colOf cell a)
    rw [heq, hM, hF, ← hK, min_self]
  have ha : a ∈ (F (colOf cell a)).filter fun j => rowOf cell (σ j) < K := by
    rw [hfull]
    simp [F]
  exact (Finset.mem_filter.1 ha).2

/-- If no two entries in a common column of `cell` share a row after applying `σ`, then
`σ⁻¹ = q * r` with `q` a column permutation and `r` a row permutation. -/
theorem exists_decomp (σ : Perm α)
    (H : ∀ a b, colOf cell a = colOf cell b → rowOf cell (σ a) = rowOf cell (σ b) → a = b) :
    ∃ q r : Perm α, (∀ i, colOf cell (q i) = colOf cell i) ∧
      (∀ i, rowOf cell (r i) = rowOf cell i) ∧ σ⁻¹ = q * r := by
  let _ := Fintype.ofEquiv μ.cells cell.symm
  have hmem : ∀ a, (rowOf cell (σ a), colOf cell a) ∈ μ.cells := fun a =>
    YoungDiagram.mem_iff_lt_colLen.2 (rowOf_lt_colLen cell σ H a)
  let φ : α → μ.cells := fun a => ⟨_, hmem a⟩
  have hφ : Function.Injective φ := by
    intro a b h
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq] at h'
    exact H a b h'.2 h'.1
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ, Fintype.card_congr cell⟩
  let τ : Perm α := (Equiv.ofBijective φ hbij).trans cell.symm
  have hτ : ∀ a, (cell (τ a)).val = (rowOf cell (σ a), colOf cell a) := by
    intro a
    simp [τ, φ]
  refine ⟨τ⁻¹, τ * σ⁻¹, ?_, ?_, ?_⟩
  · intro i
    have := congrArg Prod.snd (hτ (τ⁻¹ i))
    simpa [colOf] using this.symm
  · intro i
    have := congrArg Prod.fst (hτ (σ⁻¹ i))
    simpa [rowOf] using this
  · rw [inv_mul_cancel_left]

/-- The pigeonhole swap lemma: if `τ` is not a product of a column permutation and a row
permutation, then two distinct entries in a common column of `cell` share a row after
applying `τ⁻¹`. -/
theorem exists_swap_of_not_decomp (τ : Perm α)
    (h : ¬ ∃ q r : Perm α, (∀ i, colOf cell (q i) = colOf cell i) ∧
      (∀ i, rowOf cell (r i) = rowOf cell i) ∧ τ = q * r) :
    ∃ a b, a ≠ b ∧ colOf cell a = colOf cell b ∧ rowOf cell (τ⁻¹ a) = rowOf cell (τ⁻¹ b) := by
  by_contra hne
  push Not at hne
  apply h
  obtain ⟨q, r, hq, hr, he⟩ := exists_decomp cell τ⁻¹ fun a b hc hrow => by
    by_contra hab
    exact hne a b hab hc hrow
  exact ⟨q, r, hq, hr, by simpa using he⟩

/-! ### Row and column stabilizers and the von Neumann lemma -/

section Algebra

variable [Fintype α] [DecidableEq α]

/-- Whether `τ` factors as a column permutation times a row permutation of the numbering. -/
@[expose] def IsDecomp (τ : Perm α) : Prop :=
  ∃ q r : Perm α, (∀ i, colOf cell (q i) = colOf cell i) ∧
    (∀ i, rowOf cell (r i) = rowOf cell i) ∧ τ = q * r

/-- The row stabilizer of the numbering `cell`. -/
@[expose] def rowStab : Finset (Perm α) :=
  Finset.univ.filter fun σ => ∀ i, rowOf cell (σ i) = rowOf cell i

/-- The column stabilizer of the numbering `cell`. -/
@[expose] def colStab : Finset (Perm α) :=
  Finset.univ.filter fun σ => ∀ i, colOf cell (σ i) = colOf cell i

theorem mem_rowStab {σ : Perm α} : σ ∈ rowStab cell ↔ ∀ i, rowOf cell (σ i) = rowOf cell i := by
  simp [rowStab]

theorem mem_colStab {σ : Perm α} : σ ∈ colStab cell ↔ ∀ i, colOf cell (σ i) = colOf cell i := by
  simp [colStab]

theorem one_mem_rowStab : (1 : Perm α) ∈ rowStab cell := by simp [mem_rowStab]

theorem one_mem_colStab : (1 : Perm α) ∈ colStab cell := by simp [mem_colStab]

theorem mul_mem_rowStab {σ τ : Perm α} (hσ : σ ∈ rowStab cell) (hτ : τ ∈ rowStab cell) :
    σ * τ ∈ rowStab cell := by
  rw [mem_rowStab] at *
  intro i
  rw [Perm.mul_apply, hσ, hτ]

theorem mul_mem_colStab {σ τ : Perm α} (hσ : σ ∈ colStab cell) (hτ : τ ∈ colStab cell) :
    σ * τ ∈ colStab cell := by
  rw [mem_colStab] at *
  intro i
  rw [Perm.mul_apply, hσ, hτ]

theorem inv_mem_rowStab {σ : Perm α} (hσ : σ ∈ rowStab cell) : σ⁻¹ ∈ rowStab cell := by
  rw [mem_rowStab] at *
  intro i
  have := hσ (σ⁻¹ i)
  rw [show σ (σ⁻¹ i) = i from (Equiv.eq_symm_apply σ).mp rfl] at this
  exact this.symm

theorem inv_mem_colStab {σ : Perm α} (hσ : σ ∈ colStab cell) : σ⁻¹ ∈ colStab cell := by
  rw [mem_colStab] at *
  intro i
  have := hσ (σ⁻¹ i)
  rw [show σ (σ⁻¹ i) = i from (Equiv.eq_symm_apply σ).mp rfl] at this
  exact this.symm

theorem swap_mem_rowStab {a b : α} (h : rowOf cell a = rowOf cell b) :
    swap a b ∈ rowStab cell := by
  rw [mem_rowStab]
  intro i
  rw [swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

theorem swap_mem_colStab {a b : α} (h : colOf cell a = colOf cell b) :
    swap a b ∈ colStab cell := by
  rw [mem_colStab]
  intro i
  rw [swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

theorem eq_one_of_mem_rowStab_colStab {σ : Perm α} (hr : σ ∈ rowStab cell)
    (hc : σ ∈ colStab cell) : σ = 1 :=
  Equiv.ext fun i => eq_of_rowOf_colOf cell ((mem_rowStab cell).1 hr i) ((mem_colStab cell).1 hc i)

open MonoidAlgebra

/-- The row symmetrizer `a = ∑_{r ∈ P} r`. -/
@[expose] noncomputable def rowSym : MonoidAlgebra ℂ (Perm α) :=
  ∑ σ ∈ rowStab cell, single σ (1 : ℂ)

/-- The column antisymmetrizer `b = ∑_{q ∈ Q} sgn(q) q`. -/
@[expose] noncomputable def colAntisym : MonoidAlgebra ℂ (Perm α) :=
  ∑ σ ∈ colStab cell, single σ ((Perm.sign σ : ℤ) : ℂ)

/-- The Young symmetrizer `c = b * a` of the numbering `cell`. -/
@[expose] noncomputable def ysym : MonoidAlgebra ℂ (Perm α) :=
  colAntisym cell * rowSym cell

theorem sign_mul_self_complex (σ : Perm α) :
    ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

theorem single_mul_colAntisym {q : Perm α} (hq : q ∈ colStab cell) :
    single q (1 : ℂ) * colAntisym cell = ((Perm.sign q : ℤ) : ℂ) • colAntisym cell := by
  rw [colAntisym, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_nbij' (q * ·) (q⁻¹ * ·) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    exact mul_mem_colStab cell hq hσ
  · intro σ hσ
    exact mul_mem_colStab cell (inv_mem_colStab cell hq) hσ
  · intro σ _
    simp
  · intro σ _
    simp
  · intro σ _
    rw [single_mul_single, one_mul, smul_single, smul_eq_mul, Perm.sign_mul, Units.val_mul,
      Int.cast_mul, ← mul_assoc, sign_mul_self_complex, one_mul]

theorem rowSym_mul_single {r : Perm α} (hr : r ∈ rowStab cell) :
    rowSym cell * single r (1 : ℂ) = rowSym cell := by
  rw [rowSym, Finset.sum_mul]
  refine Finset.sum_nbij' (· * r) (· * r⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    exact mul_mem_rowStab cell hσ hr
  · intro σ hσ
    exact mul_mem_rowStab cell hσ (inv_mem_rowStab cell hr)
  · intro σ _
    simp
  · intro σ _
    simp
  · intro σ _
    rw [single_mul_single, one_mul]

theorem single_mul_ysym {q : Perm α} (hq : q ∈ colStab cell) :
    single q (1 : ℂ) * ysym cell = ((Perm.sign q : ℤ) : ℂ) • ysym cell := by
  rw [ysym, ← mul_assoc, single_mul_colAntisym cell hq, smul_mul_assoc]

theorem ysym_mul_single {r : Perm α} (hr : r ∈ rowStab cell) :
    ysym cell * single r (1 : ℂ) = ysym cell := by
  rw [ysym, mul_assoc, rowSym_mul_single cell hr]

/-- The invariance property characterizing multiples of the Young symmetrizer. -/
@[expose] def Invariant (y : MonoidAlgebra ℂ (Perm α)) : Prop :=
  ∀ q ∈ colStab cell, ∀ r ∈ rowStab cell,
    single q (1 : ℂ) * y * single r (1 : ℂ) = ((Perm.sign q : ℤ) : ℂ) • y

theorem invariant_ysym : Invariant cell (ysym cell) := by
  intro q hq r hr
  rw [single_mul_ysym cell hq, smul_mul_assoc, ysym_mul_single cell hr]

theorem invariant_mul_mul (x : MonoidAlgebra ℂ (Perm α)) :
    Invariant cell (ysym cell * x * ysym cell) := by
  intro q hq r hr
  rw [show single q (1 : ℂ) * (ysym cell * x * ysym cell) * single r 1 =
      (single q (1 : ℂ) * ysym cell) * x * (ysym cell * single r 1) by simp only [mul_assoc],
    single_mul_ysym cell hq, ysym_mul_single cell hr, smul_mul_assoc, smul_mul_assoc]

theorem coeff_mul_of_invariant {y : MonoidAlgebra ℂ (Perm α)} (hy : Invariant cell y)
    {q r : Perm α} (hq : q ∈ colStab cell) (hr : r ∈ rowStab cell) :
    y.coeff (q * r) = ((Perm.sign q : ℤ) : ℂ) * y.coeff 1 := by
  have h := congrArg (fun z => z.coeff (q * 1 * r)) (hy q hq r hr)
  rw [coeff_mul_single_mul, coeff_single_mul_mul, mul_one, one_mul, mul_one,
    coeff_smul_apply, smul_eq_mul] at h
  rw [h, ← mul_assoc, sign_mul_self_complex, one_mul]

theorem coeff_eq_zero_of_invariant {y : MonoidAlgebra ℂ (Perm α)} (hy : Invariant cell y)
    {τ : Perm α} (hτ : ¬ IsDecomp cell τ) : y.coeff τ = 0 := by
  obtain ⟨a, b, hab, hc, hrow⟩ := exists_swap_of_not_decomp cell τ hτ
  have ht : swap a b ∈ colStab cell := swap_mem_colStab cell hc
  have hconj : τ⁻¹ * swap a b * τ = swap (τ⁻¹ a) (τ⁻¹ b) := by
    rw [swap_apply_apply, inv_inv]
  have hr : τ⁻¹ * swap a b * τ ∈ rowStab cell := by
    rw [hconj]
    exact swap_mem_rowStab cell hrow
  have h := congrArg (fun z => z.coeff (swap a b * τ * (τ⁻¹ * swap a b * τ))) (hy _ ht _ hr)
  rw [coeff_mul_single_mul, coeff_single_mul_mul, mul_one, one_mul,
    coeff_smul_apply, smul_eq_mul] at h
  have he : swap a b * τ * (τ⁻¹ * swap a b * τ) = τ := by
    simp only [mul_assoc, mul_inv_cancel_left, swap_mul_self_mul]
  rw [he, Perm.sign_swap hab] at h
  have h2 : (2 : ℂ) * y.coeff τ = 0 := by
    rw [two_mul]
    nth_rewrite 2 [h]
    simp
  simpa using h2

theorem coeff_ysym (τ : Perm α) :
    (ysym cell).coeff τ = ∑ q ∈ colStab cell, ∑ r ∈ rowStab cell,
      if q * r = τ then ((Perm.sign q : ℤ) : ℂ) else 0 := by
  rw [ysym, colAntisym, rowSym, Finset.sum_mul_sum, coeff_sum, sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_sum, sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [single_mul_single, mul_one, coeff_single, Finsupp.single_apply]
  exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl

theorem coeff_one_ysym : (ysym cell).coeff 1 = 1 := by
  rw [coeff_ysym, Finset.sum_eq_single (1 : Perm α)]
  · rw [Finset.sum_eq_single (1 : Perm α)]
    · simp
    · intro r _ hr
      simp [hr]
    · intro h
      exact (h (one_mem_rowStab cell)).elim
  · intro q hq hq1
    refine Finset.sum_eq_zero fun r hr => ?_
    have hne : q * r ≠ 1 := by
      intro h
      apply hq1
      have hqr : q = r⁻¹ := eq_inv_of_mul_eq_one_left h
      exact eq_one_of_mem_rowStab_colStab cell (hqr ▸ inv_mem_rowStab cell hr) hq
    simp [hne]
  · intro h
    exact (h (one_mem_colStab cell)).elim

/-- The scalar-multiple characterization of the Young symmetrizer from Fulton–Harris,
Lemma 4.21(3), with products reversed by permutation inversion. The invariance condition is
`q * y * r = sgn(q) y` for column permutations `q` and row permutations `r`. -/
theorem eq_smul_ysym_of_invariant {y : MonoidAlgebra ℂ (Perm α)} (hy : Invariant cell y) :
    y = y.coeff 1 • ysym cell := by
  ext τ
  rw [coeff_smul_apply, smul_eq_mul]
  by_cases hτ : IsDecomp cell τ
  · obtain ⟨q, r, hq, hr, rfl⟩ := hτ
    have hq' : q ∈ colStab cell := (mem_colStab cell).2 hq
    have hr' : r ∈ rowStab cell := (mem_rowStab cell).2 hr
    rw [coeff_mul_of_invariant cell hy hq' hr',
      coeff_mul_of_invariant cell (invariant_ysym cell) hq' hr', coeff_one_ysym]
    ring
  · rw [coeff_eq_zero_of_invariant cell hy hτ,
      coeff_eq_zero_of_invariant cell (invariant_ysym cell) hτ, mul_zero]

theorem ysym_mul_mul_ysym (x : MonoidAlgebra ℂ (Perm α)) :
    ysym cell * x * ysym cell = (ysym cell * x * ysym cell).coeff 1 • ysym cell :=
  eq_smul_ysym_of_invariant cell (invariant_mul_mul cell x)

end Algebra

end YoungTab

/-! ### The Specht module and the trace formula -/

section Specht

open MonoidAlgebra

variable {n : ℕ}

/-- The row-major numbering of the Young diagram of `p` used in the definition of
`youngSymmetrizer`. -/
@[expose] noncomputable def tabCell (p : Nat.Partition n) :
    Fin n ≃ (YoungDiagram.ofPartition p).cells :=
  let μ : YoungDiagram := YoungDiagram.ofPartition p
  let cellsLex : Finset (ℕ ×ₗ ℕ) := μ.cells.map ⟨toLex, toLex.injective⟩
  let e : Fin n ≃o cellsLex :=
    cellsLex.orderIsoOfFin ((Finset.card_map _).trans (YoungDiagram.card_ofPartition p))
  e.toEquiv.trans
    { toFun := fun x => ⟨ofLex x.val, by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 x.property
        rw [← hyx]
        exact hy⟩
      invFun := fun y => ⟨toLex y.val, Finset.mem_map_of_mem _ y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem tabCell_coe (p : Nat.Partition n) (i : Fin n) :
    ((tabCell p i : (YoungDiagram.ofPartition p).cells) : ℕ × ℕ) =
      ofLex ((((YoungDiagram.ofPartition p).cells.map ⟨toLex, toLex.injective⟩).orderIsoOfFin
        ((Finset.card_map _).trans (YoungDiagram.card_ofPartition p))) i).val := by
  simp only [tabCell, Equiv.trans_apply]
  rfl

theorem youngSymmetrizer_eq_ysym (p : Nat.Partition n) :
    youngSymmetrizer p = YoungTab.ysym (tabCell p) := by
  dsimp only [youngSymmetrizer, YoungTab.ysym, YoungTab.colAntisym, YoungTab.rowSym,
    YoungTab.colStab, YoungTab.rowStab, YoungTab.colOf, YoungTab.rowOf]
  simp only [tabCell_coe]

/-- The Specht module `V^p = ℂ[S_n] * c_p`, the left ideal generated by the Young symmetrizer. -/
noncomputable abbrev spechtSpace (p : Nat.Partition n) :
    Submodule ℂ (MonoidAlgebra ℂ (Perm (Fin n))) :=
  LinearMap.range (LinearMap.mulRight ℂ (youngSymmetrizer p))

/-- The Specht representation: left multiplication on the Specht module `spechtSpace p`. This is
the representation whose character is `spechtChar p`. -/
@[expose] noncomputable def spechtRep (p : Nat.Partition n) :
    Representation ℂ (Perm (Fin n)) (spechtSpace p) :=
  let c : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) := youngSymmetrizer p
  { toFun := fun σ =>
      { toFun := fun v =>
          ⟨MonoidAlgebra.single σ (1 : ℂ) * v.val,
            v.property.elim fun x hx =>
              ⟨MonoidAlgebra.single σ (1 : ℂ) * x,
                (mul_assoc (MonoidAlgebra.single σ (1 : ℂ)) x c).trans
                  (congrArg (MonoidAlgebra.single σ (1 : ℂ) * ·) hx)⟩⟩
        map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
        map_smul' := fun r _ => Subtype.ext (mul_smul_comm r _ _) }
    map_one' := LinearMap.ext fun v => Subtype.ext <|
      (congrArg (· * v.val) (MonoidAlgebra.one_def (R := ℂ) (M := Equiv.Perm (Fin n))).symm).trans
        (one_mul v.val)
    map_mul' := fun σ τ => LinearMap.ext fun v => Subtype.ext <|
      (congrArg (· * v.val)
        ((congrArg (MonoidAlgebra.single (σ * τ)) (one_mul (1 : ℂ)).symm).trans
          (MonoidAlgebra.single_mul_single σ τ (1 : ℂ) 1).symm)).trans
        (mul_assoc _ _ _) }

theorem spechtChar_eq_character (p : Nat.Partition n) :
    spechtChar p = (spechtRep p).character := rfl

@[simp]
theorem spechtRep_apply_coe (p : Nat.Partition n) (σ : Perm (Fin n)) (v : spechtSpace p) :
    ((spechtRep p σ v : spechtSpace p) : MonoidAlgebra ℂ (Perm (Fin n))) =
      single σ (1 : ℂ) * (v : MonoidAlgebra ℂ (Perm (Fin n))) := rfl

/-- The scalar `κ_p` with `c_p * c_p = κ_p • c_p`. -/
@[expose] noncomputable def youngKappa (p : Nat.Partition n) : ℂ :=
  (youngSymmetrizer p * youngSymmetrizer p).coeff 1

theorem youngSymmetrizer_coeff_one' (p : Nat.Partition n) :
    (youngSymmetrizer p).coeff 1 = 1 :=
  (youngSymmetrizer_eq_ysym p) ▸ YoungTab.coeff_one_ysym (tabCell p)

/-- **Young symmetrizer sandwich**: `c_p * x * c_p` is a scalar multiple of `c_p`. -/
theorem youngSymmetrizer_mul_mul_youngSymmetrizer (p : Nat.Partition n)
    (x : MonoidAlgebra ℂ (Perm (Fin n))) :
    youngSymmetrizer p * x * youngSymmetrizer p =
      (youngSymmetrizer p * x * youngSymmetrizer p).coeff 1 • youngSymmetrizer p :=
  (youngSymmetrizer_eq_ysym p) ▸ YoungTab.ysym_mul_mul_ysym (tabCell p) x

theorem youngSymmetrizer_mul_self_eq_kappa (p : Nat.Partition n) :
    youngSymmetrizer p * youngSymmetrizer p = youngKappa p • youngSymmetrizer p := by
  have h := youngSymmetrizer_mul_mul_youngSymmetrizer p 1
  rw [mul_one] at h
  exact h

/-- **von Neumann's lemma** for `c_p`: an element `y` with `q * y * r = sgn(q) y` for all column
permutations `q` and row permutations `r` of the row-major tableau is a multiple of `c_p`. -/
theorem eq_smul_youngSymmetrizer_of_invariant (p : Nat.Partition n)
    {y : MonoidAlgebra ℂ (Perm (Fin n))} (hy : YoungTab.Invariant (tabCell p) y) :
    y = y.coeff 1 • youngSymmetrizer p :=
  (youngSymmetrizer_eq_ysym p) ▸ YoungTab.eq_smul_ysym_of_invariant (tabCell p) hy

/-- Trace formula: `κ_p χ^p(π) = ∑_μ c_p(μ⁻¹ π⁻¹ μ)`. -/
theorem youngKappa_mul_spechtChar (p : Nat.Partition n) (π : Perm (Fin n)) :
    youngKappa p * spechtChar p π =
      ∑ μ : Perm (Fin n), (youngSymmetrizer p).coeff (μ⁻¹ * π⁻¹ * μ) := by
  set c := youngSymmetrizer p with hc
  let f : MonoidAlgebra ℂ (Perm (Fin n)) →ₗ[ℂ] MonoidAlgebra ℂ (Perm (Fin n)) :=
    LinearMap.mulLeft ℂ (single π (1 : ℂ)) ∘ₗ LinearMap.mulRight ℂ c
  have hf : ∀ x, f x ∈ spechtSpace p := fun x =>
    ⟨single π (1 : ℂ) * x, by simp [f, c, mul_assoc]⟩
  have hres := LinearMap.trace_restrict_eq_of_forall_mem (spechtSpace p) f hf
  have hrestr : f.restrict (fun x _ => hf x) = youngKappa p • spechtRep p π := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    obtain ⟨x, hx⟩ := v.property
    change single π (1 : ℂ) * (v.val * c) = youngKappa p • (single π (1 : ℂ) * v.val)
    rw [← hx]
    change single π (1 : ℂ) * (x * c * c) = youngKappa p • (single π (1 : ℂ) * (x * c))
    rw [mul_assoc x c c, hc, youngSymmetrizer_mul_self_eq_kappa, mul_smul_comm, mul_smul_comm]
  rw [spechtChar_eq_character, Representation.character, ← smul_eq_mul, ← map_smul, ← hrestr,
    hres, LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis (Perm (Fin n)) ℂ),
    Matrix.trace]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply]
  change (single π (1 : ℂ) * (single μ (1 : ℂ) * c)).coeff μ = _
  rw [coeff_single_mul_apply, coeff_single_mul_apply, one_mul, one_mul, mul_assoc]

theorem youngKappa_mul_spechtChar_one (p : Nat.Partition n) :
    youngKappa p * spechtChar p 1 = (n.factorial : ℂ) := by
  rw [youngKappa_mul_spechtChar]
  simp [youngSymmetrizer_coeff_one', Fintype.card_perm]

theorem spechtChar_one_ne_zero' (p : Nat.Partition n) : spechtChar p 1 ≠ 0 := by
  intro h
  have := youngKappa_mul_spechtChar_one p
  rw [h, mul_zero] at this
  exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)) this.symm

theorem youngKappa_eq (p : Nat.Partition n) :
    youngKappa p = (n.factorial : ℂ) / spechtChar p 1 :=
  eq_div_of_mul_eq (spechtChar_one_ne_zero' p) (youngKappa_mul_spechtChar_one p)

/-- **Young symmetrizer theorem**, quasi-idempotence: `c_p * c_p = (n! / f^p) • c_p`. -/
theorem youngSymmetrizer_sq (p : Nat.Partition n) :
    youngSymmetrizer p * youngSymmetrizer p =
      ((n.factorial : ℂ) / spechtChar p 1) • youngSymmetrizer p := by
  rw [youngSymmetrizer_mul_self_eq_kappa, youngKappa_eq]

/-- The Young idempotent `p_p = (f^p / n!) • c_p`. -/
@[expose] noncomputable def youngIdempotent (p : Nat.Partition n) :
    MonoidAlgebra ℂ (Perm (Fin n)) :=
  (spechtChar p 1 / (n.factorial : ℂ)) • youngSymmetrizer p

theorem youngIdempotent_mul_self (p : Nat.Partition n) :
    youngIdempotent p * youngIdempotent p = youngIdempotent p := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hf := spechtChar_one_ne_zero' p
  rw [youngIdempotent, smul_mul_smul_comm, youngSymmetrizer_sq, smul_smul]
  congr 1
  field_simp

/-- The Specht character is a class function. -/
theorem spechtChar_conj (p : Nat.Partition n) (σ τ : Perm (Fin n)) :
    spechtChar p (τ * σ * τ⁻¹) = spechtChar p σ :=
  Representation.char_conj (spechtRep p) σ τ

/-- The Specht character is invariant under inversion. -/
theorem spechtChar_inv (p : Nat.Partition n) (σ : Perm (Fin n)) :
    spechtChar p σ⁻¹ = spechtChar p σ := by
  obtain ⟨τ, hτ⟩ := isConj_iff.1 (Perm.isConj_iff_cycleType_eq.2 (Perm.cycleType_inv σ))
  conv_rhs => rw [← hτ]
  rw [spechtChar_conj]

end Specht

/-! ### Combinatorial expansion of the trace formula -/

/-- Embedding of `S_l` into `S_n` (for `l ≤ n`) via `Fin.castLE`, fixing `{l, …, n - 1}`. -/
@[expose] noncomputable def embedPerm {l n : ℕ} (h : l ≤ n) (π : Perm (Fin l)) : Perm (Fin n) :=
  π.viaFintypeEmbedding (Fin.castLEEmb h)

section Embed

variable {l n : ℕ} (h : l ≤ n)

theorem embedPerm_apply_castLE (π : Perm (Fin l)) (i : Fin l) :
    embedPerm h π (Fin.castLE h i) = Fin.castLE h (π i) :=
  Perm.viaFintypeEmbedding_apply_image π (Fin.castLEEmb h) i

theorem embedPerm_apply_of_le (π : Perm (Fin l)) {m : Fin n} (hm : l ≤ m.val) :
    embedPerm h π m = m := by
  refine Perm.viaFintypeEmbedding_apply_notMem_range π (Fin.castLEEmb h) ?_
  rintro ⟨i, rfl⟩
  exact absurd hm (not_le.2 i.isLt)

theorem castLE_mk {m : Fin n} (hm : m.val < l) : Fin.castLE h ⟨m.val, hm⟩ = m := Fin.ext rfl

theorem embedPerm_mul (σ τ : Perm (Fin l)) :
    embedPerm h (σ * τ) = embedPerm h σ * embedPerm h τ := by
  ext m
  by_cases hm : m.val < l
  · rw [← castLE_mk h hm, Perm.mul_apply, embedPerm_apply_castLE, embedPerm_apply_castLE,
      embedPerm_apply_castLE, Perm.mul_apply]
  · push Not at hm
    rw [Perm.mul_apply, embedPerm_apply_of_le h _ hm, embedPerm_apply_of_le h _ hm,
      embedPerm_apply_of_le h _ hm]

theorem embedPerm_injective : Function.Injective (embedPerm (l := l) h) := by
  intro σ τ hστ
  ext i
  have := congrArg (fun ρ : Perm (Fin n) => (ρ (Fin.castLE h i)).val) hστ
  simpa [embedPerm_apply_castLE] using this

theorem sign_embedPerm (π : Perm (Fin l)) : Perm.sign (embedPerm h π) = Perm.sign π :=
  Perm.viaFintypeEmbedding_sign π (Fin.castLEEmb h)

theorem exists_embedPerm_eq (σ : Perm (Fin n)) (hσ : ∀ m : Fin n, l ≤ m.val → σ m = m) :
    ∃ π : Perm (Fin l), embedPerm h π = σ := by
  have hlt : ∀ i : Fin l, (σ (Fin.castLE h i)).val < l := by
    intro i
    by_contra hge
    push Not at hge
    have h1 := hσ _ hge
    have h2 : σ (Fin.castLE h i) = Fin.castLE h i := σ.injective h1
    rw [h2] at hge
    exact absurd hge (not_le.2 i.isLt)
  let f : Fin l → Fin l := fun i => ⟨(σ (Fin.castLE h i)).val, hlt i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hv := congrArg Fin.val hij
    have : σ (Fin.castLE h i) = σ (Fin.castLE h j) := Fin.ext hv
    exact Fin.castLE_injective h (σ.injective this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  ext m
  by_cases hm : m.val < l
  · rw [← castLE_mk h hm, embedPerm_apply_castLE]
    rfl
  · push Not at hm
    rw [embedPerm_apply_of_le h _ hm, hσ m hm]

end Embed

namespace YoungTab

section Expansion

variable {α : Type*} [Fintype α] [DecidableEq α] {μ : YoungDiagram} (cell : α ≃ μ.cells)

open MonoidAlgebra

/-- The numbering `cell ∘ ν` is compatible with `(σ₁, σ₂)`: `σ₁` preserves columns and `σ₂`
preserves rows. -/
@[expose] def Compat (σ₁ σ₂ ν : Perm α) : Prop :=
  (∀ j, colOf cell (ν (σ₁ j)) = colOf cell (ν j)) ∧ (∀ j, rowOf cell (ν (σ₂ j)) = rowOf cell (ν j))

instance (σ₁ σ₂ : Perm α) : DecidablePred (Compat cell σ₁ σ₂) := fun ν => by
  unfold Compat
  infer_instance

theorem conj_mem_colStab_iff (ν σ : Perm α) :
    ν * σ * ν⁻¹ ∈ colStab cell ↔ ∀ j, colOf cell (ν (σ j)) = colOf cell (ν j) := by
  rw [mem_colStab]
  constructor
  · intro hc j
    simpa [Perm.mul_apply] using hc (ν j)
  · intro hc i
    simpa [Perm.mul_apply] using hc (ν⁻¹ i)

theorem conj_mem_rowStab_iff (ν σ : Perm α) :
    ν * σ * ν⁻¹ ∈ rowStab cell ↔ ∀ j, rowOf cell (ν (σ j)) = rowOf cell (ν j) := by
  rw [mem_rowStab]
  constructor
  · intro hc j
    simpa [Perm.mul_apply] using hc (ν j)
  · intro hc i
    simpa [Perm.mul_apply] using hc (ν⁻¹ i)

theorem sign_conj' (ν σ : Perm α) : Perm.sign (ν * σ * ν⁻¹) = Perm.sign σ := by
  rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, mul_right_comm, Int.units_mul_self, one_mul]

theorem coeff_ysym_conj_eq (π ν : Perm α) :
    (ysym cell).coeff (ν * π * ν⁻¹) =
      ∑ s ∈ Finset.univ.filter (fun s : Perm α × Perm α => s.1 * s.2 = π),
        if Compat cell s.1 s.2 ν then ((Perm.sign s.1 : ℤ) : ℂ) else 0 := by
  rw [← Finset.sum_filter, coeff_ysym, ← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => (ν⁻¹ * x.1 * ν, ν⁻¹ * x.2 * ν))
    (fun s => (ν * s.1 * ν⁻¹, ν * s.2 * ν⁻¹)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨⟨hq, hr⟩, hqr⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · calc ν⁻¹ * x.1 * ν * (ν⁻¹ * x.2 * ν) = ν⁻¹ * (x.1 * x.2) * ν := by group
        _ = π := by rw [hqr]; group
    · rw [← conj_mem_colStab_iff]
      simpa [mul_assoc] using hq
    · rw [← conj_mem_rowStab_iff]
      simpa [mul_assoc] using hr
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hs ⊢
    obtain ⟨hπ, hc, hr⟩ := hs
    refine ⟨⟨(conj_mem_colStab_iff cell ν s.1).2 hc, (conj_mem_rowStab_iff cell ν s.2).2 hr⟩, ?_⟩
    calc ν * s.1 * ν⁻¹ * (ν * s.2 * ν⁻¹) = ν * (s.1 * s.2) * ν⁻¹ := by group
      _ = ν * π * ν⁻¹ := by rw [hπ]
  · intro x _
    ext1 <;> simp only <;> group
  · intro s _
    ext1 <;> simp only <;> group
  · intro x _
    have hs := sign_conj' ν⁻¹ x.1
    rw [inv_inv] at hs
    simp only
    rw [hs]

theorem sum_coeff_ysym_conj (π : Perm α) :
    ∑ ν : Perm α, (ysym cell).coeff (ν * π * ν⁻¹) =
      ∑ s ∈ Finset.univ.filter (fun s : Perm α × Perm α => s.1 * s.2 = π),
        ((Perm.sign s.1 : ℤ) : ℂ) * ((Finset.univ.filter (Compat cell s.1 s.2)).card : ℂ) := by
  simp_rw [coeff_ysym_conj_eq cell π]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

end Expansion

section Reduction

variable {n l : ℕ} {μ : YoungDiagram} (cell : Fin n ≃ μ.cells) (h : l ≤ n)

/-- Compatibility of a function `g : Fin l → μ` with a pair `(σ₁, σ₂)`, as in `compatCount`. -/
@[expose] def CompatFun (g : Fin l → μ.cells) (σ₁ σ₂ : Perm (Fin l)) : Prop :=
  (∀ i, (g (σ₁ i)).val.2 = (g i).val.2) ∧ (∀ i, (g (σ₂ i)).val.1 = (g i).val.1)

instance (σ₁ σ₂ : Perm (Fin l)) : DecidablePred fun g : Fin l → μ.cells => CompatFun g σ₁ σ₂ :=
  fun g => by
    unfold CompatFun
    infer_instance

theorem compat_embed_iff (σ₁ σ₂ : Perm (Fin l)) (ν : Perm (Fin n)) :
    Compat cell (embedPerm h σ₁) (embedPerm h σ₂) ν ↔
      CompatFun (fun i => cell (ν (Fin.castLE h i))) σ₁ σ₂ := by
  constructor
  · rintro ⟨hc, hr⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hc (Fin.castLE h i)
      rwa [embedPerm_apply_castLE] at this
    · have := hr (Fin.castLE h i)
      rwa [embedPerm_apply_castLE] at this
  · rintro ⟨hc, hr⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_cases hj : j.val < l
      · rw [← castLE_mk h hj, embedPerm_apply_castLE]
        exact hc _
      · rw [embedPerm_apply_of_le h _ (not_lt.1 hj)]
    · by_cases hj : j.val < l
      · rw [← castLE_mk h hj, embedPerm_apply_castLE]
        exact hr _
      · rw [embedPerm_apply_of_le h _ (not_lt.1 hj)]

include cell in
theorem fixed_of_compat {π : Perm (Fin l)} {σ₁ σ₂ ν : Perm (Fin n)}
    (hmul : σ₁ * σ₂ = embedPerm h π) (hc : Compat cell σ₁ σ₂ ν) (m : Fin n) (hm : l ≤ m.val) :
    σ₂ m = m ∧ σ₁ m = m := by
  have h1 : σ₁ (σ₂ m) = m := by rw [← Perm.mul_apply, hmul, embedPerm_apply_of_le h π hm]
  have hcol := hc.1 (σ₂ m)
  rw [h1] at hcol
  have hrow := hc.2 m
  have h2 : σ₂ m = m := ν.injective (eq_of_rowOf_colOf cell hrow hcol.symm)
  refine ⟨h2, ?_⟩
  rw [h2] at h1
  exact h1

/-- Number of permutations of `Fin n` fixing the image of `Fin.castLE h` pointwise. -/
@[expose] noncomputable def fixCount : ℕ :=
  (Finset.univ.filter fun ν : Perm (Fin n) => ∀ i : Fin l, ν (Fin.castLE h i) = Fin.castLE h i).card

theorem card_fiber (k : Fin l → Fin n) (hk : Function.Injective k) :
    (Finset.univ.filter fun ν : Perm (Fin n) => ∀ i, ν (Fin.castLE h i) = k i).card =
      fixCount h := by
  classical
  let e : {x // x ∈ Set.range (Fin.castLE h)} ≃ {x // x ∈ Set.range k} :=
    (Equiv.ofInjective _ (Fin.castLE_injective h)).symm.trans (Equiv.ofInjective k hk)
  let ν₀ : Perm (Fin n) := e.extendSubtype
  have hν₀ : ∀ i, ν₀ (Fin.castLE h i) = k i := by
    intro i
    simp only [ν₀]
    rw [Equiv.extendSubtype_apply_of_mem e _ ⟨i, rfl⟩]
    simp only [e, Equiv.trans_apply]
    rw [Equiv.ofInjective_symm_apply (Fin.castLE_injective h) i]
    rfl
  unfold fixCount
  refine Finset.card_equiv (Equiv.mulLeft ν₀⁻¹) ?_
  intro ν
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, Perm.mul_apply]
  constructor
  · intro hν i
    rw [hν i, ← hν₀ i]
    simp
  · intro hν i
    have := congrArg ν₀ (hν i)
    simpa [hν₀] using this

theorem card_compat_embed (σ₁ σ₂ : Perm (Fin l)) :
    (Finset.univ.filter (Compat cell (embedPerm h σ₁) (embedPerm h σ₂))).card =
      fixCount h * (Finset.univ.filter fun g : Fin l → μ.cells =>
        Function.Injective g ∧ CompatFun g σ₁ σ₂).card := by
  classical
  let R : Perm (Fin n) → (Fin l → μ.cells) := fun ν i => cell (ν (Fin.castLE h i))
  have hR : ∀ ν, Function.Injective (R ν) := fun ν =>
    cell.injective.comp (ν.injective.comp (Fin.castLE_injective h))
  rw [Finset.filter_congr (fun ν _ => compat_embed_iff cell h σ₁ σ₂ ν)]
  rw [Finset.card_eq_sum_card_fiberwise (f := R)
    (t := Finset.univ.filter fun g : Fin l → μ.cells => Function.Injective g ∧ CompatFun g σ₁ σ₂)]
  · rw [Finset.sum_congr rfl (g := fun _ => fixCount h), Finset.sum_const, smul_eq_mul, mul_comm]
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [← card_fiber h (fun i => cell.symm (g i)) (cell.symm.injective.comp hg.1)]
    congr 1
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hνg⟩ i
      rw [← hνg]
      simp [R]
    · intro hν
      have hνg : R ν = g := by
        funext i
        simp [R, hν i]
      have hνg' : (fun i => cell (ν (Fin.castLE h i))) = g := hνg
      exact ⟨hνg' ▸ hg.2, hνg⟩
  · intro ν hν
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hν
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨hR ν, hν⟩

include cell in
theorem factorial_eq_fixCount_mul :
    n.factorial = fixCount h * n.descFactorial l := by
  classical
  let R : Perm (Fin n) → (Fin l → μ.cells) := fun ν i => cell (ν (Fin.castLE h i))
  have hR : ∀ ν, Function.Injective (R ν) := fun ν =>
    cell.injective.comp (ν.injective.comp (Fin.castLE_injective h))
  have hcard : (Finset.univ.filter fun g : Fin l → μ.cells => Function.Injective g).card =
      n.descFactorial l := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, ← Fintype.card_congr cell, Fintype.card_fin]
  have htot : (Finset.univ : Finset (Perm (Fin n))).card = n.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← htot, ← hcard]
  rw [Finset.card_eq_sum_card_fiberwise (f := R)
    (t := Finset.univ.filter fun g : Fin l → μ.cells => Function.Injective g)]
  · rw [Finset.sum_congr rfl (g := fun _ => fixCount h), Finset.sum_const, smul_eq_mul, mul_comm]
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [← card_fiber h (fun i => cell.symm (g i)) (cell.symm.injective.comp hg)]
    congr 1
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro hνg i
      rw [← hνg]
      simp [R]
    · intro hν
      funext i
      simp [R, hν i]
  · intro ν _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact hR ν

theorem sum_compat_embed (π : Perm (Fin l)) :
    ∑ s ∈ Finset.univ.filter (fun s : Perm (Fin n) × Perm (Fin n) => s.1 * s.2 = embedPerm h π),
        ((Perm.sign s.1 : ℤ) : ℂ) * ((Finset.univ.filter (Compat cell s.1 s.2)).card : ℂ) =
      ∑ s ∈ Finset.univ.filter (fun s : Perm (Fin l) × Perm (Fin l) => s.1 * s.2 = π),
        ((Perm.sign s.1 : ℤ) : ℂ) *
          ((Finset.univ.filter (Compat cell (embedPerm h s.1) (embedPerm h s.2))).card : ℂ) := by
  symm
  refine Finset.sum_bij_ne_zero (fun s _ _ => (embedPerm h s.1, embedPerm h s.2)) ?_ ?_ ?_ ?_
  · intro s hs _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [← embedPerm_mul, hs]
  · intro s₁ _ _ s₂ _ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (embedPerm_injective h heq.1) (embedPerm_injective h heq.2)
  · intro t ht hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hcard : (Finset.univ.filter (Compat cell t.1 t.2)).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      apply hne
      rw [hemp]
      simp
    obtain ⟨ν, hν⟩ := hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
    obtain ⟨σ₁, hσ₁⟩ := exists_embedPerm_eq h t.1 fun m hm =>
      (fixed_of_compat cell h ht hν m hm).2
    obtain ⟨σ₂, hσ₂⟩ := exists_embedPerm_eq h t.2 fun m hm =>
      (fixed_of_compat cell h ht hν m hm).1
    refine ⟨(σ₁, σ₂), ?_, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply embedPerm_injective h
      rw [embedPerm_mul, hσ₁, hσ₂, ht]
    · rw [← sign_embedPerm h σ₁, hσ₁, hσ₂]
      exact hne
    · simp [hσ₁, hσ₂]
  · intro s _ _
    simp only [sign_embedPerm]

end Reduction

end YoungTab

section StanleyFormula

/-- The number of **injective** maps `f : Fin l → μ` with `c ∘ f ∘ σ₁ = c ∘ f` and
`r ∘ f ∘ σ₂ = r ∘ f` (`Ñ^μ_{S_l}(σ₁, σ₂)` in `paper/paper.tex`). -/
@[expose] noncomputable def injCompatCount (μ : YoungDiagram) {l : ℕ}
    (σ₁ σ₂ : Perm (Fin l)) : ℕ :=
  (Finset.univ.filter fun f : Fin l → μ.cells => Function.Injective f ∧
    (∀ i, (f (σ₁ i)).val.2 = (f i).val.2) ∧ (∀ i, (f (σ₂ i)).val.1 = (f i).val.1)).card

variable {n : ℕ}

/-- **Trace formula on `S_l`** (Féray–Śniady Proposition 5). -/
theorem descFactorial_mul_spechtChar_div_eq_sum_injCompatCount (p : Nat.Partition n) {l : ℕ}
    (h : l ≤ n) (π : Perm (Fin l)) :
    (n.descFactorial l : ℂ) * (spechtChar p (embedPerm h π) / spechtChar p 1) =
      ∑ q ∈ Finset.univ.filter
          (fun q : Perm (Fin l) × Perm (Fin l) => q.1 * q.2 = π),
        ((Perm.sign q.1 : ℤ) : ℂ) * (injCompatCount (YoungDiagram.ofPartition p) q.1 q.2 : ℂ) := by
  set cell := tabCell p
  have hF := YoungTab.factorial_eq_fixCount_mul cell h
  have hFne : (YoungTab.fixCount h : ℂ) ≠ 0 := by
    intro h0
    have : (n.factorial : ℂ) = 0 := by rw [hF, Nat.cast_mul, h0, zero_mul]
    exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n) this
  have hf := spechtChar_one_ne_zero' p
  -- the trace formula with `tilde(π)⁻¹`
  have htr := youngKappa_mul_spechtChar p (embedPerm h π)⁻¹
  rw [spechtChar_inv, inv_inv, youngKappa_eq] at htr
  have hconj : ∑ μ : Perm (Fin n), (youngSymmetrizer p).coeff (μ⁻¹ * embedPerm h π * μ) =
      ∑ μ : Perm (Fin n), (youngSymmetrizer p).coeff (μ * embedPerm h π * μ⁻¹) :=
    Fintype.sum_equiv (Equiv.inv _) _ _ fun μ => by simp
  rw [hconj, youngSymmetrizer_eq_ysym, YoungTab.sum_coeff_ysym_conj,
    YoungTab.sum_compat_embed cell h] at htr
  simp_rw [YoungTab.card_compat_embed cell h] at htr
  apply mul_left_cancel₀ hFne
  have hrhs : ∀ q : Perm (Fin l) × Perm (Fin l),
      ((Perm.sign q.1 : ℤ) : ℂ) * (((YoungTab.fixCount h *
        (Finset.univ.filter fun g : Fin l → (YoungDiagram.ofPartition p).cells =>
          Function.Injective g ∧ YoungTab.CompatFun g q.1 q.2).card : ℕ) : ℂ)) =
      (YoungTab.fixCount h : ℂ) * (((Perm.sign q.1 : ℤ) : ℂ) *
        (injCompatCount (YoungDiagram.ofPartition p) q.1 q.2 : ℂ)) := by
    intro q
    rw [Nat.cast_mul]
    unfold injCompatCount YoungTab.CompatFun
    ring
  simp_rw [hrhs] at htr
  rw [← Finset.mul_sum] at htr
  rw [← htr]
  rw [show (n.factorial : ℂ) = (YoungTab.fixCount h : ℂ) * (n.descFactorial l : ℂ) by
    rw [hF, Nat.cast_mul]]
  field_simp


section Involution

variable {μ : YoungDiagram} {l : ℕ}

/-- The compatibility predicate of `compatCount`, for a pair `q = (σ₁, σ₂)`. -/
@[expose] def CompatPair (f : Fin l → μ.cells) (q : Perm (Fin l) × Perm (Fin l)) : Prop :=
  (∀ i, (f (q.1 i)).val.2 = (f i).val.2) ∧ (∀ i, (f (q.2 i)).val.1 = (f i).val.1)

instance (f : Fin l → μ.cells) : DecidablePred (CompatPair f) := fun q => by
  unfold CompatPair
  infer_instance

theorem compatPair_swap_iff (f : Fin l → μ.cells) {a b : Fin l} (hab : f a = f b)
    (q : Perm (Fin l) × Perm (Fin l)) :
    CompatPair f (q.1 * swap a b, swap a b * q.2) ↔ CompatPair f q := by
  have hft : ∀ x, f (swap a b x) = f x := by
    intro x
    rw [swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hab]
    · rw [h2, hab]
    · rfl
  unfold CompatPair
  simp only [Perm.mul_apply, hft]
  refine and_congr_left' ⟨fun H i => ?_, fun H i => ?_⟩
  · have := H (swap a b i)
    rwa [swap_apply_self, hft] at this
  · rw [H, hft]

theorem sum_sign_compatPair_eq_zero (f : Fin l → μ.cells) (hf : ¬ Function.Injective f)
    (π : Perm (Fin l)) :
    ∑ q ∈ Finset.univ.filter (fun q : Perm (Fin l) × Perm (Fin l) => q.1 * q.2 = π),
      (if CompatPair f q then ((Perm.sign q.1 : ℤ) : ℂ) else 0) = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    unfold Function.Injective at hf
    push Not at hf
    exact hf
  set t := swap a b
  let φ : Perm (Fin l) × Perm (Fin l) → Perm (Fin l) × Perm (Fin l) := fun q => (q.1 * t, t * q.2)
  have hφφ : ∀ q, φ (φ q) = q := by
    intro q
    simp only [φ, t, mul_assoc, swap_mul_self, mul_one, swap_mul_self_mul]
  set g : Perm (Fin l) × Perm (Fin l) → ℂ := fun q =>
    if CompatPair f q then ((Perm.sign q.1 : ℤ) : ℂ) else 0 with hg
  have hgφ : ∀ q, g (φ q) = -g q := by
    intro q
    simp only [hg, φ, compatPair_swap_iff f hab q, t]
    split_ifs
    · rw [Perm.sign_mul, Perm.sign_swap hne]
      simp
    · simp
  set S := Finset.univ.filter (fun q : Perm (Fin l) × Perm (Fin l) => q.1 * q.2 = π)
  have hS : ∀ q ∈ S, φ q ∈ S := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    simp only [φ, t, mul_assoc, swap_mul_self_mul]
    exact hq
  have hsum : ∑ q ∈ S, g (φ q) = ∑ q ∈ S, g q :=
    Finset.sum_nbij' φ φ hS hS (fun q _ => hφφ q) (fun q _ => hφφ q) (fun q _ => rfl)
  simp_rw [hgφ, Finset.sum_neg_distrib] at hsum
  have h2 : (2 : ℂ) * ∑ q ∈ S, g q = 0 := by linear_combination -hsum
  simpa using h2

/-- **Sign-reversing involution** (Féray–Śniady Lemma 6): non-injective maps
cancel, so `Ñ` may be replaced by `N̂ = compatCount`. -/
theorem sum_sign_injCompatCount_eq (μ : YoungDiagram) (π : Perm (Fin l)) :
    ∑ q ∈ Finset.univ.filter (fun q : Perm (Fin l) × Perm (Fin l) => q.1 * q.2 = π),
        ((Perm.sign q.1 : ℤ) : ℂ) * (injCompatCount μ q.1 q.2 : ℂ) =
      ∑ q ∈ Finset.univ.filter (fun q : Perm (Fin l) × Perm (Fin l) => q.1 * q.2 = π),
        ((Perm.sign q.1 : ℤ) : ℂ) * (compatCount μ q.1 q.2 : ℂ) := by
  set S := Finset.univ.filter (fun q : Perm (Fin l) × Perm (Fin l) => q.1 * q.2 = π)
  have hcc : ∀ q : Perm (Fin l) × Perm (Fin l), (compatCount μ q.1 q.2 : ℂ) =
      (injCompatCount μ q.1 q.2 : ℂ) +
        ((Finset.univ.filter fun f : Fin l → μ.cells =>
          ¬ Function.Injective f ∧ CompatPair f q).card : ℂ) := by
    intro q
    have h1 : compatCount μ q.1 q.2 =
        (Finset.univ.filter fun f : Fin l → μ.cells => CompatPair f q).card := by
      unfold compatCount
      rw [Fintype.card_subtype]
      rfl
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun f : Fin l → μ.cells => CompatPair f q)
      (fun f => Function.Injective f)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    rw [h1, ← h2, Nat.cast_add]
    unfold injCompatCount CompatPair
    congr 3
    · ext f
      simp only [and_comm]
    · ext f
      simp only [and_comm]
  simp_rw [hcc, mul_add, Finset.sum_add_distrib]
  rw [left_eq_add]
  have hZ : ∀ q ∈ S, ((Perm.sign q.1 : ℤ) : ℂ) *
      ((Finset.univ.filter fun f : Fin l → μ.cells =>
        ¬ Function.Injective f ∧ CompatPair f q).card : ℂ) =
      ∑ f : Fin l → μ.cells,
        if ¬ Function.Injective f then
          (if CompatPair f q then ((Perm.sign q.1 : ℤ) : ℂ) else 0) else 0 := by
    intro q _
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h1 : Function.Injective f <;> by_cases h2 : CompatPair f q <;> simp [h1, h2]
  rw [Finset.sum_congr rfl hZ, Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  by_cases hf : Function.Injective f
  · simp [hf]
  · simp only [hf, not_false_eq_true, ite_true]
    exact sum_sign_compatPair_eq_zero f hf π

end Involution

/-- **The sign-reversing involution in character form**: Stanley's formula with all
compatible maps, including noninjective ones. -/
theorem descFactorial_mul_spechtChar_div_eq_sum_compatCount {n : ℕ} (p : Nat.Partition n) {l : ℕ}
    (h : l ≤ n) (π : Perm (Fin l)) :
    (n.descFactorial l : ℂ) * (spechtChar p (embedPerm h π) / spechtChar p 1) =
      ∑ q ∈ Finset.univ.filter
          (fun q : Perm (Fin l) × Perm (Fin l) => q.1 * q.2 = π),
        ((Perm.sign q.1 : ℤ) : ℂ) * (compatCount (YoungDiagram.ofPartition p) q.1 q.2 : ℂ) := by
  rw [descFactorial_mul_spechtChar_div_eq_sum_injCompatCount, sum_sign_injCompatCount_eq]

/-- **Self-contained explicit Féray–Śniady character bound**: for
`1 ≤ l ≤ n`, `π ∈ S_l ≤ S_n`, and `max(λ₁, λ'₁, l) ≤ A ≤ n`,
`|χ^λ(π) / f^λ| ≤ 4^(l-1) e^(l(l-1)/(2A)) A^|π| n^(l-|π|) / n^{\underline l}`. -/
theorem spechtChar_div_dim_le {n : ℕ} (p : Nat.Partition n) {l : ℕ} (hl : 1 ≤ l) (h : l ≤ n)
    (π : Perm (Fin l)) {A : ℝ}
    (hmax : (max ((YoungDiagram.ofPartition p).rowLen 0)
      ((YoungDiagram.ofPartition p).colLen 0) : ℝ) ≤ A)
    (hlA : (l : ℝ) ≤ A) (hAn : A ≤ (n : ℝ)) :
    ‖spechtChar p (embedPerm h π) / spechtChar p 1‖ ≤
      (4 : ℝ) ^ (l - 1) * Real.exp ((l * (l - 1) : ℝ) / (2 * A)) * A ^ permLength π *
        (n : ℝ) ^ (l - permLength π) / (n.descFactorial l : ℝ) := by
  have hD : (0 : ℝ) < n.descFactorial l := Nat.cast_pos.2 (Nat.descFactorial_pos.2 h)
  have hcard : ((YoungDiagram.ofPartition p).card : ℝ) = n := by
    rw [YoungDiagram.card_ofPartition]
  have hbound := sum_compatCount_le (YoungDiagram.ofPartition p) hl π hmax hlA
    (by rw [hcard]; exact hAn)
  rw [hcard] at hbound
  rw [le_div_iff₀ hD]
  have hsign : ∀ σ : Perm (Fin l), ‖((Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> simp [hs]
  calc ‖spechtChar p (embedPerm h π) / spechtChar p 1‖ * (n.descFactorial l : ℝ)
        = ‖(n.descFactorial l : ℂ) * (spechtChar p (embedPerm h π) / spechtChar p 1)‖ := by
          rw [norm_mul, Complex.norm_natCast, mul_comm]
    _ = ‖∑ q ∈ Finset.univ.filter
          (fun q : Perm (Fin l) × Perm (Fin l) => q.1 * q.2 = π),
        ((Perm.sign q.1 : ℤ) : ℂ) * (compatCount (YoungDiagram.ofPartition p) q.1 q.2 : ℂ)‖ := by
          rw [descFactorial_mul_spechtChar_div_eq_sum_compatCount]
    _ ≤ ∑ q ∈ Finset.univ.filter
          (fun q : Perm (Fin l) × Perm (Fin l) => q.1 * q.2 = π),
        ‖((Perm.sign q.1 : ℤ) : ℂ) * (compatCount (YoungDiagram.ofPartition p) q.1 q.2 : ℂ)‖ :=
          norm_sum_le _ _
    _ = ∑ q ∈ Finset.univ.filter
          (fun q : Perm (Fin l) × Perm (Fin l) => q.1 * q.2 = π),
        (compatCount (YoungDiagram.ofPartition p) q.1 q.2 : ℝ) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [norm_mul, hsign, one_mul, Complex.norm_natCast]
    _ ≤ _ := hbound

end StanleyFormula

/-! ### Irreducibility of the Specht representation -/

section Irreducible

open MonoidAlgebra

variable {n : ℕ}

theorem youngSymmetrizer_mem_spechtSpace (p : Nat.Partition n) :
    youngSymmetrizer p ∈ spechtSpace p :=
  ⟨1, one_mul _⟩

theorem youngSymmetrizer_ne_zero' (p : Nat.Partition n) : youngSymmetrizer p ≠ 0 := by
  intro h0
  have := youngSymmetrizer_coeff_one' p
  rw [h0, coeff_zero] at this
  simp at this

/-- The left ideal of `ℂ[S_n]` underlying a subrepresentation of the Specht representation. -/
@[expose] noncomputable def subrepIdeal (p : Nat.Partition n)
    (W : Subrepresentation (spechtRep p)) :
    Submodule (MonoidAlgebra ℂ (Perm (Fin n))) (MonoidAlgebra ℂ (Perm (Fin n))) where
  carrier := {a | ∃ v : spechtSpace p, v ∈ W ∧ (v : MonoidAlgebra ℂ (Perm (Fin n))) = a}
  add_mem' := by
    rintro _ _ ⟨v₁, h₁, rfl⟩ ⟨v₂, h₂, rfl⟩
    exact ⟨v₁ + v₂, W.toSubmodule.add_mem h₁ h₂, rfl⟩
  zero_mem' := ⟨0, W.toSubmodule.zero_mem, rfl⟩
  smul_mem' := by
    rintro x _ ⟨v, hv, rfl⟩
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, W.toSubmodule.zero_mem, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha, hae⟩ := hx
      obtain ⟨b, hb, hbe⟩ := hy
      refine ⟨a + b, W.toSubmodule.add_mem ha hb, ?_⟩
      rw [Submodule.coe_add, hae, hbe, smul_eq_mul, smul_eq_mul, smul_eq_mul, add_mul]
    | single g r =>
      refine ⟨r • spechtRep p g v, W.toSubmodule.smul_mem r (W.apply_mem_toSubmodule g hv), ?_⟩
      rw [Submodule.coe_smul, spechtRep_apply_coe, smul_eq_mul, ← smul_mul_assoc, smul_single,
        smul_eq_mul, mul_one]

/-- **Irreducibility of the Specht representation.** -/
theorem spechtRep_isIrreducible (p : Nat.Partition n) :
    Representation.IsIrreducible (spechtRep p) := by
  set c := youngSymmetrizer p with hcdef
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro hbt
    have hmem : (⟨c, youngSymmetrizer_mem_spechtSpace p⟩ : spechtSpace p) ∈
        (⊤ : Subrepresentation (spechtRep p)) := Submodule.mem_top
    rw [← hbt] at hmem
    have h0 := (Submodule.mem_bot ℂ).1 hmem
    exact youngSymmetrizer_ne_zero' p (congrArg Subtype.val h0)
  · intro W
    by_cases hW : ∃ w ∈ W, c * (w : MonoidAlgebra ℂ (Perm (Fin n))) ≠ 0
    · right
      obtain ⟨w, hw, hcw⟩ := hW
      obtain ⟨x, hx⟩ := w.property
      have hJ : c * w.val ∈ subrepIdeal p W := (subrepIdeal p W).smul_mem c ⟨w, hw, rfl⟩
      have hcx : c * w.val = (c * x * c).coeff 1 • c := by
        rw [← hx]
        change c * (x * c) = _
        rw [← mul_assoc]
        exact youngSymmetrizer_mul_mul_youngSymmetrizer p x
      set κ := (c * x * c).coeff 1
      have hκ : κ ≠ 0 := by
        intro h0
        apply hcw
        rw [hcx, h0, zero_smul]
      have hcJ : c ∈ subrepIdeal p W := by
        have := (subrepIdeal p W).smul_mem (single 1 κ⁻¹) hJ
        convert this using 1
        rw [smul_eq_mul, hcx, mul_smul_comm]
        ext g
        simp [coeff_single_mul_apply, hκ]
      refine eq_top_iff.2 fun v _ => ?_
      obtain ⟨y, hy⟩ := v.property
      obtain ⟨v', hv', hv'e⟩ := (subrepIdeal p W).smul_mem y hcJ
      have : v' = v := Subtype.ext (by rw [hv'e, ← hy]; rfl)
      rw [← this]
      exact hv'
    · left
      push Not at hW
      have : NeZero ((Nat.card (Perm (Fin n)) : ℂ)) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
      obtain ⟨q, hq⟩ := MonoidAlgebra.Submodule.exists_isCompl (subrepIdeal p W)
      have h1 : (1 : MonoidAlgebra ℂ (Perm (Fin n))) ∈ subrepIdeal p W ⊔ q := by
        rw [hq.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.1 h1
      refine eq_bot_iff.2 fun w hw => ?_
      obtain ⟨x, hx⟩ := w.property
      obtain ⟨v', hv', hv'e⟩ := he
      have hwe : w.val * e = 0 := by
        rw [← hx, ← hv'e]
        change x * c * v'.val = 0
        rw [mul_assoc, hW v' hv', mul_zero]
      have hw1 : w.val = w.val * f := by
        conv_lhs => rw [← mul_one w.val, ← hef, mul_add, hwe, zero_add]
      have hwq : w.val ∈ q := by
        rw [hw1]
        exact q.smul_mem w.val hf
      have hwJ : w.val ∈ subrepIdeal p W := ⟨w, hw, rfl⟩
      have hbot : w.val ∈ (⊥ : Submodule (MonoidAlgebra ℂ (Perm (Fin n)))
          (MonoidAlgebra ℂ (Perm (Fin n)))) := by
        rw [← hq.inf_eq_bot]
        exact Submodule.mem_inf.2 ⟨hwJ, hwq⟩
      have hw0 : w = 0 := Subtype.ext ((Submodule.mem_bot _).1 hbot)
      rw [hw0]
      exact Submodule.zero_mem _

end Irreducible


/-! ### Dominance and pairwise non-isomorphism -/

namespace YoungTab

section Dominance

/-- Number of cells of `D` lying in rows `< K`. -/
@[expose] def rowsBelow (D : YoungDiagram) (K : ℕ) : ℕ :=
  (D.cells.filter fun x => x.1 < K).card

theorem card_cells_col_lt (E : YoungDiagram) (c K : ℕ) :
    (E.cells.filter fun x => x.2 = c ∧ x.1 < K).card = min (E.colLen c) K := by
  have hset : (E.cells.filter fun x => x.2 = c ∧ x.1 < K) =
      Finset.range (min (E.colLen c) K) ×ˢ {c} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
    have := @YoungDiagram.mem_iff_lt_colLen E i j
    change (i, j) ∈ E ↔ _ at this
    constructor
    · rintro ⟨hi1, rfl, hi2⟩
      exact ⟨lt_min (this.1 hi1) hi2, rfl⟩
    · rintro ⟨hi1, rfl⟩
      exact ⟨this.2 (lt_of_lt_of_le hi1 (min_le_left _ _)), rfl,
        lt_of_lt_of_le hi1 (min_le_right _ _)⟩
  rw [hset, Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one]

variable {α : Type*} [Fintype α] {D E : YoungDiagram} (cellD : α ≃ D.cells) (cellE : α ≃ E.cells)

omit [Fintype α] in
/-- Pigeonhole dominance: if no two entries in a common column of `cellE` share a row of `cellD`
after applying `σ`, then the shape of `cellD` is dominated by the shape of `cellE`. -/
theorem rowsBelow_le (σ : Perm α)
    (H : ∀ a b, colOf cellE a = colOf cellE b → rowOf cellD (σ a) = rowOf cellD (σ b) → a = b)
    (K : ℕ) : rowsBelow D K ≤ rowsBelow E K := by
  let _ := Fintype.ofEquiv E.cells cellE.symm
  set T : Finset ℕ := Finset.univ.image (colOf cellE)
  have h1 : rowsBelow D K = (Finset.univ.filter fun a => rowOf cellD (σ a) < K).card := by
    rw [rowsBelow, ← card_filter_cell cellD (fun x => x.1 < K)]
    exact (Finset.card_equiv σ (fun a => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl)).symm
  have h2 : (Finset.univ.filter fun a => rowOf cellD (σ a) < K).card = ∑ c ∈ T,
      (Finset.univ.filter fun a => colOf cellE a = c ∧ rowOf cellD (σ a) < K).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := colOf cellE) (t := T)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.filter_filter]
      congr 1
      ext j
      simp [and_comm]
    · intro j _
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have h3 : rowsBelow E K = ∑ c ∈ T, (E.cells.filter fun x => x.2 = c ∧ x.1 < K).card := by
    rw [rowsBelow, Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := T)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.filter_filter]
      congr 1
      ext x
      simp [and_comm]
    · intro x hx
      have hx' : x ∈ E.cells := (Finset.mem_filter.1 hx).1
      refine Finset.mem_image.2 ⟨cellE.symm ⟨x, hx'⟩, Finset.mem_univ _, ?_⟩
      simp [colOf]
  rw [h1, h2, h3]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [card_cells_col_lt]
  refine le_min ?_ ?_
  · calc _ ≤ (Finset.univ.filter fun a => colOf cellE a = c).card :=
          Finset.card_le_card fun a ha => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ha.1
      _ = E.colLen c := by
          rw [YoungDiagram.colLen_eq_card]
          exact card_filter_cell cellE (fun x => x.2 = c)
  · have := Finset.card_le_card_of_injOn (fun a => rowOf cellD (σ a))
      (s := Finset.univ.filter fun a => colOf cellE a = c ∧ rowOf cellD (σ a) < K)
      (t := Finset.range K) ?_ ?_
    · simpa using this
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simpa using ha.2
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact H a b (ha.1.trans hb.1.symm) hab

omit [Fintype α] in
theorem eq_of_rowsBelow_eq {D E : YoungDiagram} (h : ∀ K, rowsBelow D K = rowsBelow E K) :
    D = E := by
  have hrow : ∀ (F : YoungDiagram) (i : ℕ), F.rowLen i + rowsBelow F i = rowsBelow F (i + 1) := by
    intro F i
    rw [YoungDiagram.rowLen_eq_card, rowsBelow, rowsBelow, ← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, YoungDiagram.mem_row_iff, Finset.mem_filter,
        YoungDiagram.mem_cells]
      constructor
      · rintro (⟨hx, hx1⟩ | ⟨hx, hx1⟩)
        · exact ⟨hx, by omega⟩
        · exact ⟨hx, by omega⟩
      · rintro ⟨hx, hx1⟩
        by_cases hxi : x.1 = i
        · exact Or.inl ⟨hx, hxi⟩
        · exact Or.inr ⟨hx, by omega⟩
    · refine Finset.disjoint_left.2 fun x h1 h2 => ?_
      simp only [YoungDiagram.mem_row_iff, Finset.mem_filter] at h1 h2
      omega
  have hlen : ∀ i, D.rowLen i = E.rowLen i := by
    intro i
    have h1 := hrow D i
    have h2 := hrow E i
    rw [h, h] at h1
    omega
  refine SetLike.ext fun x => ?_
  obtain ⟨i, j⟩ := x
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hlen]

variable [DecidableEq α]

open MonoidAlgebra

theorem rowSym_mul_single_mul_colAntisym_eq_zero {K : ℕ} (hK : rowsBelow E K < rowsBelow D K)
    (g : Perm α) : rowSym cellD * single g (1 : ℂ) * colAntisym cellE = 0 := by
  have hH : ¬ ∀ a b, colOf cellE a = colOf cellE b → rowOf cellD (g a) = rowOf cellD (g b) →
      a = b := fun H => absurd (rowsBelow_le cellD cellE g H K) (not_le.2 hK)
  push Not at hH
  obtain ⟨a, b, hc, hr, hab⟩ := hH
  have ht : swap (g a) (g b) ∈ rowStab cellD := swap_mem_rowStab cellD hr
  have hs : swap a b ∈ colStab cellE := swap_mem_colStab cellE hc
  have hcomm : swap (g a) (g b) * g = g * swap a b := by
    rw [swap_apply_apply, inv_mul_cancel_right]
  set X := rowSym cellD * single g (1 : ℂ) * colAntisym cellE with hXdef
  have e1 : X = rowSym cellD * (single (swap (g a) (g b)) (1 : ℂ) * single g 1) *
      colAntisym cellE := by
    rw [← mul_assoc (rowSym cellD), rowSym_mul_single cellD ht]
  have e2 : single (swap (g a) (g b)) (1 : ℂ) * single g 1 = single g 1 * single (swap a b) 1 := by
    rw [single_mul_single, single_mul_single, hcomm]
  have e3 : X = rowSym cellD * single g 1 * (single (swap a b) (1 : ℂ) * colAntisym cellE) := by
    rw [e1, e2]
    simp only [mul_assoc]
  rw [single_mul_colAntisym cellE hs, Perm.sign_swap hab, mul_smul_comm, ← hXdef] at e3
  have h2 : (2 : ℂ) • X = 0 := by
    rw [two_smul]
    nth_rewrite 2 [e3]
    simp
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem ysym_mul_mul_ysym_eq_zero {K : ℕ} (hK : rowsBelow E K < rowsBelow D K)
    (x : MonoidAlgebra ℂ (Perm α)) : ysym cellD * x * ysym cellE = 0 := by
  have hx : rowSym cellD * x * colAntisym cellE = 0 := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add, add_mul, hx, hy, add_zero]
    | single g r =>
      rw [show single g r = r • single g (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one],
        mul_smul_comm, smul_mul_assoc, rowSym_mul_single_mul_colAntisym_eq_zero cellD cellE hK,
        smul_zero]
  calc ysym cellD * x * ysym cellE =
        colAntisym cellD * (rowSym cellD * x * colAntisym cellE) * rowSym cellE := by
          simp only [ysym, mul_assoc]
    _ = 0 := by rw [hx, mul_zero, zero_mul]

end Dominance

end YoungTab

section NonIso

open MonoidAlgebra

variable {n : ℕ}

theorem mul_mem_spechtSpace (p : Nat.Partition n) (a : MonoidAlgebra ℂ (Perm (Fin n)))
    {v : MonoidAlgebra ℂ (Perm (Fin n))} (hv : v ∈ spechtSpace p) : a * v ∈ spechtSpace p := by
  obtain ⟨x, rfl⟩ := hv
  exact ⟨a * x, by simp [mul_assoc]⟩

/-- Intertwining maps between Specht representations are `ℂ[S_n]`-linear. -/
theorem intertwining_mul {p q : Nat.Partition n}
    (φ : Representation.IntertwiningMap (spechtRep p) (spechtRep q))
    (a : MonoidAlgebra ℂ (Perm (Fin n))) (v : spechtSpace p) :
    ((φ ⟨a * v.val, mul_mem_spechtSpace p a v.property⟩ : spechtSpace q) :
      MonoidAlgebra ℂ (Perm (Fin n))) = a * (φ v).val := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    have : (⟨0 * v.val, mul_mem_spechtSpace p 0 v.property⟩ : spechtSpace p) = 0 :=
      Subtype.ext (zero_mul _)
    rw [this, map_zero, zero_mul]
    rfl
  | add x y hx hy =>
    have : (⟨(x + y) * v.val, mul_mem_spechtSpace p (x + y) v.property⟩ : spechtSpace p) =
        ⟨x * v.val, mul_mem_spechtSpace p x v.property⟩ + ⟨y * v.val,
            mul_mem_spechtSpace p y v.property⟩ :=
      Subtype.ext (add_mul _ _ _)
    rw [this, map_add, Submodule.coe_add, hx, hy, add_mul]
  | single g r =>
    have : (⟨single g r * v.val, mul_mem_spechtSpace p (single g r) v.property⟩ : spechtSpace p) =
        r • spechtRep p g v := Subtype.ext (by
      rw [Submodule.coe_smul, spechtRep_apply_coe, ← smul_mul_assoc, smul_single, smul_eq_mul,
        mul_one])
    rw [this, map_smul, φ.isIntertwining, Submodule.coe_smul, spechtRep_apply_coe,
      ← smul_mul_assoc, smul_single, smul_eq_mul, mul_one]

theorem youngKappa_ne_zero (p : Nat.Partition n) : youngKappa p ≠ 0 := by
  rw [youngKappa_eq]
  exact div_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)) (spechtChar_one_ne_zero' p)

theorem intertwining_eq_zero_of_rowsBelow_lt {p q : Nat.Partition n} {K : ℕ}
    (hK : YoungTab.rowsBelow (YoungDiagram.ofPartition q) K <
      YoungTab.rowsBelow (YoungDiagram.ofPartition p) K)
    (φ : Representation.IntertwiningMap (spechtRep p) (spechtRep q)) (v : spechtSpace p) :
    φ v = 0 := by
  set c := youngSymmetrizer p with hc
  have hzero : ∀ x, c * x * youngSymmetrizer q = 0 := by
    intro x
    rw [hc, youngSymmetrizer_eq_ysym p, youngSymmetrizer_eq_ysym q]
    exact YoungTab.ysym_mul_mul_ysym_eq_zero (tabCell p) (tabCell q) hK x
  set v₀ : spechtSpace p := ⟨c, youngSymmetrizer_mem_spechtSpace p⟩
  have hv₀ : φ v₀ = 0 := by
    have h1 : v₀ = (youngKappa p)⁻¹ •
        (⟨c * v₀.val, mul_mem_spechtSpace p c v₀.property⟩ : spechtSpace p) := by
      apply Subtype.ext
      change c = (youngKappa p)⁻¹ • (c * c)
      rw [hc, youngSymmetrizer_mul_self_eq_kappa, smul_smul, inv_mul_cancel₀ (youngKappa_ne_zero p),
        one_smul]
    rw [h1, map_smul]
    obtain ⟨y, hy⟩ := (φ v₀).property
    have h2 : (φ ⟨c * v₀.val, mul_mem_spechtSpace p c v₀.property⟩ : spechtSpace q) = 0 := by
      apply Subtype.ext
      rw [intertwining_mul, ← hy]
      change c * (y * youngSymmetrizer q) = 0
      rw [← mul_assoc]
      exact hzero y
    rw [h2, smul_zero]
  obtain ⟨y, hy⟩ := v.property
  have hv : v = ⟨y * v₀.val, mul_mem_spechtSpace p y v₀.property⟩ := Subtype.ext hy.symm
  rw [hv]
  apply Subtype.ext
  rw [intertwining_mul, hv₀]
  simp

/-- **Pairwise non-isomorphism** of Specht representations. -/
theorem spechtRep_equiv_isEmpty {p q : Nat.Partition n} (hpq : p ≠ q) :
    IsEmpty (Representation.Equiv (spechtRep p) (spechtRep q)) := by
  refine ⟨fun e => ?_⟩
  have hv₀ : ∀ r : Nat.Partition n,
      (⟨youngSymmetrizer r, youngSymmetrizer_mem_spechtSpace r⟩ : spechtSpace r) ≠ 0 :=
    fun r h => youngSymmetrizer_ne_zero' r (congrArg Subtype.val h)
  by_cases h1 : ∃ K, YoungTab.rowsBelow (YoungDiagram.ofPartition q) K <
      YoungTab.rowsBelow (YoungDiagram.ofPartition p) K
  · obtain ⟨K, hK⟩ := h1
    have := intertwining_eq_zero_of_rowsBelow_lt hK e.toIntertwiningMap
      ⟨youngSymmetrizer p, youngSymmetrizer_mem_spechtSpace p⟩
    rw [Representation.Equiv.coe_toIntertwiningMap] at this
    exact hv₀ p ((map_eq_zero_iff e (EquivLike.injective e)).1 this)
  by_cases h2 : ∃ K, YoungTab.rowsBelow (YoungDiagram.ofPartition p) K <
      YoungTab.rowsBelow (YoungDiagram.ofPartition q) K
  · obtain ⟨K, hK⟩ := h2
    have := intertwining_eq_zero_of_rowsBelow_lt hK e.symm.toIntertwiningMap
      ⟨youngSymmetrizer q, youngSymmetrizer_mem_spechtSpace q⟩
    rw [Representation.Equiv.coe_toIntertwiningMap] at this
    exact hv₀ q ((map_eq_zero_iff e.symm (EquivLike.injective e.symm)).1 this)
  push Not at h1 h2
  apply hpq
  have hμ : YoungDiagram.ofPartition p = YoungDiagram.ofPartition q :=
    YoungTab.eq_of_rowsBelow_eq fun K => le_antisymm (h1 K) (h2 K)
  have := congrArg YoungDiagram.equivPartition
    (Subtype.ext hμ : (⟨_, YoungDiagram.card_ofPartition p⟩ : {μ : YoungDiagram // μ.card = n}) =
      ⟨_, YoungDiagram.card_ofPartition q⟩)
  simpa [YoungDiagram.equivPartition] using this

/-- **Orthonormality of Specht characters.** -/
theorem spechtChar_orthonormal (p q : Nat.Partition n) :
    (n.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin n), spechtChar p σ * spechtChar q σ⁻¹ =
      if p = q then 1 else 0 := by
  have hcard : (Nat.card (Perm (Fin n)) : ℂ) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have : Invertible (Nat.card (Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (by rw [hcard]; exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
  have := spechtRep_isIrreducible p
  have := spechtRep_isIrreducible q
  have h := Representation.char_orthonormal (spechtRep p) (spechtRep q)
  rw [hcard] at h
  rw [spechtChar_eq_character, spechtChar_eq_character, h]
  by_cases hpq : p = q
  · subst hpq
    have : Nonempty (Representation.Equiv (spechtRep p) (spechtRep p)) :=
      ⟨Representation.Equiv.refl _⟩
    simp [this]
  · have := spechtRep_equiv_isEmpty (Ne.symm hpq)
    simp [hpq, not_nonempty_iff.2 this]

end NonIso


/-! ### Completeness: Specht characters span the class functions -/

section Completeness

open MonoidAlgebra

variable {n : ℕ}

theorem sum_spechtChar_mul_spechtChar_inv (p q : Nat.Partition n) :
    ∑ σ : Perm (Fin n), spechtChar p σ * spechtChar q σ⁻¹ =
      if p = q then (n.factorial : ℂ) else 0 := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have h := spechtChar_orthonormal p q
  calc ∑ σ : Perm (Fin n), spechtChar p σ * spechtChar q σ⁻¹ =
        (n.factorial : ℂ) * ((n.factorial : ℂ)⁻¹ *
          ∑ σ : Perm (Fin n), spechtChar p σ * spechtChar q σ⁻¹) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    _ = _ := by
          rw [h]
          split_ifs <;> simp

theorem spechtChar_one_eq_finrank' (p : Nat.Partition n) :
    spechtChar p 1 = (Module.finrank ℂ (spechtSpace p) : ℂ) := by
  rw [spechtChar_eq_character, Representation.char_one]

/-- A representative of a conjugacy class. -/
noncomputable def conjRep (C : ConjClasses (Perm (Fin n))) : Perm (Fin n) :=
  Classical.choose (ConjClasses.exists_rep C)

theorem isConj_conjRep_mk (σ : Perm (Fin n)) : IsConj (conjRep (ConjClasses.mk σ)) σ :=
  ConjClasses.mk_eq_mk_iff_isConj.1 (Classical.choose_spec (ConjClasses.exists_rep _))

theorem classFun_conjRep_mk {f : Perm (Fin n) → ℂ}
    (hf : ∀ σ τ : Perm (Fin n), f (τ * σ * τ⁻¹) = f σ) (σ : Perm (Fin n)) :
    f (conjRep (ConjClasses.mk σ)) = f σ := by
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_conjRep_mk σ)
  calc f (conjRep (ConjClasses.mk σ)) = f (c * conjRep (ConjClasses.mk σ) * c⁻¹) := (hf _ _).symm
    _ = f σ := by rw [hc]

/-- Every class function on `S_n` is a linear combination of Specht characters. -/
theorem exists_eq_sum_spechtChar (f : Perm (Fin n) → ℂ)
    (hf : ∀ σ τ : Perm (Fin n), f (τ * σ * τ⁻¹) = f σ) :
    ∃ a : Nat.Partition n → ℂ, ∀ σ, f σ = ∑ p, a p * spechtChar p σ := by
  classical
  have : Fintype (ConjClasses (Perm (Fin n))) :=
    Fintype.ofSurjective ConjClasses.mk ConjClasses.mk_surjective
  let lift : (Perm (Fin n) → ℂ) → (ConjClasses (Perm (Fin n)) → ℂ) := fun g C => g (conjRep C)
  let χ : Nat.Partition n → (ConjClasses (Perm (Fin n)) → ℂ) := fun p => lift (spechtChar p)
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hli : LinearIndependent ℂ χ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha q
    have hpt : ∀ σ, ∑ p, a p * spechtChar p σ = 0 := by
      intro σ
      have := congrFun ha (ConjClasses.mk σ)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, χ, lift, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [classFun_conjRep_mk (spechtChar_conj p) σ]
    have hsum : ∑ σ : Perm (Fin n), (∑ p, a p * spechtChar p σ) * spechtChar q σ⁻¹ =
        (n.factorial : ℂ) * a q := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_spechtChar_mul_spechtChar_inv]
      simp [mul_comm]
    simp_rw [hpt, zero_mul, Finset.sum_const_zero] at hsum
    exact (mul_eq_zero.1 hsum.symm).resolve_left hn
  have hcard : Fintype.card (ConjClasses (Perm (Fin n))) ≤ Fintype.card (Nat.Partition n) := by
    have hinj : Function.Injective fun C : ConjClasses (Perm (Fin n)) => (conjRep C).partition := by
      intro C D hCD
      obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
      obtain ⟨τ, rfl⟩ := ConjClasses.exists_rep D
      have h1 := Perm.partition_eq_of_isConj.2 hCD
      rw [ConjClasses.mk_eq_mk_iff_isConj]
      exact ((isConj_conjRep_mk σ).symm.trans h1).trans (isConj_conjRep_mk τ)
    have := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_fin] using this
  have hcard' : Fintype.card (Nat.Partition n) =
      Module.finrank ℂ (ConjClasses (Perm (Fin n)) → ℂ) := by
    refine le_antisymm (hli.fintype_card_le_finrank) ?_
    rw [Module.finrank_fintype_fun_eq_card]
    exact hcard
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard'
  have hmem : lift f ∈ Submodule.span ℂ (Set.range χ) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨a, fun σ => ?_⟩
  have := congrFun ha (ConjClasses.mk σ)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, χ, lift] at this
  rw [classFun_conjRep_mk hf σ] at this
  rw [← this]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [classFun_conjRep_mk (spechtChar_conj p) σ]

/-- The regular character decomposes as `∑_p f^p χ^p`. -/
theorem regular_eq_sum_spechtChar (σ : Perm (Fin n)) :
    (if σ = 1 then (n.factorial : ℂ) else 0) = ∑ p, spechtChar p 1 * spechtChar p σ := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  obtain ⟨a, ha⟩ := exists_eq_sum_spechtChar (fun σ : Perm (Fin n) =>
    if σ = 1 then (n.factorial : ℂ) else 0) (fun σ τ => by
      by_cases hσ : σ = 1
      · simp [hσ]
      · have : τ * σ * τ⁻¹ ≠ 1 := by
          intro h
          apply hσ
          have := congrArg (fun x => τ⁻¹ * x * τ) h
          simpa [mul_assoc] using this
        simp [hσ, this])
  have hcoef : ∀ q, a q = spechtChar q 1 := by
    intro q
    have h1 : ∑ σ : Perm (Fin n), (if σ = 1 then (n.factorial : ℂ) else 0) * spechtChar q σ⁻¹ =
        (n.factorial : ℂ) * spechtChar q 1 := by
      rw [Finset.sum_eq_single (1 : Perm (Fin n))]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    have h2 : ∑ σ : Perm (Fin n), (if σ = 1 then (n.factorial : ℂ) else 0) * spechtChar q σ⁻¹ =
        (n.factorial : ℂ) * a q := by
      simp_rw [ha, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_spechtChar_mul_spechtChar_inv]
      simp [mul_comm]
    rw [h1] at h2
    exact (mul_left_cancel₀ hn h2).symm
  rw [ha σ]
  simp_rw [hcoef]

theorem sum_spechtChar_one_sq :
    ∑ p : Nat.Partition n, spechtChar p 1 ^ 2 = (n.factorial : ℂ) := by
  have := regular_eq_sum_spechtChar (n := n) 1
  simp only [↓reduceIte] at this
  rw [this]
  simp [sq]

/-- **Completeness**: `∑_p (dim V^p)^2 = n!`. -/
theorem sum_spechtDim_sq :
    ∑ p : Nat.Partition n, (Module.finrank ℂ (spechtSpace p)) ^ 2 = n.factorial := by
  have h := sum_spechtChar_one_sq (n := n)
  simp_rw [spechtChar_one_eq_finrank'] at h
  exact_mod_cast h

end Completeness


/-! ### Central orthogonal idempotents -/

section CentralIdempotents

open MonoidAlgebra

variable {n : ℕ}

/-- Left multiplication by `y ∈ ℂ[S_n]` on the Specht module. -/
@[expose] noncomputable def spechtAct (p : Nat.Partition n) (y : MonoidAlgebra ℂ (Perm (Fin n))) :
    spechtSpace p →ₗ[ℂ] spechtSpace p :=
  (LinearMap.mulLeft ℂ y).restrict fun _ hv => mul_mem_spechtSpace p y hv

@[simp]
theorem spechtAct_apply_coe (p : Nat.Partition n) (y : MonoidAlgebra ℂ (Perm (Fin n)))
    (v : spechtSpace p) :
    ((spechtAct p y v : spechtSpace p) : MonoidAlgebra ℂ (Perm (Fin n))) = y * v := rfl

theorem trace_spechtAct (p : Nat.Partition n) (y : MonoidAlgebra ℂ (Perm (Fin n))) :
    LinearMap.trace ℂ (spechtSpace p) (spechtAct p y) =
      ∑ g : Perm (Fin n), y.coeff g * spechtChar p g := by
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    have : spechtAct p 0 = 0 := LinearMap.ext fun v => Subtype.ext (zero_mul _)
    simp [this]
  | add x y hx hy =>
    have : spechtAct p (x + y) = spechtAct p x + spechtAct p y :=
      LinearMap.ext fun v => Subtype.ext (add_mul _ _ _)
    rw [this, map_add, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [coeff_add, add_apply, add_mul]
  | single g r =>
    have : spechtAct p (single g r) = r • spechtRep p g := LinearMap.ext fun v => Subtype.ext (by
      rw [spechtAct_apply_coe, LinearMap.smul_apply, Submodule.coe_smul, spechtRep_apply_coe,
        ← smul_mul_assoc, smul_single, smul_eq_mul, mul_one])
    rw [this, map_smul, smul_eq_mul, Finset.sum_eq_single g]
    · rw [coeff_single, Finsupp.single_eq_same, spechtChar_eq_character, Representation.character]
    · intro h _ hh
      rw [coeff_single, Finsupp.single_eq_of_ne hh, zero_mul]
    · simp

/-- **Faithfulness**: an element of `ℂ[S_n]` annihilating every Specht module is zero. -/
theorem eq_zero_of_mul_spechtSpace_eq_zero (z : MonoidAlgebra ℂ (Perm (Fin n)))
    (hz : ∀ p : Nat.Partition n, ∀ v ∈ spechtSpace p, z * v = 0) : z = 0 := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  ext g
  rw [coeff_zero, zero_apply]
  set y := z * single g⁻¹ (1 : ℂ)
  have hy1 : y.coeff 1 = z.coeff g := by
    simp [y, coeff_mul_single_apply]
  have htr : ∀ p, ∑ h : Perm (Fin n), y.coeff h * spechtChar p h = 0 := by
    intro p
    rw [← trace_spechtAct]
    have : spechtAct p y = 0 := LinearMap.ext fun v => Subtype.ext (by
      rw [spechtAct_apply_coe, mul_assoc]
      exact hz p _ (mul_mem_spechtSpace p _ v.property))
    rw [this, map_zero]
  have hsum : ∑ h : Perm (Fin n), y.coeff h * (if h = 1 then (n.factorial : ℂ) else 0) = 0 := by
    simp_rw [regular_eq_sum_spechtChar, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp_rw [mul_left_comm _ (spechtChar p 1), ← Finset.mul_sum, htr p, mul_zero]
  rw [Finset.sum_eq_single (1 : Perm (Fin n))] at hsum
  · simp only [↓reduceIte] at hsum
    rw [← hy1]
    exact (mul_eq_zero.1 hsum).resolve_right hn
  · intro b _ hb
    simp [hb]
  · simp

/-- The central idempotent `e_p = (f^p / n!) ∑_σ χ^p(σ) σ`. -/
@[expose] noncomputable def centralIdempotent (p : Nat.Partition n) :
    MonoidAlgebra ℂ (Perm (Fin n)) :=
  (spechtChar p 1 / (n.factorial : ℂ)) • ∑ σ : Perm (Fin n), spechtChar p σ • single σ (1 : ℂ)

theorem coeff_centralIdempotent (p : Nat.Partition n) (g : Perm (Fin n)) :
    (centralIdempotent p).coeff g = spechtChar p 1 / (n.factorial : ℂ) * spechtChar p g := by
  rw [centralIdempotent, coeff_smul_apply, smul_eq_mul, coeff_sum,
    sum_apply, Finset.sum_eq_single g]
  · rw [coeff_smul_apply, coeff_single, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro h _ hh
    rw [coeff_smul_apply, coeff_single, Finsupp.single_eq_of_ne (Ne.symm hh),
      smul_zero]
  · simp

/-- `e_p` is central in `ℂ[S_n]`. -/
theorem centralIdempotent_mul_comm (p : Nat.Partition n) (x : MonoidAlgebra ℂ (Perm (Fin n))) :
    x * centralIdempotent p = centralIdempotent p * x := by
  have hsingle : ∀ g : Perm (Fin n),
      single g (1 : ℂ) * centralIdempotent p = centralIdempotent p * single g 1 := by
    intro g
    ext h
    rw [coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one,
      coeff_centralIdempotent, coeff_centralIdempotent]
    congr 1
    rw [← spechtChar_conj p (g⁻¹ * h) g]
    congr 1
    group
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | single g r =>
    rw [show single g r = r • single g (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one],
      smul_mul_assoc, mul_smul_comm, hsingle]

/-- A central element acts on the Specht module `V^q` by a scalar. -/
theorem exists_smul_of_central (q : Nat.Partition n) (z : MonoidAlgebra ℂ (Perm (Fin n)))
    (hz : ∀ x, x * z = z * x) : ∃ s : ℂ, spechtAct q z = s • LinearMap.id := by
  set c := youngSymmetrizer q with hc
  have hκ := youngKappa_ne_zero q
  refine ⟨(c * z * c).coeff 1 / youngKappa q, LinearMap.ext fun v => Subtype.ext ?_⟩
  obtain ⟨x, hx⟩ := v.property
  rw [spechtAct_apply_coe, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul, ← hx]
  change z * (x * c) = _ • (x * c)
  have hzc : z * c = ((c * z * c).coeff 1 / youngKappa q) • c := by
    have h1 : z * c * c = youngKappa q • (z * c) := by
      rw [mul_assoc, hc, youngSymmetrizer_mul_self_eq_kappa, mul_smul_comm]
    have h2 : z * c * c = c * z * c := by rw [← hz c]
    have h3 : c * z * c = (c * z * c).coeff 1 • c := youngSymmetrizer_mul_mul_youngSymmetrizer q z
    rw [h2, h3] at h1
    rw [div_eq_inv_mul, ← smul_smul, h1, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  rw [← mul_assoc, ← hz x, mul_assoc, hzc, mul_smul_comm]

/-- `e_p` acts on `V^q` as `δ_{pq}`. -/
theorem spechtAct_centralIdempotent (p q : Nat.Partition n) :
    spechtAct q (centralIdempotent p) = (if p = q then (1 : ℂ) else 0) • LinearMap.id := by
  obtain ⟨s, hs⟩ := exists_smul_of_central q (centralIdempotent p) (centralIdempotent_mul_comm p)
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hq := spechtChar_one_ne_zero' q
  have htr := trace_spechtAct q (centralIdempotent p)
  rw [hs, map_smul, LinearMap.trace_id, ← spechtChar_one_eq_finrank'] at htr
  simp_rw [coeff_centralIdempotent, mul_assoc] at htr
  rw [← Finset.mul_sum] at htr
  have hsum : ∑ g : Perm (Fin n), spechtChar p g * spechtChar q g =
      if p = q then (n.factorial : ℂ) else 0 := by
    rw [← sum_spechtChar_mul_spechtChar_inv]
    simp_rw [spechtChar_inv]
  rw [hsum] at htr
  rw [hs]
  congr 1
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte] at htr ⊢
    rw [smul_eq_mul] at htr
    field_simp at htr
    exact htr
  · simp only [hpq, ↓reduceIte] at htr ⊢
    rw [mul_zero, smul_eq_mul] at htr
    exact (mul_eq_zero.1 htr).resolve_right hq

theorem centralIdempotent_mul_apply (p q : Nat.Partition n) (v : spechtSpace q) :
    centralIdempotent p * (v : MonoidAlgebra ℂ (Perm (Fin n))) =
      (if p = q then (1 : ℂ) else 0) • (v : MonoidAlgebra ℂ (Perm (Fin n))) := by
  have h := congrArg Subtype.val (LinearMap.congr_fun (spechtAct_centralIdempotent p q) v)
  rw [spechtAct_apply_coe] at h
  rw [h, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul]

/-- `e_p` is idempotent. -/
theorem centralIdempotent_mul_self (p : Nat.Partition n) :
    centralIdempotent p * centralIdempotent p = centralIdempotent p := by
  rw [← sub_eq_zero]
  refine eq_zero_of_mul_spechtSpace_eq_zero _ fun r v hv => ?_
  rw [sub_mul, mul_assoc]
  have h1 := centralIdempotent_mul_apply p r ⟨v, hv⟩
  simp only at h1
  rw [h1, mul_smul_comm, h1, smul_smul]
  split_ifs <;> simp

/-- The `e_p` are pairwise orthogonal. -/
theorem centralIdempotent_mul_of_ne {p q : Nat.Partition n} (hpq : p ≠ q) :
    centralIdempotent p * centralIdempotent q = 0 := by
  refine eq_zero_of_mul_spechtSpace_eq_zero _ fun r v hv => ?_
  rw [mul_assoc]
  have h1 := centralIdempotent_mul_apply q r ⟨v, hv⟩
  have h2 := centralIdempotent_mul_apply p r ⟨v, hv⟩
  simp only at h1 h2
  rw [h1, mul_smul_comm, h2, smul_smul]
  by_cases hpr : p = r
  · subst hpr
    simp [Ne.symm hpq]
  · simp [hpr]

/-- The `e_p` sum to `1`. -/
theorem sum_centralIdempotent :
    ∑ p : Nat.Partition n, centralIdempotent p = 1 := by
  rw [← sub_eq_zero]
  refine eq_zero_of_mul_spechtSpace_eq_zero _ fun r v hv => ?_
  rw [sub_mul, one_mul, Finset.sum_mul]
  have h1 : ∀ p, centralIdempotent p * v = (if p = r then (1 : ℂ) else 0) • v := fun p =>
    centralIdempotent_mul_apply p r ⟨v, hv⟩
  simp_rw [h1]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

end CentralIdempotents

end Lieb
