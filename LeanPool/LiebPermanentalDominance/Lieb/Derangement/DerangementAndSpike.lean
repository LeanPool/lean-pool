/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurWeyl
public import LeanPool.LiebPermanentalDominance.Lieb.Rep.NaruseProof

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.ZetaValues

/-!
# Young's branching rule, the hook length formula for `χ^p(1)`, and derangement-sum tools

This file proves Young's branching rule for the restriction of the Specht modules `V^p` from
`S_{n+1}` to `S_n`, and its iterate from `S_n` to `S_k`, without the Robinson–Schensted
correspondence or Specht polytabloids.

The lower bound `resMult p q ≥ 1` for `q ⋖ p` comes from a numbering of `p` that extends the
row-major numbering of `q`: the restriction of its (conjugated) Young symmetrizer to `S_n` is the
Young symmetrizer `c_q`, so the embedded central idempotent `e_q` acts on `V^p` by a nonzero
idempotent, whose trace `f^q · resMult p q` is therefore nonzero. Frobenius reciprocity
`∑_p resMult p q f^p = (n + 1) f^q`, the dual hook length recurrence
`∑_{p ⋗ q} #SYT(p) = (n + 1) #SYT(q)` (a Lagrange interpolation identity), and induction on `n`
then force every inequality to be an equality.

We also prove the elementary bound `p(k) ≤ e^{π √(2k/3)}` on the number of partitions, and set
up the support-`k` derangement sums `T_k` with the exact expansion `I_p(1 + E) = 1 + ∑_k T_k`.

## Main definitions

* `Lieb.embedHom`: the embedding `S_l → S_n` (`l ≤ n`) as a monoid homomorphism.
* `Lieb.resMult p q`: the multiplicity of `V^q` in `Res^{S_{n+1}}_{S_n} V^p`.
* `Lieb.IsAddableRow`, `Lieb.addCorner`: adding a cell at the end of a row.
* `Lieb.frobNorm`, `Lieb.derangSum`: the Frobenius norm and the support-`k` derangement sums.

## Main results

* `Lieb.resMult_eq`: `resMult p q = (n!)⁻¹ ∑_{σ ∈ S_n} χ^p(σ) χ^q(σ⁻¹)`.
* `Lieb.sum_resMult_mul_spechtChar_one`: Frobenius reciprocity for `Ind_{S_n}^{S_{n+1}}`.
* `Lieb.resMult_ne_zero`: `resMult p q ≠ 0` when `q ⋖ p` in Young's lattice.
* `Lieb.sum_hookDim_addCorner`, `Lieb.sum_cover_sytCount`: the dual hook length recurrence.
* `Lieb.res_one_mult_eq`: Young's branching rule `resMult p q = [q ⋖ p]`.
* `Lieb.spechtDim_eq_sytCount`, `Lieb.spechtChar_one_eq_hookDim`: `dim V^p = χ^p(1)` is the
  number of standard Young tableaux of shape `p`, and equals `n! / ∏ h(c)`.
* `Lieb.res_k_mult_eq_skewSYTCount`: the multiplicity of `V^μ` in `Res^{S_n}_{S_k} V^p` is the
  number `f^{p/μ}` of standard Young tableaux of skew shape `p / μ`.
* `Lieb.card_partition_le_exp`: `p(k) ≤ e^{π √(2k/3)}`.
* `Lieb.normImmanant_one_add_eq_sum_derangSum`: `I_p(1 + E) = 1 + ∑_{k=2}^n T_k` for `E` with
  zero diagonal.
-/

public section

namespace Lieb

open Equiv MonoidAlgebra Finset

/-! ### The embedding `S_l → S_n` -/

section EmbedAux

variable {k l n : ℕ}

theorem embedPerm_one (h : l ≤ n) : embedPerm h (1 : Perm (Fin l)) = 1 := by
  ext m
  by_cases hm : m.val < l
  · rw [← castLE_mk h hm, embedPerm_apply_castLE]
    rfl
  · rw [embedPerm_apply_of_le h _ (not_lt.1 hm)]
    rfl

/-- The embedding `S_l → S_n` as a monoid homomorphism. -/
@[expose] noncomputable def embedHom (h : l ≤ n) : Perm (Fin l) →* Perm (Fin n) where
  toFun := embedPerm h
  map_one' := embedPerm_one h
  map_mul' := embedPerm_mul h

theorem embedHom_apply (h : l ≤ n) (σ : Perm (Fin l)) : embedHom h σ = embedPerm h σ := rfl

theorem embedPerm_inv (h : l ≤ n) (σ : Perm (Fin l)) :
    embedPerm h σ⁻¹ = (embedPerm h σ)⁻¹ :=
  map_inv (embedHom h) σ

theorem embedPerm_embedPerm (h₁ : k ≤ l) (h₂ : l ≤ n) (σ : Perm (Fin k)) :
    embedPerm h₂ (embedPerm h₁ σ) = embedPerm (h₁.trans h₂) σ := by
  ext m
  by_cases hm : m.val < k
  · have e : m = Fin.castLE h₂ (Fin.castLE h₁ ⟨m.val, hm⟩) := Fin.ext rfl
    have e' : Fin.castLE (h₁.trans h₂) ⟨m.val, hm⟩ = Fin.castLE h₂ (Fin.castLE h₁ ⟨m.val, hm⟩) :=
      Fin.ext rfl
    rw [e, embedPerm_apply_castLE, embedPerm_apply_castLE, ← e', embedPerm_apply_castLE]
    rfl
  · push Not at hm
    rw [embedPerm_apply_of_le (h₁.trans h₂) _ hm]
    by_cases hl : m.val < l
    · have e : m = Fin.castLE h₂ ⟨m.val, hl⟩ := Fin.ext rfl
      rw [e, embedPerm_apply_castLE, embedPerm_apply_of_le h₁ _ hm]
    · rw [embedPerm_apply_of_le h₂ _ (not_lt.1 hl)]

theorem embedPerm_refl (σ : Perm (Fin n)) : embedPerm le_rfl σ = σ := by
  ext m
  have e : m = Fin.castLE (le_refl n) ⟨m.val, m.isLt⟩ := Fin.ext rfl
  rw [e, embedPerm_apply_castLE]
  rfl

theorem embedPerm_eq_one_iff (h : l ≤ n) {σ : Perm (Fin l)} : embedPerm h σ = 1 ↔ σ = 1 := by
  rw [← embedPerm_one h]
  exact (embedPerm_injective h).eq_iff

theorem spechtChar_embedPerm_conj (h : l ≤ n) (p : Nat.Partition n) (σ τ : Perm (Fin l)) :
    spechtChar p (embedPerm h (τ * σ * τ⁻¹)) = spechtChar p (embedPerm h σ) := by
  rw [embedPerm_mul, embedPerm_mul, embedPerm_inv, spechtChar_conj]

end EmbedAux

/-! ### Restriction multiplicities -/

section ResMult

variable {n : ℕ}

theorem blockEquiv_inl {m : ℕ} (hm : m ≤ n) (x : Fin m) :
    blockEquiv hm (Sum.inl x) = Fin.castLE hm x :=
  Fin.ext (by simp [blockEquiv])

theorem blockEquiv_inr_val {m : ℕ} (hm : m ≤ n) (y : Fin (n - m)) :
    (blockEquiv hm (Sum.inr y)).val = m + y.val := by
  simp [blockEquiv]

theorem blockPerm_one_right {m : ℕ} (hm : m ≤ n) (σ : Perm (Fin m)) :
    blockPerm hm σ 1 = embedPerm hm σ := by
  ext i
  by_cases hi : i.val < m
  · have e : i = blockEquiv hm (Sum.inl ⟨i.val, hi⟩) := by
      rw [blockEquiv_inl]; exact Fin.ext rfl
    rw [e, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, blockEquiv_inl,
      Perm.sumCongr_apply, Sum.map_inl, blockEquiv_inl, embedPerm_apply_castLE]
  · push Not at hi
    have e : i = blockEquiv hm (Sum.inr ⟨i.val - m, by omega⟩) :=
      Fin.ext (by rw [blockEquiv_inr_val]; simp only; omega)
    rw [embedPerm_apply_of_le hm _ hi]
    conv_lhs => rw [e]
    rw [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
      Sum.map_inr, Perm.one_apply, ← e]

theorem perm_eq_one_of_sub {m : ℕ} (τ : Perm (Fin (m + 1 - m))) : τ = 1 :=
  Equiv.ext fun i => Fin.ext (by
    have h1 := i.isLt
    have h2 := (τ i).isLt
    simp only [Perm.one_apply]
    omega)

theorem spechtChar_one_of_sub {m : ℕ} (β : Nat.Partition (m + 1 - m)) : spechtChar β 1 = 1 := by
  have hsum := sum_spechtDim_sq (n := m + 1 - m)
  have hf : (m + 1 - m).factorial = 1 := by rw [show m + 1 - m = 1 by omega]; rfl
  rw [hf] at hsum
  have hle : Module.finrank ℂ (spechtSpace β) ^ 2 ≤ 1 := by
    refine le_of_le_of_eq ?_ hsum
    exact Finset.single_le_sum (f := fun p => Module.finrank ℂ (spechtSpace p) ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ β)
  have hpos : Module.finrank ℂ (spechtSpace β) ≠ 0 := by
    intro h0
    apply spechtChar_one_ne_zero' β
    rw [spechtChar_one_eq_finrank', h0, Nat.cast_zero]
  have h1 : Module.finrank ℂ (spechtSpace β) = 1 := by
    rcases Nat.lt_or_ge (Module.finrank ℂ (spechtSpace β)) 2 with h | h
    · omega
    · nlinarith
  rw [spechtChar_one_eq_finrank', h1, Nat.cast_one]

/-- The multiplicity of the Specht module `V^q` of `S_n` in the restriction of the Specht module
`V^p` of `S_{n+1}`. -/
@[expose] noncomputable def resMult (p : Nat.Partition (n + 1)) (q : Nat.Partition n) : ℕ :=
  lrCoeffNat (Nat.le_succ n) p q (Nat.Partition.indiscrete _)

/-- The restriction multiplicity as a character inner product on `S_n`. -/
theorem resMult_eq (p : Nat.Partition (n + 1)) (q : Nat.Partition n) :
    (resMult p q : ℂ) = (n.factorial : ℂ)⁻¹ *
      ∑ σ : Perm (Fin n), spechtChar p (embedPerm (Nat.le_succ n) σ) * spechtChar q σ⁻¹ := by
  rw [resMult, ← lrCoeff_eq_lrCoeffNat, lrCoeff]
  have hf : (n + 1 - n).factorial = 1 := by rw [show n + 1 - n = 1 by omega]; rfl
  rw [hf, Nat.cast_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_eq_single (1 : Perm (Fin (n + 1 - n))) fun τ hτ => absurd
    (perm_eq_one_of_sub τ) hτ]
  rw [blockPerm_one_right, inv_one, spechtChar_one_of_sub, mul_one]

/-- The restriction of `χ^p` to `S_n` expands in the characters `χ^q` with the multiplicities
`resMult p q`. -/
theorem spechtChar_embedPerm_eq_sum (p : Nat.Partition (n + 1)) (σ : Perm (Fin n)) :
    spechtChar p (embedPerm (Nat.le_succ n) σ) = ∑ q, (resMult p q : ℂ) * spechtChar q σ := by
  rw [classFun_eq_sum_spechtChar (fun σ => spechtChar p (embedPerm (Nat.le_succ n) σ))
    (fun σ τ => spechtChar_embedPerm_conj _ p σ τ) σ]
  simp_rw [resMult_eq]

/-- `f^p = ∑_q resMult p q f^q`. -/
theorem spechtChar_one_eq_sum (p : Nat.Partition (n + 1)) :
    spechtChar p 1 = ∑ q, (resMult p q : ℂ) * spechtChar q 1 := by
  rw [← spechtChar_embedPerm_eq_sum, embedPerm_one]

/-- **Frobenius reciprocity** for `Ind_{S_n}^{S_{n+1}}`: `∑_p resMult p q f^p = (n + 1) f^q`. -/
theorem sum_resMult_mul_spechtChar_one (q : Nat.Partition n) :
    ∑ p : Nat.Partition (n + 1), (resMult p q : ℂ) * spechtChar p 1 =
      ((n + 1 : ℕ) : ℂ) * spechtChar q 1 := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  simp_rw [resMult_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ σ : Perm (Fin n), ∑ p : Nat.Partition (n + 1), (n.factorial : ℂ)⁻¹ *
      (spechtChar p (embedPerm (Nat.le_succ n) σ) * spechtChar q σ⁻¹) * spechtChar p 1 =
      (n.factorial : ℂ)⁻¹ * spechtChar q σ⁻¹ *
        (if embedPerm (Nat.le_succ n) σ = 1 then ((n + 1).factorial : ℂ) else 0) := by
    intro σ
    rw [regular_eq_sum_spechtChar, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp_rw [h, embedPerm_eq_one_iff]
  rw [Finset.sum_eq_single (1 : Perm (Fin n))]
  · rw [ite_eq_left rfl, inv_one, Nat.factorial_succ]
    push_cast
    field_simp
  · intro σ _ hσ
    rw [ite_eq_right hσ, mul_zero]
  · simp

end ResMult

/-! ### Conjugating a numbering -/

namespace YoungTab

variable {α : Type*} [Fintype α] [DecidableEq α] {μ : YoungDiagram} (cell : α ≃ μ.cells)

theorem mem_rowStab_trans {g σ : Perm α} :
    σ ∈ rowStab ((g : α ≃ α).trans cell) ↔ g * σ * g⁻¹ ∈ rowStab cell := by
  rw [mem_rowStab, mem_rowStab]
  constructor
  · intro h i
    have := h (g⁻¹ i)
    simpa [rowOf, Perm.mul_apply] using this
  · intro h i
    have := h (g i)
    simpa [rowOf, Perm.mul_apply] using this

theorem mem_colStab_trans {g σ : Perm α} :
    σ ∈ colStab ((g : α ≃ α).trans cell) ↔ g * σ * g⁻¹ ∈ colStab cell := by
  rw [mem_colStab, mem_colStab]
  constructor
  · intro h i
    have := h (g⁻¹ i)
    simpa [colOf, Perm.mul_apply] using this
  · intro h i
    have := h (g i)
    simpa [colOf, Perm.mul_apply] using this

theorem rowSym_trans (g : Perm α) :
    rowSym ((g : α ≃ α).trans cell) = single g⁻¹ (1 : ℂ) * rowSym cell * single g 1 := by
  rw [rowSym, rowSym, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_nbij' (fun σ => g * σ * g⁻¹) (fun τ => g⁻¹ * τ * g) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    exact (mem_rowStab_trans cell).1 hσ
  · intro τ hτ
    refine (mem_rowStab_trans cell).2 ?_
    simpa [mul_assoc] using hτ
  · intro σ _
    simp [mul_assoc]
  · intro τ _
    simp [mul_assoc]
  · intro σ _
    rw [single_mul_single, single_mul_single, one_mul, one_mul]
    congr 1
    group

theorem colAntisym_trans (g : Perm α) :
    colAntisym ((g : α ≃ α).trans cell) = single g⁻¹ (1 : ℂ) * colAntisym cell * single g 1 := by
  rw [colAntisym, colAntisym, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_nbij' (fun σ => g * σ * g⁻¹) (fun τ => g⁻¹ * τ * g) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    exact (mem_colStab_trans cell).1 hσ
  · intro τ hτ
    refine (mem_colStab_trans cell).2 ?_
    simpa [mul_assoc] using hτ
  · intro σ _
    simp [mul_assoc]
  · intro σ _
    simp [mul_assoc]
  · intro σ _
    rw [single_mul_single, single_mul_single, one_mul, mul_one, sign_conj']
    congr 1
    group

/-- Renumbering a Young diagram conjugates its Young symmetrizer. -/
theorem ysym_trans (g : Perm α) :
    ysym ((g : α ≃ α).trans cell) = single g⁻¹ (1 : ℂ) * ysym cell * single g 1 := by
  rw [ysym, ysym, colAntisym_trans, rowSym_trans]
  have h1 : single g (1 : ℂ) * single g⁻¹ 1 = 1 := by
    rw [single_mul_single, mul_inv_cancel, one_mul]
    exact MonoidAlgebra.one_def.symm
  calc single g⁻¹ (1 : ℂ) * colAntisym cell * single g 1 *
        (single g⁻¹ 1 * rowSym cell * single g 1)
      = single g⁻¹ (1 : ℂ) * colAntisym cell * (single g 1 * single g⁻¹ 1) *
          rowSym cell * single g 1 := by simp only [mul_assoc]
    _ = _ := by rw [h1, mul_one, mul_assoc _ (colAntisym cell)]

end YoungTab

/-! ### The lower bound `resMult p q ≥ 1` for `q ⋖ p` -/

section LowerBound

variable {n : ℕ}

/-- The numbering of `P = Q ∪ {c}` extending a numbering of `Q` by sending the last label to
`c`. -/
@[expose] noncomputable def extCellFun {Q P : YoungDiagram} (cellQ : Fin n ≃ Q.cells)
    (hsub : Q.cells ⊆ P.cells) {c : ℕ × ℕ} (hcP : c ∈ P.cells) (i : Fin (n + 1)) : P.cells :=
  if h : i.val < n then ⟨(cellQ ⟨i.val, h⟩).val, hsub (cellQ ⟨i.val, h⟩).property⟩ else ⟨c, hcP⟩

theorem extCellFun_bijective {Q P : YoungDiagram} (cellQ : Fin n ≃ Q.cells)
    (hsub : Q.cells ⊆ P.cells) {c : ℕ × ℕ} (hcP : c ∈ P.cells) (hcQ : c ∉ Q.cells)
    (hcard : P.card = n + 1) : Function.Bijective (extCellFun cellQ hsub hcP) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · intro i j hij
    simp only [extCellFun] at hij
    split_ifs at hij with hi hj hj
    · have h1 := congrArg Subtype.val hij
      have h2 := cellQ.injective (Subtype.ext h1)
      have h3 := congrArg Fin.val h2
      exact Fin.ext h3
    · have h1 : ((cellQ ⟨i.val, hi⟩ : Q.cells) : ℕ × ℕ) = c := congrArg Subtype.val hij
      exact absurd (h1 ▸ (cellQ ⟨i.val, hi⟩).property) hcQ
    · have h1 : c = ((cellQ ⟨j.val, hj⟩ : Q.cells) : ℕ × ℕ) := congrArg Subtype.val hij
      exact absurd (h1 ▸ (cellQ ⟨j.val, hj⟩).property) hcQ
    · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  · rw [Fintype.card_fin, Fintype.card_coe, ← YoungDiagram.card, hcard]

theorem extCellFun_castLE {Q P : YoungDiagram} (cellQ : Fin n ≃ Q.cells)
    (hsub : Q.cells ⊆ P.cells) {c : ℕ × ℕ} (hcP : c ∈ P.cells) (x : Fin n) :
    (extCellFun cellQ hsub hcP (Fin.castLE (Nat.le_succ n) x) : ℕ × ℕ) = cellQ x := by
  simp only [extCellFun]
  split_ifs with h
  · rfl
  · exact absurd x.isLt h

variable {Q P : YoungDiagram} (cellQ : Fin n ≃ Q.cells) (cellP : Fin (n + 1) ≃ P.cells)

theorem embedPerm_mem_rowStab
    (H : ∀ x, (cellP (Fin.castLE (Nat.le_succ n) x) : ℕ × ℕ) = cellQ x) {a : Perm (Fin n)}
    (ha : a ∈ YoungTab.rowStab cellQ) :
    embedPerm (Nat.le_succ n) a ∈ YoungTab.rowStab cellP := by
  rw [YoungTab.mem_rowStab] at ha ⊢
  intro i
  by_cases hi : i.val < n
  · rw [← castLE_mk (Nat.le_succ n) hi, embedPerm_apply_castLE]
    simp only [YoungTab.rowOf, H]
    exact ha _
  · rw [embedPerm_apply_of_le _ _ (not_lt.1 hi)]

theorem embedPerm_mem_colStab
    (H : ∀ x, (cellP (Fin.castLE (Nat.le_succ n) x) : ℕ × ℕ) = cellQ x) {a : Perm (Fin n)}
    (ha : a ∈ YoungTab.colStab cellQ) :
    embedPerm (Nat.le_succ n) a ∈ YoungTab.colStab cellP := by
  rw [YoungTab.mem_colStab] at ha ⊢
  intro i
  by_cases hi : i.val < n
  · rw [← castLE_mk (Nat.le_succ n) hi, embedPerm_apply_castLE]
    simp only [YoungTab.colOf, H]
    exact ha _
  · rw [embedPerm_apply_of_le _ _ (not_lt.1 hi)]

/-- The restriction of the Young symmetrizer of `P` to `S_n` is the Young symmetrizer of `Q`. -/
theorem coeff_embedPerm_ysym
    (H : ∀ x, (cellP (Fin.castLE (Nat.le_succ n) x) : ℕ × ℕ) = cellQ x) (ρ : Perm (Fin n)) :
    (YoungTab.ysym cellP).coeff (embedPerm (Nat.le_succ n) ρ) = (YoungTab.ysym cellQ).coeff ρ := by
  set Y := YoungTab.ysym cellP
  let y : MonoidAlgebra ℂ (Perm (Fin n)) :=
    ofCoeff (Finsupp.equivFunOnFinite.symm fun ρ => Y.coeff (embedPerm (Nat.le_succ n) ρ))
  have hy : ∀ ρ, y.coeff ρ = Y.coeff (embedPerm (Nat.le_succ n) ρ) := fun ρ => by
    simp [y]
  have hinv : YoungTab.Invariant cellQ y := by
    intro a ha b hb
    ext ρ
    have hY := congrArg (fun z => z.coeff (embedPerm (Nat.le_succ n) ρ))
      (YoungTab.invariant_ysym cellP _ (embedPerm_mem_colStab cellQ cellP H ha) _
        (embedPerm_mem_rowStab cellQ cellP H hb))
    simp only [coeff_mul_single_apply, coeff_single_mul_apply, MonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, one_mul, mul_one, sign_embedPerm] at hY ⊢
    rw [hy, hy, ← hY, embedPerm_mul, embedPerm_mul, embedPerm_inv, embedPerm_inv]
  have h1 := YoungTab.eq_smul_ysym_of_invariant cellQ hinv
  rw [hy, embedPerm_one, YoungTab.coeff_one_ysym, one_smul] at h1
  rw [← hy, h1]

end LowerBound

section Transfer

variable {l n : ℕ} (h : l ≤ n)

theorem sum_coeff_single_mul {G : Type*} [Fintype G] (a : G) (r : ℂ)
    (F : G → ℂ) : ∑ g, (single a r : MonoidAlgebra ℂ G).coeff g * F g = r * F a := by
  classical
  rw [Fintype.sum_eq_single a]
  · rw [coeff_single, Finsupp.single_eq_same]
  · intro b hb
    rw [coeff_single, Finsupp.single_eq_of_ne hb, zero_mul]

theorem sum_coeff_mapDomain_mul (x : MonoidAlgebra ℂ (Perm (Fin l)))
    (F : Perm (Fin n) → ℂ) :
    ∑ g, (mapDomain (embedHom h) x).coeff g * F g = ∑ σ, x.coeff σ * F (embedPerm h σ) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [mapDomain_add]
    simp only [coeff_add, add_apply, add_mul, Finset.sum_add_distrib, hx, hy]
  | single σ r =>
    rw [mapDomain_single, sum_coeff_single_mul, sum_coeff_single_mul, embedHom_apply]

theorem coeff_mapDomain_mul_embed (x : MonoidAlgebra ℂ (Perm (Fin l)))
    (Y : MonoidAlgebra ℂ (Perm (Fin n))) (y : MonoidAlgebra ℂ (Perm (Fin l)))
    (hY : ∀ ρ, Y.coeff (embedPerm h ρ) = y.coeff ρ) (τ : Perm (Fin l)) :
    (mapDomain (embedHom h) x * Y).coeff (embedPerm h τ) = (x * y).coeff τ := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    rw [mapDomain_add, add_mul, add_mul, coeff_add, coeff_add, add_apply,
      add_apply, hx, hx']
  | single σ r =>
    rw [mapDomain_single, coeff_single_mul_apply, coeff_single_mul_apply, embedHom_apply,
      ← embedPerm_inv, ← embedPerm_mul, hY]

end Transfer

section LowerBound2

variable {n : ℕ}

theorem eq_zero_of_isIdempotentElem_of_trace_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {e : V →ₗ[ℂ] V} (he : IsIdempotentElem e)
    (h : LinearMap.trace ℂ V e = 0) : e = 0 :=
  (LinearMap.IsIdempotentElem.trace_eq_zero_iff he).1 h

/-- **Lower bound in Young's branching rule**: if `q ⋖ p`, then `V^q` occurs in the restriction
of `V^p`. -/
theorem resMult_ne_zero {p : Nat.Partition (n + 1)} {q : Nat.Partition n}
    (hpq : YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p)) :
    resMult p q ≠ 0 := by
  obtain ⟨hle, hcard⟩ := mem_removableSubdiagrams.1 hpq
  set P := YoungDiagram.ofPartition p with hP
  set Q := YoungDiagram.ofPartition q with hQ
  have hPc : P.card = n + 1 := YoungDiagram.card_ofPartition p
  have hsub : Q.cells ⊆ P.cells := fun x hx =>
    (YoungDiagram.mem_cells _).2 (hle ((YoungDiagram.mem_cells _).1 hx))
  obtain ⟨c, hcP, hcQ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := Q.cells) (t := P.cells)
    (by change Q.card < P.card; omega)
  set cellQ := tabCell q
  let cellP : Fin (n + 1) ≃ P.cells :=
    Equiv.ofBijective _ (extCellFun_bijective cellQ hsub hcP hcQ hPc)
  have H : ∀ x, (cellP (Fin.castLE (Nat.le_succ n) x) : ℕ × ℕ) = cellQ x :=
    extCellFun_castLE cellQ hsub hcP
  set g : Perm (Fin (n + 1)) := cellP.trans (tabCell p).symm
  have hcellP : cellP = (g : Fin (n + 1) ≃ Fin (n + 1)).trans (tabCell p) := by
    refine Equiv.ext fun i => ?_
    simp [g]
  have hY : YoungTab.ysym cellP = single g⁻¹ (1 : ℂ) * youngSymmetrizer p * single g 1 := by
    rw [hcellP, YoungTab.ysym_trans, youngSymmetrizer_eq_ysym]
  have hres : ∀ ρ, (YoungTab.ysym cellP).coeff (embedPerm (Nat.le_succ n) ρ) =
      (youngSymmetrizer q).coeff ρ := fun ρ => by
    rw [coeff_embedPerm_ysym cellQ cellP H, ← youngSymmetrizer_eq_ysym]
  set E := mapDomain (embedHom (Nat.le_succ n)) (centralIdempotent q) with hE
  have hEE : E * E = E := by rw [hE, ← mapDomain_mul, centralIdempotent_mul_self]
  have hidem : IsIdempotentElem (spechtAct p E) := LinearMap.ext fun v => Subtype.ext (by
    change E * (E * (v : MonoidAlgebra ℂ (Perm (Fin (n + 1))))) = E * v
    rw [← mul_assoc, hEE])
  have htr : LinearMap.trace ℂ _ (spechtAct p E) = spechtChar q 1 * (resMult p q : ℂ) := by
    rw [trace_spechtAct, hE, sum_coeff_mapDomain_mul, resMult_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [coeff_centralIdempotent, spechtChar_inv]
    ring
  intro h0
  rw [h0, Nat.cast_zero, mul_zero] at htr
  have hzero := eq_zero_of_isIdempotentElem_of_trace_eq_zero hidem htr
  have hv : E * (single g⁻¹ (1 : ℂ) * youngSymmetrizer p) = 0 := by
    have := congrArg Subtype.val (LinearMap.congr_fun hzero
      ⟨single g⁻¹ (1 : ℂ) * youngSymmetrizer p, ⟨single g⁻¹ 1, rfl⟩⟩)
    simpa using this
  have hEY : E * YoungTab.ysym cellP = 0 := by
    rw [hY, ← mul_assoc, hv, zero_mul]
  have hcq : centralIdempotent q * youngSymmetrizer q = youngSymmetrizer q := by
    have := centralIdempotent_mul_apply q q ⟨_, youngSymmetrizer_mem_spechtSpace q⟩
    simpa using this
  apply youngSymmetrizer_ne_zero' q
  ext τ
  have := coeff_mapDomain_mul_embed (Nat.le_succ n) (centralIdempotent q) _ _ hres τ
  rw [← hE, hEY, hcq] at this
  rw [← this]
  rfl

end LowerBound2

/-! ### Adding a cell: the dual hook length recurrence -/

section UpIdentity

open Polynomial in
/-- For distinct reals `y_r`, one of which vanishes and none of which is `-1`,
`∑_r (y_r + 1)⁻¹ ∏_{j ≠ r} (y_r + 1 - y_j) / (y_r - y_j) = 1`. -/
theorem sum_inv_add_one_mul_prod {d : ℕ} (y : Fin d → ℝ) (hy : Function.Injective y)
    {s : Fin d} (hs : y s = 0) (hne : ∀ r, y r + 1 ≠ 0) :
    ∑ r, (y r + 1)⁻¹ * ∏ j ∈ univ.erase r, ((y r + 1 - y j) / (y r - y j)) = 1 := by
  set P1 : ℝ[X] := ∏ j, (X - C (y j - 1)) with hP1
  set P2 : ℝ[X] := ∏ j, (X - C (y j)) with hP2
  have hm1 : P1.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hm2 : P2.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hd1 : P1.degree = d := by
    rw [hP1, degree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
      Finset.sum_congr rfl fun j _ => degree_X_sub_C _]
    simp
  have hd2 : P2.degree = d := by
    rw [hP2, degree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
      Finset.sum_congr rfl fun j _ => degree_X_sub_C _]
    simp
  have hdeg : (P1 - P2).degree < #(univ : Finset (Fin d)) := by
    rw [card_univ, Fintype.card_fin, ← hd1]
    exact degree_sub_lt_left (hd1.trans hd2.symm) hm1.ne_zero
      (by rw [hm1.leadingCoeff, hm2.leadingCoeff])
  have hL := congrArg (eval (-1)) (Lagrange.eq_interpolate (s := univ) (v := y) hy.injOn hdeg)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at hL
  simp only [eval_mul, eval_C, Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_sub,
    eval_X, hP1, hP2] at hL
  set D : ℝ := ∏ j, (-1 - y j) with hD
  have hDne : D ≠ 0 := prod_ne_zero_iff.2 fun j _ => by
    intro hj
    exact hne j (by linarith)
  have h0 : ∏ j, (-1 - (y j - 1)) = 0 := prod_eq_zero (mem_univ s) (by rw [hs]; ring)
  have hterm : ∀ r, (∏ j, (y r - (y j - 1)) - ∏ j, (y r - y j)) *
      ∏ j ∈ univ.erase r, ((y r - y j)⁻¹ * (-1 - y j)) =
      -D * ((y r + 1)⁻¹ * ∏ j ∈ univ.erase r, ((y r + 1 - y j) / (y r - y j))) := by
    intro r
    have hb : ∏ j ∈ univ.erase r, (y r - y j) ≠ 0 := prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 fun h => (ne_of_mem_erase hj) (hy h).symm
    have hDr : D = (-1 - y r) * ∏ j ∈ univ.erase r, (-1 - y j) :=
      (mul_prod_erase univ (fun j => -1 - y j) (mem_univ r)).symm
    rw [← mul_prod_erase univ (fun j => y r - (y j - 1)) (mem_univ r),
      prod_eq_zero (mem_univ r) (sub_self (y r)), hDr, prod_mul_distrib, prod_inv_distrib,
      prod_div_distrib]
    have he : ∏ j ∈ univ.erase r, (y r - (y j - 1)) = ∏ j ∈ univ.erase r, (y r + 1 - y j) :=
      prod_congr rfl fun j _ => by ring
    rw [he]
    have hr := hne r
    field_simp
    ring
  simp_rw [hterm, h0, ← Finset.mul_sum] at hL
  have : -D * 1 = -D * ∑ r, (y r + 1)⁻¹ * ∏ j ∈ univ.erase r, ((y r + 1 - y j) / (y r - y j)) := by
    rw [← hL]; ring
  exact (mul_left_cancel₀ (neg_ne_zero.2 hDne) this).symm

theorem IsAddableRow.le_colLen {q : YoungDiagram} {r : ℕ} (hr : IsAddableRow q r) :
    r ≤ q.colLen 0 :=
  Nat.lt_succ_iff.1 (isAddableRow_of_lt_colLen_succ hr)

theorem colLen_addCorner_le {q : YoungDiagram} {r : ℕ} (hr : IsAddableRow q r) :
    (addCorner q r).colLen 0 ≤ q.colLen 0 + 1 := by
  have := hr.le_colLen
  rw [← YoungAux.rowLen_eq_zero_iff, rowLen_addCorner hr, ite_eq_right (by omega)]
  exact (YoungAux.rowLen_eq_zero_iff q _).2 (by omega)

theorem shiftedRowLen_addCorner {q : YoungDiagram} {d : ℕ} {r : Fin d}
    (hr : IsAddableRow q r) (j : Fin d) :
    (shiftedRowLen (addCorner q r) d j : ℝ) = shiftedRowLen q d j + if j = r then 1 else 0 := by
  simp only [shiftedRowLen, rowLen_addCorner hr, Fin.val_inj]
  split_ifs with h
  · subst h; push_cast; ring
  · simp

/-- The ratio `f^{q + c} / f^q` for a cell `c` added at the end of row `r`. -/
theorem hookDim_addCorner (q : YoungDiagram) (r : Fin (q.colLen 0 + 1))
    (hr : IsAddableRow q r) :
    hookDim (addCorner q r) = hookDim q * (q.card + 1) *
      (((shiftedRowLen q (q.colLen 0 + 1) r : ℝ) + 1)⁻¹ *
        ∏ j ∈ univ.erase r, (((shiftedRowLen q (q.colLen 0 + 1) r : ℝ) + 1 -
          shiftedRowLen q (q.colLen 0 + 1) j) /
          ((shiftedRowLen q (q.colLen 0 + 1) r : ℝ) - shiftedRowLen q (q.colLen 0 + 1) j))) := by
  set y : Fin (q.colLen 0 + 1) → ℝ := fun i => (shiftedRowLen q (q.colLen 0 + 1) i : ℝ) with hy
  change hookDim (addCorner q r) = hookDim q * (q.card + 1) *
    ((y r + 1)⁻¹ * ∏ j ∈ univ.erase r, ((y r + 1 - y j) / (y r - y j)))
  have key := hookDim_removeCorner_mul (addCorner q r) (colLen_addCorner_le hr) r
    (isRemovableRow_addCorner hr)
  rw [removeCorner_addCorner hr, card_addCorner hr] at key
  have hx : ∀ j, (shiftedRowLen (addCorner q r) (q.colLen 0 + 1) j : ℝ) =
      y j + if j = r then 1 else 0 :=
    shiftedRowLen_addCorner hr
  have hinjq : ∀ j ∈ univ.erase r, y r - y j ≠ 0 := fun j hj => sub_ne_zero.2 fun h =>
    (ne_of_mem_erase hj) ((strictAnti_shiftedRowLen q _).injective (Nat.cast_injective h)).symm
  have hinjν : ∀ j ∈ univ.erase r, y r + 1 - y j ≠ 0 := fun j hj => by
    have h := (strictAnti_shiftedRowLen (addCorner q r) (q.colLen 0 + 1)).injective.ne
      (ne_of_mem_erase hj)
    have h' : (shiftedRowLen (addCorner q r) (q.colLen 0 + 1) j : ℝ) ≠
        shiftedRowLen (addCorner q r) (q.colLen 0 + 1) r := fun e => h (Nat.cast_injective e)
    rw [hx, hx, ite_eq_right (ne_of_mem_erase hj), ite_eq_left rfl] at h'
    intro e
    apply h'
    linarith
  have hprod : ∏ j ∈ univ.erase r,
      (((shiftedRowLen (addCorner q r) (q.colLen 0 + 1) r : ℝ) - 1 -
        shiftedRowLen (addCorner q r) (q.colLen 0 + 1) j) /
      ((shiftedRowLen (addCorner q r) (q.colLen 0 + 1) r : ℝ) -
        shiftedRowLen (addCorner q r) (q.colLen 0 + 1) j)) =
      ∏ j ∈ univ.erase r, ((y r - y j) / (y r + 1 - y j)) :=
    prod_congr rfl fun j hj => by
      rw [hx, hx, ite_eq_right (ne_of_mem_erase hj), ite_eq_left rfl]
      ring_nf
  rw [hprod, hx, ite_eq_left rfl] at key
  have hAB : (∏ j ∈ univ.erase r, ((y r + 1 - y j) / (y r - y j))) *
      ∏ j ∈ univ.erase r, ((y r - y j) / (y r + 1 - y j)) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun j hj => by
      have := hinjq j hj
      have := hinjν j hj
      field_simp
  have hyr : y r + 1 ≠ 0 := by
    have : (0 : ℝ) ≤ y r := Nat.cast_nonneg _
    linarith
  push_cast at key
  rw [key]
  calc hookDim (addCorner q r) = hookDim (addCorner q r) *
        ((∏ j ∈ univ.erase r, ((y r + 1 - y j) / (y r - y j))) *
          ∏ j ∈ univ.erase r, ((y r - y j) / (y r + 1 - y j))) * ((y r + 1) * (y r + 1)⁻¹) := by
        rw [hAB, mul_inv_cancel₀ hyr, mul_one, mul_one]
    _ = _ := by ring

theorem prod_eq_zero_of_not_isAddableRow (q : YoungDiagram) (r : Fin (q.colLen 0 + 1))
    (hr : ¬IsAddableRow q r) :
    ∏ j ∈ univ.erase r, (((shiftedRowLen q (q.colLen 0 + 1) r : ℝ) + 1 -
      shiftedRowLen q (q.colLen 0 + 1) j) /
      ((shiftedRowLen q (q.colLen 0 + 1) r : ℝ) - shiftedRowLen q (q.colLen 0 + 1) j)) = 0 := by
  unfold IsAddableRow at hr
  push Not at hr
  obtain ⟨hr0, hlt⟩ := hr
  have heq : q.rowLen r = q.rowLen (r - 1) :=
    le_antisymm (q.rowLen_anti _ _ (Nat.sub_le _ _)) hlt
  have hrd := r.isLt
  set j : Fin (q.colLen 0 + 1) := ⟨r - 1, by omega⟩
  have hj : j ∈ univ.erase r := mem_erase.2 ⟨fun h => by
    have := congrArg Fin.val h; simp [j] at this; omega, mem_univ _⟩
  refine prod_eq_zero hj ?_
  have hnat : shiftedRowLen q (q.colLen 0 + 1) r + 1 = shiftedRowLen q (q.colLen 0 + 1) j := by
    simp only [shiftedRowLen, j, ← heq]
    omega
  rw [div_eq_zero_iff]
  left
  rw [← sub_eq_zero.2 (congrArg (Nat.cast : ℕ → ℝ) hnat)]
  push_cast
  ring

/-- **Dual hook length recurrence**: `∑_{q ⋖ p} f^p = (|q| + 1) f^q`, over the addable rows. -/
theorem sum_hookDim_addCorner (q : YoungDiagram) :
    ∑ r : Fin (q.colLen 0 + 1), (if IsAddableRow q r then hookDim (addCorner q r) else 0) =
      (q.card + 1) * hookDim q := by
  set y : Fin (q.colLen 0 + 1) → ℝ := fun i => (shiftedRowLen q (q.colLen 0 + 1) i : ℝ) with hy
  have hterm : ∀ r : Fin (q.colLen 0 + 1),
      (if IsAddableRow q r then hookDim (addCorner q r) else 0) =
      hookDim q * (q.card + 1) *
        ((y r + 1)⁻¹ * ∏ j ∈ univ.erase r, ((y r + 1 - y j) / (y r - y j))) := by
    intro r
    split_ifs with hr
    · exact hookDim_addCorner q r hr
    · rw [prod_eq_zero_of_not_isAddableRow q r hr, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
  have hinj : Function.Injective y := fun i j h =>
    (strictAnti_shiftedRowLen q _).injective (Nat.cast_injective h)
  have hs : y (Fin.last (q.colLen 0)) = 0 := by
    simp only [hy, shiftedRowLen, Fin.val_last]
    rw [(YoungAux.rowLen_eq_zero_iff q _).2 le_rfl]
    simp
  have hne : ∀ r, y r + 1 ≠ 0 := fun r => by
    have : (0 : ℝ) ≤ y r := Nat.cast_nonneg _
    linarith
  rw [sum_inv_add_one_mul_prod y hinj hs hne]
  ring

end UpIdentity

/-! ### Young's branching rule -/

section Branching

variable {n : ℕ}

theorem toPartition_congr {ν μ : YoungDiagram} (e : ν = μ) {m : ℕ} (h : ν.card = m)
    (h' : μ.card = m) : ν.toPartition h = μ.toPartition h' := by
  subst e
  rfl

theorem ofPartition_injective : Function.Injective (YoungDiagram.ofPartition (n := n)) := by
  intro p q h
  have := toPartition_congr h (YoungDiagram.card_ofPartition p) (YoungDiagram.card_ofPartition q)
  rwa [YoungDiagram.toPartition_ofPartition, YoungDiagram.toPartition_ofPartition] at this

theorem exists_removeCorner_eq {P Q : YoungDiagram} (h : Q ∈ removableSubdiagrams P) :
    ∃ r, IsRemovableRow P r ∧ removeCorner P r = Q := by
  classical
  have h1 : ∑ ν' ∈ removableSubdiagrams P, (if ν' = Q then 1 else 0 : ℕ) = 1 := by
    simp [h]
  rw [sum_removableSubdiagrams] at h1
  obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
  refine ⟨r, (mem_filter.1 hr).2, ?_⟩
  by_contra hc
  exact hne (ite_eq_right hc)

theorem addCorner_of_removeCorner {P Q : YoungDiagram} {r : ℕ} (hr : IsRemovableRow P r)
    (hQ : removeCorner P r = Q) :
    IsAddableRow Q r ∧ addCorner Q r = P ∧ r < Q.colLen 0 + 1 := by
  have hrow : ∀ i, Q.rowLen i = if i = r then P.rowLen r - 1 else P.rowLen i := fun i => by
    rw [← hQ, rowLen_removeCorner P hr]
  have hr' : P.rowLen (r + 1) < P.rowLen r := hr
  have hadd : IsAddableRow Q r := by
    by_cases h0 : r = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      rw [hrow, hrow, ite_eq_left rfl, ite_eq_right (by omega)]
      have := P.rowLen_anti (r - 1) r (Nat.sub_le _ _)
      omega
  refine ⟨hadd, YoungAux.ext_rowLen fun i => ?_, ?_⟩
  · rw [rowLen_addCorner hadd, hrow, hrow]
    by_cases h : i = r
    · rw [ite_eq_left h, ite_eq_left rfl, h]; omega
    · rw [ite_eq_right h, ite_eq_right h]
  · by_contra hc
    have h1 := (YoungAux.rowLen_eq_zero_iff Q (r - 1)).2 (by omega)
    rw [hrow, ite_eq_right (by omega)] at h1
    have := P.rowLen_anti (r - 1) r (Nat.sub_le _ _)
    omega

open Classical in
/-- Sums over the diagrams covered by `ofPartition p` as sums over partitions. -/
theorem sum_removableSubdiagrams_eq_sum_cover {M : Type*} [AddCommMonoid M]
    (p : Nat.Partition (n + 1)) (f : YoungDiagram → M) :
    ∑ ν' ∈ removableSubdiagrams (YoungDiagram.ofPartition p), f ν' =
      ∑ q ∈ univ.filter (fun q : Nat.Partition n =>
        YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p)),
        f (YoungDiagram.ofPartition q) := by
  refine (Finset.sum_bij (fun q _ => YoungDiagram.ofPartition q) (fun q hq => (mem_filter.1 hq).2)
    (fun q₁ _ q₂ _ h => ofPartition_injective h) (fun ν' hν' => ?_) (fun _ _ => rfl)).symm
  have hc : ν'.card = n := by
    have := (mem_removableSubdiagrams.1 hν').2
    rw [YoungDiagram.card_ofPartition] at this
    omega
  exact ⟨ν'.toPartition hc, mem_filter.2 ⟨mem_univ _, by
    rw [YoungDiagram.ofPartition_toPartition]; exact hν'⟩, YoungDiagram.ofPartition_toPartition hc⟩

theorem ofPartition_ne_bot (p : Nat.Partition (n + 1)) : YoungDiagram.ofPartition p ≠ ⊥ := by
  intro h
  have := YoungDiagram.card_ofPartition p
  rw [h, YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty] at this
  omega

open Classical in
/-- `f^p = ∑_{q ⋖ p} f^q` over partitions. -/
theorem sytCount_eq_sum_cover (p : Nat.Partition (n + 1)) :
    sytCount (YoungDiagram.ofPartition p) =
      ∑ q ∈ univ.filter (fun q : Nat.Partition n =>
        YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p)),
        sytCount (YoungDiagram.ofPartition q) := by
  rw [sytCount_eq_sum (ofPartition_ne_bot p), sum_removableSubdiagrams_eq_sum_cover]

open Classical in
/-- **Dual hook length recurrence** over partitions: `∑_{p ⋗ q} f^p = (n + 1) f^q`. -/
theorem sum_cover_sytCount (q : Nat.Partition n) :
    ∑ p ∈ univ.filter (fun p : Nat.Partition (n + 1) =>
        YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p)),
        sytCount (YoungDiagram.ofPartition p) =
      (n + 1) * sytCount (YoungDiagram.ofPartition q) := by
  set Q := YoungDiagram.ofPartition q with hQ
  have hQc : Q.card = n := YoungDiagram.card_ofPartition q
  have hbij : ∑ r ∈ univ.filter (fun r : Fin (Q.colLen 0 + 1) => IsAddableRow Q r),
      hookDim (addCorner Q r) = ∑ p ∈ univ.filter (fun p : Nat.Partition (n + 1) =>
        Q ∈ removableSubdiagrams (YoungDiagram.ofPartition p)),
        hookDim (YoungDiagram.ofPartition p) := by
    refine Finset.sum_bij (fun r hr => (addCorner Q r).toPartition
      (by rw [card_addCorner (mem_filter.1 hr).2, hQc])) ?_ ?_ ?_ ?_
    · intro r hr
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [YoungDiagram.ofPartition_toPartition]
      exact mem_removableSubdiagrams.2 ⟨le_addCorner _ _,
        (card_addCorner (mem_filter.1 hr).2).symm⟩
    · intro r₁ h₁ r₂ h₂ he
      have h := congrArg YoungDiagram.ofPartition he
      rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition] at h
      have h' := congrArg (fun ν : YoungDiagram => ν.rowLen r₁) h
      rw [rowLen_addCorner (mem_filter.1 h₁).2, rowLen_addCorner (mem_filter.1 h₂).2,
        ite_eq_left rfl] at h'
      by_contra hne
      rw [ite_eq_right (fun e => hne (Fin.ext e))] at h'
      omega
    · intro p hp
      obtain ⟨r, hrem, hrQ⟩ := exists_removeCorner_eq (mem_filter.1 hp).2
      obtain ⟨hadd, heq, hlt⟩ := addCorner_of_removeCorner hrem hrQ
      exact ⟨⟨r, hlt⟩, mem_filter.2 ⟨mem_univ _, hadd⟩,
        (toPartition_congr heq _ (YoungDiagram.card_ofPartition p)).trans
          YoungDiagram.toPartition_ofPartition⟩
    · intro r hr
      rw [YoungDiagram.ofPartition_toPartition]
  have hreal : ((∑ p ∈ univ.filter (fun p : Nat.Partition (n + 1) =>
      Q ∈ removableSubdiagrams (YoungDiagram.ofPartition p)),
      sytCount (YoungDiagram.ofPartition p) : ℕ) : ℝ) = ((n + 1) * sytCount Q : ℕ) := by
    rw [Nat.cast_sum, Finset.sum_congr rfl fun p _ => sytCount_eq_hookDim _, ← hbij,
      Finset.sum_filter]
    have := sum_hookDim_addCorner Q
    rw [hQc] at this
    rw [this]
    push_cast
    rw [sytCount_eq_hookDim]
  exact_mod_cast hreal

theorem finrank_spechtSpace_pos (p : Nat.Partition n) : 0 < Module.finrank ℂ (spechtSpace p) := by
  refine Nat.pos_of_ne_zero fun h0 => spechtChar_one_ne_zero' p ?_
  rw [spechtChar_one_eq_finrank', h0, Nat.cast_zero]

theorem finrank_eq_sum_resMult (p : Nat.Partition (n + 1)) :
    Module.finrank ℂ (spechtSpace p) =
      ∑ q, resMult p q * Module.finrank ℂ (spechtSpace q) := by
  have h := spechtChar_one_eq_sum p
  simp_rw [spechtChar_one_eq_finrank'] at h
  exact_mod_cast h

theorem sum_resMult_mul_finrank (q : Nat.Partition n) :
    ∑ p : Nat.Partition (n + 1), resMult p q * Module.finrank ℂ (spechtSpace p) =
      (n + 1) * Module.finrank ℂ (spechtSpace q) := by
  have h := sum_resMult_mul_spechtChar_one q
  simp_rw [spechtChar_one_eq_finrank'] at h
  exact_mod_cast h

open Classical in
theorem branching_step
    (ih : ∀ q : Nat.Partition n,
      Module.finrank ℂ (spechtSpace q) = sytCount (YoungDiagram.ofPartition q)) :
    (∀ p : Nat.Partition (n + 1),
      Module.finrank ℂ (spechtSpace p) = sytCount (YoungDiagram.ofPartition p)) ∧
    ∀ (p : Nat.Partition (n + 1)) (q : Nat.Partition n), resMult p q =
      if YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p) then 1
      else 0 := by
  -- `f^p ≥ #SYT(p)`
  have hge : ∀ p : Nat.Partition (n + 1), sytCount (YoungDiagram.ofPartition p) ≤
      Module.finrank ℂ (spechtSpace p) := by
    intro p
    rw [sytCount_eq_sum_cover, finrank_eq_sum_resMult, Finset.sum_filter]
    refine Finset.sum_le_sum fun q _ => ?_
    split_ifs with hq
    · rw [← ih q]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (resMult_ne_zero hq))
    · exact Nat.zero_le _
  -- the chain of inequalities for each `q`
  have hchain : ∀ q : Nat.Partition n,
      (∀ p : Nat.Partition (n + 1),
        YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p) →
        Module.finrank ℂ (spechtSpace p) = sytCount (YoungDiagram.ofPartition p)) ∧
      ∀ p : Nat.Partition (n + 1), resMult p q * Module.finrank ℂ (spechtSpace p) =
        if YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p) then
          Module.finrank ℂ (spechtSpace p) else 0 := by
    intro q
    set A : Nat.Partition (n + 1) → ℕ := fun p =>
      if YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p) then
        sytCount (YoungDiagram.ofPartition p) else 0 with hAdef
    set B : Nat.Partition (n + 1) → ℕ := fun p =>
      if YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p) then
        Module.finrank ℂ (spechtSpace p) else 0 with hBdef
    have h1 : ∀ p ∈ (univ : Finset (Nat.Partition (n + 1))), A p ≤ B p := fun p _ => by
      simp only [hAdef, hBdef]
      split_ifs
      · exact hge p
      · exact le_rfl
    have h2 : ∀ p ∈ (univ : Finset (Nat.Partition (n + 1))),
        B p ≤ resMult p q * Module.finrank ℂ (spechtSpace p) := fun p _ => by
      simp only [hBdef]
      split_ifs with hpq
      · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (resMult_ne_zero hpq))
      · exact Nat.zero_le _
    have hA : ∑ p, A p =
        ∑ p : Nat.Partition (n + 1), resMult p q * Module.finrank ℂ (spechtSpace p) := by
      rw [hAdef, ← Finset.sum_filter, sum_cover_sytCount, sum_resMult_mul_finrank, ih]
    have hS1 := Finset.sum_le_sum h1
    have hS2 := Finset.sum_le_sum h2
    have e1 : ∑ p, A p = ∑ p, B p := le_antisymm hS1 (hA ▸ hS2)
    have e2 : ∑ p, B p =
        ∑ p : Nat.Partition (n + 1), resMult p q * Module.finrank ℂ (spechtSpace p) :=
      le_antisymm hS2 (hA ▸ hS1)
    refine ⟨fun p hp => ?_, fun p => ?_⟩
    · have := (Finset.sum_eq_sum_iff_of_le h1).1 e1 p (mem_univ _)
      simp only [hAdef, hBdef] at this
      rw [ite_eq_left hp, ite_eq_left hp] at this
      exact this.symm
    · exact ((Finset.sum_eq_sum_iff_of_le h2).1 e2 p (mem_univ _)).symm
  refine ⟨fun p => ?_, fun p q => ?_⟩
  · -- `p` covers some `q`
    have hpos := sytCount_pos (YoungDiagram.ofPartition p)
    rw [sytCount_eq_sum_cover] at hpos
    obtain ⟨q, hq, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact (hchain q).1 p (mem_filter.1 hq).2
  · have h := (hchain q).2 p
    have hd := finrank_spechtSpace_pos p
    split_ifs with hpq
    · rw [ite_eq_left hpq] at h
      exact (Nat.mul_eq_right hd.ne').1 h
    · rw [ite_eq_right hpq] at h
      exact (mul_eq_zero.1 h).resolve_right hd.ne'

theorem finrank_spechtSpace_zero (p : Nat.Partition 0) :
    Module.finrank ℂ (spechtSpace p) = sytCount (YoungDiagram.ofPartition p) := by
  have hsum := sum_spechtDim_sq (n := 0)
  rw [Nat.factorial_zero] at hsum
  have hle : Module.finrank ℂ (spechtSpace p) ^ 2 ≤ 1 := by
    refine le_of_le_of_eq ?_ hsum
    exact Finset.single_le_sum (f := fun p => Module.finrank ℂ (spechtSpace p) ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hpos := finrank_spechtSpace_pos p
  have hbot : YoungDiagram.ofPartition p = ⊥ :=
    eq_bot_of_card_eq_zero (YoungDiagram.card_ofPartition p)
  rw [hbot, sytCount_bot]
  rcases Nat.lt_or_ge (Module.finrank ℂ (spechtSpace p)) 2 with h | h
  · omega
  · nlinarith

/-- **The dimension of the Specht module** `V^p` is the number of standard Young tableaux of shape
`p`. -/
theorem spechtDim_eq_sytCount : ∀ {n : ℕ} (p : Nat.Partition n),
    Module.finrank ℂ (spechtSpace p) = sytCount (YoungDiagram.ofPartition p)
  | 0, p => finrank_spechtSpace_zero p
  | _ + 1, p => (branching_step fun q => spechtDim_eq_sytCount q).1 p

theorem spechtChar_one_eq_sytCount (p : Nat.Partition n) :
    spechtChar p 1 = (sytCount (YoungDiagram.ofPartition p) : ℂ) := by
  rw [spechtChar_one_eq_finrank', spechtDim_eq_sytCount]

/-- **Hook length formula for the Specht characters**: `χ^p(1) = n! / ∏ h(c)`. -/
theorem spechtChar_one_eq_hookDim (p : Nat.Partition n) :
    spechtChar p 1 = (hookDim (YoungDiagram.ofPartition p) : ℂ) := by
  rw [spechtChar_one_eq_sytCount, ← sytCount_eq_hookDim]
  push_cast
  rfl

open Classical in
/-- **Young's branching rule**: `V^q` occurs in `Res^{S_{n+1}}_{S_n} V^p` with multiplicity one if
`q ⋖ p` in Young's lattice and zero otherwise. -/
theorem res_one_mult_eq (p : Nat.Partition (n + 1)) (q : Nat.Partition n) :
    resMult p q =
      if YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p) then 1
      else 0 :=
  (branching_step fun q => spechtDim_eq_sytCount q).2 p q

open Classical in
/-- Young's branching rule for characters: `χ^p|_{S_n} = ∑_{q ⋖ p} χ^q`. -/
theorem spechtChar_embedPerm_eq_sum_cover (p : Nat.Partition (n + 1)) (σ : Perm (Fin n)) :
    spechtChar p (embedPerm (Nat.le_succ n) σ) =
      ∑ q ∈ univ.filter (fun q : Nat.Partition n =>
        YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p)),
        spechtChar q σ := by
  rw [spechtChar_embedPerm_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [res_one_mult_eq]
  split_ifs <;> simp

theorem eq_of_le_of_card_eq {μ ν : YoungDiagram} (h : μ ≤ ν) (hc : μ.card = ν.card) : μ = ν := by
  have hsub : μ.cells ⊆ ν.cells := fun x hx =>
    (YoungDiagram.mem_cells _).2 (h ((YoungDiagram.mem_cells _).1 hx))
  have heq : μ.cells = ν.cells := Finset.eq_of_subset_of_card_le hsub (le_of_eq hc.symm)
  exact SetLike.ext fun x => by rw [← YoungDiagram.mem_cells, heq, YoungDiagram.mem_cells]

open Classical in
theorem skewSYTCount_eq_sum_cover (p : Nat.Partition (n + 1)) (M : YoungDiagram)
    (hM : M.card ≤ n) :
    skewSYTCount (YoungDiagram.ofPartition p) M =
      ∑ q ∈ univ.filter (fun q : Nat.Partition n =>
        YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p)),
        skewSYTCount (YoungDiagram.ofPartition q) M := by
  by_cases hle : M ≤ YoungDiagram.ofPartition p
  · have hne : M ≠ YoungDiagram.ofPartition p := fun h => by
      have := YoungDiagram.card_ofPartition p
      rw [← h] at this
      omega
    rw [skewSYTCount_of_lt hle hne, Finset.sum_filter_of_ne fun ν' _ h => by
      by_contra hc; exact h (skewSYTCount_of_not_le hc)]
    rw [sum_removableSubdiagrams_eq_sum_cover]
  · rw [skewSYTCount_of_not_le hle]
    refine (Finset.sum_eq_zero fun q hq => skewSYTCount_of_not_le fun h => hle ?_).symm
    exact h.trans (mem_removableSubdiagrams.1 (mem_filter.1 hq).2).1

/-- **Iterated Young branching**: for `k ≤ n`, the multiplicity of `V^μ` in
`Res^{S_n}_{S_k} V^p` is the number `f^{p/μ}` of standard Young tableaux of skew shape `p / μ`. -/
theorem res_k_mult_eq_skewSYTCount {k : ℕ} (hk : k ≤ n) (p : Nat.Partition n)
    (μ : Nat.Partition k) :
    (k.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin k), spechtChar p (embedPerm hk σ) * spechtChar μ σ⁻¹ =
      (skewSYTCount (YoungDiagram.ofPartition p) (YoungDiagram.ofPartition μ) : ℂ) := by
  induction n, hk using Nat.le_induction with
  | base =>
    simp_rw [embedPerm_refl]
    rw [spechtChar_orthonormal]
    by_cases hpμ : p = μ
    · rw [ite_eq_left hpμ, hpμ, skewSYTCount_self, Nat.cast_one]
    · rw [ite_eq_right hpμ, skewSYTCount_of_not_le, Nat.cast_zero]
      intro hle
      exact hpμ (ofPartition_injective (eq_of_le_of_card_eq hle
        (by rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition])).symm)
  | succ m hkm ih =>
    classical
    have hM : (YoungDiagram.ofPartition μ).card ≤ m := by
      rw [YoungDiagram.card_ofPartition]; exact hkm
    have hsplit : ∀ σ : Perm (Fin k), spechtChar p (embedPerm (hkm.trans (Nat.le_succ m)) σ) =
        ∑ q ∈ univ.filter (fun q : Nat.Partition m =>
          YoungDiagram.ofPartition q ∈ removableSubdiagrams (YoungDiagram.ofPartition p)),
          spechtChar q (embedPerm hkm σ) := fun σ => by
      rw [← embedPerm_embedPerm hkm (Nat.le_succ m), spechtChar_embedPerm_eq_sum_cover]
    have hproof : (hkm.trans (Nat.le_succ m)) = Nat.le_succ_of_le hkm := rfl
    rw [← hproof]
    simp_rw [hsplit, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [ih, skewSYTCount_eq_sum_cover p _ hM]
    push_cast
    rfl

end Branching

/-! ### An elementary bound on the partition numbers -/

section PartitionCount

/-- The multiplicity vector of a partition of `k`: entry `i` counts the parts equal to `i + 1`. -/
@[expose] def partCounts {k : ℕ} (p : Nat.Partition k) (i : Fin k) : ℕ :=
  p.parts.count (i.val + 1)

theorem Nat.Partition.le_of_mem_parts {k : ℕ} (p : Nat.Partition k) {v : ℕ} (hv : v ∈ p.parts) :
    v ≤ k :=
  p.parts_sum ▸ Multiset.le_sum_of_mem hv

theorem card_parts_le {k : ℕ} (p : Nat.Partition k) : Multiset.card p.parts ≤ k := by
  have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun x hx => p.parts_pos hx
  rw [smul_eq_mul, mul_one, p.parts_sum] at this
  exact this

theorem sum_partCounts {k : ℕ} (p : Nat.Partition k) :
    ∑ i : Fin k, (i.val + 1) * partCounts p i = k := by
  classical
  have hsub : p.parts.toFinset ⊆ univ.image fun i : Fin k => i.val + 1 := by
    intro v hv
    rw [Multiset.mem_toFinset] at hv
    have h1 := p.parts_pos hv
    have h2 := p.le_of_mem_parts hv
    exact mem_image.2 ⟨⟨v - 1, by omega⟩, mem_univ _, by simp only; omega⟩
  have h := Finset.sum_multiset_count_of_subset p.parts _ hsub
  rw [p.parts_sum, Finset.sum_image fun a _ b _ hab => Fin.ext (by simpa using hab)] at h
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h.symm
  rw [smul_eq_mul, mul_comm]
  rfl

theorem partCounts_injective {k : ℕ} : Function.Injective (partCounts (k := k)) := by
  intro p q h
  refine Nat.Partition.ext (Multiset.ext.2 fun v => ?_)
  by_cases hv0 : v = 0
  · subst hv0
    rw [Multiset.count_eq_zero.2 fun h => (p.parts_pos h).ne' rfl,
      Multiset.count_eq_zero.2 fun h => (q.parts_pos h).ne' rfl]
  by_cases hvk : k < v
  · rw [Multiset.count_eq_zero.2 fun h => absurd (p.le_of_mem_parts h) (by omega),
      Multiset.count_eq_zero.2 fun h => absurd (q.le_of_mem_parts h) (by omega)]
  have := congrFun h ⟨v - 1, by omega⟩
  simp only [partCounts] at this
  rwa [show v - 1 + 1 = v by omega] at this

theorem geom_sum_le_inv {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) :
    ∑ a ∈ range N, y ^ a ≤ (1 - y)⁻¹ := by
  have h := geom_sum_mul y N
  have hpos : 0 < 1 - y := by linarith
  have h2 : (∑ a ∈ range N, y ^ a) * (1 - y) = 1 - y ^ N := by linear_combination -h
  calc ∑ a ∈ range N, y ^ a = ((∑ a ∈ range N, y ^ a) * (1 - y)) / (1 - y) := by
        field_simp
    _ = (1 - y ^ N) / (1 - y) := by rw [h2]
    _ ≤ 1 / (1 - y) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hy0 N]) hpos.le
    _ = (1 - y)⁻¹ := one_div _

/-- The generating-function bound `p(k) x^k ≤ ∏_{m=1}^k (1 - x^m)⁻¹` for `0 ≤ x < 1`. -/
theorem card_partition_mul_pow_le (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (Fintype.card (Nat.Partition k) : ℝ) * x ^ k ≤ ∏ i : Fin k, (1 - x ^ (i.val + 1))⁻¹ := by
  classical
  have hy : ∀ i : Fin k, 0 ≤ x ^ (i.val + 1) ∧ x ^ (i.val + 1) < 1 := fun i =>
    ⟨pow_nonneg hx0 _, pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero _)⟩
  have h1 : ∏ i : Fin k, ∑ a ∈ range (k + 1), (x ^ (i.val + 1)) ^ a ≤
      ∏ i : Fin k, (1 - x ^ (i.val + 1))⁻¹ :=
    Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun a _ => pow_nonneg (hy i).1 a)
      fun i _ => geom_sum_le_inv (hy i).1 (hy i).2 _
  rw [Finset.prod_univ_sum] at h1
  set S := (Fintype.piFinset fun _ : Fin k => range (k + 1)).filter
    fun f => ∑ i : Fin k, (i.val + 1) * f i = k with hS
  have h2 : ∑ f ∈ S, ∏ i : Fin k, (x ^ (i.val + 1)) ^ f i ≤
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k => range (k + 1)),
        ∏ i : Fin k, (x ^ (i.val + 1)) ^ f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun f _ _ => Finset.prod_nonneg fun i _ => pow_nonneg (hy i).1 _
  have h3 : ∑ f ∈ S, ∏ i : Fin k, (x ^ (i.val + 1)) ^ f i = (S.card : ℝ) * x ^ k := by
    rw [Finset.sum_congr rfl fun f hf => (show ∏ i : Fin k, (x ^ (i.val + 1)) ^ f i = x ^ k by
      simp_rw [← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum, (mem_filter.1 hf).2]), Finset.sum_const, nsmul_eq_mul]
  have h4 : Fintype.card (Nat.Partition k) ≤ S.card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn partCounts (fun p _ => ?_)
      (fun p _ q _ h => partCounts_injective h)
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 ?_, sum_partCounts p⟩
    exact Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans (card_parts_le p))
  calc (Fintype.card (Nat.Partition k) : ℝ) * x ^ k ≤ (S.card : ℝ) * x ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (pow_nonneg hx0 k)
    _ ≤ _ := h3 ▸ h2.trans h1

/-- `∑_{m=1}^k log (1 - e^{-tm})⁻¹ ≤ π² / (6 t)` for `t > 0`. -/
theorem sum_neg_log_le (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ i : Fin k, -Real.log (1 - Real.exp (-t) ^ (i.val + 1)) ≤ Real.pi ^ 2 / (6 * t) := by
  have hx0 : 0 < Real.exp (-t) := Real.exp_pos _
  have hx1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hterm : ∀ i : Fin k, HasSum
      (fun j : ℕ => (Real.exp (-t) ^ (i.val + 1)) ^ (j + 1) / (j + 1))
      (-Real.log (1 - Real.exp (-t) ^ (i.val + 1))) := fun i =>
    Real.hasSum_pow_div_log_of_abs_lt_one (by
      rw [abs_of_nonneg (pow_nonneg hx0.le _)]
      exact pow_lt_one₀ hx0.le hx1 (Nat.succ_ne_zero _))
  have hsum := hasSum_sum (s := univ) fun i _ => hterm i
  have hzeta : HasSum (fun j : ℕ => 1 / (t * ((j : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / (6 * t)) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Nat.cast_add,
      Nat.cast_one] at h
    have h' := h.mul_left (1 / t)
    convert h' using 1
    · funext j
      field_simp
    · field_simp
      ring
  refine hasSum_le (fun j => ?_) hsum hzeta
  -- the term `j`
  set z := Real.exp (-t) ^ (j + 1) with hz
  have hz0 : 0 < z := pow_pos hx0 _
  have hzexp : z = Real.exp (-(t * (j + 1))) := by
    rw [hz, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hz1 : z < 1 := by rw [hzexp]; exact Real.exp_lt_one_iff.2 (by nlinarith)
  have hgeo : ∑ i : Fin k, z ^ (i.val + 1) ≤ z / (1 - z) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => z ^ (i + 1)) k]
    simp_rw [pow_succ', ← Finset.mul_sum]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv hz0.le hz1 k) hz0.le
  have hs : z / (1 - z) ≤ 1 / (t * (j + 1)) := by
    have hpos : 0 < t * ((j : ℝ) + 1) := by positivity
    have he := Real.add_one_le_exp (t * (j + 1))
    have hzinv : z * Real.exp (t * (j + 1)) = 1 := by
      rw [hzexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [div_le_div_iff₀ (by linarith) hpos]
    nlinarith
  have hrw : ∑ i : Fin k, (Real.exp (-t) ^ (i.val + 1)) ^ (j + 1) / ((j : ℝ) + 1) =
      (∑ i : Fin k, z ^ (i.val + 1)) / ((j : ℝ) + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz, ← pow_mul, ← pow_mul, mul_comm]
  rw [hrw, div_le_iff₀ (by positivity)]
  calc ∑ i : Fin k, z ^ (i.val + 1) ≤ 1 / (t * (j + 1)) := hgeo.trans hs
    _ = 1 / (t * ((j : ℝ) + 1) ^ 2) * ((j : ℝ) + 1) := by field_simp

/-- **Partition-number bound** `p(k) ≤ e^{π √(2k/3)}`. -/
theorem card_partition_le_exp (k : ℕ) :
    (Fintype.card (Nat.Partition k) : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) / 3)) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [Fintype.card_unique]
  set s := Real.sqrt (6 * (k : ℝ)) with hs
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = 6 * k := Real.sq_sqrt (by positivity)
  set t := Real.pi / s with ht
  have ht0 : 0 < t := div_pos Real.pi_pos hs0
  have hgen := card_partition_mul_pow_le k (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.2 (by linarith))
  have hprod : ∏ i : Fin k, (1 - Real.exp (-t) ^ (i.val + 1))⁻¹ =
      Real.exp (∑ i : Fin k, -Real.log (1 - Real.exp (-t) ^ (i.val + 1))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hlt : Real.exp (-t) ^ (i.val + 1) < 1 :=
      pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) (Nat.succ_ne_zero _)
    rw [Real.exp_neg (Real.log _), Real.exp_log (by linarith)]
  rw [hprod] at hgen
  have hlog := sum_neg_log_le k ht0
  have hpow : Real.exp (-t) ^ k = Real.exp (-(t * k)) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [hpow] at hgen
  have h1 : (Fintype.card (Nat.Partition k) : ℝ) ≤
      Real.exp (Real.pi ^ 2 / (6 * t)) * Real.exp (t * k) := by
    have h2 := hgen.trans (Real.exp_le_exp.2 hlog)
    have h3 : Real.exp (-(t * k)) * Real.exp (t * k) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (t * k), Real.exp_pos (-(t * k))]
  rw [← Real.exp_add] at h1
  refine h1.trans (le_of_eq (congrArg Real.exp ?_))
  have hsq : Real.sqrt (2 * (k : ℝ) / 3) = s / 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    nlinarith
  rw [hsq, ht]
  field_simp
  nlinarith

end PartitionCount

/-! ### Support-`k` derangement sums -/

section Derangement

variable {n : ℕ}

/-- The Frobenius norm `‖E‖_F = (∑_{i,j} |E_{ij}|²)^{1/2}`. -/
@[expose] noncomputable def frobNorm {m : Type*} [Fintype m] (E : Matrix m m ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖E i j‖ ^ 2)

/-- The support-`k` derangement sum
`T_k = (f^p)⁻¹ ∑_{|supp σ| = k} χ^p(σ) ∏_{i ∈ supp σ} E_{i σ(i)}`. -/
@[expose] noncomputable def derangSum (p : Nat.Partition n) (E : Matrix (Fin n) (Fin n) ℂ)
    (k : ℕ) : ℂ :=
  (spechtChar p 1)⁻¹ * ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ.supportFinset.card = k),
    spechtChar p σ * ∏ i ∈ σ.supportFinset, E i (σ i)

theorem prod_one_add_of_diag_eq_zero (E : Matrix (Fin n) (Fin n) ℂ) (hE : ∀ i, E i i = 0)
    (σ : Perm (Fin n)) :
    ∏ i, (1 + E) i (σ i) = ∏ i ∈ σ.supportFinset, E i (σ i) := by
  rw [← Finset.prod_subset (Finset.subset_univ σ.supportFinset) fun i _ hi => by
    rw [Perm.notMem_supportFinset_iff] at hi
    rw [hi, Matrix.add_apply, Matrix.one_apply_eq, hE, add_zero]]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Perm.mem_supportFinset_iff] at hi
  rw [Matrix.add_apply, Matrix.one_apply_ne (Ne.symm hi), zero_add]

/-- The expansion `I_p(1 + E) = 1 + ∑_{k=2}^n T_k` for a matrix `E` with zero diagonal. -/
theorem normImmanant_one_add_eq_sum_derangSum (p : Nat.Partition n)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : ∀ i, E i i = 0) :
    normImmanant p (1 + E) = 1 + ∑ k ∈ Finset.Icc 2 n, derangSum p E k := by
  set F : ℕ → ℂ := fun k => ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ.supportFinset.card = k),
    spechtChar p σ * ∏ i ∈ σ.supportFinset, E i (σ i) with hF
  have hsum : ∑ σ : Perm (Fin n), spechtChar p σ * ∏ i, (1 + E) i (σ i) =
      ∑ k ∈ range (n + 1), F k := by
    simp_rw [prod_one_add_of_diag_eq_zero E hE]
    exact (Finset.sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin n) => σ.supportFinset.card)
      (t := range (n + 1)) (fun σ _ => mem_range.2 (Nat.lt_succ_of_le
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))) _).symm
  have hF1 : F 1 = 0 := Finset.sum_eq_zero fun σ hσ =>
    absurd (mem_filter.1 hσ).2 (Perm.card_supportFinset_ne_one σ)
  have hF0 : F 0 = spechtChar p 1 := by
    rw [hF]
    simp only
    rw [Finset.sum_eq_single (1 : Perm (Fin n))]
    · simp
    · intro σ hσ hne
      exact absurd (Perm.supportFinset_eq_empty_iff.1 (Finset.card_eq_zero.1 (mem_filter.1 hσ).2))
          hne
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ _, by simp⟩) h
  have hsplit : ∑ k ∈ range (n + 1), F k = F 0 + ∑ k ∈ Finset.Icc 2 n, F k := by
    rw [← Finset.sum_filter_add_sum_filter_not (range (n + 1)) (fun k => 2 ≤ k)]
    have h1 : (range (n + 1)).filter (fun k => 2 ≤ k) = Finset.Icc 2 n := by
      ext k; simp only [mem_filter, mem_range, Finset.mem_Icc]; omega
    have h2 : ∑ k ∈ (range (n + 1)).filter (fun k => ¬2 ≤ k), F k = F 0 := by
      rw [Finset.sum_eq_single 0]
      · intro k hk hk0
        have : k = 1 := by simp only [mem_filter, mem_range] at hk; omega
        rw [this, hF1]
      · intro h
        exact absurd (mem_filter.2 ⟨mem_range.2 (Nat.succ_pos n), by omega⟩) h
    rw [h1, h2, add_comm]
  rw [normImmanant, hsum, hsplit, hF0, mul_add, inv_mul_cancel₀ (spechtChar_one_ne_zero' p),
    Finset.mul_sum]
  rfl

end Derangement

end Lieb
