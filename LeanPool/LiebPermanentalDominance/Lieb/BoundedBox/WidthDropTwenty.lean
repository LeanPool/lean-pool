/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.TwoRowAndPieriCone
public import LeanPool.LiebPermanentalDominance.Lieb.PermCap.FlagAndSquarefree

import all LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurPoly
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Two-row dominance, the horizontal Pieri rule, and Pieri-cone positivity

This file proves three pieces of the bounded-box programme in `paper/paper.tex`:

* **two-row dominance** (James–Liebeck 1987). The explicit sum of squares in
  `paper/paper.tex` proves `I_λ(A) ≤ per(A)` for every partition `λ` with at most two rows and
  every positive semidefinite `A`;
* the **horizontal Pieri rule** in `ℂ[S_{t+p}]`: `Tr_{V^ν}(e_β e_p) = f^β` if `ν / β` is a
  horizontal strip and `0` otherwise;
* **positivity and balance of the Pieri cone columns** `c_k(ν) = f^ν Tr_{V^ν}(e_β e_p E_k) / f^β`:
  `∑_ν c_k(ν) I_ν(A) ≥ 0` for positive semidefinite `A`, and `∑_ν c_k(ν) = 0` for `k ≥ 1`.

It does **not** prove the Jucys–Murphy eigenvalue of `e_β e_p F_z e_p` on `V^ν`, the rational
identity in `paper/paper.tex`, the `C_* = 20` functional in `paper/paper.tex`, or
the width-drop theorem and its consequence `I_λ ≤ per` for wide diagrams.

## Proof of two-row dominance

* `sum_star_mul_comp_perm_nonneg_of_symm`: for a product tensor `u ⊗ w` across a cut with `u`, `w`
  symmetric, `⟨u ⊗ w, σ (u ⊗ w)⟩ ≥ 0` for **every** `σ`, since `σ` is a matching permutation times
  a block permutation. Symmetrizing `⊗ v_i` over the block subgroup gives
  `sum_crossCount_mul_prod_nonneg`: `∑_σ F(#crossings) ∏ B_{i,σ i} ≥ 0` for any `F ≥ 0`.
* The character identity is proved on the two-letter tensor space `(ℂ²)^{⊗ n}`:
  on the weight space of words with `r` letters `1`, the central projector `Z_λ` has entries
  `Z(f₀,f₀) (-1)^s / C(n - r, s)` (`centralProj_two_apply`), by permutation invariance, the
  commutation of `Z_λ` with the lowering operator (`sum_tensorAction_update`), and the vanishing
  of `Z_λ` on the weight-`(r - 1)` space (a Kostka number `0`). The isotypic trace formula
  `trace_centralProj_mul_mul_permTensorMat` turns this into
  `spechtChar_mul_card_eq_twoRow`: `χ^λ(σ)/f^λ` is the average over `r`-subsets `J` of
  `(-1)^t / C(n - r, t)`, `t = |J \ σ⁻¹ J|`.

## Main results

* `Lieb.normImmanant_le_permanent_of_colLen_le_two`: two-row dominance.
* `Lieb.spechtChar_mul_card_eq_twoRow`: the two-row character as an average over cuts.
* `Lieb.sum_spechtChar_mul_spechtChar_mul`, `Lieb.sum_spechtChar_mul_spechtChar_eq_card`:
  convolution and column orthogonality of the irreducible characters.
* `Lieb.trace_centralProj_mul_mul_permTensorMat`, `Lieb.trace_centralProj_mul_weightProj`: the
  isotypic trace formula and Young's rule for the central projectors.
* `Lieb.eq_zero_of_sum_schurPoly`: linear independence of Schur polynomials in `d ≥ n` variables.
* `Lieb.trace_centralIdempotent_mul_symIdemRight`: the horizontal Pieri rule.
* `Lieb.pieriCone_immanant_nonneg`, `Lieb.sum_pieriCoeff_eq_zero`: positivity and balance of the
  Pieri cone columns.
-/

public section

namespace Lieb

open Equiv MonoidAlgebra Matrix Finset
open scoped ComplexOrder

/-! ### Positivity for block-symmetric product tensors -/

section BlockSymmetric

variable {t p d : ℕ}

/-- A permutation sends as many left positions to the right block as right positions to the left
block. -/
theorem card_left_to_right_eq (τ : Perm (Fin (t + p))) :
    #{l : Fin t | t ≤ (τ (Fin.castAdd p l) : ℕ)} = #{j : Fin p | (τ (Fin.natAdd t j) : ℕ) < t} := by
  have hsum : ∑ x : Fin (t + p), (if (τ x : ℕ) < t then 1 else 0 : ℕ) = t := by
    rw [Equiv.sum_comp τ (fun y : Fin (t + p) => if (y : ℕ) < t then 1 else 0), Fin.sum_univ_add]
    simp
  rw [Fin.sum_univ_add] at hsum
  have h2 : ∑ l : Fin t, (if (τ (Fin.castAdd p l) : ℕ) < t then 1 else 0 : ℕ) +
      #{l : Fin t | t ≤ (τ (Fin.castAdd p l) : ℕ)} = t := by
    rw [card_filter, ← sum_add_distrib]
    trans ∑ _l : Fin t, 1
    · exact sum_congr rfl fun l _ => by split_ifs <;> omega
    · simp
  simp only [card_filter] at h2 ⊢
  omega

/-- **Positivity for block-symmetric product tensors.** If `u` is symmetric under `S_t` and `w`
under `S_p`, then for the product tensor `X = u ⊗ w` across the cut `Fin (t + p)` and every
permutation `σ`, the overlap `⟨X, σ X⟩` is a nonnegative real number. Indeed `σ = π h` with `π` a
matching permutation and `h` in the block subgroup `S_t × S_p`, which fixes `X`. -/
theorem sum_star_mul_comp_perm_nonneg_of_symm (u : (Fin t → Fin d) → ℂ)
    (w : (Fin p → Fin d) → ℂ) (hu : ∀ (α : Perm (Fin t)) a, u (a ∘ α) = u a)
    (hw : ∀ (β : Perm (Fin p)) b, w (b ∘ β) = w b) (σ : Perm (Fin (t + p))) :
    0 ≤ ∑ f : Fin (t + p) → Fin d,
      star (u (f ∘ Fin.castAdd p) * w (f ∘ Fin.natAdd t)) *
        (u (f ∘ σ ∘ Fin.castAdd p) * w (f ∘ σ ∘ Fin.natAdd t)) := by
  classical
  set K : Finset (Fin t) := {l : Fin t | t ≤ (σ⁻¹ (Fin.castAdd p l) : ℕ)} with hK
  set R : Finset (Fin p) := {j : Fin p | (σ⁻¹ (Fin.natAdd t j) : ℕ) < t} with hR
  have hc : R.card = K.card := (card_left_to_right_eq σ⁻¹).symm
  set e : Fin K.card ↪ Fin p := (R.orderEmbOfFin hc).toEmbedding with he
  set g := K.orderEmbOfFin rfl
  set π := matchPerm K e with hπ
  have hs := swapProd_spec (t := t) (p := p) g e g.injective e.injective
  set h : Perm (Fin (t + p)) := π⁻¹ * σ with hh
  have hσ : σ = π * h := by rw [hh, ← mul_assoc, mul_inv_cancel, one_mul]
  -- `h` keeps the left block
  have hL : ∀ l : Fin t, (h (Fin.castAdd p l) : ℕ) < t := by
    intro l
    rw [hh, Perm.mul_apply]
    by_cases hlt : (σ (Fin.castAdd p l) : ℕ) < t
    · set l' : Fin t := ⟨σ (Fin.castAdd p l), hlt⟩
      have hy : σ (Fin.castAdd p l) = Fin.castAdd p l' := Fin.ext rfl
      have hl' : l' ∉ K := by
        rw [hK, mem_filter, not_and, not_le]
        intro _
        rw [← hy]
        simp
      have hfix : π (Fin.castAdd p l') = Fin.castAdd p l' :=
        hs.1 l' fun i hi => hl' (hi ▸ K.orderEmbOfFin_mem rfl i)
      rw [hy, Perm.inv_eq_iff_eq.2 hfix.symm]
      simp
    · rw [not_lt] at hlt
      set j : Fin p := ⟨(σ (Fin.castAdd p l) : ℕ) - t, by omega⟩
      have hy : σ (Fin.castAdd p l) = Fin.natAdd t j := Fin.ext (by simp [j]; omega)
      have hj : j ∈ R := by
        rw [hR, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [← hy]
        simp
      have hjr : j ∈ Set.range (R.orderEmbOfFin hc) := by
        rw [Finset.range_orderEmbOfFin]
        exact hj
      obtain ⟨i, hi⟩ := hjr
      have hmove : π (Fin.castAdd p (g i)) = Fin.natAdd t j := by
        rw [hπ, matchPerm, hs.2 i]
        simp [e, hi]
      rw [hy, Perm.inv_eq_iff_eq.2 hmove.symm]
      simp
  -- the induced permutation of the left block
  let α0 : Fin t → Fin t := fun l => ⟨h (Fin.castAdd p l), hL l⟩
  have hα0 : Function.Injective α0 := by
    intro a b hab
    have hv := congrArg Fin.val hab
    have : h (Fin.castAdd p a) = h (Fin.castAdd p b) := Fin.ext hv
    exact Fin.castAdd_injective _ _ (h.injective this)
  let α : Perm (Fin t) := Equiv.ofBijective α0 (Finite.injective_iff_bijective.1 hα0)
  have hα : ∀ l, h (Fin.castAdd p l) = Fin.castAdd p (α l) := fun l => Fin.ext rfl
  have hR' : ∀ j : Fin p, t ≤ (h (Fin.natAdd t j) : ℕ) := by
    intro j
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨l, hl⟩ := α.surjective ⟨h (Fin.natAdd t j), hlt⟩
    have : h (Fin.castAdd p l) = h (Fin.natAdd t j) := by
      rw [hα, hl]
      rfl
    have h2 := congrArg Fin.val (h.injective this)
    simp at h2
    omega
  let β0 : Fin p → Fin p := fun j => ⟨(h (Fin.natAdd t j) : ℕ) - t, by
    have := (h (Fin.natAdd t j)).isLt
    have := hR' j
    omega⟩
  have hβ0 : Function.Injective β0 := by
    intro a b hab
    have h1 := congrArg Fin.val hab
    simp only [β0] at h1
    have : h (Fin.natAdd t a) = h (Fin.natAdd t b) := Fin.ext (by
      have := hR' a
      have := hR' b
      omega)
    exact Fin.natAdd_injective _ _ (h.injective this)
  let β : Perm (Fin p) := Equiv.ofBijective β0 (Finite.injective_iff_bijective.1 hβ0)
  have hβ : ∀ j, h (Fin.natAdd t j) = Fin.natAdd t (β j) := fun j => Fin.ext (by
    simp only [β, Equiv.ofBijective_apply, β0, Fin.val_natAdd]
    have := hR' j
    omega)
  have hcomp : ∀ f : Fin (t + p) → Fin d,
      u (f ∘ σ ∘ Fin.castAdd p) * w (f ∘ σ ∘ Fin.natAdd t) =
        u (f ∘ π ∘ Fin.castAdd p) * w (f ∘ π ∘ Fin.natAdd t) := by
    intro f
    have e1 : f ∘ σ ∘ Fin.castAdd p = (f ∘ π ∘ Fin.castAdd p) ∘ α := by
      funext l
      simp [hσ, hα]
    have e2 : f ∘ σ ∘ Fin.natAdd t = (f ∘ π ∘ Fin.natAdd t) ∘ β := by
      funext j
      simp [hσ, hβ]
    rw [e1, e2, hu, hw]
  simp_rw [hcomp]
  exact sum_star_mul_comp_matchPerm_nonneg u w K e

/-- The block permutation `α ⊕ β` of `Fin (t + p) = Fin t ⊔ Fin p`. -/
@[expose] def lrPerm (α : Perm (Fin t)) (β : Perm (Fin p)) : Perm (Fin (t + p)) :=
  finSumFinEquiv.permCongr (Perm.sumCongr α β)

@[simp]
theorem lrPerm_castAdd (α : Perm (Fin t)) (β : Perm (Fin p)) (l : Fin t) :
    lrPerm α β (Fin.castAdd p l) = Fin.castAdd p (α l) := by
  simp [lrPerm, Equiv.permCongr_apply]

@[simp]
theorem lrPerm_natAdd (α : Perm (Fin t)) (β : Perm (Fin p)) (j : Fin p) :
    lrPerm α β (Fin.natAdd t j) = Fin.natAdd t (β j) := by
  simp [lrPerm, Equiv.permCongr_apply]

theorem lrPerm_inv (α : Perm (Fin t)) (β : Perm (Fin p)) :
    (lrPerm α β)⁻¹ = lrPerm α⁻¹ β⁻¹ := by
  rw [inv_eq_iff_mul_eq_one]
  ext x
  induction x using Fin.addCases <;> simp [Perm.mul_apply]

theorem le_lrPerm_iff (α : Perm (Fin t)) (β : Perm (Fin p)) (x : Fin (t + p)) :
    t ≤ (lrPerm α β x : ℕ) ↔ t ≤ (x : ℕ) := by
  induction x using Fin.addCases with
  | left i =>
    simp only [lrPerm_castAdd, Fin.val_castAdd]
    have := (α i).isLt
    have := i.isLt
    constructor <;> intro <;> omega
  | right j => simp

/-- The number of positions of the left block `Fin t` that `σ` sends into the right block. -/
@[expose] def crossCount (σ : Perm (Fin (t + p))) : ℕ :=
  #{l : Fin t | t ≤ (σ (Fin.castAdd p l) : ℕ)}

theorem crossCount_lrPerm_mul_mul (α α' : Perm (Fin t)) (β β' : Perm (Fin p))
    (σ : Perm (Fin (t + p))) :
    crossCount (lrPerm α β * σ * lrPerm α' β') = crossCount σ := by
  simp only [crossCount, card_filter, Perm.mul_apply, lrPerm_castAdd, le_lrPerm_iff]
  exact Equiv.sum_comp α' (fun l => if t ≤ (σ (Fin.castAdd p l) : ℕ) then 1 else 0)

/-- `⟨X, σ X⟩` for a product vector `X = ⊗ v_i` is the monomial `∏ B_{i, σ i}` of its Gram
matrix. -/
theorem sum_star_tensorVec_mul_comp (v : Fin (t + p) → Fin d → ℂ) (σ : Perm (Fin (t + p))) :
    ∑ f : Fin (t + p) → Fin d, star (tensorVec v f) * tensorVec v (f ∘ σ) =
      ∏ i, ∑ r : Fin d, v i r * star (v (σ i) r) := by
  rw [← star_tensorVec_dotProduct_permTensorMat_mulVec v σ]
  simp only [dotProduct, Pi.star_apply, permTensorMat_mulVec_apply]

theorem sum_star_tensorVec_comp_mul_comp (v : Fin (t + p) → Fin d → ℂ)
    (h ρ h' : Perm (Fin (t + p))) :
    ∑ f : Fin (t + p) → Fin d, star (tensorVec v (f ∘ h)) * tensorVec v (f ∘ ρ ∘ h') =
      ∏ i, ∑ r : Fin d, v i r * star (v ((h⁻¹ * ρ * h') i) r) := by
  rw [← sum_star_tensorVec_mul_comp]
  refine Fintype.sum_equiv (h.arrowCongr (Equiv.refl (Fin d))).symm _ _ fun f => ?_
  congr 2
  funext i
  simp [Equiv.arrowCongr_apply]

/-- **Cut-weighted monomial sums are nonnegative.** For a Gram matrix `B` and any nonnegative
weight `F` of the number of crossings of the cut `Fin t ⊔ Fin p`,
`∑_σ F(crossCount σ) ∏_i B_{i, σ i} ≥ 0`. -/
theorem sum_crossCount_mul_prod_nonneg (v : Fin (t + p) → Fin d → ℂ) (F : ℕ → ℝ)
    (hF : ∀ k, 0 ≤ F k) :
    0 ≤ ∑ σ : Perm (Fin (t + p)), (F (crossCount σ) : ℂ) *
      ∏ i, ∑ r : Fin d, v i r * star (v (σ i) r) := by
  classical
  set X := tensorVec v with hX
  set u0 : (Fin t → Fin d) → ℂ := fun a => ∏ l, v (Fin.castAdd p l) (a l)
  set w0 : (Fin p → Fin d) → ℂ := fun b => ∏ j, v (Fin.natAdd t j) (b j)
  set U : (Fin t → Fin d) → ℂ := fun a => ∑ α : Perm (Fin t), u0 (a ∘ α)
  set W : (Fin p → Fin d) → ℂ := fun b => ∑ β : Perm (Fin p), w0 (b ∘ β)
  have hU : ∀ (α : Perm (Fin t)) a, U (a ∘ α) = U a := fun α a =>
    Equiv.sum_comp (Equiv.mulLeft α) (fun α' => u0 (a ∘ α'))
  have hW : ∀ (β : Perm (Fin p)) b, W (b ∘ β) = W b := fun β b =>
    Equiv.sum_comp (Equiv.mulLeft β) (fun β' => w0 (b ∘ β'))
  have hXf : ∀ (f : Fin (t + p) → Fin d) (α : Perm (Fin t)) (β : Perm (Fin p)),
      X (f ∘ lrPerm α β) = u0 (f ∘ Fin.castAdd p ∘ α) * w0 (f ∘ Fin.natAdd t ∘ β) := by
    intro f α β
    simp [hX, tensorVec, Fin.prod_univ_add, u0, w0]
  have hY : ∀ f : Fin (t + p) → Fin d,
      ∑ α : Perm (Fin t), ∑ β : Perm (Fin p), X (f ∘ lrPerm α β) =
        U (f ∘ Fin.castAdd p) * W (f ∘ Fin.natAdd t) := by
    intro f
    simp only [hXf, U, W, Finset.sum_mul_sum]
    rfl
  -- the overlap of the symmetrized vector
  have hover : ∀ σ : Perm (Fin (t + p)),
      ∑ f : Fin (t + p) → Fin d, star (U (f ∘ Fin.castAdd p) * W (f ∘ Fin.natAdd t)) *
        (U (f ∘ σ ∘ Fin.castAdd p) * W (f ∘ σ ∘ Fin.natAdd t)) =
      ∑ α : Perm (Fin t), ∑ β : Perm (Fin p), ∑ α' : Perm (Fin t), ∑ β' : Perm (Fin p),
        ∏ i, ∑ r : Fin d, v i r *
          star (v (((lrPerm α β)⁻¹ * σ * lrPerm α' β') i) r) := by
    intro σ
    simp_rw [← sum_star_tensorVec_comp_mul_comp, ← hX]
    have hY' : ∀ f : Fin (t + p) → Fin d, U (f ∘ σ ∘ Fin.castAdd p) * W (f ∘ σ ∘ Fin.natAdd t) =
        ∑ α' : Perm (Fin t), ∑ β' : Perm (Fin p), X (f ∘ σ ∘ lrPerm α' β') := by
      intro f
      exact (hY (f ∘ σ)).symm
    simp_rw [← hY, hY', star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [Finset.sum_comm]
  have hpos : 0 ≤ ∑ σ : Perm (Fin (t + p)), (F (crossCount σ) : ℂ) *
      ∑ f : Fin (t + p) → Fin d, star (U (f ∘ Fin.castAdd p) * W (f ∘ Fin.natAdd t)) *
        (U (f ∘ σ ∘ Fin.castAdd p) * W (f ∘ σ ∘ Fin.natAdd t)) :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (Complex.zero_le_real.2 (hF _))
      (sum_star_mul_comp_perm_nonneg_of_symm U W hU hW σ)
  set N : ℕ := t.factorial * p.factorial with hN
  have hkey : ∑ σ : Perm (Fin (t + p)), (F (crossCount σ) : ℂ) *
      ∑ f : Fin (t + p) → Fin d, star (U (f ∘ Fin.castAdd p) * W (f ∘ Fin.natAdd t)) *
        (U (f ∘ σ ∘ Fin.castAdd p) * W (f ∘ σ ∘ Fin.natAdd t)) =
      ((N ^ 2 : ℕ) : ℂ) * ∑ σ : Perm (Fin (t + p)), (F (crossCount σ) : ℂ) *
        ∏ i, ∑ r : Fin d, v i r * star (v (σ i) r) := by
    have hin : ∀ (α α' : Perm (Fin t)) (β β' : Perm (Fin p)),
        ∑ σ : Perm (Fin (t + p)), (F (crossCount σ) : ℂ) *
          ∏ i, ∑ r : Fin d, v i r * star (v (((lrPerm α β)⁻¹ * σ * lrPerm α' β') i) r) =
        ∑ σ : Perm (Fin (t + p)), (F (crossCount σ) : ℂ) *
          ∏ i, ∑ r : Fin d, v i r * star (v (σ i) r) := by
      intro α α' β β'
      refine Fintype.sum_equiv ((Equiv.mulLeft (lrPerm α β)⁻¹).trans
        (Equiv.mulRight (lrPerm α' β'))) _ _ fun σ => ?_
      simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
      rw [lrPerm_inv, crossCount_lrPerm_mul_mul]
    calc _ = ∑ σ : Perm (Fin (t + p)), ∑ α : Perm (Fin t), ∑ β : Perm (Fin p),
          ∑ α' : Perm (Fin t), ∑ β' : Perm (Fin p), (F (crossCount σ) : ℂ) *
            ∏ i, ∑ r : Fin d, v i r *
              star (v (((lrPerm α β)⁻¹ * σ * lrPerm α' β') i) r) := by
          simp_rw [hover, Finset.mul_sum]
      _ = ∑ α : Perm (Fin t), ∑ β : Perm (Fin p), ∑ α' : Perm (Fin t), ∑ β' : Perm (Fin p),
          ∑ σ : Perm (Fin (t + p)), (F (crossCount σ) : ℂ) *
            ∏ i, ∑ r : Fin d, v i r *
              star (v (((lrPerm α β)⁻¹ * σ * lrPerm α' β') i) r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ _α : Perm (Fin t), ∑ _β : Perm (Fin p), ∑ _α' : Perm (Fin t),
          ∑ _β' : Perm (Fin p), ∑ σ : Perm (Fin (t + p)), (F (crossCount σ) : ℂ) *
            ∏ i, ∑ r : Fin d, v i r * star (v (σ i) r) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => hin α α' β β'
      _ = _ := by
          simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          push_cast [hN]
          ring
  rw [hkey] at hpos
  have hN0 : (0 : ℝ) < ((N ^ 2 : ℕ) : ℝ) := by
    have : 0 < N := Nat.mul_pos (Nat.factorial_pos t) (Nat.factorial_pos p)
    positivity
  have h2 := mul_nonneg (Complex.zero_le_real.2 (inv_nonneg.2 hN0.le)) hpos
  rwa [← mul_assoc, Complex.ofReal_inv, Complex.ofReal_natCast,
    inv_mul_cancel₀ (by exact_mod_cast hN0.ne'), one_mul] at h2

end BlockSymmetric

/-! ### The trace of a central projector on a permutation-invariant subspace -/

section CentralTrace

variable {n d : ℕ}

/-- **Convolution orthogonality** of irreducible characters:
`∑_τ χ^λ(τ) χ^ν(σ τ) = δ_{λν} (n! / f^λ) χ^λ(σ)`. -/
theorem sum_spechtChar_mul_spechtChar_mul (l ν : Nat.Partition n) (σ : Perm (Fin n)) :
    ∑ τ : Perm (Fin n), spechtChar l τ * spechtChar ν (σ * τ) =
      if l = ν then (n.factorial : ℂ) / spechtChar l 1 * spechtChar l σ else 0 := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hl := spechtChar_one_ne_zero' l
  have hν := spechtChar_one_ne_zero' ν
  have hco := congrArg (fun x => x.coeff σ⁻¹)
    (show centralIdempotent ν * centralIdempotent l =
      if l = ν then centralIdempotent l else 0 by
        split_ifs with h
        · rw [h, centralIdempotent_mul_self]
        · exact centralIdempotent_mul_of_ne (Ne.symm h))
  rw [coeff_mul_apply_right, Finsupp.sum_fintype _ _ (fun _ => mul_zero _)] at hco
  simp_rw [coeff_centralIdempotent] at hco
  have hre : ∀ τ : Perm (Fin n), spechtChar ν (σ⁻¹ * τ⁻¹) = spechtChar ν (σ * τ) := by
    intro τ
    rw [← _root_.mul_inv_rev, spechtChar_inv, ← spechtChar_conj ν (σ * τ) τ]
    congr 1
    group
  simp_rw [hre] at hco
  have hsum : ∑ τ : Perm (Fin n), spechtChar l τ * spechtChar ν (σ * τ) =
      ((spechtChar ν 1 / n.factorial) * (spechtChar l 1 / n.factorial))⁻¹ *
        ∑ τ : Perm (Fin n), spechtChar ν 1 / n.factorial * spechtChar ν (σ * τ) *
          (spechtChar l 1 / n.factorial * spechtChar l τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    field_simp
  rw [hsum, hco]
  split_ifs with h
  · subst h
    rw [coeff_centralIdempotent, spechtChar_inv]
    field_simp
  · simp

/-- **The isotypic trace formula.** If `M` commutes with the permutation action on
`(ℂ^d)^{⊗ n}`, then `Tr(Z_λ M σ) = (Tr(Z_λ M) / f^λ) χ^λ(σ)`. -/
theorem trace_centralProj_mul_mul_permTensorMat (l : Nat.Partition n)
    (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hM : ∀ σ : Perm (Fin n), permTensorMat σ * M = M * permTensorMat σ) (σ : Perm (Fin n)) :
    (centralProj l * M * permTensorMat σ).trace =
      (centralProj l * M).trace / spechtChar l 1 * spechtChar l σ := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hl := spechtChar_one_ne_zero' l
  set ψ : Perm (Fin n) → ℂ := fun τ => (permTensorMat τ * M).trace with hψ
  have hclass : ∀ τ ρ : Perm (Fin n), ψ (ρ * τ * ρ⁻¹) = ψ τ := by
    intro τ ρ
    simp only [hψ, permTensorMat_mul]
    rw [Matrix.mul_assoc _ (permTensorMat ρ⁻¹), hM ρ⁻¹, ← Matrix.mul_assoc, trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← permTensorMat_mul, inv_mul_cancel, permTensorMat_one, Matrix.one_mul]
  set a : Nat.Partition n → ℂ := fun ν =>
    (n.factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin n), ψ τ * spechtChar ν τ⁻¹ with ha
  have hexp : ∀ τ, ψ τ = ∑ ν : Nat.Partition n, a ν * spechtChar ν τ := fun τ =>
    classFun_eq_sum_spechtChar ψ hclass τ
  have key : ∀ σ : Perm (Fin n), (centralProj l * M * permTensorMat σ).trace =
      a l * spechtChar l σ := by
    intro σ
    rw [centralProj_eq_sum, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
    have hterm : ∀ τ : Perm (Fin n),
        (((spechtChar l 1 / (n.factorial : ℂ) * spechtChar l τ) • permTensorMat τ) * M *
          permTensorMat σ).trace =
        spechtChar l 1 / (n.factorial : ℂ) * spechtChar l τ * ψ (σ * τ) := by
      intro τ
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_mul_cycle,
        ← permTensorMat_mul]
    simp_rw [hterm, hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hν : ∀ ν : Nat.Partition n, ∑ τ : Perm (Fin n),
        spechtChar l 1 / (n.factorial : ℂ) * spechtChar l τ * (a ν * spechtChar ν (σ * τ)) =
        spechtChar l 1 / (n.factorial : ℂ) * a ν *
          ∑ τ : Perm (Fin n), spechtChar l τ * spechtChar ν (σ * τ) := by
      intro ν
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      ring
    simp_rw [hν, sum_spechtChar_mul_spechtChar_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ l]
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp
  rw [key σ]
  have h1 := key 1
  rw [permTensorMat_one, Matrix.mul_one] at h1
  rw [h1]
  field_simp

/-- If `M` commutes with the permutation action, then `Tr(Z_λ M) = f^λ Tr(p_λ M)` with `p_λ` the
Young idempotent. -/
theorem trace_centralProj_mul_eq_of_comm (l : Nat.Partition n)
    (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hM : ∀ σ : Perm (Fin n), permTensorMat σ * M = M * permTensorMat σ) :
    (centralProj l * M).trace =
      spechtChar l 1 * (tensorAction (youngIdempotent l) * M).trace := by
  have hconj : ∀ g : Perm (Fin n),
      Matrix.trace (tensorAction (d := d) (single g (1 : ℂ) * youngSymmetrizer l *
        single g⁻¹ 1) * M) =
        Matrix.trace (tensorAction (youngSymmetrizer l) * M) := by
    intro g
    rw [map_mul, map_mul, tensorAction_single, tensorAction_single, one_smul, one_smul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hM,
      Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← permTensorMat_mul,
      inv_mul_cancel, permTensorMat_one, Matrix.one_mul, Matrix.trace_mul_comm]
  rw [centralProj, centralIdempotent_eq_sum_conj, map_smul, map_sum, Matrix.smul_mul,
    Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
  simp_rw [hconj]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, youngIdempotent,
    map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp

theorem permTensorMat_mul_weightProj (σ : Perm (Fin n)) (w : Fin d → ℕ) :
    permTensorMat σ * weightProj w = weightProj w * permTensorMat σ := by
  have := tensorAction_mul_weightProj_comm (n := n) (d := d) (single σ 1) w
  simpa using this

/-- **Young's rule for the central projector**: on the weight space of weight `w`,
`Tr(Z_λ P_w) = f^λ K_{λ,w}`. -/
theorem trace_centralProj_mul_weightProj (l : Nat.Partition n) {w : Fin d → ℕ}
    (hw : w ∈ fillWeights n d) :
    (centralProj l * weightProj w).trace =
      spechtChar l 1 *
        (#{T : ssytBounded (YoungDiagram.ofPartition l) d | T.labelCount = w} : ℂ) := by
  rw [trace_centralProj_mul_eq_of_comm l _ (fun σ => permTensorMat_mul_weightProj σ w)]
  congr 1
  have := trace_youngWeightMat l w
  rw [rank_youngWeightMat_eq d l hw] at this
  exact this

end CentralTrace

/-! ### The central projector on the two-letter tensor space -/

section TwoLetter

variable {n : ℕ}

theorem fin_two_ne_one_iff (x : Fin 2) : x ≠ 1 ↔ x = 0 := by
  fin_cases x <;> simp

theorem card_and_one_add_card_and_zero (P : Fin n → Prop) [DecidablePred P]
    (g : Fin n → Fin 2) :
    #{x | P x ∧ g x = 1} + #{x | P x ∧ g x = 0} = #{x | P x} := by
  rw [← Finset.card_filter_add_card_filter_not (s := ({x | P x} : Finset (Fin n)))
    (fun x => g x = 1)]
  simp only [Finset.filter_filter, fin_two_ne_one_iff]

theorem card_one_add_card_zero (g : Fin n → Fin 2) :
    #{x | g x = 1} + #{x | g x = 0} = n := by
  have := card_and_one_add_card_and_zero (fun _ => True) g
  simpa using this

/-- Changing one value of `k` changes the size of a filter by at most the two indicator terms. -/
theorem card_filter_update (P : Fin n → Fin 2 → Prop) [∀ x y, Decidable (P x y)]
    (k : Fin n → Fin 2) (i : Fin n) (v : Fin 2) :
    #{x | P x (Function.update k i v x)} + (if P i (k i) then 1 else 0) =
      #{x | P x (k x)} + (if P i v then 1 else 0) := by
  rw [card_filter, card_filter, ← Finset.add_sum_erase _ _ (mem_univ i),
    ← Finset.add_sum_erase _ _ (mem_univ i), Function.update_self]
  have : ∑ x ∈ univ.erase i, (if P x (Function.update k i v x) then 1 else 0) =
      ∑ x ∈ univ.erase i, (if P x (k x) then 1 else 0) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  omega

/-- Two pairs of two-letter words with the same four joint letter counts differ by a permutation of
the positions. -/
theorem exists_perm_comp_eq_of_card (f g f' g' : Fin n → Fin 2)
    (h : ∀ a b : Fin 2, #{x | f x = a ∧ g x = b} = #{x | f' x = a ∧ g' x = b}) :
    ∃ τ : Perm (Fin n), f ∘ τ = f' ∧ g ∘ τ = g' := by
  let F : Fin n → Fin 2 × Fin 2 := fun x => (f' x, g' x)
  let G : Fin n → Fin 2 × Fin 2 := fun x => (f x, g x)
  have hc : ∀ c, Fintype.card {x // F x = c} = Fintype.card {x // G x = c} := by
    rintro ⟨a, b⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [F, G, Prod.mk.injEq]
    exact (h a b).symm
  let e : ∀ c, {x // F x = c} ≃ {x // G x = c} := fun c => Fintype.equivOfCardEq (hc c)
  refine ⟨Equiv.ofFiberEquiv e, ?_, ?_⟩
  · funext x
    have := Equiv.ofFiberEquiv_map e x
    simp only [F, G, Prod.mk.injEq] at this
    exact this.1
  · funext x
    have := Equiv.ofFiberEquiv_map e x
    simp only [F, G, Prod.mk.injEq] at this
    exact this.2

/-- Two pairs of two-letter words with the same numbers of `1`s and the same number of positions
`1`/`0` differ by a permutation of the positions. -/
theorem exists_perm_comp_eq (f g f' g' : Fin n → Fin 2)
    (hf : #{x | f x = 1} = #{x | f' x = 1}) (hg : #{x | g x = 1} = #{x | g' x = 1})
    (hd : #{x | f x = 1 ∧ g x = 0} = #{x | f' x = 1 ∧ g' x = 0}) :
    ∃ τ : Perm (Fin n), f ∘ τ = f' ∧ g ∘ τ = g' := by
  refine exists_perm_comp_eq_of_card f g f' g' fun a b => ?_
  have h1 := card_and_one_add_card_and_zero (fun x => f x = 1) g
  have h2 := card_and_one_add_card_and_zero (fun x => f' x = 1) g'
  have h3 := card_and_one_add_card_and_zero (fun x => f x = 0) g
  have h4 := card_and_one_add_card_and_zero (fun x => f' x = 0) g'
  have h5 := card_one_add_card_zero f
  have h6 := card_one_add_card_zero f'
  have h7 : #{x | f x = 0 ∧ g x = 1} + #{x | f x = 1 ∧ g x = 1} = #{x | g x = 1} := by
    have := card_and_one_add_card_and_zero (fun x => g x = 1) f
    simp only [and_comm (a := g _ = 1)] at this
    omega
  have h8 : #{x | f' x = 0 ∧ g' x = 1} + #{x | f' x = 1 ∧ g' x = 1} = #{x | g' x = 1} := by
    have := card_and_one_add_card_and_zero (fun x => g' x = 1) f'
    simp only [and_comm (a := g' _ = 1)] at this
    omega
  fin_cases a <;> fin_cases b <;> simp <;> omega

theorem permTensorMat_mul_centralProj {d : ℕ} (l : Nat.Partition n) (τ : Perm (Fin n)) :
    permTensorMat τ * centralProj (d := d) l = centralProj l * permTensorMat τ := by
  have h := congrArg (tensorAction (d := d)) (centralIdempotent_mul_comm l (single τ 1))
  rw [map_mul, map_mul, tensorAction_single, one_smul] at h
  exact h

theorem centralProj_apply_comp {d : ℕ} (l : Nat.Partition n) (τ : Perm (Fin n))
    (f g : Fin n → Fin d) :
    centralProj (d := d) l (f ∘ τ) (g ∘ τ) = centralProj l f g := by
  have h := congrFun (congrFun (permTensorMat_mul_centralProj (d := d) l τ) f) (g ∘ τ)
  rw [permTensorMat_mul_apply, mul_permTensorMat_apply] at h
  rw [h]
  congr 1
  funext i
  simp

theorem update_iff (a g : Fin n → Fin 2) (j : Fin n) :
    (a j = 0 ∧ g = Function.update a j 1) ↔ (g j = 1 ∧ Function.update g j 0 = a) := by
  constructor
  · rintro ⟨ha, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [Function.update_idem]
    exact Function.update_eq_self_iff.2 ha.symm
  · rintro ⟨hg, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [Function.update_idem]
    exact (Function.update_eq_self_iff.2 hg.symm).symm

/-- **The lowering operator commutes with the permutation action.** For every `x ∈ ℂ[S_n]` acting
on `(ℂ^2)^{⊗ n}`, raising a letter `0` to `1` in the row index is the same as lowering a letter
`1` to `0` in the column index. -/
theorem sum_tensorAction_update (x : MonoidAlgebra ℂ (Perm (Fin n))) (f g : Fin n → Fin 2) :
    ∑ i ∈ ({i | f i = 0} : Finset (Fin n)), tensorAction x (Function.update f i 1) g =
      ∑ j ∈ ({j | g j = 1} : Finset (Fin n)), tensorAction x f (Function.update g j 0) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  simp_rw [tensorAction_apply]
  have h1 : ∀ i, (if f i = 0 then ∑ π : Perm (Fin n), x.coeff π *
      (if g = Function.update f i 1 ∘ π then (1 : ℂ) else 0) else 0) =
      ∑ π : Perm (Fin n), x.coeff π *
        (if f i = 0 ∧ g = Function.update f i 1 ∘ π then (1 : ℂ) else 0) := by
    intro i
    split_ifs with h <;> simp [h]
  have h2 : ∀ j, (if g j = 1 then ∑ π : Perm (Fin n), x.coeff π *
      (if Function.update g j 0 = f ∘ π then (1 : ℂ) else 0) else 0) =
      ∑ π : Perm (Fin n), x.coeff π *
        (if g j = 1 ∧ Function.update g j 0 = f ∘ π then (1 : ℂ) else 0) := by
    intro j
    split_ifs with h <;> simp [h]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Equiv.sum_comp π]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hupd : Function.update f (π j) 1 ∘ π = Function.update (f ∘ π) j 1 := by
    rw [Function.update_comp_equiv]
    simp
  rw [hupd]
  have := update_iff (f ∘ π) g j
  simp only [Function.comp_apply] at this
  by_cases hc : f (π j) = 0 ∧ g = Function.update (f ∘ π) j 1
  · rw [ite_eq_left hc, ite_eq_left (this.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (this.2 h))]

theorem card_zero_and_add_card_one_and (P : Fin n → Prop) [DecidablePred P]
    (k : Fin n → Fin 2) :
    #{x | k x = 0 ∧ P x} + #{x | k x = 1 ∧ P x} = #{x | P x} := by
  have := card_and_one_add_card_and_zero P k
  simp only [and_comm (a := P _)] at this
  omega

theorem card_update_zero_of_eq_one (k : Fin n → Fin 2) (i : Fin n) (hk : k i = 1) :
    #{x | Function.update k i 0 x = 1} + 1 = #{x | k x = 1} := by
  have h := card_filter_update (fun _ y => y = 1) k i 0
  simp only [hk, ↓reduceIte, Fin.isValue] at h
  simpa using h

theorem card_update_one_of_eq_zero (k : Fin n → Fin 2) (i : Fin n) (hk : k i = 0) :
    #{x | Function.update k i 1 x = 1} = #{x | k x = 1} + 1 := by
  have h := card_filter_update (fun _ y => y = 1) k i 1
  simp only [hk, ↓reduceIte, Fin.isValue] at h
  simpa using h

theorem card_update_zero_and_of_eq_one (k g : Fin n → Fin 2) (i : Fin n) (hk : k i = 1)
    (hg : g i = 0) :
    #{x | Function.update k i 0 x = 1 ∧ g x = 0} + 1 = #{x | k x = 1 ∧ g x = 0} := by
  have h := card_filter_update (fun x y => y = 1 ∧ g x = 0) k i 0
  simp only [hk, hg, and_self, ↓reduceIte, Fin.isValue] at h
  simpa using h

theorem card_update_one_and_of_eq_zero (k g : Fin n → Fin 2) (i : Fin n) (hk : k i = 0) :
    #{x | Function.update k i 1 x = 1 ∧ g x = 0} =
      #{x | k x = 1 ∧ g x = 0} + (if g i = 0 then 1 else 0) := by
  have h := card_filter_update (fun x y => y = 1 ∧ g x = 0) k i 1
  simp only [hk, true_and, Fin.isValue] at h
  simpa using h

/-- **Entries of the central projector on the weight-`r` space** of `(ℂ^2)^{⊗ n}`. If `Z_λ` kills
the weight-`(r - 1)` space, then on the weight-`r` space its entry at a pair of words is
`Z(f₀, f₀) (-1)^s / C(n - r, s)`, with `s` the number of positions where the row word has a `1`
and the column word a `0`. -/
theorem centralProj_two_apply (l : Nat.Partition n) (r : ℕ)
    (hZ0 : 1 ≤ r → ∀ k g : Fin n → Fin 2, #{x | g x = 1} = r - 1 →
      centralProj (d := 2) l k g = 0)
    (f0 : Fin n → Fin 2) (hf0 : #{x | f0 x = 1} = r) :
    ∀ s (f g : Fin n → Fin 2), #{x | f x = 1} = r → #{x | g x = 1} = r →
      #{x | f x = 1 ∧ g x = 0} = s →
      centralProj (d := 2) l f g =
        centralProj (d := 2) l f0 f0 * ((-1) ^ s / ((n - r).choose s : ℂ)) := by
  intro s
  induction s with
  | zero =>
    intro f g hf hg hd
    obtain ⟨τ, h1, h2⟩ := exists_perm_comp_eq f0 f0 f g (by rw [hf0, hf]) (by rw [hf0, hg])
      (by
        rw [hd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ h
        rw [h.1] at h
        exact absurd h.2 (by decide))
    rw [← h1, ← h2, centralProj_apply_comp]
    simp
  | succ s ih =>
    intro f g hf hg hd
    obtain ⟨i0, hi0⟩ : ∃ i0, f i0 = 1 ∧ g i0 = 0 := by
      have : 0 < #{x | f x = 1 ∧ g x = 0} := by omega
      obtain ⟨i0, hi0⟩ := Finset.card_pos.1 this
      exact ⟨i0, by simpa using hi0⟩
    have hr : 1 ≤ r := by
      have : 0 < #{x | f x = 1} := Finset.card_pos.2 ⟨i0, by simp [hi0.1]⟩
      omega
    have hkw : #{x | Function.update f i0 0 x = 1} = r - 1 := by
      have := card_update_zero_of_eq_one f i0 hi0.1
      omega
    have hkd : #{x | Function.update f i0 0 x = 1 ∧ g x = 0} = s := by
      have := card_update_zero_and_of_eq_one f g i0 hi0.1 hi0.2
      omega
    set k := Function.update f i0 0 with hk
    have hk0 : k i0 = 0 := by simp [hk]
    set Z := centralProj (d := 2) l with hZ
    set c := Z f0 f0 * ((-1) ^ s / ((n - r).choose s : ℂ)) with hc
    -- the lowering relation at `(k, g)`
    have hlow := sum_tensorAction_update (centralIdempotent l) k g
    have hR : ∑ j ∈ ({j | g j = 1} : Finset (Fin n)),
        tensorAction (d := 2) (centralIdempotent l) k (Function.update g j 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj1 : g j = 1 := by simpa using hj
      refine hZ0 hr k _ ?_
      have := card_update_zero_of_eq_one g j hj1
      omega
    rw [hR] at hlow
    have hterm : ∀ i ∈ ({i | k i = 0} : Finset (Fin n)),
        tensorAction (d := 2) (centralIdempotent l) (Function.update k i 1) g =
          if g i = 1 then c else Z f g := by
      intro i hi
      have hki : k i = 0 := by simpa using hi
      have hw : #{x | Function.update k i 1 x = 1} = r := by
        have := card_update_one_of_eq_zero k i hki
        omega
      have hd' := card_update_one_and_of_eq_zero k g i hki
      split_ifs with hgi
      · rw [hgi] at hd'
        exact ih _ g hw hg (by simp at hd'; omega)
      · have hgi0 : g i = 0 := (fin_two_ne_one_iff _).1 hgi
        rw [hgi0] at hd'
        obtain ⟨τ, h1, h2⟩ := exists_perm_comp_eq f g (Function.update k i 1) g (by rw [hf, hw])
          rfl (by simp at hd'; omega)
        change Z (Function.update k i 1) g = Z f g
        rw [← h1]
        conv_lhs => rw [← h2]
        rw [hZ, centralProj_apply_comp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      Finset.filter_filter, Finset.filter_filter] at hlow
    simp only [fin_two_ne_one_iff] at hlow
    -- the two counts
    have hc1 : #{i | k i = 0 ∧ g i = 1} = s + 1 := by
      have h1 := card_and_one_add_card_and_zero (fun x => k x = 1) g
      have h2 := card_zero_and_add_card_one_and (fun x => g x = 1) k
      omega
    have hc0 : #{i | k i = 0 ∧ g i = 0} = n - r - s := by
      have h1 := card_zero_and_add_card_one_and (fun x => g x = 0) k
      have h2 := card_one_add_card_zero g
      omega
    have hpos : 0 < #{i | k i = 0 ∧ g i = 0} := Finset.card_pos.2 ⟨i0, by simp [hk0, hi0.2]⟩
    rw [hc1, hc0, nsmul_eq_mul, nsmul_eq_mul] at hlow
    have hms : ((n - r - s : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      omega
    have hch := Nat.choose_succ_right_eq (n - r) s
    have hC1 : ((n - r).choose s : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact (Nat.choose_pos (by omega)).ne'
    have hC2 : ((n - r).choose (s + 1) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact (Nat.choose_pos (by omega)).ne'
    have hch' : ((n - r).choose (s + 1) : ℂ) * ((s : ℂ) + 1) =
        ((n - r).choose s : ℂ) * ((n - r - s : ℕ) : ℂ) := by
      exact_mod_cast hch
    have hZfg : Z f g = -(((s + 1 : ℕ) : ℂ) * c) / ((n - r - s : ℕ) : ℂ) := by
      rw [eq_div_iff hms]
      linear_combination hlow
    rw [hZfg, hc]
    field_simp
    push_cast
    linear_combination (-(Z f0 f0) * (-1) ^ s) * hch'

end TwoLetter

/-! ### Two-row diagrams and their Kostka numbers -/

section TwoRowShape

theorem card_cells_row (μ : YoungDiagram) (v : ℕ) :
    #{c : μ.cells | (c : ℕ × ℕ).1 = v} = μ.rowLen v := by
  rw [YoungDiagram.rowLen_eq_card]
  refine Finset.card_bij (fun c _ => c.val) (fun c hc => ?_) (fun c _ c' _ h => Subtype.ext h)
    fun c hc => ?_
  · rw [YoungDiagram.mem_row_iff]
    exact ⟨(μ.mem_cells _).1 c.property, (Finset.mem_filter.1 hc).2⟩
  · rw [YoungDiagram.mem_row_iff] at hc
    exact ⟨⟨c, (μ.mem_cells _).2 hc.1⟩, by simp [hc.2], rfl⟩

theorem fst_lt_two_of_colLen_le_two {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 2) (c : μ.cells) :
    (c : ℕ × ℕ).1 < 2 := by
  have h1 : (c : ℕ × ℕ).1 < μ.colLen (c : ℕ × ℕ).2 :=
    YoungDiagram.mem_iff_lt_colLen.1 ((μ.mem_cells _).1 c.property)
  have h2 := μ.colLen_anti 0 (c : ℕ × ℕ).2 (Nat.zero_le _)
  omega

/-- A diagram with at most two rows has `|μ| = μ₁ + μ₂`. -/
theorem card_eq_rowLen_add_rowLen {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 2) :
    μ.card = μ.rowLen 0 + μ.rowLen 1 := by
  rw [← card_cells_row, ← card_cells_row, YoungDiagram.card]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset μ.cells))
    (fun c : μ.cells => (c : ℕ × ℕ).1 = 0)
  rw [Finset.card_univ, Fintype.card_coe] at h
  have e : ({c : μ.cells | (c : ℕ × ℕ).1 = 1} : Finset μ.cells) =
      ({c : μ.cells | ¬ (c : ℕ × ℕ).1 = 0} : Finset μ.cells) :=
    Finset.filter_congr fun c _ => by
      have := fst_lt_two_of_colLen_le_two hμ c
      omega
  rw [e]
  exact h.symm

variable {n : ℕ}

/-- In a semistandard tableau with entries in `{0, 1}`, every cell of the second row is `1`. -/
theorem rowLen_one_le_labelCount (μ : YoungDiagram) (T : ssytBounded μ 2) :
    μ.rowLen 1 ≤ T.labelCount 1 := by
  rw [← card_cells_row, ssytBounded.labelCount]
  refine Finset.card_le_card fun c hc => ?_
  rw [Finset.mem_filter] at hc ⊢
  refine ⟨mem_univ _, ?_⟩
  obtain ⟨⟨i, j⟩, hcm⟩ := c
  simp only at hc
  obtain ⟨-, rfl⟩ := hc
  have h1 := ssyt_row_le_entry T.val ((μ.mem_cells _).1 hcm)
  have h2 := T.property (1, j) hcm
  apply Fin.ext
  simp only [ssytBounded.label, Fin.val_one]
  simp only at h1 h2
  omega

theorem labelCount_highestWeight (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ 2) (v : Fin 2) :
    (ssytBounded.highestWeight hμ).labelCount v = μ.rowLen v := by
  rw [← card_cells_row, ssytBounded.labelCount]
  congr 1
  refine Finset.filter_congr fun c _ => ?_
  have hc : (c : ℕ × ℕ) ∈ μ := (μ.mem_cells _).1 c.property
  simp only [ssytBounded.label, ssytBounded.highestWeight, Fin.ext_iff]
  rw [SemistandardYoungTableau.highestWeight_apply]
  simp [hc]

/-- The content of a two-letter word, `(#0s, #1s)`. -/
theorem fillContent_eq_iff (f : Fin n → Fin 2) (r : ℕ) :
    fillContent f = ![n - r, r] ↔ #{x | f x = 1} = r := by
  have h := card_one_add_card_zero f
  constructor
  · intro hf
    have := congrFun hf 1
    simpa [fillContent] using this
  · intro hf
    funext j
    fin_cases j
    · simp only [fillContent, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      omega
    · simpa [fillContent] using hf

theorem exists_card_eq_one (r : ℕ) (hr : r ≤ n) : ∃ f : Fin n → Fin 2, #{x | f x = 1} = r := by
  refine ⟨fun x => if (x : ℕ) < r then 1 else 0, ?_⟩
  have : ({x | (if (x : ℕ) < r then (1 : Fin 2) else 0) = 1} : Finset (Fin n)) =
      ({x : Fin n | (x : ℕ) < r} : Finset (Fin n)) :=
    Finset.filter_congr fun x _ => by split_ifs <;> simp_all
  rw [this, Fin.card_filter_val_lt]
  omega

theorem mem_fillWeights_two (r : ℕ) (hr : r ≤ n) : ![n - r, r] ∈ fillWeights n 2 := by
  obtain ⟨f, hf⟩ := exists_card_eq_one r hr
  rw [← (fillContent_eq_iff f r).2 hf]
  exact fillContent_mem_fillWeights f

end TwoRowShape

/-! ### The two-row character as an average over cuts -/

section TwoRowCharacter

variable {n : ℕ}

theorem weightProj_conjTranspose (w : Fin 2 → ℕ) :
    (weightProj (n := n) w)ᴴ = weightProj w := by
  rw [weightProj, Matrix.diagonal_conjTranspose]
  congr 1
  funext f
  by_cases h : fillContent f = w <;> simp [h]

/-- If no semistandard tableau of shape `λ` has weight `w`, then `Z_λ` kills the weight space of
weight `w`. -/
theorem centralProj_mul_weightProj_eq_zero (l : Nat.Partition n) {w : Fin 2 → ℕ}
    (hw : w ∈ fillWeights n 2)
    (hK : ∀ T : ssytBounded (YoungDiagram.ofPartition l) 2, T.labelCount ≠ w) :
    centralProj (d := 2) l * weightProj w = 0 := by
  have htr := trace_centralProj_mul_weightProj l hw
  have hempty : (#{T : ssytBounded (YoungDiagram.ofPartition l) 2 | T.labelCount = w}) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun T _ => hK T
  rw [hempty, Nat.cast_zero, mul_zero] at htr
  have hpsd := (centralProj_posSemidef (d := 2) l).conjTranspose_mul_mul_same (weightProj w)
  have hcomm : weightProj w * centralProj (d := 2) l = centralProj l * weightProj w :=
    (tensorAction_mul_weightProj_comm (centralIdempotent l) w).symm
  rw [weightProj_conjTranspose, hcomm, Matrix.mul_assoc, weightProj_mul_self] at hpsd
  exact (Matrix.PosSemidef.trace_eq_zero_iff hpsd).1 htr

/-- **The two-row character as an average over cuts**. Let `λ` have at most two
rows and second row `r`. Then for every `σ`,
`χ^λ(σ) · #{|J| = r} = f^λ ∑_{|J| = r} (-1)^t / C(n - r, t)`, with `t = |J \ σ⁻¹ J|`; here the
`r`-subsets `J` are the two-letter words `f` with `r` letters `1`. -/
theorem spechtChar_mul_card_eq_twoRow (l : Nat.Partition n)
    (hl : (YoungDiagram.ofPartition l).colLen 0 ≤ 2) (σ : Perm (Fin n)) :
    spechtChar l σ *
        (#{f : Fin n → Fin 2 | #{x | f x = 1} = (YoungDiagram.ofPartition l).rowLen 1} : ℂ) =
      spechtChar l 1 * ∑ f ∈ ({f | #{x | f x = 1} = (YoungDiagram.ofPartition l).rowLen 1} :
          Finset (Fin n → Fin 2)),
        (-1) ^ #{x | f x = 1 ∧ f (σ x) = 0} /
          ((n - (YoungDiagram.ofPartition l).rowLen 1).choose
            #{x | f x = 1 ∧ f (σ x) = 0} : ℂ) := by
  set μ := YoungDiagram.ofPartition l with hμ
  set r := μ.rowLen 1 with hr
  have hn : n = μ.rowLen 0 + r := by
    rw [← card_eq_rowLen_add_rowLen hl, hμ, YoungDiagram.card_ofPartition]
  have hr01 : r ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (by norm_num)
  have hrn : r ≤ n := by omega
  set Z := centralProj (d := 2) l with hZ
  set w : Fin 2 → ℕ := ![n - r, r] with hw
  set Wp := weightProj (n := n) w with hWp
  -- the trace and the Kostka number
  have htr := trace_centralProj_mul_weightProj l (mem_fillWeights_two r hrn)
  have hK : 0 < #{T : ssytBounded μ 2 | T.labelCount = w} := by
    refine Finset.card_pos.2 ⟨ssytBounded.highestWeight hl, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, funext fun v => ?_⟩
    rw [labelCount_highestWeight μ hl v]
    fin_cases v
    · simp [hw]
      omega
    · simp [hw, hr]
  -- `Z_λ` kills the weight-`(r - 1)` space
  have hZ0 : 1 ≤ r → ∀ k g : Fin n → Fin 2, #{x | g x = 1} = r - 1 → Z k g = 0 := by
    intro hr1 k g hg
    have h0 := centralProj_mul_weightProj_eq_zero l (mem_fillWeights_two (r - 1) (by omega))
      (fun T hT => by
        have h1 := rowLen_one_le_labelCount μ T
        rw [hT] at h1
        simp at h1
        omega)
    have h2 := congrFun (congrFun h0 k) g
    rw [weightProj, Matrix.mul_diagonal, (fillContent_eq_iff g (r - 1)).2 hg] at h2
    simpa using h2
  obtain ⟨f0, hf0⟩ := exists_card_eq_one r hrn
  have hent := centralProj_two_apply l r hZ0 f0 hf0
  -- the trace against a permutation, entrywise
  have htrace : ∀ τ : Perm (Fin n), (Z * Wp * permTensorMat τ).trace =
      Z f0 f0 * ∑ f ∈ ({f | #{x | f x = 1} = r} : Finset (Fin n → Fin 2)),
        (-1) ^ #{x | f x = 1 ∧ f (τ⁻¹ x) = 0} /
          ((n - r).choose #{x | f x = 1 ∧ f (τ⁻¹ x) = 0} : ℂ) := by
    intro τ
    rw [Matrix.trace]
    simp only [Matrix.diag, mul_permTensorMat_apply, hWp, weightProj, Matrix.mul_diagonal]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [fillContent_comp_perm, hw, fillContent_eq_iff]
    split_ifs with hf
    · rw [mul_one]
      refine hent _ f _ hf ?_ rfl
      rw [← hf]
      exact Finset.card_equiv τ⁻¹ (fun x => by simp)
    · rw [mul_zero]
  have hiso := trace_centralProj_mul_mul_permTensorMat l Wp
    (fun τ => permTensorMat_mul_weightProj τ w)
  have h1 := htrace 1
  rw [permTensorMat_one, Matrix.mul_one] at h1
  have hsum1 : ∑ f ∈ ({f | #{x | f x = 1} = r} : Finset (Fin n → Fin 2)),
      (-1 : ℂ) ^ #{x | f x = 1 ∧ f ((1 : Perm (Fin n))⁻¹ x) = 0} /
        ((n - r).choose #{x | f x = 1 ∧ f ((1 : Perm (Fin n))⁻¹ x) = 0} : ℂ) =
      (#{f : Fin n → Fin 2 | #{x | f x = 1} = r} : ℂ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have : #{x | f x = 1 ∧ f ((1 : Perm (Fin n))⁻¹ x) = 0} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ h
      simp only [inv_one, Perm.coe_one, id_eq] at h
      rw [h.1] at h
      exact absurd h.2 (by decide)
    rw [this]
    simp
  rw [hsum1] at h1
  have hg0 : Z f0 f0 ≠ 0 := by
    intro h
    have h1' : (centralProj (d := 2) l * weightProj (n := n) ![n - r, r]).trace =
        Z f0 f0 * (#{f : Fin n → Fin 2 | #{x | f x = 1} = r} : ℂ) := h1
    rw [h, zero_mul] at h1'
    rw [h1'] at htr
    have hf := spechtChar_one_ne_zero' l
    have hKc : (#{T : ssytBounded μ 2 | T.labelCount = w} : ℂ) ≠ 0 := by
      exact_mod_cast hK.ne'
    exact mul_ne_zero hf hKc htr.symm
  have hσ := hiso σ⁻¹
  rw [htrace σ⁻¹, h1, spechtChar_inv, inv_inv] at hσ
  have hf := spechtChar_one_ne_zero' l
  field_simp at hσ
  linear_combination -hσ

end TwoRowCharacter

/-! ### Two-row dominance -/

section TwoRowDominance

variable {n d : ℕ}

/-- An identification `Fin (r + (n - r)) ≃ Fin n` sending the first block onto the positions of the
letters `1` of a two-letter word with `r` letters `1`. -/
theorem exists_equiv_block (f : Fin n → Fin 2) :
    ∃ e : Fin (#{x | f x = 1} + (n - #{x | f x = 1})) ≃ Fin n, ∀ y,
      f (e y) = if (y : ℕ) < #{x | f x = 1} then 1 else 0 := by
  set r := #{x | f x = 1} with hr
  have hrn : r ≤ n := by
    have := card_one_add_card_zero f
    omega
  let G : Fin (r + (n - r)) → Fin 2 := fun y => if (y : ℕ) < r then 1 else 0
  have hG1 : #{y | G y = 1} = r := by
    have : ({y | G y = 1} : Finset (Fin (r + (n - r)))) =
        ({y : Fin (r + (n - r)) | (y : ℕ) < r} : Finset (Fin (r + (n - r)))) :=
      Finset.filter_congr fun y _ => by simp only [G]; split_ifs <;> simp_all
    rw [this, Fin.card_filter_val_lt]
    omega
  have hG := card_one_add_card_zero G
  have hf := card_one_add_card_zero f
  have hc : ∀ c, Fintype.card {y // G y = c} = Fintype.card {x // f x = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    fin_cases c
    · simp only [Fin.zero_eta, Fin.isValue]
      omega
    · simp only [Fin.mk_one, Fin.isValue]
      omega
  let e := Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c))
  exact ⟨e, fun y => Equiv.ofFiberEquiv_map _ y⟩

/-- **Cut-weighted monomial sums are nonnegative**, for the cut given by any subset `J` of the
positions (the letters `1` of a two-letter word `f`): for a Gram matrix `B` and any weight
`F ≥ 0` of `|J \ σ⁻¹ J|`, `∑_σ F(|J \ σ⁻¹ J|) ∏_i B_{i, σ i} ≥ 0`. -/
theorem sum_cut_mul_prod_nonneg_aux (v : Fin n → Fin d → ℂ) (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k)
    (f : Fin n → Fin 2) (r : ℕ) (e : Fin (r + (n - r)) ≃ Fin n)
    (he : ∀ y, f (e y) = if (y : ℕ) < r then 1 else 0) :
    0 ≤ ∑ σ : Perm (Fin n), (F #{x | f x = 1 ∧ f (σ x) = 0} : ℂ) *
      ∏ i, ∑ r : Fin d, v i r * star (v (σ i) r) := by
  have h := sum_crossCount_mul_prod_nonneg (t := r) (p := n - r) (fun y => v (e y)) F hF
  refine h.trans_eq (Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ' => ?_)
  congr 1
  · congr 2
    rw [crossCount]
    have h1 : #{x | f x = 1 ∧ f ((e.permCongr σ') x) = 0} =
        #{y : Fin (r + (n - r)) | f (e y) = 1 ∧ f (e (σ' y)) = 0} := by
      refine Finset.card_equiv e.symm fun x => ?_
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Equiv.permCongr_apply, Equiv.apply_symm_apply]
    rw [h1, card_filter, card_filter, Fin.sum_univ_add]
    simp only [he, Fin.val_castAdd, Fin.val_natAdd]
    have hz : ∀ j : Fin (n - r), ¬ (r + (j : ℕ) < r) := fun j => by omega
    simp only [hz, ↓reduceIte, Fin.is_lt, Fin.isValue]
    simp only [Fin.isValue, zero_ne_one, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero,
      true_and]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h1 h2 h2 <;> first | rfl | omega
  · conv_rhs => rw [← Equiv.prod_comp e]
    simp [Equiv.permCongr_apply]

/-- **Cut-weighted monomial sums are nonnegative**, for the cut given by any subset `J` of the
positions (the letters `1` of a two-letter word `f`): for a Gram matrix `B` and any weight
`F ≥ 0` of `|J \ σ⁻¹ J|`, `∑_σ F(|J \ σ⁻¹ J|) ∏_i B_{i, σ i} ≥ 0`. -/
theorem sum_cut_mul_prod_nonneg (v : Fin n → Fin d → ℂ) (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k)
    (f : Fin n → Fin 2) :
    0 ≤ ∑ σ : Perm (Fin n), (F #{x | f x = 1 ∧ f (σ x) = 0} : ℂ) *
      ∏ i, ∑ r : Fin d, v i r * star (v (σ i) r) := by
  obtain ⟨e, he⟩ := exists_equiv_block f
  exact sum_cut_mul_prod_nonneg_aux v F hF f _ e he

theorem one_sub_neg_one_pow_div_choose_nonneg (m k : ℕ) :
    0 ≤ 1 - (-1 : ℝ) ^ k / (m.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos (m.choose k) with h | h
  · simp [h]
  · have hc : (1 : ℝ) ≤ m.choose k := by exact_mod_cast h
    have hp : (-1 : ℝ) ^ k ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ k with h' | h' <;> norm_num [h']
    have : (-1 : ℝ) ^ k / (m.choose k : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith

theorem permanent_eq_sum_prod (A : Matrix (Fin n) (Fin n) ℂ) :
    A.permanent = ∑ σ : Perm (Fin n), ∏ i, A i (σ i) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  rfl

/-- **Two-row dominance**.
For every partition `λ` with at most two rows and every positive semidefinite `A`,
`I_λ(A) ≤ per(A)`. -/
theorem normImmanant_le_permanent_of_colLen_le_two (n : ℕ) (p : Nat.Partition n)
    (hp : (YoungDiagram.ofPartition p).colLen 0 ≤ 2) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) : (normImmanant p A).re ≤ A.permanent.re := by
  obtain ⟨v, hv⟩ := exists_gram_of_posSemidef hA
  have hchar := spechtChar_mul_card_eq_twoRow p hp
  set r := (YoungDiagram.ofPartition p).rowLen 1 with hr
  set S : Finset (Fin n → Fin 2) := {f | #{x | f x = 1} = r} with hS
  have hmv : ∀ σ : Perm (Fin n), ∏ i, A i (σ i) = ∏ i, ∑ r : Fin n, v i r * star (v (σ i) r) :=
    fun σ => Finset.prod_congr rfl fun i _ => hv i (σ i)
  set φ : ℕ → ℂ := fun k => (-1) ^ k / ((n - r).choose k : ℂ) with hφ
  have hf := spechtChar_one_ne_zero' p
  have hI : (#S : ℂ) * normImmanant p A =
      ∑ f ∈ S, ∑ σ : Perm (Fin n), φ #{x | f x = 1 ∧ f (σ x) = 0} * ∏ i, A i (σ i) := by
    rw [normImmanant]
    calc (#S : ℂ) * ((spechtChar p 1)⁻¹ *
          ∑ σ : Perm (Fin n), spechtChar p σ * ∏ i, A i (σ i)) =
        ∑ σ : Perm (Fin n), (spechtChar p 1)⁻¹ * (spechtChar p σ * #S) * ∏ i, A i (σ i) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          ring
      _ = ∑ σ : Perm (Fin n), ∑ f ∈ S,
          φ #{x | f x = 1 ∧ f (σ x) = 0} * ∏ i, A i (σ i) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [hchar σ, ← mul_assoc, inv_mul_cancel₀ hf, one_mul, Finset.sum_mul]
      _ = _ := Finset.sum_comm
  have hP : (#S : ℂ) * A.permanent = ∑ f ∈ S, ∑ σ : Perm (Fin n), ∏ i, A i (σ i) := by
    rw [permanent_eq_sum_prod, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    simp only [Nat.cast_one, one_mul]
  have hdiff : 0 ≤ (#S : ℂ) * (A.permanent - normImmanant p A) := by
    rw [mul_sub, hP, hI, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun f _ => ?_
    rw [← Finset.sum_sub_distrib]
    have h := sum_cut_mul_prod_nonneg v (fun k => 1 - (-1 : ℝ) ^ k / ((n - r).choose k : ℝ))
      (fun k => one_sub_neg_one_pow_div_choose_nonneg _ _) f
    refine h.trans_eq (Finset.sum_congr rfl fun σ _ => ?_)
    rw [← hmv, hφ]
    push_cast
    ring
  have hSpos : 0 < #S := by
    obtain ⟨f, hf⟩ := exists_card_eq_one (n := n) r (by
      have := card_eq_rowLen_add_rowLen hp
      rw [YoungDiagram.card_ofPartition] at this
      omega)
    exact Finset.card_pos.2 ⟨f, by simp [hS, hf]⟩
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast hSpos
  have h2 := mul_nonneg (Complex.zero_le_real.2 (inv_nonneg.2 hS0.le)) hdiff
  rw [← mul_assoc, Complex.ofReal_inv, Complex.ofReal_natCast,
    inv_mul_cancel₀ (by exact_mod_cast hS0.ne'), one_mul] at h2
  have := (Complex.nonneg_iff.1 h2).1
  rw [Complex.sub_re] at this
  linarith

end TwoRowDominance

/-! ### The Pieri cone: positivity and balance of the matching columns -/

section PieriCone

variable {t p d : ℕ}

theorem lrPerm_mul (α α' : Perm (Fin t)) (β β' : Perm (Fin p)) :
    lrPerm α β * lrPerm α' β' = lrPerm (α * α') (β * β') := by
  ext x
  induction x using Fin.addCases <;> simp [Perm.mul_apply]

theorem lrPerm_injective :
    Function.Injective fun x : Perm (Fin t) × Perm (Fin p) => lrPerm x.1 x.2 := by
  rintro ⟨α, β⟩ ⟨α', β'⟩ h
  simp only at h
  have h1 : α = α' := by
    ext l
    have := congrArg (fun π : Perm (Fin (t + p)) => (π (Fin.castAdd p l) : ℕ)) h
    simpa using this
  have h2 : β = β' := by
    ext j
    have := congrArg (fun π : Perm (Fin (t + p)) => (π (Fin.natAdd t j) : ℕ)) h
    simpa using this
  rw [h1, h2]

theorem blockPerm_eq_lrPerm (σ : Perm (Fin t)) :
    blockPerm (Nat.le_add_right t p) σ 1 = lrPerm σ 1 := by
  have hl : ∀ l : Fin t, blockEquiv (Nat.le_add_right t p) (Sum.inl l) = Fin.castAdd p l :=
    fun l => Fin.ext (by simp [blockEquiv])
  have hr : ∀ j : Fin (t + p - t), (blockEquiv (Nat.le_add_right t p) (Sum.inr j) : ℕ) =
      t + j := fun j => by simp [blockEquiv]
  have hsl : ∀ l : Fin t, (blockEquiv (Nat.le_add_right t p)).symm (Fin.castAdd p l) =
      Sum.inl l := fun l => by
    rw [Equiv.symm_apply_eq, hl]
  ext x
  induction x using Fin.addCases with
  | left l => simp [blockPerm, Equiv.permCongr_apply, hsl, hl]
  | right j =>
    have hsr : (blockEquiv (Nat.le_add_right t p)).symm (Fin.natAdd t j) =
        Sum.inr ⟨j, by omega⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      rw [hr]
      simp
    simp [blockPerm, Equiv.permCongr_apply, hsr, hr]

/-- The left block idempotent `e_β`, as a combination of block permutations. -/
theorem blockLeftAlg_centralIdempotent_eq (β : Nat.Partition t) :
    blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) = ∑ σ : Perm (Fin t),
      (spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ) •
        single (lrPerm σ (1 : Perm (Fin p))) 1 := by
  rw [blockLeftAlg_centralIdempotent]
  simp_rw [blockPerm_eq_lrPerm]

/-- The right symmetrizer `e_p = (p!)⁻¹ ∑_{β ∈ S_p} β`. -/
theorem symIdemRight_eq :
    symIdemRight t p = ((p.factorial : ℂ))⁻¹ •
      ∑ β : Perm (Fin p), single (lrPerm (1 : Perm (Fin t)) β) 1 := by
  rw [symIdemRight]
  congr 1
  have hinj : Function.Injective fun β : Perm (Fin p) => lrPerm (1 : Perm (Fin t)) β :=
    fun β β' h => (Prod.ext_iff.1 (lrPerm_injective (t := t) (p := p)
      (a₁ := (1, β)) (a₂ := (1, β')) h)).2
  have himg : (univ.filter fun σ : Perm (Fin (t + p)) => IsRightPerm σ) =
      univ.image fun β : Perm (Fin p) => lrPerm (1 : Perm (Fin t)) β := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun σ hσ => ?_) ?_
    · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hσ
      rw [Finset.mem_filter]
      exact ⟨mem_univ _, fun l => by simp⟩
    · rw [card_filter_isRightPerm, Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
  rw [himg, Finset.sum_image fun β _ β' _ h => hinj h]

/-- `e_β e_p` as a combination of the block permutations `σ ⊕ β`. -/
theorem pieriIdem_eq (β : Nat.Partition t) :
    blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p =
      ∑ σ : Perm (Fin t), ∑ τ : Perm (Fin p),
        (spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ * ((p.factorial : ℂ))⁻¹) •
          single (lrPerm σ τ) 1 := by
  rw [blockLeftAlg_centralIdempotent_eq, symIdemRight_eq, mul_smul_comm, Finset.sum_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [smul_mul_assoc, single_mul_single, one_mul, lrPerm_mul, one_mul, mul_one, smul_smul]
  ring_nf

theorem symIdemRight_mul_comm_blockLeftAlg (β : Nat.Partition t) :
    symIdemRight t p * blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) =
      blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p := by
  rw [blockLeftAlg_centralIdempotent_eq, symIdemRight_eq, smul_mul_assoc, Finset.sum_mul,
    mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, single_mul_single, single_mul_single, lrPerm_mul,
    lrPerm_mul]
  simp

theorem pieriIdem_mul_self (β : Nat.Partition t) :
    (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p) *
      (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p) =
    blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p := by
  rw [mul_assoc, ← mul_assoc (symIdemRight t p), symIdemRight_mul_comm_blockLeftAlg,
    mul_assoc, symIdemRight_mul_self, ← mul_assoc, ← map_mul, centralIdempotent_mul_self]

theorem tensorAction_eq_sum {n : ℕ} (x : MonoidAlgebra ℂ (Perm (Fin n))) :
    tensorAction (d := d) x = ∑ τ : Perm (Fin n), x.coeff τ • permTensorMat τ := by
  ext f g
  rw [tensorAction_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Matrix.smul_apply, permTensorMat_apply, smul_eq_mul]

theorem tensorAction_pieriIdem (β : Nat.Partition t) :
    tensorAction (d := d)
        (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p) =
      ∑ σ : Perm (Fin t), ∑ τ : Perm (Fin p),
        (spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ * ((p.factorial : ℂ))⁻¹) •
          permTensorMat (lrPerm σ τ) := by
  rw [pieriIdem_eq, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_smul, tensorAction_single, one_smul]

/-- `T(e_β e_p)` is Hermitian. -/
theorem tensorAction_pieriIdem_conjTranspose (β : Nat.Partition t) :
    (tensorAction (d := d)
        (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p))ᴴ =
      tensorAction (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) *
        symIdemRight t p) := by
  rw [tensorAction_pieriIdem, Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, permTensorMat_conjTranspose,
    lrPerm_inv]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun τ => ?_
  simp only [Equiv.inv_apply, star_mul', star_div₀, star_natCast, star_spechtChar, star_inv₀,
    spechtChar_inv]

/-- `T(e_β e_p)` maps product tensors across the cut to product tensors across the cut. -/
theorem tensorAction_pieriIdem_mulVec (β : Nat.Partition t) (u : (Fin t → Fin d) → ℂ)
    (w : (Fin p → Fin d) → ℂ) :
    tensorAction (d := d)
        (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p) *ᵥ
      (fun f : Fin (t + p) → Fin d => u (f ∘ Fin.castAdd p) * w (f ∘ Fin.natAdd t)) =
    fun f => (∑ σ : Perm (Fin t), spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ *
        u (f ∘ Fin.castAdd p ∘ σ)) *
      (((p.factorial : ℂ))⁻¹ * ∑ τ : Perm (Fin p), w (f ∘ Fin.natAdd t ∘ τ)) := by
  funext f
  rw [tensorAction_pieriIdem, Matrix.sum_mulVec, Finset.sum_apply]
  simp_rw [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
    permTensorMat_mulVec_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h1 : (f ∘ lrPerm σ τ) ∘ Fin.castAdd p = f ∘ Fin.castAdd p ∘ σ := by
    funext l
    simp
  have h2 : (f ∘ lrPerm σ τ) ∘ Fin.natAdd t = f ∘ Fin.natAdd t ∘ τ := by
    funext j
    simp
  rw [h1, h2]
  ring

theorem star_dotProduct_mul_mul_mulVec {ι : Type*} [Fintype ι] (M E : Matrix ι ι ℂ)
    (hM : Mᴴ = M) (X : ι → ℂ) :
    star X ⬝ᵥ ((M * E * M) *ᵥ X) = star (M *ᵥ X) ⬝ᵥ (E *ᵥ (M *ᵥ X)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.star_mulVec, hM]

/-- For a product tensor `X` across the cut, `⟨X, T(e_β e_p E_k e_β e_p) X⟩ ≥ 0`. -/
theorem star_dotProduct_tensorAction_pieri_nonneg (β : Nat.Partition t) (k : ℕ)
    (u : (Fin t → Fin d) → ℂ) (w : (Fin p → Fin d) → ℂ) :
    0 ≤ star (fun f : Fin (t + p) → Fin d => u (f ∘ Fin.castAdd p) * w (f ∘ Fin.natAdd t)) ⬝ᵥ
      (tensorAction ((blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) *
          symIdemRight t p) * matchingAvg t p k *
        (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p)) *ᵥ
        fun f : Fin (t + p) → Fin d => u (f ∘ Fin.castAdd p) * w (f ∘ Fin.natAdd t)) := by
  rw [map_mul, map_mul, star_dotProduct_mul_mul_mulVec _ _ (tensorAction_pieriIdem_conjTranspose β),
    tensorAction_pieriIdem_mulVec]
  exact star_dotProduct_tensorAction_matchingAvg_mulVec_nonneg
    (fun a => ∑ σ : Perm (Fin t), spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ * u (a ∘ σ))
    (fun b => ((p.factorial : ℂ))⁻¹ * ∑ τ : Perm (Fin p), w (b ∘ τ)) k

/-- **Column orthogonality**: `∑_ν χ^ν(τ) χ^ν(σ) = #{g | g τ g⁻¹ = σ}`. -/
theorem sum_spechtChar_mul_spechtChar_eq_card {n : ℕ} (τ σ : Perm (Fin n)) :
    ∑ ν : Nat.Partition n, spechtChar ν τ * spechtChar ν σ =
      (#{g : Perm (Fin n) | g * τ * g⁻¹ = σ} : ℂ) := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  set F : Perm (Fin n) → ℂ := fun σ => (#{g : Perm (Fin n) | g * τ * g⁻¹ = σ} : ℂ) with hF
  have hclass : ∀ σ ρ : Perm (Fin n), F (ρ * σ * ρ⁻¹) = F σ := by
    intro σ ρ
    simp only [hF]
    congr 1
    refine (Finset.card_equiv (Equiv.mulLeft ρ⁻¹) fun g => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft]
    constructor <;> intro h
    · have h' := congrArg (fun x => ρ⁻¹ * x * ρ) h
      convert h' using 1 <;> group
    · have h' := congrArg (fun x => ρ * x * ρ⁻¹) h
      convert h' using 1
      group
  have key := classFun_eq_sum_spechtChar F hclass σ
  change _ = F σ
  rw [key]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hs : ∑ ρ : Perm (Fin n), F ρ * spechtChar ν ρ⁻¹ = (n.factorial : ℂ) * spechtChar ν τ := by
    simp only [hF, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ g : Perm (Fin n), ∑ ρ : Perm (Fin n),
        (if g * τ * g⁻¹ = ρ then (1 : ℂ) else 0) * spechtChar ν ρ⁻¹ = spechtChar ν τ := by
      intro g
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [spechtChar_inv, spechtChar_conj]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hs]
  field_simp

/-- **Averaging over relabelings.** `∑_g ∑_τ y(τ) m(g τ g⁻¹) = ∑_ν f^ν Tr_{V^ν}(y) I_ν(A)`, with
`m(σ) = ∏_i A_{i, σ i}`. -/
theorem sum_conj_eq_sum_spechtChar {n : ℕ} (y : MonoidAlgebra ℂ (Perm (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ g : Perm (Fin n), ∑ τ : Perm (Fin n), y.coeff τ * ∏ i, A i ((g * τ * g⁻¹) i) =
      ∑ ν : Nat.Partition n, spechtChar ν 1 *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) * normImmanant ν A := by
  have h1 : ∀ ν : Nat.Partition n, spechtChar ν 1 *
      LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) * normImmanant ν A =
      ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n),
        y.coeff τ * (spechtChar ν τ * spechtChar ν σ) * ∏ i, A i (σ i) := by
    intro ν
    rw [mul_comm (spechtChar ν 1), mul_assoc, spechtChar_one_mul_normImmanant, trace_spechtAct,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  have h2 : ∀ τ σ : Perm (Fin n), ∑ ν : Nat.Partition n,
      y.coeff τ * (spechtChar ν τ * spechtChar ν σ) * ∏ i, A i (σ i) =
      ∑ g : Perm (Fin n), if g * τ * g⁻¹ = σ then y.coeff τ * ∏ i, A i (σ i) else 0 := by
    intro τ σ
    have e : ∑ ν : Nat.Partition n,
        y.coeff τ * (spechtChar ν τ * spechtChar ν σ) * ∏ i, A i (σ i) =
        y.coeff τ * (∑ ν : Nat.Partition n, spechtChar ν τ * spechtChar ν σ) *
          ∏ i, A i (σ i) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [e, sum_spechtChar_mul_spechtChar_eq_card, card_filter,
      Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp
  have h3 : ∀ τ : Perm (Fin n), ∑ g : Perm (Fin n), y.coeff τ * ∏ i, A i ((g * τ * g⁻¹) i) =
      ∑ σ : Perm (Fin n), ∑ ν : Nat.Partition n,
        y.coeff τ * (spechtChar ν τ * spechtChar ν σ) * ∏ i, A i (σ i) := by
    intro τ
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  calc _ = ∑ τ : Perm (Fin n), ∑ g : Perm (Fin n), y.coeff τ * ∏ i, A i ((g * τ * g⁻¹) i) :=
        Finset.sum_comm
    _ = ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n), ∑ ν : Nat.Partition n,
        y.coeff τ * (spechtChar ν τ * spechtChar ν σ) * ∏ i, A i (σ i) :=
        Finset.sum_congr rfl fun τ _ => h3 τ
    _ = ∑ ν : Nat.Partition n, ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n),
        y.coeff τ * (spechtChar ν τ * spechtChar ν σ) * ∏ i, A i (σ i) := by
        have hsw : ∀ τ : Perm (Fin n), ∑ σ : Perm (Fin n), ∑ ν : Nat.Partition n,
            y.coeff τ * (spechtChar ν τ * spechtChar ν σ) * ∏ i, A i (σ i) =
            ∑ ν : Nat.Partition n, ∑ σ : Perm (Fin n),
              y.coeff τ * (spechtChar ν τ * spechtChar ν σ) * ∏ i, A i (σ i) :=
          fun τ => Finset.sum_comm
        rw [Finset.sum_congr rfl fun τ _ => hsw τ]
        exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun ν _ => (h1 ν).symm

/-- The quadratic form of `T(y)` on a relabelled product vector `⊗_i v_{g i}`. -/
theorem star_tensorVec_comp_dotProduct_tensorAction {n : ℕ} (v : Fin n → Fin d → ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, A i j = ∑ r : Fin d, v i r * star (v j r))
    (y : MonoidAlgebra ℂ (Perm (Fin n))) (g : Perm (Fin n)) :
    star (tensorVec fun i => v (g i)) ⬝ᵥ (tensorAction y *ᵥ tensorVec fun i => v (g i)) =
      ∑ τ : Perm (Fin n), y.coeff τ * ∏ i, A i ((g * τ * g⁻¹) i) := by
  rw [tensorAction_eq_sum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, star_tensorVec_dotProduct_permTensorMat_mulVec,
    smul_eq_mul]
  congr 1
  conv_rhs => rw [← Equiv.prod_comp g]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hA]
  simp [Perm.mul_apply]

theorem spechtAct_mul {n : ℕ} (ν : Nat.Partition n) (a b : MonoidAlgebra ℂ (Perm (Fin n))) :
    spechtAct ν (a * b) = spechtAct ν a ∘ₗ spechtAct ν b :=
  LinearMap.ext fun v => Subtype.ext (mul_assoc a b v.val)

/-- The Pieri-cone coefficient `c_k(ν) = f^ν Tr_{V^ν}(e_β e_p E_k) / f^β`. -/
@[expose] noncomputable def pieriCoeff (β : Nat.Partition t) (p k : ℕ) (ν : Nat.Partition (t + p)) :
    ℝ :=
  (spechtChar ν 1 * LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν
    (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p *
      matchingAvg t p k)) / spechtChar β 1).re

theorem trace_spechtAct_pieri (β : Nat.Partition t) (k : ℕ) (ν : Nat.Partition (t + p)) :
    LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν
      ((blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p) *
        matchingAvg t p k *
        (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p))) =
    LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν
      (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p *
        matchingAvg t p k)) := by
  set z := blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p
  rw [spechtAct_mul, LinearMap.trace_comp_comm', ← spechtAct_mul, ← mul_assoc,
    pieriIdem_mul_self]

theorem spechtChar_one_eq_natCast {n : ℕ} (β : Nat.Partition n) :
    spechtChar β 1 = ((Module.finrank ℂ (spechtSpace β) : ℕ) : ℂ) :=
  spechtChar_one_eq_finrank' β

/-- **Positivity of the Pieri cone columns.** For every base `β ⊢ t`, block size `p`, crossing
number `k`, and positive semidefinite `A`, `∑_ν c_k(ν) I_ν(A) ≥ 0`. -/
theorem pieriCone_immanant_nonneg (β : Nat.Partition t) (p k : ℕ)
    (A : Matrix (Fin (t + p)) (Fin (t + p)) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition (t + p), pieriCoeff β p k ν * (normImmanant ν A).re := by
  obtain ⟨v, hv⟩ := exists_gram_of_posSemidef hA
  have hpos : 0 ≤ ∑ g : Perm (Fin (t + p)),
      star (tensorVec fun i => v (g i)) ⬝ᵥ
        (tensorAction ((blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) *
          symIdemRight t p) * matchingAvg t p k *
          (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p)) *ᵥ
          tensorVec fun i => v (g i)) := by
    refine Finset.sum_nonneg fun g _ => ?_
    have hX : (tensorVec fun i => v (g i)) = fun f : Fin (t + p) → Fin (t + p) =>
        (fun a : Fin t → Fin (t + p) => ∏ l, v (g (Fin.castAdd p l)) (a l)) (f ∘ Fin.castAdd p) *
          (fun b : Fin p → Fin (t + p) => ∏ j, v (g (Fin.natAdd t j)) (b j))
            (f ∘ Fin.natAdd t) := by
      funext f
      simp [tensorVec, Fin.prod_univ_add]
    rw [hX]
    exact star_dotProduct_tensorAction_pieri_nonneg (p := p) (d := t + p) β k
      (fun a : Fin t → Fin (t + p) => ∏ l, v (g (Fin.castAdd p l)) (a l))
      (fun b : Fin p → Fin (t + p) => ∏ j, v (g (Fin.natAdd t j)) (b j))
  simp_rw [star_tensorVec_comp_dotProduct_tensorAction v hv] at hpos
  rw [sum_conj_eq_sum_spechtChar] at hpos
  simp_rw [trace_spechtAct_pieri] at hpos
  set S := ∑ ν : Nat.Partition (t + p), spechtChar ν 1 *
      LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν
        (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p *
          matchingAvg t p k)) * normImmanant ν A with hS
  have hfb := spechtChar_one_eq_natCast β
  set N := Module.finrank ℂ (spechtSpace β)
  have hN : (0 : ℝ) < N := by exact_mod_cast finrank_spechtSpace_pos β
  have hre : ∑ ν : Nat.Partition (t + p), pieriCoeff β p k ν * (normImmanant ν A).re =
      S.re / N := by
    rw [hS, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hIm := normImmanant_im_eq_zero_of_posSemidef ν hA
    simp only [pieriCoeff, hfb, Complex.div_natCast_re, Complex.mul_re, hIm, mul_zero, sub_zero]
    ring
  rw [hre]
  exact div_nonneg (Complex.nonneg_iff.1 hpos).1 hN.le

/-- No `k`-matching with `k ≥ 1` lies in the block subgroup `S_t × S_p`. -/
theorem matchPerm_ne_lrPerm (K : Finset (Fin t)) (hK : K.Nonempty) (h : Fin K.card ↪ Fin p)
    (α : Perm (Fin t)) (β : Perm (Fin p)) : matchPerm K h ≠ lrPerm α β := by
  intro he
  obtain ⟨l, hl⟩ := hK
  have h1 := (movesLeftInto_matchPerm K h l).2 hl
  rw [he, lrPerm_castAdd, Fin.val_castAdd] at h1
  exact absurd h1 (not_le.2 (α l).isLt)

theorem coeff_matchingAvg_lrPerm {k : ℕ} (hk : 1 ≤ k) (α : Perm (Fin t)) (β : Perm (Fin p)) :
    (matchingAvg t p k).coeff (lrPerm α β) = 0 := by
  rw [matchingAvg, matchingSum, coeff_smul, _root_.smul_apply, coeff_sum,
    _root_.sum_apply, Finset.sum_eq_zero, smul_zero]
  intro K hK
  rw [coeff_sum, _root_.sum_apply]
  refine Finset.sum_eq_zero fun h _ => ?_
  have hKn : K.Nonempty := by
    rw [← Finset.card_pos, (Finset.mem_powersetCard.1 hK).2]
    omega
  rw [coeff_single, Finsupp.single_eq_of_ne (matchPerm_ne_lrPerm K hKn h α β).symm]

/-- **Balance of the Pieri cone columns**: `∑_ν c_k(ν) = 0` for `k ≥ 1`. -/
theorem sum_pieriCoeff_eq_zero (β : Nat.Partition t) (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ ν : Nat.Partition (t + p), pieriCoeff β p k ν = 0 := by
  set y := blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p *
    matchingAvg t p k with hy
  have hy1 : y.coeff 1 = 0 := by
    rw [hy, pieriIdem_eq, Finset.sum_mul, coeff_sum, _root_.sum_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Finset.sum_mul, coeff_sum, _root_.sum_apply]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [smul_mul_assoc, coeff_smul, _root_.smul_apply, coeff_single_mul_apply, mul_one, lrPerm_inv,
      coeff_matchingAvg_lrPerm hk, mul_zero, smul_zero]
  have hsum : ∑ ν : Nat.Partition (t + p), spechtChar ν 1 *
      LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) = 0 := by
    simp_rw [trace_spechtAct, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ g : Perm (Fin (t + p)), ∑ ν : Nat.Partition (t + p),
        spechtChar ν 1 * (y.coeff g * spechtChar ν g) =
        y.coeff g * (if g = 1 then ((t + p).factorial : ℂ) else 0) := by
      intro g
      rw [regular_eq_sum_spechtChar, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      ring
    simp_rw [this, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [hy1]
  simp only [pieriCoeff]
  rw [← Complex.re_sum, ← Finset.sum_div, ← hy, hsum, zero_div, Complex.zero_re]

end PieriCone

/-! ### Linear independence of Schur polynomials -/

section SchurIndependence

open MvPolynomial

theorem colLen_zero_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card, YoungDiagram.card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem rowLen_eq_zero_of_colLen_le {μ : YoungDiagram} {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra h
  have h1 : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
  have h2 := YoungDiagram.mem_iff_lt_colLen.1 h1
  omega

theorem youngDiagram_eq_of_rowLen {μ ν : YoungDiagram} {d : ℕ} (hμ : μ.colLen 0 ≤ d)
    (hν : ν.colLen 0 ≤ d) (h : ∀ i < d, μ.rowLen i = ν.rowLen i) : μ = ν := by
  have hr : ∀ i, μ.rowLen i = ν.rowLen i := fun i => by
    by_cases hi : i < d
    · exact h i hi
    · rw [rowLen_eq_zero_of_colLen_le (by omega), rowLen_eq_zero_of_colLen_le (by omega)]
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen, hr]

theorem perm_eq_one_of_strictAnti {d : ℕ} {f g : Fin d → ℕ} (hf : StrictAnti f) (hg : StrictAnti g)
    (σ : Perm (Fin d)) (h : ∀ j, f (σ j) = g j) : σ = 1 := by
  have hmono : StrictMono σ := by
    intro i j hij
    have := hg hij
    rw [← h, ← h] at this
    exact hf.lt_iff_gt.1 this
  have := hmono.eq_id
  ext j
  simp [this]

open Classical in
/-- The coefficient of the leading monomial `x^{μ + δ}` of an alternant. -/
theorem coeff_det_alternantMatrix {d : ℕ} (μ ν : YoungDiagram) (hμ : μ.colLen 0 ≤ d)
    (hν : ν.colLen 0 ≤ d) :
    (alternantMatrix μ (X : Fin d → MvPolynomial (Fin d) ℝ)).det.coeff
        (Finsupp.equivFunOnFinite.symm (shiftedRowLen ν d)) =
      if μ = ν then 1 else 0 := by
  rw [Matrix.det_apply, MvPolynomial.coeff_sum]
  have hterm : ∀ σ : Perm (Fin d),
      (Perm.sign σ • ∏ i, alternantMatrix μ (X : Fin d → MvPolynomial (Fin d) ℝ) (σ i) i).coeff
        (Finsupp.equivFunOnFinite.symm (shiftedRowLen ν d)) =
      if σ = 1 ∧ μ = ν then 1 else 0 := by
    intro σ
    have hprod : ∏ i, alternantMatrix μ (X : Fin d → MvPolynomial (Fin d) ℝ) (σ i) i =
        monomial (∑ i, Finsupp.single (σ i) (shiftedRowLen μ d i)) 1 := by
      rw [monomial_sum_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [alternantMatrix, Matrix.of_apply, X_pow_eq_monomial]
      rfl
    rw [hprod, Units.smul_def, AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_monomial]
    by_cases hc : σ = 1 ∧ μ = ν
    · obtain ⟨rfl, rfl⟩ := hc
      have he : ∑ i, Finsupp.single ((1 : Perm (Fin d)) i) (shiftedRowLen μ d i) =
          Finsupp.equivFunOnFinite.symm (shiftedRowLen μ d) := by
        ext j
        simp [_root_.sum_apply, Finsupp.single_apply]
      rw [ite_eq_left he.symm, ite_eq_left (⟨rfl, rfl⟩ : (1 : Perm (Fin d)) = 1 ∧ μ = μ)]
      simp
    · rw [ite_eq_right hc, ite_eq_right, smul_zero]
      intro he
      apply hc
      have hj : ∀ j, shiftedRowLen μ d (σ⁻¹ j) = shiftedRowLen ν d j := by
        intro j
        have := congrArg (fun e => e j) he.symm
        simp only [_root_.sum_apply] at this
        rw [show (Finsupp.equivFunOnFinite.symm (shiftedRowLen ν d)) j = shiftedRowLen ν d j
          from rfl] at this
        rw [← this, Finset.sum_eq_single (σ⁻¹ j)]
        · simp
        · intro i _ hi
          rw [Finsupp.single_apply, ite_eq_right (fun h' => hi (by rw [h']; simp))]
        · simp
      have hσ := perm_eq_one_of_strictAnti (strictAnti_shiftedRowLen μ d)
        (strictAnti_shiftedRowLen ν d) σ⁻¹ hj
      rw [inv_eq_one] at hσ
      refine ⟨hσ, youngDiagram_eq_of_rowLen hμ hν fun i hi => ?_⟩
      have := hj ⟨i, hi⟩
      rw [hσ, inv_one, Perm.coe_one, id_eq, shiftedRowLen, shiftedRowLen] at this
      simpa using this
  simp_rw [hterm]
  by_cases h : μ = ν
  · rw [Finset.sum_eq_single 1]
    · simp [h]
    · intro σ _ hσ
      simp [hσ]
    · simp
  · simp [h]

/-- **Linear independence of Schur polynomials** in `d ≥ n` variables. -/
theorem eq_zero_of_sum_schurPoly {n d : ℕ} (hd : n ≤ d) (c : Nat.Partition n → ℝ)
    (h : ∀ x : Fin d → ℝ, ∑ ν, c ν * schurPoly (YoungDiagram.ofPartition ν) x = 0)
    (ν0 : Nat.Partition n) : c ν0 = 0 := by
  have hcol : ∀ ν : Nat.Partition n, (YoungDiagram.ofPartition ν).colLen 0 ≤ d := fun ν => by
    have := colLen_zero_le_card (YoungDiagram.ofPartition ν)
    rw [YoungDiagram.card_ofPartition] at this
    omega
  set X : Fin d → MvPolynomial (Fin d) ℝ := MvPolynomial.X
  have hP : ∑ ν, C (c ν) * schurPoly (YoungDiagram.ofPartition ν) X = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, map_mul, eval_C, map_zero]
    have hs : ∀ μ : YoungDiagram, eval x (schurPoly μ X) = schurPoly μ x := fun μ => by
      have := map_schurPoly (eval x) μ X
      simpa [X] using this
    simp_rw [hs]
    exact h x
  have hA : ∑ ν, C (c ν) * (alternantMatrix (YoungDiagram.ofPartition ν) X).det = 0 := by
    have := congrArg (· * (vandermondeRev X).det) hP
    simp only [zero_mul, Finset.sum_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [mul_assoc, schurPoly_mul_vandermonde _ (hcol ν)]
  have hc := congrArg
    (fun P : MvPolynomial (Fin d) ℝ => P.coeff
      (Finsupp.equivFunOnFinite.symm (shiftedRowLen (YoungDiagram.ofPartition ν0) d))) hA
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at hc
  rw [Finset.sum_eq_single ν0, coeff_det_alternantMatrix _ _ (hcol ν0) (hcol ν0),
    ite_eq_left rfl, mul_one] at hc
  · simpa using hc
  · intro ν _ hν
    rw [coeff_det_alternantMatrix _ _ (hcol ν) (hcol ν0),
      ite_eq_right (fun h => hν (ofPartition_injective n h)), mul_zero]
  · simp

end SchurIndependence

/-! ### The horizontal Pieri rule for `e_β e_p` -/

section HorizontalPieri

variable {n d : ℕ}

/-- `Tr(Z_ν D^{⊗ n} T(y)) = s_ν(x) Tr_{V^ν}(y)` for a diagonal `D = diag(x)`. -/
theorem trace_centralProj_mul_diag_mul_tensorAction (ν : Nat.Partition n) (x : Fin d → ℂ)
    (y : MonoidAlgebra ℂ (Perm (Fin n))) :
    (centralProj ν * tensorMat (fun _ : Fin n => Matrix.diagonal x) * tensorAction y).trace =
      schurPoly (YoungDiagram.ofPartition ν) x *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) := by
  have hf := spechtChar_one_ne_zero' ν
  have hZD : (centralProj (d := d) ν * tensorMat (fun _ : Fin n => Matrix.diagonal x)).trace =
      spechtChar ν 1 * schurPoly (YoungDiagram.ofPartition ν) x := by
    rw [trace_centralProj_mul_tensorMat_eq, trace_youngIdempotent_mul_tensorMat_diagonal]
  rw [tensorAction_eq_sum, Matrix.mul_sum, Matrix.trace_sum, trace_spechtAct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_centralProj_mul_mul_permTensorMat ν _
      (fun σ => permTensorMat_mul_tensorMat σ (Matrix.diagonal x)), hZD]
  field_simp

/-- `Tr(D^{⊗ n} T(y)) = ∑_ν s_ν(x) Tr_{V^ν}(y)` for a diagonal `D = diag(x)`. -/
theorem trace_diag_mul_tensorAction (x : Fin d → ℂ) (y : MonoidAlgebra ℂ (Perm (Fin n))) :
    (tensorMat (fun _ : Fin n => Matrix.diagonal x) * tensorAction y).trace =
      ∑ ν : Nat.Partition n, schurPoly (YoungDiagram.ofPartition ν) x *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) := by
  conv_lhs => rw [← Matrix.one_mul (tensorMat _), ← sum_centralProj (n := n) (d := d)]
  rw [Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun ν _ => trace_centralProj_mul_diag_mul_tensorAction ν x y

theorem trace_diag_mul_permTensorMat (x : Fin d → ℂ) (π : Perm (Fin n)) :
    (tensorMat (fun _ : Fin n => Matrix.diagonal x) * permTensorMat π).trace =
      ∑ f : Fin n → Fin d, if f ∘ ⇑π⁻¹ = f then ∏ i, x (f i) else 0 := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.diag, mul_permTensorMat_apply, tensorMat_diagonal, Matrix.diagonal_apply]
  by_cases h : f ∘ ⇑π⁻¹ = f
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h]

theorem trace_diag_mul_permTensorMat_lrPerm {t p : ℕ} (x : Fin d → ℂ) (σ : Perm (Fin t))
    (τ : Perm (Fin p)) :
    (tensorMat (fun _ : Fin (t + p) => Matrix.diagonal x) * permTensorMat (lrPerm σ τ)).trace =
      (tensorMat (fun _ : Fin t => Matrix.diagonal x) * permTensorMat σ).trace *
        (tensorMat (fun _ : Fin p => Matrix.diagonal x) * permTensorMat τ).trace := by
  rw [trace_diag_mul_permTensorMat, trace_diag_mul_permTensorMat, trace_diag_mul_permTensorMat,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Fintype.sum_equiv (Fin.appendEquiv t p).symm _ _ fun f => ?_)
  set a := f ∘ Fin.castAdd p
  set b := f ∘ Fin.natAdd t
  have hf : f = Fin.append a b := (Fin.append_castAdd_natAdd).symm
  have hsymm : (Fin.appendEquiv t p).symm f = (a, b) := by
    rw [Equiv.symm_apply_eq, hf]
    rfl
  rw [hsymm]
  simp only
  have hcomp : f ∘ ⇑(lrPerm σ τ)⁻¹ = Fin.append (a ∘ ⇑σ⁻¹) (b ∘ ⇑τ⁻¹) := by
    rw [lrPerm_inv]
    funext i
    induction i using Fin.addCases <;> simp [a, b]
  have hiff : f ∘ ⇑(lrPerm σ τ)⁻¹ = f ↔ a ∘ ⇑σ⁻¹ = a ∧ b ∘ ⇑τ⁻¹ = b := by
    rw [hcomp]
    constructor
    · intro h
      constructor
      · funext l
        have := congrFun h (Fin.castAdd p l)
        simpa [a] using this
      · funext j
        have := congrFun h (Fin.natAdd t j)
        simpa [b] using this
    · rintro ⟨h1, h2⟩
      rw [h1, h2, ← hf]
  have hprod : ∏ i, x (f i) = (∏ l, x (a l)) * ∏ j, x (b j) := by
    rw [Fin.prod_univ_add]
    rfl
  rw [hprod]
  by_cases h1 : a ∘ ⇑σ⁻¹ = a
  · by_cases h2 : b ∘ ⇑τ⁻¹ = b
    · rw [ite_eq_left (hiff.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 (hiff.1 h).2), ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h => h1 (hiff.1 h).1), ite_eq_right h1, zero_mul]

theorem ofPartition_indiscrete (p : ℕ) :
    YoungDiagram.ofPartition (Nat.Partition.indiscrete p) = rowDiagram p := by
  ext ⟨i, j⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h := YoungDiagram.card_ofPartition (Nat.Partition.indiscrete 0)
    rw [YoungDiagram.card, Finset.card_eq_zero] at h
    simp [h, mem_rowDiagram]
  · simp [YoungDiagram.ofPartition, YoungDiagram.mem_ofRowLens,
      Nat.Partition.indiscrete_parts hp.ne', mem_rowDiagram]

/-- `Tr(D^{⊗(t+p)} T(e_β e_p)) = f^β s_β(x) h_p(x)`. -/
theorem trace_diag_mul_tensorAction_pieriIdem {t p : ℕ} (β : Nat.Partition t) (x : Fin d → ℂ) :
    (tensorMat (fun _ : Fin (t + p) => Matrix.diagonal x) *
        tensorAction (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) *
          symIdemRight t p)).trace =
      spechtChar β 1 * schurPoly (YoungDiagram.ofPartition β) x * schurPoly (rowDiagram p) x := by
  rw [tensorAction_pieriIdem, Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_diag_mul_permTensorMat_lrPerm]
  have hL : ∑ σ : Perm (Fin t), spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ *
      (tensorMat (fun _ : Fin t => Matrix.diagonal x) * permTensorMat σ).trace =
      spechtChar β 1 * schurPoly (YoungDiagram.ofPartition β) x := by
    rw [← trace_youngIdempotent_mul_tensorMat_diagonal, ← trace_centralProj_mul_tensorMat_eq,
      Matrix.trace_mul_comm, centralProj_eq_sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hR : ((p.factorial : ℂ))⁻¹ * ∑ τ : Perm (Fin p),
      (tensorMat (fun _ : Fin p => Matrix.diagonal x) * permTensorMat τ).trace =
      schurPoly (rowDiagram p) x := by
    have := trace_youngIdempotent_mul_tensorMat_diagonal d (Nat.Partition.indiscrete p) x
    rw [← ofPartition_indiscrete, ← this, ← one_mul (Matrix.trace _),
      ← spechtChar_indiscrete p 1, ← trace_centralProj_mul_tensorMat_eq, Matrix.trace_mul_comm,
      centralProj_eq_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, spechtChar_indiscrete,
      spechtChar_indiscrete]
    ring
  rw [← hL, ← hR, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

/-- `ν / β` is a horizontal strip: `β ⊆ ν` and no two cells of `ν \ β` lie in the same column. -/
@[expose] def IsHorizStripOver (β ν : YoungDiagram) : Prop :=
  β ≤ ν ∧ ∀ x ∈ ν.cells \ β.cells, ∀ y ∈ ν.cells \ β.cells, x.2 = y.2 → x = y

theorem interlaces_iff_isHorizStripOver (β ν : YoungDiagram) :
    Interlaces β ν ↔ IsHorizStripOver β ν := by
  constructor
  · rintro ⟨hle, hi⟩
    refine ⟨hle, ?_⟩
    have key : ∀ i i' j, i < i' → (i', j) ∈ ν → (i, j) ∉ β → False := by
      intro i i' j hii' hy hx
      have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hy
      have h2 := ν.rowLen_anti (i + 1) i' hii'
      have h3 := hi i
      exact hx (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
    rintro ⟨i, j⟩ hx ⟨i', j'⟩ hy (hj : j = j')
    subst hj
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hx hy
    rcases lt_trichotomy i i' with h | h | h
    · exact (key i i' j h hy.1 hx.2).elim
    · rw [h]
    · exact (key i' i j h hx.1 hy.2).elim
  · rintro ⟨hle, h⟩
    refine ⟨hle, fun i => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    set j := β.rowLen i
    have h1 : (i + 1, j) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.2 hlt
    have h2 : (i, j) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.2
      (lt_of_lt_of_le hlt (ν.rowLen_anti i (i + 1) (Nat.le_succ i)))
    have h3 : (i, j) ∉ β := fun hm => by
      have := YoungDiagram.mem_iff_lt_rowLen.1 hm
      omega
    have h4 : (i + 1, j) ∉ β := fun hm => by
      have := YoungDiagram.mem_iff_lt_rowLen.1 hm
      have := β.rowLen_anti i (i + 1) (Nat.le_succ i)
      omega
    have := h (i, j) (by simp [h2, h3]) (i + 1, j) (by simp [h1, h4]) rfl
    simp at this

open Classical in
theorem sum_finset_eq_sum_partition {N : ℕ} {M : Type*} [AddCommMonoid M]
    (H : Finset YoungDiagram) (hH : ∀ μ ∈ H, μ.card = N) (g : YoungDiagram → M) :
    ∑ μ ∈ H, g μ = ∑ ν : Nat.Partition N,
      if YoungDiagram.ofPartition ν ∈ H then g (YoungDiagram.ofPartition ν) else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_image (fun a _ b _ h => ofPartition_injective N h)]
  congr 1
  ext μ
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hμ
    exact ⟨μ.toPartition (hH μ hμ), by rw [YoungDiagram.ofPartition_toPartition]; exact hμ,
      YoungDiagram.ofPartition_toPartition _⟩
  · rintro ⟨ν, hν, rfl⟩
    exact hν

open Classical in
/-- **The horizontal Pieri rule in `ℂ[S_{t+p}]`.** The trace of `e_β e_p` on the Specht module `V^ν`
is `f^β` if `ν / β` is a horizontal strip, and `0` otherwise. -/
theorem trace_centralIdempotent_mul_symIdemRight {t : ℕ} (β : Nat.Partition t) (p : ℕ)
    (ν : Nat.Partition (t + p)) :
    LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν
        (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p)) =
      if IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) then
        spechtChar β 1 else 0 := by
  set e := blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p
  set H := horizStrips (YoungDiagram.ofPartition β) (t + p) p
  have hβcol : (YoungDiagram.ofPartition β).colLen 0 ≤ t + p := by
    have := colLen_zero_le_card (YoungDiagram.ofPartition β)
    rw [YoungDiagram.card_ofPartition] at this
    omega
  have hH : ∀ μ ∈ H, μ.card = t + p := fun μ hμ => by
    rw [(mem_horizStrips.1 hμ).2.1, YoungDiagram.card_ofPartition]
  have hmem : ∀ ν : Nat.Partition (t + p), YoungDiagram.ofPartition ν ∈ H ↔
      IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) := by
    intro ν
    rw [mem_horizStrips, ← interlaces_iff_isHorizStripOver, YoungDiagram.card_ofPartition,
      YoungDiagram.card_ofPartition]
    have := colLen_zero_le_card (YoungDiagram.ofPartition ν)
    rw [YoungDiagram.card_ofPartition] at this
    constructor
    · exact fun h => h.2.2
    · exact fun h => ⟨this, rfl, h⟩
  -- the identity of polynomial functions
  set c : Nat.Partition (t + p) → ℂ := fun ν =>
    LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν e) -
      if YoungDiagram.ofPartition ν ∈ H then spechtChar β 1 else 0 with hc
  have hid : ∀ x : Fin (t + p) → ℝ,
      ∑ ν, ((schurPoly (YoungDiagram.ofPartition ν) x : ℝ) : ℂ) * c ν = 0 := by
    intro x
    have hcast : ∀ μ : YoungDiagram,
        schurPoly μ (fun i => (x i : ℂ)) = ((schurPoly μ x : ℝ) : ℂ) := fun μ =>
      (map_schurPoly Complex.ofRealHom μ x).symm
    have h1 := trace_diag_mul_tensorAction (fun i => (x i : ℂ)) e
    rw [trace_diag_mul_tensorAction_pieriIdem] at h1
    have h2 := schurPoly_mul_hsymm (YoungDiagram.ofPartition β) hβcol p x
    rw [← schurPoly_one_row] at h2
    simp_rw [hcast] at h1
    have h3 : spechtChar β 1 * ((schurPoly (YoungDiagram.ofPartition β) x : ℝ) : ℂ) *
        ((schurPoly (rowDiagram p) x : ℝ) : ℂ) =
        ∑ ν : Nat.Partition (t + p), ((schurPoly (YoungDiagram.ofPartition ν) x : ℝ) : ℂ) *
          (if YoungDiagram.ofPartition ν ∈ H then spechtChar β 1 else 0) := by
      rw [mul_assoc, ← Complex.ofReal_mul, h2, Complex.ofReal_sum, Finset.mul_sum,
        sum_finset_eq_sum_partition H hH]
      refine Finset.sum_congr rfl fun ν _ => ?_
      split_ifs <;> ring
    simp only [hc, mul_sub, Finset.sum_sub_distrib]
    rw [← h1, h3, sub_self]
  have hzero : ∀ ν, c ν = 0 := by
    intro ν
    have hre := eq_zero_of_sum_schurPoly (le_refl (t + p)) (fun ν => (c ν).re) (fun x => by
      have := congrArg Complex.re (hid x)
      simpa [Complex.re_sum, Complex.mul_re, mul_comm] using this) ν
    have him := eq_zero_of_sum_schurPoly (le_refl (t + p)) (fun ν => (c ν).im) (fun x => by
      have := congrArg Complex.im (hid x)
      simpa [Complex.im_sum, Complex.mul_im, mul_comm] using this) ν
    exact Complex.ext hre him
  have := hzero ν
  rw [hc, sub_eq_zero] at this
  rw [this]
  simp only [hmem]

end HorizontalPieri

end Lieb
