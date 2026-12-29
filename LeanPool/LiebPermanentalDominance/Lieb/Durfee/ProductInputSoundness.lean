/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.CoherentBranching

/-!
# Soundness of product-input restricted-type certificates

This file formalizes the soundness of the product-input restricted-type certificate verifier
used in `paper/paper.tex`, `certificates/verifiers/product_input/d12_even/prices.py`,
`certificates/verifiers/product_input/d12_even/recheck.py`,
`certificates/verifiers/product_input/d13_packed/mixed_height.py`, and
`certificates/verifiers/product_input/d13_w18/verify_type.py`.

For a first-row width `q ≥ 2`, tail height `r` (`1 ≤ r`, `r + 1 ≤ q`), and a restricted long
type `γ` with `γ.colLen 0 ≤ r` and `γ.rowLen 0 ≤ q`, mixed sectors are indexed by legal
horizontal removals `S ⊆ γ.cells` of size `|S| ≤ q`, with raw mixed gap
`gap(q, r, S) = ∏_{x ∈ S} (r + 2q - 1 + c(x)) / r^{\overline{|S|}}
               - ∏_{x ∈ S} (q - 1 + c(x)) / (-q)^{\overline{|S|}}`.

On product inputs `a ⊗ w` (`a` `γ`-isotypic in `(ℂ^q)^{⊗ s}`, `w` a symmetrized product of `q`
vectors in `ℂ^q`), we prove the validity of the three certificate inequality families:

1. **Pairwise marked rank** (`ProductPriceTerm.markedRank j`, `1 ≤ j < q`):
   `C(q, j) * v_j(S) - v_q(S)` has nonnegative expectation.
2. **Shared Schmidt-rank hook budget** (`ProductPriceTerm.sharedSchmidt k`, `1 ≤ k < q`):
   `newton(q, k, S) - 1_{S = Z} * W_k(Z)` has nonnegative expectation.
3. **Signed residual comparison** (`ProductPriceTerm.signedResidual J`, `1 ≤ |J| < q`):
   flipping the sign of negative ordinary outputs on the `J`-marked contraction gives a
   nonnegative mixed-sector inequality.

## Main public exports (`namespace Lieb.Durfee`)

* `Lieb.Durfee.ProductPriceTerm`: the three certificate term constructors (`sharedSchmidt`,
  `markedRank`, `signedResidual`).
* `Lieb.Durfee.ProductTypeCert`: exact nonnegative rational price list.
* `Lieb.Durfee.ProductTypeCertValid`: validity of a certificate on `(q, r, γ)`.
* `Lieb.Durfee.firstRow_height_drop_of_productCerts`: soundness theorem turning per-type
  product-input certificates into the first-row height drop for `lam`.
-/

public section

open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee.HD7

namespace Lieb.Durfee

section TermSoundness

open scoped ComplexOrder

open scoped Classical ComplexOrder in
private theorem marked_rank_contraction_norm :
    ∀ {n : ℕ},
    ∀ {s : ℕ},
    ∀ (γ : Nat.Partition s),
    ∀ (a : (Fin s → Fin (n + 2)) → ℂ),
    ∀ (w : (Fin (n + 2) → Fin (n + 2)) → ℂ),
    ∀ {j : ℕ},
    ∀ (_hjq : j < n + 2),
    let q : ℕ := n + 2
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hrow : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2),
    let Z := fullStrip γd
    ∀ (_hZcard : Z.card = q),
    ∀ (_hqs : q ≤ s),
    ∀ (hjs : j ≤ s),
    ∀ (hjle : j ≤ q),
    let α₀d := removeDiag γd Z
    ∀ (hα₀card : α₀d.card = s - q),
    let α₀ : Nat.Partition (s - q) := α₀d.toPartition hα₀card
    let P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ *
        symIdemTail (Nat.sub_le s q)
    let L := (Z.powersetCard j).filter (fun J => IsLegalRemoval γd J)
    ∀ (hμJ_card : ∀ J ∈ L, (removeDiag γd J).card = s - j),
    let μOf : (J : Finset (ℕ × ℕ)) → J ∈ L → Nat.Partition (s - j) :=
        fun J hJ => (removeDiag γd J).toPartition (hμJ_card J hJ)
    ∀ (_hμOf_inj : ∀ J₁ (h₁ : J₁ ∈ L) J₂ (h₂ : J₂ ∈ L), μOf J₁ h₁ = μOf J₂ h₂ → J₁ = J₂),
    let eOf : (J : Finset (ℕ × ℕ)) → J ∈ L → MonoidAlgebra ℂ (Perm (Fin s)) :=
        fun J hJ => blockLeftAlg (Nat.sub_le s j) (centralIdempotent (μOf J hJ))
    let M : Perm (Fin s) → (Fin (s - q) → Fin q) → (Fin (q - j) → Fin q) → (Fin (q - j) →
      Fin q) → ℂ :=
        fun σ f0 cM gR =>
          ∑ J ∈ L.attach,
            contractK j hjs hjle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
              q) σ *ᵥ a)) w
              (joinFin (show s - q ≤ s - j by omega) f0 (cM ∘ finCongr (by omega))) gR
    ∀ σ : Perm (Fin s),
    ∑ f0 : Fin (s - q) → Fin q, ∑ cM : Fin (q - j) → Fin q, ∑ gR : Fin (q - j) → Fin q,
      star (M σ f0 cM gR) * M σ f0 cM gR =
    ∑ J ∈ L.attach, ∑ fL : Fin (s - j) → Fin q, ∑ gR : Fin (q - j) → Fin q,
      star (contractK j hjs hjle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
        q) σ *ᵥ a)) w fL gR) *
        contractK j hjs hjle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
          q) σ *ᵥ a)) w fL gR := by
  classical
  intro n s γ a w j hjq q γd hrow Z hZcard hqs hjs hjle α₀d hα₀card α₀ P L hμJ_card μOf hμOf_inj
    eOf M σ
  have hrecomb : ∀ F : (Fin (s - j) → Fin q) → ℂ,
      ∑ f0 : Fin (s - q) → Fin q, ∑ cM : Fin (q - j) → Fin q,
        F (joinFin (show s - q ≤ s - j by omega) f0 (cM ∘ finCongr (by omega))) =
      ∑ fL : Fin (s - j) → Fin q, F fL := fun F => by
    rw [sum_fin_eq_sum_joinFin (show s - q ≤ s - j by omega) F]
    refine Finset.sum_congr rfl fun f0 _ => ?_
    let eM : (Fin (q - j) → Fin q) ≃ (Fin ((s - j) - (s - q)) → Fin q) :=
      Equiv.arrowCongr (finCongr (by omega : (s - j) - (s - q) = q - j)).symm (Equiv.refl _)
    exact Fintype.sum_equiv eM _ _ fun _ => rfl
  simp_rw [M]
  rw [hrecomb (fun fL => ∑ gR : Fin (q - j) → Fin q,
    star (∑ J ∈ L.attach, contractK j hjs hjle
        (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR) *
      (∑ J ∈ L.attach, contractK j hjs hjle
        (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR))]
  rw [Finset.sum_comm]
  have horth : ∀ gR : Fin (q - j) → Fin q,
      ∑ fL : Fin (s - j) → Fin q,
        star (∑ J ∈ L.attach, contractK j hjs hjle
            (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR) *
          (∑ J ∈ L.attach, contractK j hjs hjle
            (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR) =
      ∑ J ∈ L.attach, ∑ fL : Fin (s - j) → Fin q,
        star (contractK j hjs hjle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
          q) σ *ᵥ a)) w fL gR) *
          contractK j hjs hjle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
            q) σ *ᵥ a)) w fL gR := by
    intro gR
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J₁ _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single J₁]
    · intro J₂ _ hJne
      have hμne : μOf J₁.val J₁.property ≠ μOf J₂.val J₂.property := fun h =>
        hJne (Subtype.ext (hμOf_inj J₁.val J₁.property J₂.val J₂.property h).symm)
      exact contractK_blockLeft_orth hjs hjle hμne P (permTensorMat (d := q) σ *ᵥ a) w gR
    · intro h; exact absurd (Finset.mem_attach _ _) h
  simp_rw [horth]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_comm

open scoped Classical ComplexOrder in
private theorem marked_rank_contraction_trace :
    ∀ {n : ℕ},
    ∀ {s : ℕ},
    ∀ (γ : Nat.Partition s),
    ∀ (a : (Fin s → Fin (n + 2)) → ℂ),
    ∀ (w : (Fin (n + 2) → Fin (n + 2)) → ℂ),
    ∀ {j : ℕ},
    ∀ (_hjq : j < n + 2),
    let q : ℕ := n + 2
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hrow : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2),
    let Z := fullStrip γd
    ∀ (_hwS : IsSymT w),
    ∀ (_hZcard : Z.card = q),
    ∀ (_hZleg : IsLegalRemoval γd Z),
    ∀ (hqs : q ≤ s),
    ∀ (hjs : j ≤ s),
    ∀ (hjle : j ≤ q),
    let α₀d := removeDiag γd Z
    ∀ (hα₀card : α₀d.card = s - q),
    let α₀ : Nat.Partition (s - q) := α₀d.toPartition hα₀card
    ∀ (_hα₀_eq : YoungDiagram.ofPartition α₀ = α₀d),
    let P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ *
        symIdemTail (Nat.sub_le s q)
    ∀ (_hhorZ : IsHorizStripOver (YoungDiagram.ofPartition α₀) γd),
    let L := (Z.powersetCard j).filter (fun J => IsLegalRemoval γd J)
    ∀ (hμJ_card : ∀ J ∈ L, (removeDiag γd J).card = s - j),
    let μOf : (J : Finset (ℕ × ℕ)) → J ∈ L → Nat.Partition (s - j) :=
        fun J hJ => (removeDiag γd J).toPartition (hμJ_card J hJ)
    ∀ (_hμOf_eq : ∀ J (hJ : J ∈ L), YoungDiagram.ofPartition (μOf J hJ) = removeDiag γd J),
    let eOf : (J : Finset (ℕ × ℕ)) → J ∈ L → MonoidAlgebra ℂ (Perm (Fin s)) :=
        fun J hJ => blockLeftAlg (Nat.sub_le s j) (centralIdempotent (μOf J hJ))
    let M : Perm (Fin s) → (Fin (s - q) → Fin q) → (Fin (q - j) → Fin q) → (Fin (q - j) →
      Fin q) → ℂ :=
        fun σ f0 cM gR =>
          ∑ J ∈ L.attach,
            contractK j hjs hjle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
              q) σ *ᵥ a)) w
              (joinFin (show s - q ≤ s - j by omega) f0 (cM ∘ finCongr (by omega))) gR
    let elim0q : Fin (q - q) → Fin q := Fin.elim0 ∘ finCongr (Nat.sub_self q)
    ∀ σ f0,
    ∑ cM, M σ f0 cM cM =
      contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w f0 elim0q := by
  classical
  intro n s γ a w j hjq q γd hrow Z hwS hZcard hZleg hqs hjs hjle α₀d hα₀card α₀ hα₀_eq P hhorZ L
    hμJ_card μOf hμOf_eq eOf M elim0q σ f0
  simp only [M]
  rw [Finset.sum_comm]
  have hJterm : ∀ J : {J // J ∈ L},
      ∑ cM : Fin (q - j) → Fin q,
        contractK j hjs hjle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
            q) σ *ᵥ a)) w
          (joinFin (show s - q ≤ s - j by omega) f0 (cM ∘ finCongr (by omega))) cM =
      ((sliceWeight J.val Z / ((q.choose j : ℕ) : ℚ) : ℚ) : ℂ) *
        contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d :=
          q) σ *ᵥ a)) w f0 elim0q := by
    intro J
    have hα₀μ : YoungDiagram.ofPartition α₀ ≤ YoungDiagram.ofPartition (μOf J.val J.property) := by
      rw [hα₀_eq, hμOf_eq J.val J.property, ← YoungDiagram.cells_subset_iff, removeDiag_cells hZleg,
        removeDiag_cells (Finset.mem_filter.1 J.property).2]
      exact Finset.sdiff_subset_sdiff Subset.rfl (Finset.mem_powersetCard.1
        (Finset.mem_filter.1 J.property).1).1
    have hμγ : YoungDiagram.ofPartition (μOf J.val J.property) ≤ γd := by
      rw [hμOf_eq J.val J.property]; exact (isHorizStripOver_removeDiag
          (Finset.mem_filter.1 J.property).2).1
    have hsd1 : γd.cells \ (YoungDiagram.ofPartition (μOf J.val J.property)).cells = J.val := by
      rw [hμOf_eq J.val J.property]; exact sdiff_removeDiag_cells (Finset.mem_filter.1 J.property).2
    have hsd2 : γd.cells \ (YoungDiagram.ofPartition α₀).cells = Z := by
      rw [hα₀_eq]; exact sdiff_removeDiag_cells hZleg
    rw [sharedSchmidt_trace_term hjle hqs γ α₀ (μOf J.val J.property) hhorZ hα₀μ hμγ a w hwS σ f0]
    simp only [γd] at hsd1 hsd2; rw [hsd1, hsd2]
  simp_rw [hJterm, ← Finset.sum_mul]
  have hsum1 : ∑ J ∈ L.attach, ((sliceWeight J.val Z / ((q.choose j : ℕ) : ℚ) : ℚ) : ℂ) = 1 := by
    rw [Finset.sum_attach L (fun J => ((sliceWeight J Z / ((q.choose j : ℕ) : ℚ) : ℚ) : ℂ))]
    have hsum_L : ∑ J ∈ L, ((sliceWeight J Z / ((q.choose j : ℕ) : ℚ) : ℚ) : ℂ) =
        ∑ J ∈ Z.powersetCard j, ((sliceWeight J Z / ((q.choose j : ℕ) : ℚ) : ℚ) : ℂ) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun J hJ hJnot => ?_
      have hnot : ¬ IsLegalRemoval γd J := fun h => hJnot (Finset.mem_filter.2 ⟨hJ, h⟩)
      rw [sliceWeight_eq_zero_of_not_isLegalRemoval (Finset.mem_powersetCard.1 hJ).1 hnot,
        zero_div]
      simp
    rw [hsum_L, ← Rat.cast_sum, ← Finset.sum_div,
      sum_sliceWeight_powersetCard (boxContent_injOn_fullStrip γd) (by
        rw [hZcard]
        exact hjle), hZcard,
      div_self (Nat.cast_ne_zero.2 (Nat.choose_pos hjle).ne'), Rat.cast_one]
  rw [hsum1, one_mul]

open scoped Classical ComplexOrder in
private theorem marked_rank_difference_nonnegative :
    ∀ {n : ℕ},
    ∀ {s : ℕ},
    ∀ (γ : Nat.Partition s),
    ∀ (a : (Fin s → Fin (n + 2)) → ℂ),
    ∀ (w : (Fin (n + 2) → Fin (n + 2)) → ℂ),
    ∀ {j : ℕ},
    let q : ℕ := n + 2
    let γd := YoungDiagram.ofPartition γ
    let Z := fullStrip γd
    ∀ (hμc_card : (compDiag γd s q).card = s * (n + 1)),
    let μc : Nat.Partition (s * (n + 1)) := (compDiag γd s q).toPartition hμc_card
    let c : ℝ := ((n + 1).factorial : ℝ) ^ s
    let fac : ℝ := c⁻¹ * (∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ))) / ((s.descFactorial q : ℕ) : ℝ)
    ∀ (_hreal : 0 ≤
      fac *
          ∑ ν,
            (eigenW (dualTN a) w μc ν).re *
              ↑(↑(q.choose j) * markedMoment q j (stripOfDualDiag γd s q
                (YoungDiagram.ofPartition ν))) -
        fac * ∑ ν, (eigenW (dualTN a) w μc ν).re * ↑(markedMoment q q (stripOfDualDiag γd s q
          (YoungDiagram.ofPartition ν)))),
    ∀ (_hfac_pos : 0 < fac),
    0 ≤ ∑ ν : Nat.Partition (s * (n + 1) + q),
    (eigenW (dualTN a) w μc ν).re *
      ((((q.choose j : ℕ) : ℚ) * markedMoment q j (stripOfDualDiag γd s q
        (YoungDiagram.ofPartition ν)) -
        markedMoment q q (stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)) : ℚ) : ℝ) := by
  classical
  intro n s γ a w j q γd Z hμc_card μc c fac hreal hfac_pos
  have h1 : 0 ≤ fac * ∑ ν : Nat.Partition (s * (n + 1) + q),
      (eigenW (dualTN a) w μc ν).re *
        ((((q.choose j : ℕ) : ℚ) * markedMoment q j (stripOfDualDiag γd s q
          (YoungDiagram.ofPartition ν)) -
          markedMoment q q (stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)) : ℚ) : ℝ) := by
    have heq : fac * ∑ ν : Nat.Partition (s * (n + 1) + q),
        (eigenW (dualTN a) w μc ν).re *
          ((((q.choose j : ℕ) : ℚ) * markedMoment q j (stripOfDualDiag γd s q
            (YoungDiagram.ofPartition ν)) -
            markedMoment q q (stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)) : ℚ) : ℝ) =
        fac * ∑ ν : Nat.Partition (s * (n + 1) + q),
          (eigenW (dualTN a) w μc ν).re *
            ((((q.choose j : ℕ) : ℚ) * markedMoment q j (stripOfDualDiag γd s q
              (YoungDiagram.ofPartition ν)) : ℚ) : ℝ) -
        fac * ∑ ν : Nat.Partition (s * (n + 1) + q),
          (eigenW (dualTN a) w μc ν).re *
            (markedMoment q q (stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)) : ℝ) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Rat.cast_sub, mul_sub]
    rw [heq]; linarith
  exact (mul_nonneg_iff_of_pos_left hfac_pos).1 h1

open scoped Classical ComplexOrder in
private theorem marked_rank_sum_bound :
    ∀ {n : ℕ},
    ∀ {s : ℕ},
    ∀ (γ : Nat.Partition s),
    ∀ (a : (Fin s → Fin (n + 2)) → ℂ),
    ∀ (_ha : centralProj (d := n + 2) γ *ᵥ a = a),
    ∀ (w : (Fin (n + 2) → Fin (n + 2)) → ℂ),
    ∀ {j : ℕ},
    ∀ (_hjq : j < n + 2),
    let q : ℕ := n + 2
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hrow : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2),
    let Z := fullStrip γd
    ∀ (_hwS : IsSymT w),
    ∀ (_hZcard : Z.card = q),
    ∀ (hqs : q ≤ s),
    ∀ (hjs : j ≤ s),
    ∀ (hjle : j ≤ q),
    let α₀d := removeDiag γd Z
    ∀ (hα₀card : α₀d.card = s - q),
    let α₀ : Nat.Partition (s - q) := α₀d.toPartition hα₀card
    ∀ (_hα₀_eq : YoungDiagram.ofPartition α₀ = α₀d),
    let P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ *
        symIdemTail (Nat.sub_le s q)
    let L := (Z.powersetCard j).filter (fun J => IsLegalRemoval γd J)
    ∀ (hμJ_card : ∀ J ∈ L, (removeDiag γd J).card = s - j),
    let μOf : (J : Finset (ℕ × ℕ)) → J ∈ L → Nat.Partition (s - j) :=
        fun J hJ => (removeDiag γd J).toPartition (hμJ_card J hJ)
    let eOf : (J : Finset (ℕ × ℕ)) → J ∈ L → MonoidAlgebra ℂ (Perm (Fin s)) :=
        fun J hJ => blockLeftAlg (Nat.sub_le s j) (centralIdempotent (μOf J hJ))
    let M : Perm (Fin s) → (Fin (s - q) → Fin q) → (Fin (q - j) → Fin q) → (Fin (q - j) →
      Fin q) → ℂ :=
        fun σ f0 cM gR =>
          ∑ J ∈ L.attach,
            contractK j hjs hjle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
              q) σ *ᵥ a)) w
              (joinFin (show s - q ≤ s - j by omega) f0 (cM ∘ finCongr (by omega))) gR
    ∀ (_hM_rank : ∀ σ f0,
          star (∑ cM, M σ f0 cM cM) * (∑ cM, M σ f0 cM cM) ≤
            ((q.choose j : ℕ) : ℂ) * ∑ cM, ∑ gR, star (M σ f0 cM gR) * M σ f0 cM gR),
    let elim0q : Fin (q - q) → Fin q := Fin.elim0 ∘ finCongr (Nat.sub_self q)
    ∀ (_hM_tr : ∀ σ f0,
          ∑ cM, M σ f0 cM cM =
            contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w f0 elim0q),
    mSumK q a w / ((s.descFactorial q : ℕ) : ℂ) ≤
    ((q.choose j : ℕ) : ℂ) * ((s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ f0 : Fin (s - q) → Fin q,
      ∑ cM : Fin (q - j) → Fin q, ∑ gR : Fin (q - j) → Fin q, star (M σ f0 cM gR) *
        M σ f0 cM gR) := by
  classical
  intro n s γ a ha w j hjq q γd hrow Z hwS hZcard hqs hjs hjle α₀d hα₀card α₀ hα₀_eq P L hμJ_card
    μOf eOf M hM_rank elim0q hM_tr
  rw [← sharedSchmidt_mSumQ_eq_full hqs γ α₀ hrow hα₀_eq a ha w hwS]
  have htr_sum : ∑ σ : Perm (Fin s), ∑ f0 : Fin (s - q) → Fin q,
        star (contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d :=
          q) σ *ᵥ a)) w f0 elim0q) *
          contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w f0 elim0q =
      ∑ σ : Perm (Fin s), ∑ f0 : Fin (s - q) → Fin q,
        star (∑ cM, M σ f0 cM cM) * (∑ cM, M σ f0 cM cM) :=
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun f0 _ => by rw [hM_tr σ f0]
  rw [htr_sum]
  have hs0 : (0 : ℂ) ≤ (s.factorial : ℂ)⁻¹ := by
    rw [show ((s.factorial : ℂ)⁻¹) = ((((s.factorial : ℝ)⁻¹) : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.2 (inv_nonneg.2 (Nat.cast_nonneg _))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hs0
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun f0 _ => hM_rank σ f0

open scoped Classical ComplexOrder in
private theorem marked_rank_total_expansion :
    ∀ {n : ℕ},
    ∀ {s : ℕ},
    ∀ (γ : Nat.Partition s),
    ∀ (a : (Fin s → Fin (n + 2)) → ℂ),
    ∀ (_ha : centralProj (d := n + 2) γ *ᵥ a = a),
    ∀ (w : (Fin (n + 2) → Fin (n + 2)) → ℂ),
    ∀ {_j : ℕ},
    let q : ℕ := n + 2
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2),
    ∀ (_hrow : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2),
    let Z := fullStrip γd
    ∀ (_hwS : IsSymT w),
    ∀ (_hγcard : γd.card = s),
    ∀ (_hZcard : Z.card = q),
    ∀ (hμc_card : (compDiag γd s q).card = s * (n + 1)),
    let μc : Nat.Partition (s * (n + 1)) := (compDiag γd s q).toPartition hμc_card
    ∀ (_hμc : YoungDiagram.ofPartition μc = compDiag γd s q),
    ∀ (_hqmc_pos : ∀ x ∈ Z, (0 : ℝ) < (q : ℝ) - (boxContent x : ℝ)),
    let c : ℝ := ((n + 1).factorial : ℝ) ^ s
    ∀ (_heig_other : ∀ (μ : Nat.Partition (s * (n + 1))) (ν : Nat.Partition (s * (n + 1) + q)),
          μ ≠ μc → eigenW (dualTN a) w μ ν = 0),
    mSumK q a w / ((s.descFactorial q : ℕ) : ℂ) =
    ((((c⁻¹ * (∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ))) / ((s.descFactorial q : ℕ) : ℝ)) *
      ∑ ν : Nat.Partition (s * (n + 1) + q),
        (eigenW (dualTN a) w μc ν).re *
          (markedMoment q q (stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)) : ℝ) : ℝ) :
            ℂ)) := by
  classical
  intro n s γ a ha w j q γd hcol hrow Z hwS hγcard hZcard hμc_card μc hμc hqmc_pos c heig_other
  rw [sharedSchmidt_mSumQ_re γ hcol hrow a ha w hwS]
  rw [Finset.sum_eq_single μc (fun μ _ hne => Finset.sum_eq_zero fun ν _ => by
    rw [heig_other μ ν hne, Complex.zero_re]; split_ifs <;> rfl) (by simp)]
  simp only [c, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  have hZ_fac : ∏ x ∈ Z, ((q : ℝ) + (boxContent x : ℝ)) =
      (∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ))) *
        ∏ x ∈ Z, (((q : ℝ) + (boxContent x : ℝ)) / ((q : ℝ) - (boxContent x : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    field_simp [(hqmc_pos x hx).ne']
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases hE0 : eigenW (dualTN a) w μc ν = 0
  · rw [hE0, Complex.zero_re]; split_ifs <;> ring
  have hhor : IsHorizStripOver (YoungDiagram.ofPartition μc) (YoungDiagram.ofPartition ν) := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_not_horiz _ w hwS h)
  have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ q := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_lt_colLen _ w (by omega))
  set S := stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)
  have hSleg : IsLegalRemoval γd S := stripOfDualDiag_isLegalRemoval hγcard hcol hrow.le
    (hμc ▸ hhor) hνcol
  by_cases hSZ : S = Z
  · rw [ite_eq_left hSZ]
    have hmm : (markedMoment q q S : ℝ) =
        ∏ x ∈ Z, (((q : ℝ) + (boxContent x : ℝ)) / ((q : ℝ) - (boxContent x : ℝ))) := by
      rw [hSZ]; unfold markedMoment
      have hpc : Z.powersetCard q = {Z} := by
        ext K; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
        exact ⟨fun ⟨hsub, hc⟩ => Finset.eq_of_subset_of_card_le hsub (by omega),
          fun h => by subst h; exact ⟨Subset.refl _, hZcard⟩⟩
      rw [hpc, Finset.sum_singleton, Nat.choose_self, hZcard]
      have hsw : sliceWeight Z Z = 1 := by simp [sliceWeight]
      rw [hsw]
      simp only [Nat.cast_one, mul_one, div_one, one_mul, Rat.cast_prod, Rat.cast_div,
        Rat.cast_intCast, Rat.cast_sub, Rat.cast_natCast]
      refine Finset.prod_congr rfl fun x _ => by push_cast; ring
    rw [hmm, hZ_fac]; ring
  · rw [ite_eq_right hSZ]
    have hlt : S.card < q := by
      have hle' := card_le_rowLen_of_isLegalRemoval hSleg
      rw [hrow] at hle'
      exact lt_of_le_of_ne hle' fun hc => hSZ (eq_fullStrip_of_card_eq hSleg (by rw [hc, hrow]))
    have hpc : S.powersetCard q = ∅ := Finset.powersetCard_eq_empty.2 hlt
    have hmm : markedMoment q q S = 0 := by simp [markedMoment, hpc]
    rw [hmm, Rat.cast_zero]; ring

open scoped Classical in
/-- Sums over the legal removals `J ⊆ Z` of size `j` that are contained in the legal removal
`S ⊆ Z`, weighted by `sliceWeight J S`, are sums over all subsets of `S` of size `j`: the weight
of an illegal removal vanishes. -/
private theorem sum_attach_ite_subset_eq {γd : YoungDiagram} {Z S : Finset (ℕ × ℕ)} (hSZ : S ⊆ Z)
    (hSleg : IsLegalRemoval γd S) (j : ℕ) (F : Finset (ℕ × ℕ) → ℂ) :
    ∑ J ∈ ((Z.powersetCard j).filter (fun J => IsLegalRemoval γd J)).attach,
      (if J.val ⊆ S then ((sliceWeight J.val S : ℚ) : ℂ) * F J.val else 0) =
      ∑ J ∈ S.powersetCard j, ((sliceWeight J S : ℚ) : ℂ) * F J := by
  rw [Finset.sum_attach ((Z.powersetCard j).filter (fun J => IsLegalRemoval γd J))
    (fun J => if J ⊆ S then ((sliceWeight J S : ℚ) : ℂ) * F J else 0)]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun J => J ⊆ S)]
  have h0 : ∑ J ∈ ((Z.powersetCard j).filter (fun J => IsLegalRemoval γd J)).filter
      (fun J => ¬ J ⊆ S), (if J ⊆ S then ((sliceWeight J S : ℚ) : ℂ) * F J else 0) = 0 :=
    Finset.sum_eq_zero fun J hJ => by simp [(Finset.mem_filter.1 hJ).2]
  rw [h0, add_zero]
  have hfilt_eq : ((Z.powersetCard j).filter (fun J => IsLegalRemoval γd J)).filter
      (fun J => J ⊆ S) = (S.powersetCard j).filter (fun J => IsLegalRemoval γd J) := by
    ext J; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨⟨_, hJc⟩, hJl⟩, hJS⟩ => ⟨⟨hJS, hJc⟩, hJl⟩,
      fun ⟨⟨hJS, hJc⟩, hJl⟩ => ⟨⟨⟨hJS.trans hSZ, hJc⟩, hJl⟩, hJS⟩⟩
  rw [hfilt_eq]
  have hite : ∀ J ∈ (S.powersetCard j).filter (fun J => IsLegalRemoval γd J),
      (if J ⊆ S then ((sliceWeight J S : ℚ) : ℂ) * F J else 0) =
        ((sliceWeight J S : ℚ) : ℂ) * F J :=
    fun J hJ => ite_eq_left (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hJ).1).1
  rw [Finset.sum_congr rfl hite]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun J hJ hJnot => ?_
  have hnot : ¬ IsLegalRemoval γd J := fun h => hJnot (Finset.mem_filter.2 ⟨hJ, h⟩)
  rw [sliceWeight_eq_zero_of_not_isLegalRemoval_subset
    (Finset.mem_powersetCard.1 hJ).1 hSleg hnot, Rat.cast_zero, zero_mul]

open scoped Classical ComplexOrder in
private theorem marked_rank_weighted_expansion : ∀ {n : ℕ}, ∀ {s : ℕ}, ∀ (γ : Nat.Partition s),
    ∀ (a : (Fin s → Fin (n + 2)) → ℂ), ∀ (_ha : centralProj (d := n + 2) γ *ᵥ a = a),
    ∀ (w : (Fin (n + 2) → Fin (n + 2)) → ℂ), ∀ {j : ℕ}, ∀ (_hjq : j < n + 2),
    let q : ℕ := n + 2
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2),
    ∀ (_hrow : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2),
    let Z := fullStrip γd
    ∀ (_hwS : IsSymT w),
    ∀ (_hγcard : γd.card = s),
    ∀ (_hZcard : Z.card = q),
    ∀ (_hZleg : IsLegalRemoval γd Z),
    ∀ (_hqs : q ≤ s),
    ∀ (hjs : j ≤ s),
    ∀ (hjle : j ≤ q),
    ∀ (hμc_card : (compDiag γd s q).card = s * (n + 1)),
    let μc : Nat.Partition (s * (n + 1)) := (compDiag γd s q).toPartition hμc_card
    ∀ (_hμc : YoungDiagram.ofPartition μc = compDiag γd s q),
    let α₀d := removeDiag γd Z
    ∀ (hα₀card : α₀d.card = s - q),
    let α₀ : Nat.Partition (s - q) := α₀d.toPartition hα₀card
    ∀ (_hα₀_eq : YoungDiagram.ofPartition α₀ = α₀d),
    let P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ *
        symIdemTail (Nat.sub_le s q)
    ∀ (_hhorZ : IsHorizStripOver (YoungDiagram.ofPartition α₀) γd),
    let L := (Z.powersetCard j).filter (fun J => IsLegalRemoval γd J)
    ∀ (hμJ_card : ∀ J ∈ L, (removeDiag γd J).card = s - j),
    let μOf : (J : Finset (ℕ × ℕ)) → J ∈ L → Nat.Partition (s - j) :=
        fun J hJ => (removeDiag γd J).toPartition (hμJ_card J hJ)
    ∀ (_hμOf_eq : ∀ J (hJ : J ∈ L), YoungDiagram.ofPartition (μOf J hJ) = removeDiag γd J),
    ∀ (_hqmc_pos : ∀ x ∈ Z, (0 : ℝ) < (q : ℝ) - (boxContent x : ℝ)),
    let eOf : (J : Finset (ℕ × ℕ)) → J ∈ L → MonoidAlgebra ℂ (Perm (Fin s)) :=
        fun J hJ => blockLeftAlg (Nat.sub_le s j) (centralIdempotent (μOf J hJ))
    let M : Perm (Fin s) → (Fin (s - q) → Fin q) → (Fin (q - j) → Fin q) → (Fin (q - j) →
      Fin q) → ℂ := fun σ f0 cM gR =>
          ∑ J ∈ L.attach, contractK j hjs hjle (tensorAction (eOf J.val J.property *
              P) *ᵥ (permTensorMat
            (d := q) σ *ᵥ a)) w (joinFin (show s - q ≤ s - j by omega) f0 (cM ∘ finCongr (by
            omega))) gR
    ∀ (_hM_hs : ∀ σ : Perm (Fin s), ∑ f0 : Fin (s - q) → Fin q, ∑ cM : Fin (q - j) → Fin q, ∑ gR :
        Fin (q - j) → Fin q, star (M σ f0 cM gR) * M σ f0 cM gR = ∑ J ∈ L.attach, ∑ fL : Fin (s -
        j) → Fin q, ∑ gR : Fin (q - j) → Fin q, star (contractK j hjs hjle (tensorAction (eOf J.val
        J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR) * contractK j hjs hjle
            (tensorAction
        (eOf J.val J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR),
    let c : ℝ := ((n + 1).factorial : ℝ) ^ s
    ((q.choose j : ℕ) : ℂ) * ((s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ f0 : Fin (s - q) → Fin q,
      ∑ cM : Fin (q - j) → Fin q, ∑ gR : Fin (q - j) → Fin q, star (M σ f0 cM gR) * M σ f0 cM gR) =
    ((((c⁻¹ * (∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ))) / ((s.descFactorial q : ℕ) : ℝ)) *
      ∑ ν : Nat.Partition (s * (n + 1) + q), (eigenW (dualTN a) w μc ν).re *
          ((((q.choose j : ℕ) : ℚ) * markedMoment q j (stripOfDualDiag γd s q
            (YoungDiagram.ofPartition ν)) : ℚ) : ℝ) : ℝ) : ℂ)) := by
  classical
  intro n s γ a ha w j hjq q γd hcol hrow Z hwS hγcard hZcard hZleg hqs hjs hjle hμc_card μc hμc
    α₀d hα₀card α₀ hα₀_eq P hhorZ L hμJ_card μOf hμOf_eq hqmc_pos eOf M hM_hs c
  simp_rw [hM_hs]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  have hterm_J : ∀ J : {J // J ∈ L}, ((q.choose j : ℕ) : ℂ) * ((s.factorial : ℂ)⁻¹ * ∑ σ : Perm
      (Fin s), ∑ fL : Fin (s - j) → Fin q, ∑ gR : Fin (q - j) → Fin q, star (contractK j hjs hjle
      (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR) *
        contractK j hjs hjle (tensorAction (eOf J.val J.property * P) *ᵥ
          (permTensorMat (d := q) σ *ᵥ a)) w fL gR) =
      (((c : ℂ)⁻¹ * (∏ x ∈ Z, ((q : ℂ) - (boxContent x : ℂ))) / ((s.descFactorial q : ℕ) : ℂ)) *
      ((q.choose j : ℕ) : ℂ)⁻¹) * ∑ ν : Nat.Partition (s * (n + 1) + q), eigenW (dualTN a) w μc ν
      * (if J.val ⊆ stripOfDualDiag γd s q (YoungDiagram.ofPartition ν) then
            ((sliceWeight J.val (stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) * ∏
              x ∈ J.val, ((((2 * q : ℤ) - ((stripOfDualDiag γd s q (YoungDiagram.ofPartition
              ν)).card : ℤ) + boxContent x : ℤ) : ℚ) : ℂ) / ((q : ℂ) - (boxContent x : ℂ))
          else 0) := by
    intro J
    have hJleg : IsLegalRemoval γd J.val := (Finset.mem_filter.1 J.property).2
    have hJcard : J.val.card = j := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 J.property).1).2
    have hJZ : J.val ⊆ Z := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 J.property).1).1
    have hα₀μ : YoungDiagram.ofPartition α₀ ≤ YoungDiagram.ofPartition (μOf J.val J.property) := by
      rw [hα₀_eq, hμOf_eq J.val J.property, ← YoungDiagram.cells_subset_iff, removeDiag_cells hZleg,
        removeDiag_cells hJleg]
      exact Finset.sdiff_subset_sdiff Subset.rfl hJZ
    have hμγ : YoungDiagram.ofPartition (μOf J.val J.property) ≤ γd := by
      rw [hμOf_eq J.val J.property]; exact (isHorizStripOver_removeDiag hJleg).1
    have havg := avg_perm_contractK_pieriTail_eq hjle hqs α₀
      (μOf J.val J.property) γ hhorZ hα₀μ hμγ a ha w hwS
    have hsd1 : γd.cells \ (YoungDiagram.ofPartition (μOf J.val J.property)).cells = J.val := by
      rw [hμOf_eq J.val J.property]; exact sdiff_removeDiag_cells hJleg
    have hsd2 : γd.cells \ (YoungDiagram.ofPartition α₀).cells = Z := by
      rw [hα₀_eq]; exact sdiff_removeDiag_cells hZleg
    rw [hsd1, hsd2] at havg
    rw [havg]
    have hratio := sliceWeight_mul_spechtChar_ratio hjle hqs γ α₀ (μOf J.val J.property) hrow hcol
      hα₀_eq hJleg hJcard (hμOf_eq J.val J.property)
    have hmns := markedNormSq_eq_sum_eigenW hjs hjle γ hcol hrow.le μc hμc J.val hJleg hJcard
      (μOf J.val J.property) (hμOf_eq J.val J.property) a ha w hwS
    have hcj_ne : ((q.choose j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hjle).ne'
    have hdj_ne : ((s.descFactorial j : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hjs).ne'
    have hqmcJ_ne : ∏ x ∈ J.val, ((q : ℂ) - (boxContent x : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun x hx => by
        have : (0 : ℝ) < (q : ℝ) - (boxContent x : ℝ) := hqmc_pos x (hJZ hx)
        exact_mod_cast this.ne'
    have hqpcJ_ne : ∀ x ∈ J.val, ((q : ℂ) + (boxContent x : ℂ)) ≠ 0 := fun x hx => by
      have hxγ : x ∈ γd.cells := (Finset.mem_sdiff.1 ((sdiff_removeDiag_cells hJleg).symm ▸ hx)).1
      have hrow' : x.1 < γd.colLen 0 := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1
        ((YoungDiagram.mem_cells _).1 hxγ)) (γd.colLen_anti 0 x.2 (Nat.zero_le _))
      have hq_row : x.1 < q := hrow'.trans (show γd.colLen 0 < q from hcol)
      have : (0 : ℤ) < (q : ℤ) + boxContent x := by
        simp only [boxContent]
        omega
      exact_mod_cast this.ne'
    have hdq_ne : ((s.descFactorial q : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hqs).ne'
    have h1 : ((q.choose j : ℕ) : ℂ) * (((sliceWeight J.val Z / ((q.choose j : ℕ) : ℚ) : ℚ) : ℂ) *
        (spechtChar α₀ 1 / spechtChar (μOf J.val J.property) 1) *
            markedNormSq j hjs hjle (μOf J.val J.property) a
        w) = ((((s.descFactorial j : ℕ) : ℂ) / ((s.descFactorial q : ℕ) : ℂ)) * (∏ x ∈ Z, ((q : ℂ)
        - (boxContent x : ℂ))) / (∏ x ∈ J.val, ((q : ℂ) - (boxContent x : ℂ)))) * (((s.descFactorial
        j : ℕ) : ℂ) * ((q.choose j : ℕ) : ℂ))⁻¹ * (((s.descFactorial j : ℕ) : ℂ) * ((q.choose j :
        ℕ) : ℂ) * markedNormSq j hjs hjle (μOf J.val J.property) a w) := by
      rw [Rat.cast_div, Rat.cast_natCast]
      have hrat' : ((sliceWeight J.val Z : ℚ) : ℂ) *
          (spechtChar α₀ 1 / spechtChar (μOf J.val J.property) 1)
        = (((s.descFactorial j : ℕ) : ℂ) / ((s.descFactorial q : ℕ) : ℂ)) * (∏ x ∈ Z, ((q : ℂ) -
        (boxContent x : ℂ))) / (∏ x ∈ J.val, ((q : ℂ) - (boxContent x : ℂ))) := by
        rw [eq_div_iff hqmcJ_ne]; exact hratio
      have hre : ((q.choose j : ℕ) : ℂ) * (((sliceWeight J.val Z : ℚ) : ℂ) / ((q.choose j : ℕ) : ℂ)
        * (spechtChar α₀ 1 / spechtChar (μOf J.val J.property) 1) *
            markedNormSq j hjs hjle (μOf J.val J.property) a
        w) = (((sliceWeight J.val Z : ℚ) : ℂ) *
            (spechtChar α₀ 1 / spechtChar (μOf J.val J.property) 1)) *
        markedNormSq j hjs hjle (μOf J.val J.property) a w := by field_simp [hcj_ne]
      rw [hre, hrat']; field_simp [hcj_ne, hdj_ne, hdq_ne, hqmcJ_ne]
    rw [h1, hmns]
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    set S := stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)
    by_cases hJS : J.val ⊆ S
    · rw [ite_eq_left hJS]
      simp only [markedContractionFactor, hJS, ↓reduceIte, Rat.cast_mul, Rat.cast_prod,
        Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_intCast]
      have hprod_eq : (∏ x ∈ J.val, ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ)) *
          (∏ x ∈ J.val, ((((2 *
          (q : ℤ) - (S.card : ℤ) + boxContent x : ℤ) : ℂ)) / ((q : ℂ) + (boxContent x : ℂ)))) / (∏
          x ∈ J.val, ((q : ℂ) - (boxContent x : ℂ))) = ∏ x ∈ J.val, ((((2 * (q : ℤ) - (S.card : ℤ) +
          boxContent x : ℤ) : ℂ)) / ((q : ℂ) - (boxContent x : ℂ))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun x hx => ?_
        have hne1 := hqpcJ_ne x hx
        have hne2 : (q : ℂ) - (boxContent x : ℂ) ≠ 0 := by
          have : (0 : ℝ) < (q : ℝ) - (boxContent x : ℝ) := hqmc_pos x (hJZ hx)
          exact_mod_cast this.ne'
        have h1 : ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ) = (q : ℂ) + (boxContent x : ℂ) := by
          push_cast; ring
        rw [h1]; field_simp [hne1, hne2]
      have hcC : (((n + 1).factorial : ℂ) ^ s) = (c : ℂ) := by simp [c]
      rw [hcC, ← hprod_eq]
      dsimp only [q] at hcj_ne hdq_ne hqmcJ_ne ⊢
      have hre : ∀ (dj dq pZ pJ cj cC pqc eig sw p2q : ℂ), dj ≠ 0 → cj ≠ 0 → dq ≠ 0 → pJ ≠ 0 →
          ((dj / dq * pZ / pJ) * (dj * cj)⁻¹ * (cC⁻¹ * pqc)) * (eig * (sw * p2q)) =
            ((cC⁻¹ * pZ / dq) * cj⁻¹) * (eig * (sw * (pqc * p2q / pJ))) := by
        intro dj dq pZ pJ cj cC pqc eig sw p2q hdj hcj hdq hpJ
        field_simp [hdj, hcj, hdq, hpJ]
      exact hre _ _ _ _ _ _ _ _ _ _ hdj_ne hcj_ne hdq_ne hqmcJ_ne
    · rw [ite_eq_right hJS]
      simp only [markedContractionFactor, hJS, ↓reduceIte, Rat.cast_zero, mul_zero]
  simp_rw [hterm_J, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_prod,
    Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases hE0 : eigenW (dualTN a) w μc ν = 0
  · rw [hE0, Complex.zero_re]; simp
  have hhor : IsHorizStripOver (YoungDiagram.ofPartition μc) (YoungDiagram.ofPartition ν) := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_not_horiz _ w hwS h)
  have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ q := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_lt_colLen _ w (by omega))
  set S := stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)
  have hSleg : IsLegalRemoval γd S := stripOfDualDiag_isLegalRemoval hγcard hcol hrow.le
    (hμc ▸ hhor) hνcol
  have hSZ : S ⊆ Z := subset_fullStrip_of_isLegalRemoval hSleg
  have heig_re : eigenW (dualTN a) w μc ν = (((eigenW (dualTN a) w μc ν).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [(Complex.nonneg_iff.1 (eigenW_nonneg (dualTN a) w μc ν)).2])
  conv_lhs => rw [← Finset.mul_sum, heig_re]
  -- Compare `∑ J ∈ L.attach, if J ⊆ S then ...` with `C(q, j)^2 * markedMoment q j S`
  have hsum_mm : ∑ J ∈ L.attach, (if J.val ⊆ S then
          ((sliceWeight J.val S : ℚ) : ℂ) * ∏ x ∈ J.val, ((((2 * q : ℤ) - (S.card : ℤ) +
              boxContent x : ℤ) : ℚ) : ℂ) / ((q : ℂ) - (boxContent x : ℂ))
        else 0) =
      ∑ J ∈ S.powersetCard j, ((sliceWeight J S : ℚ) : ℂ) * ∏ x ∈ J, ((((2 * q : ℤ) - (S.card : ℤ)
          + boxContent x : ℤ) : ℚ) : ℂ) / ((q : ℂ) - (boxContent x : ℂ)) :=
    sum_attach_ite_subset_eq hSZ hSleg j fun J => ∏ x ∈ J, ((((2 * q : ℤ) - (S.card : ℤ) +
      boxContent x : ℤ) : ℚ) : ℂ) / ((q : ℂ) - (boxContent x : ℂ))
  rw [hsum_mm]
  have hcj_ne : ((q.choose j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hjle).ne'
  rw [Complex.ofReal_ratCast]
  simp only [markedMoment, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, Rat.cast_sum, Rat.cast_prod, Rat.cast_sub, Rat.cast_intCast]
  have halg : ∀ (A B E Ssum : ℂ), B ≠ 0 →
      A * B⁻¹ * (E * Ssum) = A * (E * (B * (1 / (B * B) * Ssum))) := fun A B E Ssum hB => by
    field_simp [hB]
  exact halg _ _ _ _ hcj_ne

/-- **Family 1 (`markedRank`) soundness**:
for `γ ⊢ s` with `γ.colLen 0 < q`, `γ.rowLen 0 = q` (`q = n + 2`), `centralProj γ *ᵥ a = a`,
`IsSymProd w`, and `1 ≤ j < q`, the mixed-sector expectation of `productPriceCol q γ
(.markedRank j)`
is nonnegative. -/
theorem markedRank_nonneg {n s : ℕ} (γ : Nat.Partition s)
    (hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hrow : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymProd w)
    {j : ℕ} (_hj1 : 1 ≤ j) (hjq : j < n + 2) :
    0 ≤ ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
      (eigenW (dualTN a) w μ ν).re *
        productPriceCol (n + 2) (YoungDiagram.ofPartition γ) (.markedRank j)
          (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n +
            2) (YoungDiagram.ofPartition ν)) := by
  classical
  let q : ℕ := n + 2
  set γd := YoungDiagram.ofPartition γ
  set Z := fullStrip γd
  have hwS : IsSymT w := isSymT_of_isSymProd hw
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  have hZcard : Z.card = q := by rw [card_fullStrip, hrow]
  have hZleg : IsLegalRemoval γd Z := isLegalRemoval_fullStrip γd
  have hqs : q ≤ s := by have := removeDiag_card hZleg; omega
  have hjs : j ≤ s := by omega
  have hjle : j ≤ q := hjq.le
  have hμc_card : (compDiag γd s q).card = s * (n + 1) := by
    rw [compDiag_card_eq γd hcol.le hγcard.le, hγcard,
      show s * q = s * (n + 1) + s by dsimp [q]; ring, Nat.add_sub_cancel]
  let μc : Nat.Partition (s * (n + 1)) := (compDiag γd s q).toPartition hμc_card
  have hμc : YoungDiagram.ofPartition μc = compDiag γd s q :=
    YoungDiagram.ofPartition_toPartition hμc_card
  let α₀d := removeDiag γd Z
  have hα₀card : α₀d.card = s - q := by
    have := removeDiag_card hZleg; change α₀d.card + Z.card = γd.card at this; omega
  set α₀ : Nat.Partition (s - q) := α₀d.toPartition hα₀card
  have hα₀_eq : YoungDiagram.ofPartition α₀ = α₀d := YoungDiagram.ofPartition_toPartition hα₀card
  set P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ *
    symIdemTail (Nat.sub_le s q)
  have hhorZ : IsHorizStripOver (YoungDiagram.ofPartition α₀) γd := by
    rw [hα₀_eq]; exact isHorizStripOver_removeDiag hZleg
  set L := (Z.powersetCard j).filter (fun J => IsLegalRemoval γd J)
  have hμJ_card : ∀ J ∈ L, (removeDiag γd J).card = s - j := fun J hJ => by
    have h1 := removeDiag_card (Finset.mem_filter.1 hJ).2
    have h2 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hJ).1).2
    omega
  let μOf : (J : Finset (ℕ × ℕ)) → J ∈ L → Nat.Partition (s - j) :=
    fun J hJ => (removeDiag γd J).toPartition (hμJ_card J hJ)
  have hμOf_eq : ∀ J (hJ : J ∈ L), YoungDiagram.ofPartition (μOf J hJ) = removeDiag γd J :=
    fun J hJ => YoungDiagram.ofPartition_toPartition (hμJ_card J hJ)
  have hμOf_inj : ∀ J₁ (h₁ : J₁ ∈ L) J₂ (h₂ : J₂ ∈ L), μOf J₁ h₁ = μOf J₂ h₂ → J₁ = J₂ := by
    intro J₁ h₁ J₂ h₂ heq
    have h1 := congrArg YoungDiagram.ofPartition heq
    rw [hμOf_eq J₁ h₁, hμOf_eq J₂ h₂] at h1
    rw [← sdiff_removeDiag_cells (Finset.mem_filter.1 h₁).2,
      ← sdiff_removeDiag_cells (Finset.mem_filter.1 h₂).2, h1]
  have hqmc_pos : ∀ x ∈ Z, (0 : ℝ) < (q : ℝ) - (boxContent x : ℝ) := by
    intro x hx
    simp only [Z, fullStrip, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have hc' : c < q := by simp only [q, ← hrow]; exact hc
    have hcp : 0 < γd.colLen c := (YoungDiagram.mem_iff_lt_colLen).1
      ((YoungDiagram.mem_iff_lt_rowLen).2 hc)
    have : (0 : ℤ) < (q : ℤ) - boxContent (γd.colLen c - 1, c) := by
      simp only [boxContent]; omega
    exact_mod_cast this
  obtain ⟨uW, vW, hw_fac⟩ := isSymProd_factor_choose hw hjle
  let eOf : (J : Finset (ℕ × ℕ)) → J ∈ L → MonoidAlgebra ℂ (Perm (Fin s)) :=
    fun J hJ => blockLeftAlg (Nat.sub_le s j) (centralIdempotent (μOf J hJ))
  let M : Perm (Fin s) → (Fin (s - q) → Fin q) → (Fin (q - j) → Fin q) → (Fin (q - j) → Fin q) →
    ℂ :=
    fun σ f0 cM gR =>
      ∑ J ∈ L.attach,
        contractK j hjs hjle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
            q) σ *ᵥ a)) w
          (joinFin (show s - q ≤ s - j by omega) f0 (cM ∘ finCongr (by omega))) gR
  -- Step 1: Rank `≤ C(q, j)` bound on each `(σ, f0)`
  have hM_rank : ∀ σ f0,
      star (∑ cM, M σ f0 cM cM) * (∑ cM, M σ f0 cM cM) ≤
        ((q.choose j : ℕ) : ℂ) * ∑ cM, ∑ gR, star (M σ f0 cM gR) * M σ f0 cM gR := by
    intro σ f0
    let U : Fin (q.choose j) → (Fin (q - j) → Fin q) → ℂ := fun t cM =>
      ∑ J ∈ L.attach, ∑ c : Fin j → Fin q,
        (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a))
          (joinTail hjs (joinFin (show s - q ≤ s - j by omega) f0 (cM ∘ finCongr (by omega))) c) *
          star (uW t c)
    refine HD7.trace_sq_le_rank_mul_hs U (fun t gR => star (vW t gR)) (M σ f0) fun cM gR => ?_
    simp only [M, U, contractK, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hw_fac c gR, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [star_mul']; ring
  -- Step 2: Trace of `M σ f0` equals `contractK q (tensorAction P *ᵥ (σ *ᵥ a)) w f0 elim0q`
  let elim0q : Fin (q - q) → Fin q := Fin.elim0 ∘ finCongr (Nat.sub_self q)
  have hM_tr : ∀ σ f0,
      ∑ cM, M σ f0 cM cM =
        contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w f0 elim0q :=
    @marked_rank_contraction_trace n s γ a w j hjq hrow hwS hZcard hZleg hqs hjs hjle hα₀card
      hα₀_eq hhorZ hμJ_card hμOf_eq
  -- Step 3: HS norm squared of `M σ f0` (orthogonal over `J ∈ L`)
  have hM_hs : ∀ σ : Perm (Fin s),
      ∑ f0 : Fin (s - q) → Fin q, ∑ cM : Fin (q - j) → Fin q, ∑ gR : Fin (q - j) → Fin q,
        star (M σ f0 cM gR) * M σ f0 cM gR =
      ∑ J ∈ L.attach, ∑ fL : Fin (s - j) → Fin q, ∑ gR : Fin (q - j) → Fin q,
        star (contractK j hjs hjle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
          q) σ *ᵥ a)) w fL gR) *
          contractK j hjs hjle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
            q) σ *ᵥ a)) w fL gR :=
    @marked_rank_contraction_norm n s γ a w j hjq hrow hZcard hqs hjs hjle hα₀card hμJ_card hμOf_inj
  -- Step 4: Average over `σ` and evaluate both sides via `sharedSchmidt_mSumQ_re` & Export 3C-1!
  have hsum_ineq : mSumK q a w / ((s.descFactorial q : ℕ) : ℂ) ≤
      ((q.choose j : ℕ) : ℂ) * ((s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ f0 : Fin (s - q) →
        Fin q,
        ∑ cM : Fin (q - j) → Fin q, ∑ gR : Fin (q - j) → Fin q, star (M σ f0 cM gR) *
          M σ f0 cM gR) :=
    @marked_rank_sum_bound n s γ a ha w j hjq hrow hwS hZcard hqs hjs hjle hα₀card hα₀_eq
      hμJ_card hM_rank hM_tr
  set c : ℝ := ((n + 1).factorial : ℝ) ^ s
  have hc_pos : 0 < c := pow_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) _
  have hhdq_pos : (0 : ℝ) < ((s.descFactorial q : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.descFactorial_pos.2 hqs)
  have hqmc_prod_pos : (0 : ℝ) < ∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ)) := Finset.prod_pos hqmc_pos
  have heig_other : ∀ (μ : Nat.Partition (s * (n + 1))) (ν : Nat.Partition (s * (n + 1) + q)),
      μ ≠ μc → eigenW (dualTN a) w μ ν = 0 := fun μ ν hne => by
    unfold eigenW
    rw [centralIdempotent_mul_comm ν, map_mul, ← Matrix.mulVec_mulVec,
      tensorAction_blockLeftAlg_mulVec_prodT]
    have hμ0 : centralProj (d := q) μ *ᵥ dualTN a = 0 := by
      rw [← ha]
      exact centralProj_mulVec_dualTN γ μ (fun h => hne (ofPartition_injective
        (h.trans hμc.symm))) a
    change star (prodT (dualTN a) w) ⬝ᵥ (centralProj (d := q) ν *ᵥ prodT (centralProj (d :=
      q) μ *ᵥ dualTN a) w) = 0
    rw [hμ0]
    have hp0 : prodT (0 : (Fin (s * (n + 1)) → Fin q) → ℂ) w = 0 := by funext x; simp [prodT]
    rw [hp0, Matrix.mulVec_zero, dotProduct_zero]
  -- Evaluate LHS in terms of `markedMoment q q`
  have hLHS_eval : mSumK q a w / ((s.descFactorial q : ℕ) : ℂ) =
      ((((c⁻¹ * (∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ))) / ((s.descFactorial q : ℕ) : ℝ)) *
        ∑ ν : Nat.Partition (s * (n + 1) + q),
          (eigenW (dualTN a) w μc ν).re *
            (markedMoment q q (stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)) : ℝ) : ℝ) :
              ℂ)) :=
    @marked_rank_total_expansion n s γ a ha w j hcol hrow hwS hγcard hZcard hμc_card hμc hqmc_pos
      heig_other
  -- Evaluate RHS in terms of `C(q, j) * markedMoment q j` via
  -- `avg_perm_contractK_pieriTail_eq` + Export 3C-1!
  have hRHS_eval : ((q.choose j : ℕ) : ℂ) * ((s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s),
    ∑ f0 : Fin (s - q) → Fin q,
        ∑ cM : Fin (q - j) → Fin q, ∑ gR : Fin (q - j) → Fin q, star (M σ f0 cM gR) *
          M σ f0 cM gR) =
      ((((c⁻¹ * (∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ))) / ((s.descFactorial q : ℕ) : ℝ)) *
        ∑ ν : Nat.Partition (s * (n + 1) + q),
          (eigenW (dualTN a) w μc ν).re *
            ((((q.choose j : ℕ) : ℚ) * markedMoment q j (stripOfDualDiag γd s q
              (YoungDiagram.ofPartition ν)) : ℚ) : ℝ) : ℝ) : ℂ)) :=
    @marked_rank_weighted_expansion n s γ a ha w j hjq hcol hrow hwS hγcard hZcard hZleg hqs hjs
      hjle hμc_card hμc hα₀card hα₀_eq hhorZ hμJ_card hμOf_eq hqmc_pos hM_hs
  -- Extract real inequality and cancel the strictly positive prefactor
  rw [hLHS_eval, hRHS_eval] at hsum_ineq
  have hreal := (Complex.nonneg_iff.1 (sub_nonneg.2 hsum_ineq)).1
  simp only [← Complex.ofReal_sub, Complex.ofReal_re] at hreal
  set fac : ℝ := c⁻¹ * (∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ))) / ((s.descFactorial q : ℕ) : ℝ)
  have hfac_pos : 0 < fac := by positivity
  have hdiff_nn : 0 ≤ ∑ ν : Nat.Partition (s * (n + 1) + q),
      (eigenW (dualTN a) w μc ν).re *
        ((((q.choose j : ℕ) : ℚ) * markedMoment q j (stripOfDualDiag γd s q
          (YoungDiagram.ofPartition ν)) -
          markedMoment q q (stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)) : ℚ) : ℝ) :=
    @marked_rank_difference_nonnegative n s γ a w j hμc_card hreal hfac_pos
  rw [Finset.sum_eq_single μc (fun μ _ hne => Finset.sum_eq_zero fun ν _ => by
    rw [heig_other μ ν hne, Complex.zero_re, zero_mul]) (by simp)]
  exact hdiff_nn

open scoped Classical ComplexOrder in
private theorem signed_residual_expansion :
    ∀ {n : ℕ},
    ∀ {s : ℕ},
    ∀ (γ : Nat.Partition s),
    ∀ (a : (Fin s → Fin (n + 2)) → ℂ),
    ∀ (_ha : centralProj (d := n + 2) γ *ᵥ a = a),
    ∀ (w : (Fin (n + 2) → Fin (n + 2)) → ℂ),
    ∀ (J : Finset (ℕ × ℕ)),
    let q : ℕ := n + 2
    let γd := YoungDiagram.ofPartition γ
    ∀ (_hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2),
    ∀ (_hrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2),
    ∀ (_hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J),
    let k := J.card
    ∀ (_hJq : J.card < n + 2),
    ∀ (_hwS : IsSymT w),
    ∀ (hks : k ≤ s),
    ∀ (hkq : k ≤ q),
    ∀ (hμJ_card : (removeDiag γd J).card = s - k),
    let μJ : Nat.Partition (s - k) := (removeDiag γd J).toPartition hμJ_card
    ∀ (_hμJ : YoungDiagram.ofPartition μJ = removeDiag γd J),
    ∀ (hμc_card : (compDiag γd s q).card = s * (n + 1)),
    let μc : Nat.Partition (s * (n + 1)) := (compDiag γd s q).toPartition hμc_card
    ∀ (_hμc : YoungDiagram.ofPartition μc = compDiag γd s q),
    let negSet := canonicalNegOutputs q γd J
    let negParts : Finset (Nat.Partition (s - k + (q - k))) :=
        Finset.univ.filter fun ν₀ => YoungDiagram.ofPartition ν₀ ∈ negSet
    ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) *
    ((((q.choose k : ℕ) : ℂ) - 1) * markedNormSq k hks hkq μJ a w +
      2 * ∑ ν₀ ∈ negParts, markedPtQuad k hks hkq μJ (centralProj (d := q) ν₀) a w) =
    ((((n + 1).factorial : ℂ) ^ s)⁻¹ * (∏ x ∈ J, ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ))) *
      ∑ ν : Nat.Partition (s * (n + 1) + q),
        eigenW (dualTN a) w μc ν *
          ((signedResidualCol q γd J negSet (stripOfDualDiag γd s q
            (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) := by
  classical
  intro n s γ a ha w J q γd hcol hrow hJ k hJq hwS hks hkq hμJ_card μJ hμJ hμc_card μc hμc negSet
    negParts
  rw [mul_add, ← mul_assoc, mul_comm (((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ)),
    mul_assoc,
    markedNormSq_eq_sum_eigenW hks hkq γ hcol hrow μc hμc J hJ rfl μJ hμJ a ha w hwS]
  have hsum_neg : ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) *
        (2 * ∑ ν₀ ∈ negParts, markedPtQuad k hks hkq μJ (centralProj (d := q) ν₀) a w) =
      2 * ((((n + 1).factorial : ℂ) ^ s)⁻¹ * (∏ x ∈ J, ((((q : ℕ) : ℤ) +
        boxContent x : ℤ) : ℂ))) *
        ∑ ν : Nat.Partition (s * (n + 1) + q),
          eigenW (dualTN a) w μc ν *
            ((markedContractionFactor q J (stripOfDualDiag γd s q
              (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) *
            ∑ ν₀ ∈ negParts, ((transposedProjEig q (q - k) (YoungDiagram.ofPartition μJ)
              (YoungDiagram.ofPartition ν₀)
              (stripOfDualDiag γd s q (YoungDiagram.ofPartition ν) \ J) : ℚ) : ℂ) := by
    have hterm : ∀ ν₀ ∈ negParts,
        ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) *
          markedPtQuad k hks hkq μJ (centralProj (d := q) ν₀) a w =
        (((n + 1).factorial : ℂ) ^ s)⁻¹ * (∏ x ∈ J, ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ)) *
          ∑ ν : Nat.Partition (s * (n + 1) + q),
            eigenW (dualTN a) w μc ν *
              ((markedContractionFactor q J (stripOfDualDiag γd s q
                (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) *
              ((transposedProjEig q (q - k) (YoungDiagram.ofPartition μJ)
                (YoungDiagram.ofPartition ν₀)
                (stripOfDualDiag γd s q (YoungDiagram.ofPartition ν) \ J) : ℚ) : ℂ) :=
                  fun ν₀ hν₀ => by
      have hmem : YoungDiagram.ofPartition ν₀ ∈ horizAdditions (removeDiag γd J) (q - k) :=
        (Finset.mem_filter.1 (Finset.mem_filter.1 hν₀).2).1
      have hhor : IsHorizStripOver (YoungDiagram.ofPartition μJ)
        (YoungDiagram.ofPartition ν₀) := by
        rw [hμJ]; exact (mem_horizAdditions.1 hmem).1
      exact markedTransposedProj_eq_sum_eigenW hks hkq γ hcol hrow μc hμc J hJ rfl μJ hμJ ν₀
        hhor a ha w hwS
    calc ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) *
            (2 * ∑ ν₀ ∈ negParts, markedPtQuad k hks hkq μJ (centralProj (d := q) ν₀) a w)
        = 2 * ∑ ν₀ ∈ negParts, ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) *
            markedPtQuad k hks hkq μJ (centralProj (d := q) ν₀) a w := by
          rw [mul_left_comm, Finset.mul_sum]
      _ = 2 * ((((n + 1).factorial : ℂ) ^ s)⁻¹ * (∏ x ∈ J, ((((q : ℕ) : ℤ) +
        boxContent x : ℤ) : ℂ))) *
            ∑ ν₀ ∈ negParts, ∑ ν : Nat.Partition (s * (n + 1) + q),
              eigenW (dualTN a) w μc ν *
                ((markedContractionFactor q J (stripOfDualDiag γd s q
                  (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) *
                ((transposedProjEig q (q - k) (YoungDiagram.ofPartition μJ)
                  (YoungDiagram.ofPartition ν₀)
                  (stripOfDualDiag γd s q (YoungDiagram.ofPartition ν) \ J) : ℚ) : ℂ) := by
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc]
      _ = _ := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ν _ => by rw [Finset.mul_sum]
  rw [hsum_neg]
  -- Match `∑ ν₀ ∈ negParts, transposedProjEig ... ν₀` with `∑ νd ∈ negSet,
  -- transposedProjEig ... νd`
  have hbij_neg : ∀ T : Finset (ℕ × ℕ),
      ∑ ν₀ ∈ negParts, ((transposedProjEig q (q - k) (YoungDiagram.ofPartition μJ)
        (YoungDiagram.ofPartition ν₀) T : ℚ) : ℂ) =
      ∑ νd ∈ negSet, ((transposedProjEig q (q - k) (removeDiag γd J) νd T : ℚ) : ℂ) := fun T => by
    rw [hμJ]
    refine Finset.sum_bij (fun ν₀ _ => YoungDiagram.ofPartition ν₀) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ν₀ hν₀; exact (Finset.mem_filter.1 hν₀).2
    · intro ν₁ _ ν₂ _ h; exact ofPartition_injective h
    · intro νd hνd
      have hhor_card := mem_horizAdditions.1 (Finset.mem_filter.1 hνd).1
      have hνd_card : νd.card = s - k + (q - k) := by
        have hsub := YoungDiagram.cells_subset_iff.2 hhor_card.1.1
        have h1 := Finset.card_sdiff_add_card_eq_card hsub
        rw [hhor_card.2] at h1
        simp only [YoungDiagram.card] at h1 hμJ_card ⊢; omega
      refine ⟨νd.toPartition hνd_card, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        YoungDiagram.ofPartition_toPartition hνd_card⟩
      rwa [YoungDiagram.ofPartition_toPartition hνd_card]
  simp_rw [hbij_neg]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  set S := stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)
  by_cases hJS : J ⊆ S
  · simp only [signedResidualCol, hJS, ↓reduceIte, Rat.cast_mul, Rat.cast_add, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_sum]
    ring
  · simp [signedResidualCol, markedContractionFactor, hJS]

/-- **Family 3 (`signedResidual`) soundness**:
for `γ ⊢ s` with `γ.colLen 0 < q`, `γ.rowLen 0 ≤ q` (`q = n + 2`), `centralProj γ *ᵥ a = a`,
`IsSymProd w`, and a legal horizontal removal `J` of `γ` with `1 ≤ |J| < q`, the mixed-sector
expectation of `productPriceCol q γ (.signedResidual J)` is nonnegative. -/
theorem signedResidual_nonneg {n s : ℕ} (γ : Nat.Partition s)
    (hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymProd w)
    (J : Finset (ℕ × ℕ)) (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J)
    (_hJ1 : 1 ≤ J.card) (hJq : J.card < n + 2) :
    0 ≤ ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
      (eigenW (dualTN a) w μ ν).re *
        productPriceCol (n + 2) (YoungDiagram.ofPartition γ) (.signedResidual J)
          (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n +
            2) (YoungDiagram.ofPartition ν)) := by
  classical
  let q : ℕ := n + 2
  set γd := YoungDiagram.ofPartition γ
  set k := J.card
  have hwS : IsSymT w := isSymT_of_isSymProd hw
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  have hks : k ≤ s := by have := removeDiag_card hJ; omega
  have hkq : k ≤ q := hJq.le
  have hμJ_card : (removeDiag γd J).card = s - k := by have := removeDiag_card hJ; omega
  let μJ : Nat.Partition (s - k) := (removeDiag γd J).toPartition hμJ_card
  have hμJ : YoungDiagram.ofPartition μJ = removeDiag γd J :=
    YoungDiagram.ofPartition_toPartition hμJ_card
  have hμc_card : (compDiag γd s q).card = s * (n + 1) := by
    rw [compDiag_card_eq γd hcol.le hγcard.le, hγcard,
      show s * q = s * (n + 1) + s by dsimp [q]; ring, Nat.add_sub_cancel]
  let μc : Nat.Partition (s * (n + 1)) := (compDiag γd s q).toPartition hμc_card
  have hμc : YoungDiagram.ofPartition μc = compDiag γd s q :=
    YoungDiagram.ofPartition_toPartition hμc_card
  set negSet := canonicalNegOutputs q γd J
  set negParts : Finset (Nat.Partition (s - k + (q - k))) :=
    Finset.univ.filter fun ν₀ => YoungDiagram.ofPartition ν₀ ∈ negSet
  set P : Matrix (Fin (s - k + (q - k)) → Fin q) (Fin (s - k + (q - k)) → Fin q) ℂ :=
    ∑ ν₀ ∈ negParts, centralProj (d := q) ν₀
  have hPherm : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun ν₀ _ => centralProj_conjTranspose ν₀
  have hPidem : P * P = P := by
    simp only [P, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun ν₁ hν₁ => ?_
    rw [Finset.sum_eq_single ν₁]
    · exact centralProj_mul_self ν₁
    · intro ν₂ _ hne
      rw [centralProj, centralProj, ← map_mul, centralIdempotent_mul_of_ne hne, map_zero]
    · intro h; exact absurd hν₁ h
  -- Apply `ptQuad_rank_unitary_bound` to each `σ ∈ S_s`
  obtain ⟨uW, vW, hw_fac⟩ := isSymProd_factor_choose hw hkq
  have hpt_σ : ∀ σ : Perm (Fin s),
      let X : (Fin (s - k) → Fin q) → (Fin (q - k) → Fin q) → ℂ := fun fL gR =>
        (centralProj (d := q) μJ *ᵥ (fun fL' => contractK k hks hkq (permTensorMat (d :=
          q) σ *ᵥ a) w fL' gR)) fL
      0 ≤ (((q.choose k : ℕ) : ℂ) - 1) * (∑ fL, ∑ gR, star (X fL gR) * X fL gR) +
        2 * ∑ ν₀ ∈ negParts, ptQuad (centralProj (d := q) ν₀) X := by
    intro σ X
    let uX : Fin (q.choose k) → (Fin (s - k) → Fin q) → ℂ := fun t =>
      centralProj (d := q) μJ *ᵥ fun fL' => ∑ c : Fin k → Fin q,
        (permTensorMat (d := q) σ *ᵥ a) (joinTail hks fL' c) * star (uW t c)
    have hX_fac : ∀ fL gR, X fL gR = ∑ t : Fin (q.choose k), uX t fL * star (vW t gR) :=
      fun fL gR => by
      simp only [X, uX, contractK, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun fL' _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [hw_fac c gR, star_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [star_mul']; ring
    have hbound := ptQuad_rank_unitary_bound P hPherm hPidem uX (fun t gR => star
      (vW t gR)) X hX_fac
    have hptP : ptQuad P X = ∑ ν₀ ∈ negParts, ptQuad (centralProj (d := q) ν₀) X := by
      unfold ptQuad
      simp only [P, Matrix.sum_apply, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext f1; arg 2; ext f2; arg 2; ext g1
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext f1; arg 2; ext f2
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext f1
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rwa [hptP] at hbound
  -- Average over `σ ∈ S_s` and multiply by `s.descFactorial k * q.choose k`
  have havg_ineq : (0 : ℂ) ≤ ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) *
      ((((q.choose k : ℕ) : ℂ) - 1) * markedNormSq k hks hkq μJ a w +
        2 * ∑ ν₀ ∈ negParts, markedPtQuad k hks hkq μJ (centralProj (d := q) ν₀) a w) := by
    have hpos_fac : (0 : ℂ) ≤ ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) := by
      rw [show ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) =
        (((s.descFactorial k * q.choose k : ℕ) : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.2 (Nat.cast_nonneg _)
    refine mul_nonneg hpos_fac ?_
    have hs0 : (0 : ℂ) ≤ (s.factorial : ℂ)⁻¹ := by
      rw [show ((s.factorial : ℂ)⁻¹) = ((((s.factorial : ℝ)⁻¹) : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.2 (inv_nonneg.2 (Nat.cast_nonneg _))
    have hsum0 : (0 : ℂ) ≤ (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s),
        ((((q.choose k : ℕ) : ℂ) - 1) *
          (∑ fL, ∑ gR,
            star ((centralProj (d := q) μJ *ᵥ (fun fL' => contractK k hks hkq (permTensorMat
              (d := q) σ *ᵥ a) w fL' gR)) fL) *
              (centralProj (d := q) μJ *ᵥ (fun fL' => contractK k hks hkq (permTensorMat (d :=
                q) σ *ᵥ a) w fL' gR)) fL) +
          2 * ∑ ν₀ ∈ negParts, ptQuad (centralProj (d := q) ν₀)
            (fun fL gR => (centralProj (d := q) μJ *ᵥ (fun fL' => contractK k hks hkq
              (permTensorMat (d := q) σ *ᵥ a) w fL' gR)) fL)) :=
      mul_nonneg hs0 (Finset.sum_nonneg fun σ _ => hpt_σ σ)
    have hrew : (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s),
        ((((q.choose k : ℕ) : ℂ) - 1) *
          (∑ fL, ∑ gR,
            star ((centralProj (d := q) μJ *ᵥ (fun fL' => contractK k hks hkq (permTensorMat
              (d := q) σ *ᵥ a) w fL' gR)) fL) *
              (centralProj (d := q) μJ *ᵥ (fun fL' => contractK k hks hkq (permTensorMat (d :=
                q) σ *ᵥ a) w fL' gR)) fL) +
          2 * ∑ ν₀ ∈ negParts, ptQuad (centralProj (d := q) ν₀)
            (fun fL gR => (centralProj (d := q) μJ *ᵥ (fun fL' => contractK k hks hkq
              (permTensorMat (d := q) σ *ᵥ a) w fL' gR)) fL)) =
        (((q.choose k : ℕ) : ℂ) - 1) * markedNormSq k hks hkq μJ a w +
          2 * ∑ ν₀ ∈ negParts, markedPtQuad k hks hkq μJ (centralProj (d := q) ν₀) a w := by
      rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      · rw [markedNormSq_eq_markedPtQuad_one]; unfold markedPtQuad
        simp_rw [ptQuad_one]; ring
      · rw [Finset.sum_comm]
        simp only [markedPtQuad, ← Finset.mul_sum]
        rw [mul_left_comm, mul_left_comm (2 : ℂ)]
    rwa [← hrew]
  -- Expand via Exports 3C-1 and 3C-2!
  have hexpand : ((s.descFactorial k : ℕ) : ℂ) * ((q.choose k : ℕ) : ℂ) *
      ((((q.choose k : ℕ) : ℂ) - 1) * markedNormSq k hks hkq μJ a w +
        2 * ∑ ν₀ ∈ negParts, markedPtQuad k hks hkq μJ (centralProj (d := q) ν₀) a w) =
      ((((n + 1).factorial : ℂ) ^ s)⁻¹ * (∏ x ∈ J, ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℂ))) *
        ∑ ν : Nat.Partition (s * (n + 1) + q),
          eigenW (dualTN a) w μc ν *
            ((signedResidualCol q γd J negSet (stripOfDualDiag γd s q
              (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) :=
    @signed_residual_expansion n s γ a ha w J hcol hrow hJ hJq hwS hks hkq hμJ_card hμJ hμc_card hμc
  rw [hexpand] at havg_ineq
  -- Take real part and divide out strictly positive prefactor
  have hpref_pos : (0 : ℝ) < (((n + 1).factorial : ℝ) ^ s)⁻¹ *
      ∏ x ∈ J, ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℝ) := by
    refine mul_pos (inv_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) _))
      (Finset.prod_pos fun x hx => ?_)
    have hxγ : x ∈ γd.cells := (Finset.mem_sdiff.1 ((sdiff_removeDiag_cells hJ).symm ▸ hx)).1
    have hrow' : x.1 < γd.colLen 0 :=
      lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hxγ))
        (γd.colLen_anti 0 x.2 (Nat.zero_le _))
    exact_mod_cast (show (0 : ℤ) < (q : ℤ) + boxContent x by simp [boxContent]; omega)
  have hreal_eq : ((((n + 1).factorial : ℂ) ^ s)⁻¹ * (∏ x ∈ J, ((((q : ℕ) : ℤ) +
    boxContent x : ℤ) : ℂ))) *
        ∑ ν : Nat.Partition (s * (n + 1) + q),
          eigenW (dualTN a) w μc ν *
            ((signedResidualCol q γd J negSet (stripOfDualDiag γd s q
              (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) =
      (((((n + 1).factorial : ℝ) ^ s)⁻¹ * ∏ x ∈ J, ((((q : ℕ) : ℤ) + boxContent x : ℤ) : ℝ)) *
        ∑ ν : Nat.Partition (s * (n + 1) + q),
          (eigenW (dualTN a) w μc ν).re *
            (signedResidualCol q γd J negSet (stripOfDualDiag γd s q
              (YoungDiagram.ofPartition ν)) : ℝ) : ℝ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_prod, Complex.ofReal_intCast, Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun ν _ => ?_
    have heig : eigenW (dualTN a) w μc ν = (((eigenW (dualTN a) w μc ν).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [(Complex.nonneg_iff.1 (eigenW_nonneg (dualTN a) w μc ν)).2])
    conv_lhs => rw [heig]
    rw [Complex.ofReal_ratCast]
  rw [hreal_eq] at havg_ineq
  have hreal := (Complex.nonneg_iff.1 havg_ineq).1
  rw [Complex.ofReal_re] at hreal
  have hnn := (mul_nonneg_iff_of_pos_left hpref_pos).1 hreal
  have heig_other : ∀ (μ : Nat.Partition (s * (n + 1))) (ν : Nat.Partition (s * (n + 1) + q)),
      μ ≠ μc → eigenW (dualTN a) w μ ν = 0 := fun μ ν hne => by
    unfold eigenW
    rw [centralIdempotent_mul_comm ν, map_mul, ← Matrix.mulVec_mulVec,
      tensorAction_blockLeftAlg_mulVec_prodT]
    have hμ0 : centralProj (d := q) μ *ᵥ dualTN a = 0 := by
      rw [← ha]
      exact centralProj_mulVec_dualTN γ μ (fun h => hne (ofPartition_injective
        (h.trans hμc.symm))) a
    change star (prodT (dualTN a) w) ⬝ᵥ (centralProj (d := q) ν *ᵥ prodT (centralProj (d :=
      q) μ *ᵥ dualTN a) w) = 0
    rw [hμ0]
    have hp0 : prodT (0 : (Fin (s * (n + 1)) → Fin q) → ℂ) w = 0 := by funext x; simp [prodT]
    rw [hp0, Matrix.mulVec_zero, dotProduct_zero]
  rw [Finset.sum_eq_single μc (fun μ _ hne => Finset.sum_eq_zero fun ν _ => by
    rw [heig_other μ ν hne, Complex.zero_re, zero_mul]) (by simp)]
  exact hnn

/-- **Dispatcher for all three product-input certificate price terms**. -/
theorem productPriceTerm_nonneg {n s : ℕ} (γ : Nat.Partition s)
    (hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymProd w)
    (t : ProductPriceTerm (n + 2)) (ht : t.IsLegal (n + 2) (YoungDiagram.ofPartition γ)) :
    0 ≤ ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
      (eigenW (dualTN a) w μ ν).re *
        productPriceCol (n + 2) (YoungDiagram.ofPartition γ) t
          (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n +
            2) (YoungDiagram.ofPartition ν)) := by
  cases t with
  | sharedSchmidt k =>
    exact sharedSchmidt_nonneg γ hcol ht.2.2 a ha w hw ht.1 ht.2.1
  | markedRank j =>
    exact markedRank_nonneg γ hcol ht.2.2 a ha w hw ht.1 ht.2.1
  | signedResidual J =>
    exact signedResidual_nonneg γ hcol hrow a ha w hw J ht.1 ht.2.1 ht.2.2

end TermSoundness

/-! ### Section 5: Main soundness theorem (`firstRow_height_drop_of_productCerts`) -/

section MainSoundness

open scoped ComplexOrder

/-- Express the raw Hodge gap on `a` (`centralProj γ *ᵥ a = a`) as a sum of `mixedGap`. -/
private theorem mPhi_gap_eq_sum_mixedGap {n s r : ℕ} (hr : 1 ≤ r)
    (γ : Nat.Partition s) (hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymT w) :
    mPhi a w (r : ℂ) / (∏ k ∈ range (n + 2), ((r : ℂ) + k)) -
      mPhi a w (-((n + 2 : ℕ) : ℂ)) / (∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ) + k)) =
    (((n + 1).factorial : ℂ) ^ s)⁻¹ *
      ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
        eigenW (dualTN a) w μ ν *
          ((mixedGap (n + 2) r
            (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n +
              2) (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) := by
  set γd := YoungDiagram.ofPartition γ
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  set c : ℂ := ((n + 1).factorial : ℂ) ^ s
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hH : ∀ z : ℂ, mPhi a w z = c⁻¹ * ((-1 : ℂ) ^ (n + 2) *
      ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
        eigenW (dualTN a) w μ ν *
          skewContentProd (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) (1 - z - s -
            ((n + 2 : ℕ) : ℂ))) := by
    intro z
    rw [eq_inv_mul_iff_mul_eq₀ hc]
    have hm := mPhi_eq_sum_eigenW (dualTN a) w hw (1 - z - s - ((n + 2 : ℕ) : ℂ))
    have h := mPhi_hodge a w hw z
    rw [Fintype.card_fin] at h
    rw [h]; congr 1
    rw [(mPhi_relabel eB (dualT a) w _).symm]
    have hcast : (1 - z - ↑s - ((n : ℂ) + 2)) = 1 - z - ↑s - ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast]
    change mPhi (dualTN a) w _ = _
    rw [hm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => mul_comm _ _
  rw [hH (r : ℂ), hH (-((n + 2 : ℕ) : ℂ))]
  have hdiv : ∀ (A B : ℂ), c⁻¹ * ((-1 : ℂ) ^ (n + 2) * A) / B = c⁻¹ * (((-1 : ℂ) ^ (n + 2) *
    A) / B) :=
    fun _ _ => by ring
  rw [hdiv, hdiv, ← mul_sub]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases hE0 : eigenW (dualTN a) w μ ν = 0
  · simp [hE0]
  have hhor : IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_not_horiz _ w hw h)
  have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ n + 2 := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_lt_colLen _ w (by omega))
  have hproj : centralProj (d := n + 2) μ *ᵥ dualTN a ≠ 0 := fun h =>
    hE0 (eigenW_eq_zero_of_proj _ w ν h)
  obtain ⟨γ', hγ'a, hμγ'⟩ := exists_of_centralProj_dualTN_ne_zero a μ hproj
  have hγeq : γ' = γ := by
    by_contra hne; apply hγ'a
    rw [← ha, Matrix.mulVec_mulVec, centralProj, centralProj, ← map_mul,
      centralIdempotent_mul_of_ne hne, map_zero, Matrix.zero_mulVec]
  rw [hγeq] at hμγ'
  have hcard_sd : ((YoungDiagram.ofPartition ν).cells \ (compDiag γd s (n + 2)).cells).card = n +
    2 := by
    rw [← hμγ', Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hhor.1)]
    have h1 := YoungDiagram.card_ofPartition ν
    have h2 := YoungDiagram.card_ofPartition μ
    simp only [YoungDiagram.card] at h1 h2; omega
  set S := stripOfDualDiag γd s (n + 2) (YoungDiagram.ofPartition ν)
  have hSleg := stripOfDualDiag_isLegalRemoval hγcard hcol hrow (hμγ' ▸ hhor) hνcol
  have hν_eq : YoungDiagram.ofPartition ν = dualStripDiag γd s (n + 2) S :=
    (dualStripDiag_stripOfDualDiag hγcard hcol hrow (hμγ' ▸ hhor) hcard_sd hνcol).symm
  rw [hμγ', hν_eq]
  have hgap := dual_gap_eq_mixedGap hr hγcard hcol hrow hSleg
  have h1 : (-1 : ℂ) ^ (n + 2) * (eigenW (dualTN a) w μ ν *
        skewContentProd (compDiag γd s (n + 2)) (dualStripDiag γd s (n +
          2) S) (1 - (r : ℂ) - s - ((n + 2 : ℕ) : ℂ))) /
        (∏ k ∈ range (n + 2), ((r : ℂ) + k)) -
      (-1 : ℂ) ^ (n + 2) * (eigenW (dualTN a) w μ ν *
        skewContentProd (compDiag γd s (n + 2)) (dualStripDiag γd s (n + 2) S) (1 - -((n +
          2 : ℕ) : ℂ) - s - ((n + 2 : ℕ) : ℂ))) /
        (∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ) + k)) =
      eigenW (dualTN a) w μ ν *
        (((-1 : ℂ) ^ (n + 2) *
          skewContentProd (compDiag γd s (n + 2)) (dualStripDiag γd s (n +
            2) S) (1 - (r : ℂ) - s - ((n + 2 : ℕ) : ℂ))) /
          (∏ k ∈ range (n + 2), ((r : ℂ) + k)) -
        ((-1 : ℂ) ^ (n + 2) *
          skewContentProd (compDiag γd s (n + 2)) (dualStripDiag γd s (n + 2) S) (1 - -((n +
            2 : ℕ) : ℂ) - s - ((n + 2 : ℕ) : ℂ))) /
          (∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ) + k))) := by ring
  rw [h1, hgap]

private theorem sum_double_list_le_zero {I J α : Type*} [Fintype I] [Fintype J]
    (w : I → J → ℝ) (f : α → J → ℝ) (L : List (α × ℚ))
    (hL : ∀ p ∈ L, 0 ≤ p.2 ∧ 0 ≤ ∑ i : I, ∑ j : J, w i j * f p.1 j) :
    (∑ i : I, ∑ j : J, w i j * (L.map fun p => (p.2 : ℝ) * (-f p.1 j)).sum) ≤ 0 := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    have hp := hL p List.mem_cons_self
    have hps := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hsplit : ∑ i : I, ∑ j : J, w i j * ((p :: ps).map fun q => (q.2 : ℝ) * (-f q.1 j)).sum =
        -((p.2 : ℝ) * ∑ i : I, ∑ j : J, w i j * f p.1 j) +
        ∑ i : I, ∑ j : J, w i j * (ps.map fun q => (q.2 : ℝ) * (-f q.1 j)).sum := by
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hnn : 0 ≤ (p.2 : ℝ) * ∑ i : I, ∑ j : J, w i j * f p.1 j :=
      mul_nonneg (by exact_mod_cast hp.1) hp.2
    linarith

/-- Core positivity on `ℂ^q` from per-type product certificates. -/
private theorem core_nonneg_of_productCerts {s n r q1 : ℕ} (hr : 1 ≤ r) (hrq : r + 1 ≤ n + 2)
    (hq1 : q1 ≤ n + 2)
    (hcerts : ∀ γ : YoungDiagram, γ.colLen 0 ≤ r → γ.rowLen 0 ≤ q1 →
      ∃ cert : ProductTypeCert (n + 2), ProductTypeCertValid (n + 2) r γ cert)
    (a : (Fin s → Fin (n + 2)) → ℂ)
    (ha : ∀ γ : Nat.Partition s, centralProj (d := n + 2) γ *ᵥ a ≠ 0 →
      (YoungDiagram.ofPartition γ).colLen 0 ≤ r ∧ (YoungDiagram.ofPartition γ).rowLen 0 ≤ q1)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymProd w) :
    0 ≤ mPhi a w (r : ℂ) / ∏ k ∈ range (n + 2), ((r : ℂ) + k) -
      mPhi a w (-((n + 2 : ℕ) : ℂ)) / ∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ) + k) := by
  have hwS : IsSymT w := isSymT_of_isSymProd hw
  rw [mPhi_eq_sum_centralProj a w hwS (r : ℂ), mPhi_eq_sum_centralProj a w hwS (-((n + 2 : ℕ) : ℂ)),
    Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun γ _ => ?_
  set aγ := centralProj (d := n + 2) γ *ᵥ a
  by_cases haγ0 : aγ = 0
  · have hm0 : ∀ z, mPhi aγ w z = 0 := fun z => by
      simp only [mPhi, mVal, haγ0, Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero,
        mul_zero]
    rw [hm0, hm0]; simp
  obtain ⟨hγr, hγq1⟩ := ha γ haγ0
  have hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2 := by omega
  have hrow : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2 := hγq1.trans hq1
  have haγ_fix : centralProj (d := n + 2) γ *ᵥ aγ = aγ := by
    simp only [aγ, Matrix.mulVec_mulVec, centralProj_mul_self γ]
  rw [mPhi_gap_eq_sum_mixedGap hr γ hcol hrow aγ haγ_fix w hwS]
  set γd := YoungDiagram.ofPartition γ
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  obtain ⟨cert, hcert_w, hcert_gap⟩ := hcerts γd hγr hγq1
  -- Show real sum of `eigenW.re * mixedGap ≥ 0`
  have hgap_nn : 0 ≤ ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
      (eigenW (dualTN aγ) w μ ν).re *
        (mixedGap (n + 2) r (stripOfDualDiag γd s (n + 2) (YoungDiagram.ofPartition ν)) : ℝ) := by
    have hpt_nn : ∀ (μ : Nat.Partition (s * (n + 1))) (ν : Nat.Partition (s * (n + 1) + (n + 2))),
        0 ≤ (eigenW (dualTN aγ) w μ ν).re *
          ((mixedGap (n + 2) r (stripOfDualDiag γd s (n + 2) (YoungDiagram.ofPartition ν)) : ℝ) +
            (cert.map fun p => (p.2 : ℝ) *
              productTermEval (n + 2) γd p.1 (stripOfDualDiag γd s (n +
                2) (YoungDiagram.ofPartition ν))).sum) := by
      intro μ ν
      by_cases hE0 : eigenW (dualTN aγ) w μ ν = 0
      · rw [hE0, Complex.zero_re, zero_mul]
      refine mul_nonneg (Complex.nonneg_iff.1 (eigenW_nonneg (dualTN aγ) w μ ν)).1 ?_
      have hhor : IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) := by
        by_contra h; exact hE0 (eigenW_eq_zero_of_not_horiz _ w hwS h)
      have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ n + 2 := by
        by_contra h; exact hE0 (eigenW_eq_zero_of_lt_colLen _ w (by omega))
      have hproj : centralProj (d := n + 2) μ *ᵥ dualTN aγ ≠ 0 := fun h =>
        hE0 (eigenW_eq_zero_of_proj _ w ν h)
      obtain ⟨γ', hγ'a, hμγ'⟩ := exists_of_centralProj_dualTN_ne_zero aγ μ hproj
      have hγeq : γ' = γ := by
        by_contra hne; apply hγ'a
        rw [← haγ_fix, Matrix.mulVec_mulVec, centralProj, centralProj, ← map_mul,
          centralIdempotent_mul_of_ne hne, map_zero, Matrix.zero_mulVec]
      rw [hγeq] at hμγ'
      set S := stripOfDualDiag γd s (n + 2) (YoungDiagram.ofPartition ν)
      have hSleg := stripOfDualDiag_isLegalRemoval hγcard hcol hrow (hμγ' ▸ hhor) hνcol
      have hSq : S.card ≤ n + 2 := (card_le_rowLen_of_isLegalRemoval hSleg).trans hrow
      by_cases hSne : S.Nonempty
      · exact hcert_gap S hSleg hSne hSq
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hSne
        rw [hS0, mixedGap_empty, Rat.cast_zero, zero_add]
        have hsum0 : (cert.map fun p => (p.2 : ℝ) * productTermEval (n + 2) γd p.1 ∅).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
          rw [productTermEval, productPriceCol_empty (hcert_w p hp).2, neg_zero, mul_zero]
        rw [hsum0]
    have htot : 0 ≤ ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          (eigenW (dualTN aγ) w μ ν).re *
            ((mixedGap (n + 2) r (stripOfDualDiag γd s (n + 2) (YoungDiagram.ofPartition ν)) : ℝ) +
              (cert.map fun p => (p.2 : ℝ) *
                productTermEval (n + 2) γd p.1 (stripOfDualDiag γd s (n +
                  2) (YoungDiagram.ofPartition ν))).sum) :=
      Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => hpt_nn μ ν
    have hterms_le : (∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n +
      2)),
          (eigenW (dualTN aγ) w μ ν).re *
            (cert.map fun p => (p.2 : ℝ) *
              productTermEval (n + 2) γd p.1 (stripOfDualDiag γd s (n +
                2) (YoungDiagram.ofPartition ν))).sum) ≤ 0 :=
      sum_double_list_le_zero
        (fun μ ν => (eigenW (dualTN aγ) w μ ν).re)
        (fun t ν => productPriceCol (n + 2) γd t (stripOfDualDiag γd s (n +
          2) (YoungDiagram.ofPartition ν)))
        cert
        (fun p hp => ⟨(hcert_w p hp).1, productPriceTerm_nonneg γ hcol hrow aγ haγ_fix w hw p.1
          (hcert_w p hp).2⟩)
    have hsplit_tot : ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n +
      2)),
          (eigenW (dualTN aγ) w μ ν).re *
            ((mixedGap (n + 2) r (stripOfDualDiag γd s (n + 2) (YoungDiagram.ofPartition ν)) : ℝ) +
              (cert.map fun p => (p.2 : ℝ) *
                productTermEval (n + 2) γd p.1 (stripOfDualDiag γd s (n +
                  2) (YoungDiagram.ofPartition ν))).sum) =
        (∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          (eigenW (dualTN aγ) w μ ν).re *
            (mixedGap (n + 2) r (stripOfDualDiag γd s (n + 2) (YoungDiagram.ofPartition ν)) : ℝ)) +
        (∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          (eigenW (dualTN aγ) w μ ν).re *
            (cert.map fun p => (p.2 : ℝ) *
              productTermEval (n + 2) γd p.1 (stripOfDualDiag γd s (n +
                2) (YoungDiagram.ofPartition ν))).sum) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsplit_tot] at htot; linarith
  have hC_eq : (((n + 1).factorial : ℂ) ^ s)⁻¹ *
        ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          eigenW (dualTN aγ) w μ ν *
            ((mixedGap (n + 2) r (stripOfDualDiag γd s (n +
              2) (YoungDiagram.ofPartition ν)) : ℚ) : ℂ) =
      (((((n + 1).factorial : ℝ) ^ s)⁻¹ *
        ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          (eigenW (dualTN aγ) w μ ν).re *
            (mixedGap (n + 2) r (stripOfDualDiag γd s (n +
              2) (YoungDiagram.ofPartition ν)) : ℝ) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have heig : eigenW (dualTN aγ) w μ ν = (((eigenW (dualTN aγ) w μ ν).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [(Complex.nonneg_iff.1 (eigenW_nonneg (dualTN aγ) w μ ν)).2])
    conv_lhs => rw [heig]
    rw [Complex.ofReal_ratCast]
  rw [hC_eq]
  exact Complex.zero_le_real.2 (mul_nonneg (inv_nonneg.2 (pow_nonneg
    (Nat.cast_nonneg _) _)) hgap_nn)

/-- Lifting `core_nonneg_of_productCerts` from `ℂ^q` to `ℂ^d`. -/
private theorem r1_nonneg_of_productCerts {t n d r q1 : ℕ} (hr : 1 ≤ r) (hrq : r + 1 ≤ n + 2)
    (hq1 : q1 ≤ n + 2) (hqd : n + 2 ≤ d)
    (hcerts : ∀ γ : YoungDiagram, γ.colLen 0 ≤ r → γ.rowLen 0 ≤ q1 →
      ∃ cert : ProductTypeCert (n + 2), ProductTypeCertValid (n + 2) r γ cert)
    (β : Nat.Partition t) (hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβq1 : (YoungDiagram.ofPartition β).rowLen 0 ≤ q1) (u : (Fin t → Fin d) → ℂ)
    (hu : centralProj β *ᵥ u = u) (w : (Fin (n + 2) → Fin d) → ℂ)
    (hw : IsSymProd w) (hwl : IsLowT w) :
    0 ≤ mPhi u w (r : ℂ) / ∏ k ∈ range (n + 2), ((r : ℂ) + k) -
      mPhi u w (-((n + 2 : ℕ) : ℂ)) / ∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ) + k) := by
  rw [mPhi_eq_sum_patR u w hwl, mPhi_eq_sum_patR u w hwl, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun H _ => ?_
  obtain ⟨e, he1, he2⟩ := exists_equiv_split H
  have hm : t - H.card ≤ t := Nat.sub_le _ _
  set x : (Fin (t - H.card) ⊕ Fin (t - (t - H.card)) → Fin d) → ℂ :=
    fun F => patR (n + 2) u H (F ∘ e.symm)
  have hrel : ∀ z, mPhi (patR (n + 2) u H) w z = mPhi x w z := fun z =>
    (mPhi_relabel e.symm (patR (n + 2) u H) w z).symm
  have hlo : ∀ F, x F ≠ 0 → ∀ i, (F (Sum.inl i) : ℕ) < n + 2 := by
    intro F hF i
    simp only [x, patR] at hF
    split_ifs at hF with h
    · by_contra hc
      have hm' : e (Sum.inl i) ∈ hiSet (n + 2) (F ∘ e.symm) := by
        simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Equiv.symm_apply_apply]
        omega
      rw [h] at hm'
      exact he1 i hm'
    · exact absurd rfl hF
  have hhi : ∀ F, x F ≠ 0 → ∀ j, n + 2 ≤ (F (Sum.inr j) : ℕ) := by
    intro F hF j
    simp only [x, patR] at hF
    split_ifs at hF with h
    · have hj : e (Sum.inr j) ∈ hiSet (n + 2) (F ∘ e.symm) := by rw [h]; exact he2 j
      simpa [hiSet] using hj
    · exact absurd rfl hF
  rw [hrel, hrel, mPhi_slice hqd x w hwl hlo hhi, mPhi_slice hqd x w hwl hlo hhi,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun η _ => ?_
  refine core_nonneg_of_productCerts hr hrq hq1 hcerts _ ?_ _ (isSymProd_wLow hqd hw)
  intro γ hγ
  have ha : sliceT hqd x η = slT hqd e (patR (n + 2) u H) η := rfl
  rw [ha, slT_patR hqd e he1 he2] at hγ
  by_cases hη : ∀ j, n + 2 ≤ (η j : ℕ)
  · rw [ite_eq_left hη] at hγ
    have hle : YoungDiagram.ofPartition γ ≤ YoungDiagram.ofPartition β := by
      by_contra hγβ
      apply hγ
      have h0 := tensorAction_conjBlk_mulVec_eq_zero hm e γ β u hu hγβ
      rw [centralProj, ← slT_tensorAction_conjBlk hqd hm e u η, h0]
      funext f; rfl
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ hβr
      rw [← YoungAux.rowLen_eq_zero_iff]
      have h1 := (le_iff_rowLen_le _ _).1 hle ((YoungDiagram.ofPartition β).colLen 0)
      rw [(YoungAux.rowLen_eq_zero_iff _ _).2 le_rfl] at h1
      omega
    · exact ((le_iff_rowLen_le _ _).1 hle 0).trans hβq1
  · rw [ite_eq_right hη, Matrix.mulVec_zero] at hγ
    exact absurd rfl hγ

/-- Product-tensor positivity of `e (F_r - F_{-q}) e` from per-type product certificates. -/
private theorem dot_matchDiff_nonneg_of_productCerts {t q r q1 : ℕ} (hr : 1 ≤ r) (hrq : r + 1 ≤ q)
    (hq1 : q1 ≤ q)
    (hcerts : ∀ γ : YoungDiagram, γ.colLen 0 ≤ r → γ.rowLen 0 ≤ q1 →
      ∃ cert : ProductTypeCert q, ProductTypeCertValid q r γ cert)
    (β : Nat.Partition t) (hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβq1 : (YoungDiagram.ofPartition β).rowLen 0 ≤ q1)
    (A : Matrix (Fin (t + q)) (Fin (t + q)) ℂ) (hA : A.PosSemidef) (g : Perm (Fin (t + q))) :
    0 ≤ ∑ τ : Perm (Fin (t + q)),
      ((blockLeftAlg (Nat.le_add_right t q) (centralIdempotent β) * symIdemRight t q) *
        matchDiff t q r *
        (blockLeftAlg (Nat.le_add_right t q) (centralIdempotent β) * symIdemRight t q)).coeff τ *
        ∏ i, A i ((g * τ * g⁻¹) i) := by
  obtain ⟨p0, rfl⟩ : ∃ p0, q = p0 + 2 := ⟨q - 2, by omega⟩
  obtain ⟨v, hv, hlow⟩ := exists_gram_low hA (Nat.le_add_left (p0 + 2) t)
    (fun j => g (Fin.natAdd t j))
  rw [← star_tensorVec_comp_dotProduct_tensorAction v hv]
  set U : (Fin t → Fin (t + (p0 + 2))) → ℂ := fun a => ∏ l, v (g (Fin.castAdd (p0 + 2) l)) (a l)
  set W : (Fin (p0 + 2) → Fin (t + (p0 + 2))) → ℂ := fun c => ∏ j, v (g (Fin.natAdd t j)) (c j)
  have hX : (tensorVec fun i => v (g i)) = fun f : Fin (t + (p0 + 2)) → Fin (t + (p0 + 2)) =>
      U (f ∘ Fin.castAdd (p0 + 2)) * W (f ∘ Fin.natAdd t) := by
    funext f; simp [tensorVec, U, W, Fin.prod_univ_add]
  rw [hX, map_mul, map_mul, star_dotProduct_mul_mul_mulVec _ _
    (tensorAction_pieriIdem_conjTranspose β), tensorAction_pieriIdem_mulVec]
  set u : (Fin t → Fin (t + (p0 + 2))) → ℂ := fun a => ∑ σ : Perm (Fin t),
    spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ * U (a ∘ σ)
  set w : (Fin (p0 + 2) → Fin (t + (p0 + 2))) → ℂ := fun c =>
    ((p0 + 2).factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin (p0 + 2)), W (c ∘ τ)
  have hprod : (fun f : Fin (t + (p0 + 2)) → Fin (t + (p0 + 2)) =>
      (∑ σ : Perm (Fin t), spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ *
        U (f ∘ Fin.castAdd (p0 + 2) ∘ σ)) *
      (((p0 + 2).factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin (p0 + 2)), W (f ∘ Fin.natAdd t ∘ τ))) =
      prodT u w := rfl
  rw [hprod]
  have hu : centralProj β *ᵥ u = u := by
    have hu' : u = centralProj β *ᵥ U := by
      funext a
      rw [centralProj_eq_sum, Matrix.sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      simp [Matrix.mulVec, dotProduct, permTensorMat_apply]
    rw [hu', Matrix.mulVec_mulVec, centralProj, ← map_mul, centralIdempotent_mul_self]
  have hwP : IsSymProd w := ⟨fun j => v (g (Fin.natAdd t j)), fun _ => rfl⟩
  have hw : IsSymT w := isSymT_of_isSymProd hwP
  have hwl : IsLowT w := by
    intro c hc j
    simp only [w] at hc
    obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hc)
    have h1 : v (g (Fin.natAdd t (τ⁻¹ j))) ((c ∘ τ) (τ⁻¹ j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.1 hτ _ (Finset.mem_univ _)
    have e : τ (τ⁻¹ j) = j := by simp
    simp only [Function.comp_apply, e] at h1
    by_contra hcj
    exact h1 (hlow _ _ (not_lt.1 hcj))
  rw [matchDiff, map_sub, Matrix.sub_mulVec, dotProduct_sub,
    dot_matchF_eq u w hw _ (fun i _ => by
      have : (0 : ℝ) < (r : ℝ) + i := by positivity
      exact_mod_cast this.ne'),
    dot_matchF_eq u w hw _ (fun i hi => by
      have : (i : ℂ) ≠ ((p0 + 2 : ℕ) : ℂ) := by exact_mod_cast (show i ≠ p0 + 2 by omega)
      intro h; apply this; linear_combination h)]
  exact r1_nonneg_of_productCerts hr hrq hq1 (Nat.le_add_left _ t) hcerts β hβr hβq1 u hu w hwP hwl

/-- Combined Pieri inequality from per-type product certificates. -/
private theorem pieriComb_immanant_nonneg_of_productCerts {t q r q1 : ℕ} (hr : 1 ≤ r) (hrq : r +
    1 ≤ q)
    (hq1 : q1 ≤ q)
    (hcerts : ∀ γ : YoungDiagram, γ.colLen 0 ≤ r → γ.rowLen 0 ≤ q1 →
      ∃ cert : ProductTypeCert q, ProductTypeCertValid q r γ cert)
    (β : Nat.Partition t) (hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβq1 : (YoungDiagram.ofPartition β).rowLen 0 ≤ q1)
    (A : Matrix (Fin (t + q)) (Fin (t + q)) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition (t + q), (∑ k ∈ range (min t q + 1),
      alphaW t q r k * pieriCoeff β q k ν) * (normImmanant ν A).re := by
  set e := blockLeftAlg (Nat.le_add_right t q) (centralIdempotent β) * symIdemRight t q
  set y := e * matchDiff t q r * e
  have hpos : 0 ≤ ∑ g : Perm (Fin (t + q)), ∑ τ : Perm (Fin (t + q)),
      y.coeff τ * ∏ i, A i ((g * τ * g⁻¹) i) :=
    Finset.sum_nonneg fun g _ => dot_matchDiff_nonneg_of_productCerts hr hrq hq1 hcerts β hβr
      hβq1 A hA g
  rw [sum_conj_eq_sum_spechtChar] at hpos
  have hTr : ∀ ν : Nat.Partition (t + q), LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) =
      ∑ k ∈ range (min t q + 1), ((alphaW t q r k : ℝ) : ℂ) *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (e * matchingAvg t q k)) := by
    intro ν
    have h1 : LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) =
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (e * matchDiff t q r)) := by
      simp only [y]
      rw [spechtAct_mul, LinearMap.trace_comp_comm', ← spechtAct_mul, ← mul_assoc,
        pieriIdem_mul_self]
    rw [h1, matchDiff_eq, Finset.mul_sum]
    simp_rw [mul_smul_comm]
    exact trace_spechtAct_sum_smul ν _ _ _
  have hNβ : spechtChar β 1 = ((Module.finrank ℂ (spechtSpace β) : ℕ) : ℂ) :=
    spechtChar_one_eq_natCast β
  have hNpos : (0 : ℝ) < (Module.finrank ℂ (spechtSpace β) : ℕ) := by
    exact_mod_cast finrank_spechtSpace_pos β
  have hre : ∀ ν : Nat.Partition (t + q),
      (spechtChar ν 1 * LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) * normImmanant ν A).re =
      (Module.finrank ℂ (spechtSpace β) : ℕ) * ((∑ k ∈ range (min t q + 1),
        alphaW t q r k * pieriCoeff β q k ν) * (normImmanant ν A).re) := by
    intro ν
    have hIm := normImmanant_im_eq_zero_of_posSemidef ν hA
    have hI : normImmanant ν A = (((normImmanant ν A).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hIm])
    rw [hTr, hI, Finset.mul_sum, Finset.sum_mul, Complex.re_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpc : pieriCoeff β q k ν = (spechtChar ν 1 *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (e * matchingAvg t q k))).re /
          (Module.finrank ℂ (spechtSpace β) : ℕ) := by
      simp only [pieriCoeff, hNβ, e]; rw [Complex.div_natCast_re]
    rw [hpc]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      spechtChar_im_eq_zero, mul_zero, zero_mul, sub_zero, add_zero]
    field_simp
  have h0 := (Complex.nonneg_iff.1 hpos).1
  rw [Complex.re_sum] at h0
  simp_rw [hre] at h0
  rw [← Finset.mul_sum] at h0
  exact (mul_nonneg_iff_of_pos_left hNpos).1 h0

private theorem pieriComb_immanant_nonneg_of_productCerts' {t q n r q1 : ℕ} (h : t + q = n)
    (hr : 1 ≤ r) (hrq : r + 1 ≤ q) (hq1 : q1 ≤ q)
    (hcerts : ∀ γ : YoungDiagram, γ.colLen 0 ≤ r → γ.rowLen 0 ≤ q1 →
      ∃ cert : ProductTypeCert q, ProductTypeCertValid q r γ cert)
    (β : Nat.Partition t) (hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβq1 : (YoungDiagram.ofPartition β).rowLen 0 ≤ q1)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition n, (∑ k ∈ range (min t q + 1),
      alphaW t q r k * pieriCol h β k ν) * (normImmanant ν A).re := by
  subst h
  exact pieriComb_immanant_nonneg_of_productCerts hr hrq hq1 hcerts β hβr hβq1 A hA

/-- **Main soundness theorem for product-input restricted-type certificates** (Theorem 5.7 in
`paper/paper.tex`): if every restricted long type `γ` with height `≤ r` and width `≤ λ_2`
admits a valid nonnegative rational certificate `cert : ProductTypeCert λ_1`, then `I_λ(A)` is
bounded above by a convex combination of `I_ν(A)` over partitions `ν` of height `≤ r` for every
positive semidefinite matrix `A`. -/
theorem firstRow_height_drop_of_productCerts {n r : ℕ} (lam : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition lam).colLen 0 = r + 1) (hr : 1 ≤ r)
    (hq : r + 1 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (hcerts : ∀ γ : YoungDiagram,
      γ.colLen 0 ≤ r →
      γ.rowLen 0 ≤ (YoungDiagram.ofPartition lam).rowLen 1 →
      ∃ cert : ProductTypeCert ((YoungDiagram.ofPartition lam).rowLen 0),
        ProductTypeCertValid ((YoungDiagram.ofPartition lam).rowLen 0) r γ cert) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 ≤ r) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant lam A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  classical
  set Λ := YoungDiagram.ofPartition lam
  set q := Λ.rowLen 0
  set q1 := Λ.rowLen 1
  have hΛn : Λ.card = n := YoungDiagram.card_ofPartition lam
  have hq1 : q1 ≤ q := Λ.rowLen_anti 0 1 (Nat.zero_le _)
  set Bd := tailDiag Λ r hh
  have hBq : Bd.card + q = Λ.card := tailDiag_card Λ r hh
  have hBcard : Bd.card = n - q := by omega
  set β : Nat.Partition (n - q) := Bd.toPartition hBcard
  have hβ : YoungDiagram.ofPartition β = Bd := YoungDiagram.ofPartition_toPartition hBcard
  have hsum : n - q + q = n := by omega
  have hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r := by rw [hβ]; exact tailDiag_colLen Λ r hh
  have hβq1 : (YoungDiagram.ofPartition β).rowLen 0 ≤ q1 := by
    rw [hβ, tailDiag_rowLen]
  have hf : ∀ ν : Nat.Partition n, 0 < (spechtChar ν 1).re := fun ν => spechtChar_one_re_pos ν
  set pr : Nat.Partition n → ℝ := fun ν => pieriEvalR Bd (YoungDiagram.ofPartition ν) q (r : ℝ)
  set pq : Nat.Partition n → ℝ := fun ν => pieriEvalR Bd (YoungDiagram.ofPartition ν) q (-(q : ℝ))
  have hzr : ∀ i < q, (((r : ℝ) : ℝ) : ℂ) + i ≠ 0 := fun i _ => by
    have : (0 : ℝ) < (r : ℝ) + i := by positivity
    exact_mod_cast this.ne'
  have hzq : ∀ i < q, (((-(q : ℝ)) : ℝ) : ℂ) + i ≠ 0 := fun i hi => by
    have : (-(q : ℝ)) + i ≠ 0 := by
      have : (i : ℝ) + 1 ≤ q := by exact_mod_cast hi
      linarith
    exact_mod_cast this
  have hcomb : ∀ ν, ∑ k ∈ range (min (n - q) q + 1), alphaW (n - q) q r k * pieriCol hsum β k ν =
      (spechtChar ν 1).re * (pr ν - pq ν) := by
    intro ν
    have h1 := sum_pieriCol_eq hsum β ν (r : ℝ) hzr
    have h2 := sum_pieriCol_eq hsum β ν (-(q : ℝ)) hzq
    rw [hβ] at h1 h2
    rw [mul_sub, ← h1, ← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [alphaW]; ring
  have hnorm : ∀ z : ℝ, (∀ i < q, ((z : ℝ) : ℂ) + i ≠ 0) →
      ∑ ν : Nat.Partition n, (spechtChar ν 1).re * pieriEvalR Bd (YoungDiagram.ofPartition ν) q z =
        ∑ ν : Nat.Partition n, pieriCol hsum β 0 ν := by
    intro z hz
    have h1 : ∀ ν : Nat.Partition n, (spechtChar ν 1).re *
      pieriEvalR Bd (YoungDiagram.ofPartition ν) q z =
        ∑ k ∈ range (min (n - q) q + 1), ((n - q).choose k * q.descFactorial k : ℝ) /
          (∏ i ∈ range k, (z + i)) * pieriCol hsum β k ν := by
      intro ν; rw [sum_pieriCol_eq hsum β ν z hz, hβ]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      rw [← Finset.mul_sum, sum_pieriCol_eq_zero hsum β (Nat.pos_of_ne_zero hk), mul_zero]
    · simp
  have hpq0 : ∀ ν, ν ≠ lam → pq ν = 0 := fun ν hν =>
    pieriEvalR_neg_eq_zero Λ r hh (by rw [YoungDiagram.card_ofPartition, hΛn])
      (fun h => hν (ofPartition_injective (n := n) h))
  have hpqlam : 0 < pq lam := pieriEvalR_neg_self_pos Λ r hh
  set N0 := ∑ ν, (spechtChar ν 1).re * pr ν
  have hN0 : N0 = (spechtChar lam 1).re * pq lam := by
    have := hnorm (r : ℝ) hzr
    have h2 := hnorm (-(q : ℝ)) hzq
    rw [show N0 = ∑ ν, (spechtChar ν 1).re * pieriEvalR Bd (YoungDiagram.ofPartition ν) q
      (r : ℝ) from rfl,
      this, ← h2, Finset.sum_eq_single lam (fun ν _ hν => by
        change (spechtChar ν 1).re * pq ν = 0
        rw [hpq0 ν hν, mul_zero]) (by simp)]
  have hN0pos : 0 < N0 := by rw [hN0]; exact mul_pos (hf lam) hpqlam
  have hpr_nonneg : ∀ ν, 0 ≤ pr ν := by
    intro ν
    by_cases hc : (YoungDiagram.ofPartition ν).colLen 0 ≤ r
    · exact pieriEvalR_nonneg _ _ _ _ hc
    · exact (pieriEvalR_eq_zero_of_colLen (tailDiag_colLen Λ r hh) (by omega)).ge
  refine ⟨fun ν => (spechtChar ν 1).re * pr ν / N0, fun ν => div_nonneg
    (mul_nonneg (hf ν).le (hpr_nonneg ν)) hN0pos.le, ?_, fun ν hν => ?_, fun A hA => ?_⟩
  · rw [← Finset.sum_div, div_self hN0pos.ne']
  · by_contra hc
    apply hν
    simp only [pr]
    have h0 := pieriEvalR_eq_zero_of_colLen (r := r) (N := YoungDiagram.ofPartition ν)
      (p := q) (tailDiag_colLen Λ r hh) (by omega)
    rw [h0, mul_zero, zero_div]
  · have h := pieriComb_immanant_nonneg_of_productCerts' hsum hr hq hq1 hcerts β hβr hβq1 A hA
    simp_rw [hcomb] at h
    have hsplit : ∑ ν, (spechtChar ν 1).re * (pr ν - pq ν) * (normImmanant ν A).re =
        ∑ ν, (spechtChar ν 1).re * pr ν * (normImmanant ν A).re -
          (spechtChar lam 1).re * pq lam * (normImmanant lam A).re := by
      rw [← Finset.sum_eq_single (s := Finset.univ) lam (f := fun ν => (spechtChar ν 1).re * pq ν *
        (normImmanant ν A).re) (fun ν _ hν => by rw [hpq0 ν hν, mul_zero, zero_mul]) (by simp),
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hsplit, ← hN0] at h
    have : ∑ ν, (spechtChar ν 1).re * pr ν / N0 * (normImmanant ν A).re =
        (∑ ν, (spechtChar ν 1).re * pr ν * (normImmanant ν A).re) / N0 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ν _ => by ring
    rw [this, le_div_iff₀ hN0pos]
    linarith

end MainSoundness

end Lieb.Durfee
