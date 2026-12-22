/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Rep.Bialternant
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Lagrange

import all LeanPool.LiebPermanentalDominance.Lieb.Rep.Bialternant
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Skew standard Young tableaux, the hook length formula and excited diagrams

We count standard Young tableaux of skew shape `ν / μ` as saturated chains `μ = ν₀ ⋖ ⋯ ⋖ ν` in
Young's lattice, recursively removing a corner of `ν`, and prove the classical hook length formula
`f^ν = |ν|! / ∏ h(c)` from the branching recurrence `f^ν = ∑_{ν⁻ ⋖ ν} f^{ν⁻}`.

The recurrence for `hookDim` follows from the Frobenius hook product `prod_hookLength_eq` of
`Lieb.Rep.Bialternant` and the identity
`∑_r a_r ∏_{j ≠ r} (a_r - 1 - a_j) / (a_r - a_j) = ∑_r a_r - (d choose 2)`
for distinct reals `a_0, …, a_{d-1}`, which is a consequence of Lagrange interpolation
(`Lagrange.coeff_eq_sum`).
No probabilistic (hook walk) or bijective argument is used.

We then define excited diagrams and prove the stairs-slicing count in `paper/paper.tex`:
every excited diagram of `μ` inside `ν` is the image of `μ` under `u ↦ u + (d u, d u)` with `d`
weakly increasing along rows and columns and bounded by the Durfee rank `δ` of `ν`; encoding `d` on
the `2 r` shifted rows and columns of `μ` (`r` the Durfee rank of `μ`) by strictly increasing
sequences bounds the number of excited diagrams by `∏_p binom(ℓ_p + δ - 1, ℓ_p)`, and the
multinomial theorem, `k^k / k! ≤ e^k` and `r ≤ √k` turn this into `(e (1 + 2 δ / √k))^k`.

Naruse's skew hook length formula itself is stated as the proposition `NaruseFormula` and
proved here only for `μ = ⊥` and `μ = ν`; the skew-dimension bound is proved from the upper
bound in Naruse's formula.

## Main definitions

* `Lieb.removeCorner ν r`: `ν` with the last cell of row `r` removed, when that cell is a corner.
* `Lieb.removableSubdiagrams ν`: the diagrams covered by `ν` in Young's lattice.
* `Lieb.skewSYTCount ν μ`: the number of standard Young tableaux of skew shape `ν / μ`.
* `Lieb.sytCount ν = skewSYTCount ν ⊥`.
* `Lieb.ExcitedMove`, `Lieb.excitedDiagrams ν μ`: excited moves and excited diagrams.
* `Lieb.durfeeRank ν`: the number of diagonal cells of `ν`.
* `Lieb.NaruseFormula ν μ`: the statement of Naruse's skew hook length formula.

## Main results

* `Lieb.mem_removableSubdiagrams`: `ν' ∈ removableSubdiagrams ν ↔ ν' ≤ ν ∧ ν'.card + 1 = ν.card`.
* `Lieb.sum_mul_prod_sub_one_div`: the interpolation identity above.
* `Lieb.hookDim_eq_sum_removable`: the branching recurrence for `hookDim`.
* `Lieb.sytCount_eq_hookDim`: the hook length formula `f^ν = |ν|! / ∏ h(c)`.
* `Lieb.card_of_mem_excitedDiagrams`, `Lieb.hookLength_le`: every excited diagram has `|μ|` cells,
  and every hook of `ν` has length at most `ν_1 + ν'_1 - 1`.
* `Lieb.card_excitedDiagrams_le`: at most `(e (1 + 2 δ / √k))^k` excited diagrams.
* `Lieb.sum_excitedDiagrams_prod_hookLength_le`: the Naruse sum is at most
  `((W + H - 1) e (1 + 2 δ / √k))^k`.
* `Lieb.naruseFormula_bot`, `Lieb.naruseFormula_self`: Naruse's formula for `μ = ⊥` and `μ = ν`.
* `Lieb.skewSYTCount_div_le_of_naruse_le`: the skew-dimension bound from the upper
  bound in Naruse's formula.
-/

public section

namespace Lieb

open Finset

/-! ### An interpolation identity -/

section Interpolation

variable {ι : Type*} [DecidableEq ι]

theorem sum_sum_powerset_erase {R : Type*} [AddCommMonoid R] (s : Finset ι)
    (F : ι → Finset ι → R) :
    ∑ r ∈ s, ∑ U ∈ (s.erase r).powerset, F r U =
      ∑ T ∈ s.powerset, ∑ r ∈ T, F r (T.erase r) := by
  have h1 : ∀ r ∈ s, ∑ U ∈ (s.erase r).powerset, F r U =
      ∑ T ∈ s.powerset.filter (r ∈ ·), F r (T.erase r) := fun r hr => by
    refine sum_nbij' (insert r) (fun T => T.erase r) (fun U hU => ?_) (fun T hT => ?_)
      (fun U hU => ?_) (fun T hT => ?_) (fun U hU => ?_)
    · rw [mem_powerset] at hU
      rw [mem_filter, mem_powerset]
      exact ⟨insert_subset hr (hU.trans (erase_subset _ _)), mem_insert_self _ _⟩
    · rw [mem_filter, mem_powerset] at hT
      rw [mem_powerset]
      exact erase_subset_erase _ hT.1
    · rw [mem_powerset] at hU
      exact erase_insert fun h => (notMem_erase r s) (hU h)
    · rw [mem_filter] at hT
      exact insert_erase hT.2
    · rw [mem_powerset] at hU
      rw [erase_insert fun h => (notMem_erase r s) (hU h)]
  rw [sum_congr rfl h1]
  exact sum_comm' fun r T => by
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h.2 h.1, h.2, h.1⟩⟩

/-- Lagrange interpolation of `X`: `∑_{r ∈ T} x_r / ∏_{j ≠ r} (x_r - x_j)` is `1` for `#T = 2`
and `0` for `#T ≥ 3`. -/
theorem sum_mul_prod_inv_sub (T : Finset ι) (x : ι → ℝ) (hx : Set.InjOn x T) (hT : 2 ≤ #T) :
    ∑ r ∈ T, x r * ∏ j ∈ T.erase r, (x r - x j)⁻¹ = if #T = 2 then 1 else 0 := by
  have hdeg : (Polynomial.X : Polynomial ℝ).degree < #T := by
    rw [Polynomial.degree_X]; exact_mod_cast hT
  have h := Lagrange.coeff_eq_sum hx hdeg
  rw [Polynomial.coeff_X] at h
  simp only [Polynomial.eval_X, prod_inv_distrib, ← div_eq_mul_inv] at h ⊢
  rw [← h]
  by_cases h2 : #T = 2
  · simp [h2]
  · rw [ite_eq_right h2, ite_eq_right (show ¬1 = #T - 1 by omega)]

/-- For distinct reals `x_r`,
`∑_r x_r ∏_{j ≠ r} (x_r - 1 - x_j) / (x_r - x_j) = ∑_r x_r - (#s choose 2)`. -/
theorem sum_mul_prod_sub_one_div (s : Finset ι) (x : ι → ℝ) (hx : Set.InjOn x s) :
    ∑ r ∈ s, x r * ∏ j ∈ s.erase r, ((x r - 1 - x j) / (x r - x j)) =
      ∑ r ∈ s, x r - ((#s).choose 2 : ℝ) := by
  have hsub : ∀ r ∈ s, ∀ j ∈ s.erase r, x r - x j ≠ 0 := fun r hr j hj => by
    rw [sub_ne_zero]
    exact fun h => (ne_of_mem_erase hj) (hx (mem_of_mem_erase hj) hr h.symm)
  have hexp : ∀ r ∈ s, x r * ∏ j ∈ s.erase r, ((x r - 1 - x j) / (x r - x j)) =
      ∑ U ∈ (s.erase r).powerset, (-1) ^ #U * (x r * ∏ j ∈ U, (x r - x j)⁻¹) := fun r hr => by
    rw [prod_congr rfl fun j hj => (show (x r - 1 - x j) / (x r - x j) =
      1 + (-(x r - x j)⁻¹) by field_simp [hsub r hr j hj]; ring), prod_one_add, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    rw [prod_neg]; ring
  rw [sum_congr rfl hexp, sum_sum_powerset_erase]
  have hT : ∀ T ∈ s.powerset,
      ∑ r ∈ T, (-1) ^ #(T.erase r) * (x r * ∏ j ∈ T.erase r, (x r - x j)⁻¹) =
        (if #T = 1 then ∑ r ∈ T, x r else 0) - (if #T = 2 then 1 else 0) := fun T hTs => by
    rw [mem_powerset] at hTs
    have hxT : Set.InjOn x T := hx.mono hTs
    rcases Nat.lt_or_ge #T 2 with hc | hc
    · rw [ite_eq_right (show ¬#T = 2 by omega), sub_zero]
      obtain h | h : #T = 0 ∨ #T = 1 := by omega
      · rw [card_eq_zero] at h; simp [h]
      · obtain ⟨a, rfl⟩ := card_eq_one.1 h
        simp
    · rw [ite_eq_right (show ¬#T = 1 by omega), zero_sub]
      have : ∀ r ∈ T, (-1 : ℝ) ^ #(T.erase r) = - (-1) ^ #T := fun r hr => by
        rw [card_erase_of_mem hr, ← neg_one_mul ((-1 : ℝ) ^ #T)]
        rw [show #T = #T - 1 + 1 by omega, pow_succ]; simp
      rw [sum_congr rfl fun r hr => by rw [this r hr], ← mul_sum,
        sum_mul_prod_inv_sub T x hxT hc]
      split_ifs with h2
      · rw [h2]; norm_num
      · simp
  rw [sum_congr rfl hT, sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one, ← powersetCard_eq_filter, ← powersetCard_eq_filter, card_powersetCard,
    powersetCard_one, sum_map]
  simp

end Interpolation

/-! ### Products of pairwise differences -/

section PairProd

/-- `∏_{i < j} (x_i - x_j)`. -/
noncomputable def pairProd {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, ∏ j ∈ Ioi i, (x i - x j)

theorem pairProd_eq_mul {d : ℕ} (x : Fin d → ℝ) (r : Fin d) :
    pairProd x = (∏ i ∈ univ.erase r, ∏ j ∈ (Ioi i).erase r, (x i - x j)) *
      ((∏ i ∈ Iio r, (x i - x r)) * ∏ j ∈ Ioi r, (x r - x j)) := by
  have hi : ∀ i ∈ univ.erase r, ∏ j ∈ Ioi i, (x i - x j) =
      (if i < r then x i - x r else 1) * ∏ j ∈ (Ioi i).erase r, (x i - x j) := fun i _ => by
    split_ifs with h
    · exact (mul_prod_erase _ _ (mem_Ioi.2 h)).symm
    · rw [one_mul, erase_eq_of_notMem (fun h' => h (mem_Ioi.1 h'))]
  rw [pairProd, ← mul_prod_erase univ _ (mem_univ r), prod_congr rfl hi, prod_mul_distrib,
    ← prod_filter]
  have hf : (univ.erase r).filter (· < r) = Iio r := by
    ext i; simp only [mem_filter, mem_erase, mem_univ, mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨⟨ne_of_lt h, trivial⟩, h⟩⟩
  rw [hf]; ring

theorem pairProd_update_mul {d : ℕ} (x : Fin d → ℝ) (r : Fin d) (c : ℝ) :
    pairProd (Function.update x r c) * ∏ j ∈ univ.erase r, (x r - x j) =
      pairProd x * ∏ j ∈ univ.erase r, (c - x j) := by
  have hK : ∏ i ∈ univ.erase r, ∏ j ∈ (Ioi i).erase r,
      (Function.update x r c i - Function.update x r c j) =
        ∏ i ∈ univ.erase r, ∏ j ∈ (Ioi i).erase r, (x i - x j) :=
    prod_congr rfl fun i hi => prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_erase hi), Function.update_of_ne (ne_of_mem_erase hj)]
  have hL1 : ∏ i ∈ Iio r, (Function.update x r c i - Function.update x r c r) =
      ∏ i ∈ Iio r, (x i - c) :=
    prod_congr rfl fun i hi => by
      rw [Function.update_self, Function.update_of_ne (ne_of_lt (mem_Iio.1 hi))]
  have hL2 : ∏ j ∈ Ioi r, (Function.update x r c r - Function.update x r c j) =
      ∏ j ∈ Ioi r, (c - x j) :=
    prod_congr rfl fun j hj => by
      rw [Function.update_self, Function.update_of_ne (ne_of_gt (mem_Ioi.1 hj))]
  have hsplit : ∀ g : Fin d → ℝ, ∏ j ∈ univ.erase r, g j = (∏ j ∈ Iio r, g j) * ∏ j ∈ Ioi r, g j :=
    fun g => by
      rw [← prod_union (disjoint_left.2 fun a h1 h2 =>
        lt_asymm (mem_Iio.1 h1) (mem_Ioi.1 h2))]
      congr 1
      ext j
      simp only [mem_erase, mem_univ, mem_union, mem_Iio, mem_Ioi, and_true]
      exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩
  rw [pairProd_eq_mul _ r, pairProd_eq_mul x r, hK, hL1, hL2, hsplit (fun j => x r - x j),
    hsplit (fun j => c - x j)]
  have e1 : (∏ i ∈ Iio r, (x i - c)) * ∏ j ∈ Iio r, (x r - x j) =
      (∏ i ∈ Iio r, (x i - x r)) * ∏ j ∈ Iio r, (c - x j) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  linear_combination (∏ i ∈ univ.erase r, ∏ j ∈ (Ioi i).erase r, (x i - x j)) *
    (∏ j ∈ Ioi r, (c - x j)) * (∏ j ∈ Ioi r, (x r - x j)) * e1

end PairProd

/-! ### Removing a corner -/

section Corner

/-- The predicate that the last cell `(r, ν_r - 1)` of row `r` is a corner of `ν`. -/
@[expose] def IsRemovableRow (ν : YoungDiagram) (r : ℕ) : Prop :=
  ν.rowLen (r + 1) < ν.rowLen r

instance (ν : YoungDiagram) (r : ℕ) : Decidable (IsRemovableRow ν r) :=
  inferInstanceAs (Decidable (_ < _))

/-- The cell `c` is the last cell `(r, ν_r - 1)` of a removable row `r`. -/
@[expose] def IsCornerOfRow (ν : YoungDiagram) (r : ℕ) (c : ℕ × ℕ) : Prop :=
  c.1 = r ∧ c.2 + 1 = ν.rowLen r ∧ IsRemovableRow ν r

instance (ν : YoungDiagram) (r : ℕ) : DecidablePred (IsCornerOfRow ν r) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem isLowerSet_removeCorner (ν : YoungDiagram) (r : ℕ) :
    IsLowerSet ((ν.cells.filter fun c => ¬IsCornerOfRow ν r c : Finset (ℕ × ℕ)) :
      Set (ℕ × ℕ)) := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩ ha
  rw [Finset.mem_coe, mem_filter, YoungDiagram.mem_cells] at ha ⊢
  simp only [IsCornerOfRow, IsRemovableRow] at ha ⊢
  simp only at h1 h2
  refine ⟨ν.up_left_mem h1 h2 ha.1, fun ⟨hb1, hb2, hr⟩ => ha.2 ?_⟩
  subst hb1
  have ha1 := ν.mem_iff_lt_rowLen.1 ha.1
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · subst h; exact ⟨rfl, by omega, hr⟩
  · have := ν.rowLen_anti (b1 + 1) a1 h
    omega

/-- `ν` with the last cell of row `r` removed when it is a corner, and `ν` otherwise. -/
@[expose] def removeCorner (ν : YoungDiagram) (r : ℕ) : YoungDiagram where
  cells := ν.cells.filter fun c => ¬IsCornerOfRow ν r c
  isLowerSet := isLowerSet_removeCorner ν r

theorem mem_removeCorner {ν : YoungDiagram} {r : ℕ} {c : ℕ × ℕ} :
    c ∈ removeCorner ν r ↔ c ∈ ν ∧ ¬IsCornerOfRow ν r c := by
  rw [← YoungDiagram.mem_cells, removeCorner, YoungDiagram.mem_mk, mem_filter,
    YoungDiagram.mem_cells]

theorem rowLen_removeCorner (ν : YoungDiagram) {r : ℕ} (hr : IsRemovableRow ν r) (i : ℕ) :
    (removeCorner ν r).rowLen i = if i = r then ν.rowLen r - 1 else ν.rowLen i :=
  eq_of_forall_lt_iff fun j => by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_removeCorner, ν.mem_iff_lt_rowLen, IsCornerOfRow]
    simp only
    unfold IsRemovableRow at hr
    split_ifs with h
    · subst h
      constructor
      · rintro ⟨h1, h2⟩; by_contra h3; exact h2 ⟨rfl, by omega, hr⟩
      · intro h1; exact ⟨by omega, fun ⟨_, h2, _⟩ => by omega⟩
    · tauto

theorem removeCorner_le (ν : YoungDiagram) (r : ℕ) : removeCorner ν r ≤ ν :=
  fun _ hc => (mem_removeCorner.1 hc).1

theorem cells_removeCorner {ν : YoungDiagram} {r : ℕ} (hr : IsRemovableRow ν r) :
    (removeCorner ν r).cells = ν.cells.erase (r, ν.rowLen r - 1) := by
  ext c
  rw [YoungDiagram.mem_cells, mem_removeCorner, mem_erase, YoungDiagram.mem_cells]
  obtain ⟨c1, c2⟩ := c
  simp only [IsCornerOfRow, ne_eq, Prod.mk.injEq]
  have hr' : ν.rowLen (r + 1) < ν.rowLen r := hr
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun ⟨e1, e2⟩ => h2 ⟨e1, by omega, hr⟩, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun ⟨e1, e2, _⟩ => h1 ⟨e1, by omega⟩⟩

theorem card_removeCorner {ν : YoungDiagram} {r : ℕ} (hr : IsRemovableRow ν r) :
    (removeCorner ν r).card + 1 = ν.card := by
  have hm : (r, ν.rowLen r - 1) ∈ ν.cells := by
    rw [YoungDiagram.mem_cells, ν.mem_iff_lt_rowLen]
    unfold IsRemovableRow at hr
    omega
  rw [YoungDiagram.card, cells_removeCorner hr, card_erase_add_one hm, YoungDiagram.card]

theorem IsRemovableRow.lt_colLen {ν : YoungDiagram} {r : ℕ} (hr : IsRemovableRow ν r) :
    r < ν.colLen 0 := by
  by_contra h
  have := (YoungAux.rowLen_eq_zero_iff ν r).2 (not_lt.1 h)
  unfold IsRemovableRow at hr
  omega

/-- The diagrams covered by `ν` in Young's lattice: `ν` minus one of its corners. -/
noncomputable def removableSubdiagrams (ν : YoungDiagram) : Finset YoungDiagram :=
  haveI := Classical.decEq YoungDiagram
  ((range (ν.colLen 0)).filter (IsRemovableRow ν)).image (removeCorner ν)

theorem removeCorner_injOn (ν : YoungDiagram) :
    Set.InjOn (removeCorner ν) {r | IsRemovableRow ν r} := by
  intro r₁ h₁ r₂ h₂ h
  by_contra hne
  have := congrArg (fun μ : YoungDiagram => μ.rowLen r₁) h
  simp only [rowLen_removeCorner ν h₁, rowLen_removeCorner ν h₂, ite_eq_left,
    ite_eq_right hne] at this
  simp only [Set.mem_ofPred_eq, IsRemovableRow] at h₁
  omega

theorem sum_removableSubdiagrams {M : Type*} [AddCommMonoid M] (ν : YoungDiagram)
    (f : YoungDiagram → M) :
    ∑ ν' ∈ removableSubdiagrams ν, f ν' =
      ∑ r ∈ (range (ν.colLen 0)).filter (IsRemovableRow ν), f (removeCorner ν r) := by
  classical
  unfold removableSubdiagrams
  exact Finset.sum_image fun r₁ h₁ r₂ h₂ h =>
    removeCorner_injOn ν (mem_filter.1 h₁).2 (mem_filter.1 h₂).2 h

theorem card_lt_of_mem_removableSubdiagrams {ν ν' : YoungDiagram}
    (h : ν' ∈ removableSubdiagrams ν) : ν'.card < ν.card := by
  classical
  unfold removableSubdiagrams at h
  obtain ⟨r, hr, rfl⟩ := mem_image.1 (by convert h)
  have := card_removeCorner (mem_filter.1 hr).2
  omega

theorem mem_removableSubdiagrams {ν ν' : YoungDiagram} :
    ν' ∈ removableSubdiagrams ν ↔ ν' ≤ ν ∧ ν'.card + 1 = ν.card := by
  classical
  unfold removableSubdiagrams
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := mem_image.1 (by convert h)
    exact ⟨removeCorner_le ν r, card_removeCorner (mem_filter.1 hr).2⟩
  · rintro ⟨hle, hcard⟩
    set m := ν.colLen 0
    have hm' : ν'.colLen 0 ≤ m := by
      by_contra hc
      have h1 : (m, 0) ∈ ν' := ν'.mem_iff_lt_colLen.2 (not_le.1 hc)
      exact lt_irrefl _ (ν.mem_iff_lt_colLen.1 (hle h1))
    have hle' := YoungAux.rowLen_le_of_le hle
    have hsum : ∑ i ∈ range m, ν'.rowLen i + 1 = ∑ i ∈ range m, ν.rowLen i := by
      rw [← YoungAux.card_eq_sum_rowLen ν' hm', ← YoungAux.card_eq_sum_rowLen ν le_rfl, hcard]
    -- some row strictly shrinks
    obtain ⟨r, hrm, hr⟩ : ∃ r ∈ range m, ν'.rowLen r < ν.rowLen r := by
      by_contra hc
      have h0 : ∑ i ∈ range m, ν'.rowLen i = ∑ i ∈ range m, ν.rowLen i :=
        sum_congr rfl fun i hi => le_antisymm (hle' i) (not_lt.1 fun h => hc ⟨i, hi, h⟩)
      rw [h0] at hsum
      omega
    -- every other row is unchanged and row `r` loses exactly one cell
    have hpair : ∀ i ∈ range m, i ≠ r →
        ν'.rowLen r + ν'.rowLen i + 2 ≤ ν.rowLen r + ν.rowLen i → False := by
      intro i hi hir h
      have hs := sum_le_sum (s := range m) fun j _ => hle' j
      rw [← add_sum_erase _ _ hrm, ← add_sum_erase _ _ hrm,
        ← add_sum_erase _ _ (mem_erase.2 ⟨hir, hi⟩),
        ← add_sum_erase _ _ (mem_erase.2 ⟨hir, hi⟩)] at hsum
      have := sum_le_sum (s := ((range m).erase r).erase i) fun j _ => hle' j
      omega
    have hrow : ∀ i, ν'.rowLen i = if i = r then ν.rowLen r - 1 else ν.rowLen i := by
      intro i
      split_ifs with hi
      · subst hi
        by_contra hne
        have hs := sum_le_sum (s := (range m).erase i) fun j _ => hle' j
        rw [← add_sum_erase _ _ hrm, ← add_sum_erase _ _ hrm] at hsum
        omega
      · rcases lt_or_ge i m with him | him
        · by_contra hne
          have := hle' i
          exact hpair i (mem_range.2 him) hi (by omega)
        · rw [(YoungAux.rowLen_eq_zero_iff ν i).2 him]
          exact (YoungAux.rowLen_eq_zero_iff ν' i).2 (hm'.trans him)
    have hrem : IsRemovableRow ν r := by
      unfold IsRemovableRow
      have h1 := ν'.rowLen_anti r (r + 1) (Nat.le_succ r)
      rw [hrow, hrow, ite_eq_left rfl, ite_eq_right (by omega)] at h1
      omega
    refine mem_image.2 ⟨r, mem_filter.2 ⟨hrm, hrem⟩, ?_⟩
    exact YoungAux.ext_rowLen fun i => by rw [rowLen_removeCorner ν hrem, hrow]

end Corner

/-! ### Skew standard Young tableaux -/

section SkewSYT

open Classical in
/-- The number `f^{ν/μ}` of standard Young tableaux of skew shape `ν / μ`, counted as the
saturated chains `μ = ν₀ ⋖ ν₁ ⋖ ⋯ ⋖ ν_m = ν` in Young's lattice: `0` unless `μ ≤ ν`, `1` if
`μ = ν`, and otherwise the sum over the diagrams `ν' ⋖ ν` with `μ ≤ ν'`. -/
noncomputable def skewSYTCount (ν μ : YoungDiagram) : ℕ :=
  if μ ≤ ν then
    if μ = ν then 1 else
      ∑ ν' ∈ ((removableSubdiagrams ν).filter (μ ≤ ·)).attach, skewSYTCount ν'.val μ
  else 0
termination_by ν.card
decreasing_by exact card_lt_of_mem_removableSubdiagrams (mem_filter.1 ν'.property).1

/-- The number `f^ν` of standard Young tableaux of shape `ν`. -/
noncomputable def sytCount (ν : YoungDiagram) : ℕ :=
  skewSYTCount ν ⊥

theorem skewSYTCount_of_not_le {ν μ : YoungDiagram} (h : ¬μ ≤ ν) : skewSYTCount ν μ = 0 := by
  rw [skewSYTCount, ite_eq_right h]

theorem skewSYTCount_self (ν : YoungDiagram) : skewSYTCount ν ν = 1 := by
  rw [skewSYTCount, ite_eq_left le_rfl, ite_eq_left rfl]

open Classical in
theorem skewSYTCount_of_lt {ν μ : YoungDiagram} (h : μ ≤ ν) (hne : μ ≠ ν) :
    skewSYTCount ν μ =
      ∑ ν' ∈ (removableSubdiagrams ν).filter (μ ≤ ·), skewSYTCount ν' μ := by
  rw [skewSYTCount, ite_eq_left h, ite_eq_right hne]
  exact sum_attach _ (fun ν' => skewSYTCount ν' μ)

theorem sytCount_bot : sytCount ⊥ = 1 :=
  skewSYTCount_self ⊥

theorem sytCount_eq_sum {ν : YoungDiagram} (hν : ν ≠ ⊥) :
    sytCount ν = ∑ ν' ∈ removableSubdiagrams ν, sytCount ν' := by
  classical
  rw [sytCount, skewSYTCount_of_lt bot_le (Ne.symm hν), filter_true_of_mem fun _ _ => bot_le]
  rfl

end SkewSYT

/-! ### The hook length formula -/

section HookLength

theorem colLen_le_of_le {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.colLen 0 ≤ ν.colLen 0 := by
  by_contra hc
  have h1 : (ν.colLen 0, 0) ∈ μ := μ.mem_iff_lt_colLen.2 (not_le.1 hc)
  exact lt_irrefl _ (ν.mem_iff_lt_colLen.1 (h h1))

theorem eq_bot_of_card_eq_zero {ν : YoungDiagram} (h : ν.card = 0) : ν = ⊥ := by
  rw [YoungDiagram.card, card_eq_zero] at h
  ext c
  rw [h, YoungDiagram.cells_bot]

theorem card_pos_of_ne_bot {ν : YoungDiagram} (h : ν ≠ ⊥) : 0 < ν.card :=
  Nat.pos_of_ne_zero fun h0 => h (eq_bot_of_card_eq_zero h0)

theorem hookDim_bot : hookDim ⊥ = 1 := by
  simp [hookDim, YoungDiagram.card, YoungDiagram.cells_bot]

/-- `hookDim μ · ∏_i a_i! = |μ|! · ∏_{i<j} (a_i - a_j)` with `a = shiftedRowLen μ d`. -/
theorem hookDim_mul_prod_factorial (μ : YoungDiagram) {d : ℕ} (hμ : μ.colLen 0 ≤ d) :
    hookDim μ * ∏ i : Fin d, ((shiftedRowLen μ d i).factorial : ℝ) =
      (μ.card.factorial : ℝ) * pairProd (fun i => (shiftedRowLen μ d i : ℝ)) := by
  have hcast : ((∏ i : Fin d, ∏ j ∈ Ioi i, (shiftedRowLen μ d i - shiftedRowLen μ d j) : ℕ) :
      ℝ) = pairProd (fun i => (shiftedRowLen μ d i : ℝ)) := by
    rw [pairProd, Nat.cast_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_prod]
    exact prod_congr rfl fun j hj => by
      rw [Nat.cast_sub ((strictAnti_shiftedRowLen μ d) (mem_Ioi.1 hj)).le]
  have h := congrArg (Nat.cast : ℕ → ℝ) (prod_hookLength_eq μ hμ)
  rw [Nat.cast_mul, hcast, Nat.cast_prod, Nat.cast_prod] at h
  rw [← h, hookDim]
  field_simp [(prod_hookLength_pos μ).ne']

/-- The ratio `f^{ν - c} |ν| / f^ν` for the corner `c` at the end of row `r`. -/
theorem hookDim_removeCorner_mul (ν : YoungDiagram) {d : ℕ} (hd : ν.colLen 0 ≤ d) (r : Fin d)
    (hr : IsRemovableRow ν r) :
    hookDim (removeCorner ν r) * ν.card =
      hookDim ν * ((shiftedRowLen ν d r : ℝ) * ∏ j ∈ univ.erase r,
        (((shiftedRowLen ν d r : ℝ) - 1 - shiftedRowLen ν d j) /
          ((shiftedRowLen ν d r : ℝ) - shiftedRowLen ν d j))) := by
  set x : Fin d → ℝ := fun i => (shiftedRowLen ν d i : ℝ) with hx
  have hr' : ν.rowLen (r + 1) < ν.rowLen r := hr
  have hd' : (removeCorner ν r).colLen 0 ≤ d := (colLen_le_of_le (removeCorner_le ν r)).trans hd
  -- the shifted row lengths of `ν - c`
  have ha' : (fun i => (shiftedRowLen (removeCorner ν r) d i : ℝ)) =
      Function.update x r (x r - 1) := by
    funext i
    simp only [shiftedRowLen, rowLen_removeCorner ν hr, Fin.val_inj, hx]
    by_cases h : i = r
    · subst h
      rw [ite_eq_left rfl, Function.update_self]
      push_cast [show 1 ≤ ν.rowLen i by omega]
      ring
    · rw [ite_eq_right h, Function.update_of_ne h]
  -- factorials
  have hfac : ∏ i : Fin d, ((shiftedRowLen ν d i).factorial : ℝ) =
      x r * ∏ i : Fin d, ((shiftedRowLen (removeCorner ν r) d i).factorial : ℝ) := by
    rw [← mul_prod_erase univ _ (mem_univ r), ← mul_prod_erase univ _ (mem_univ r)]
    have h1 : ∏ i ∈ univ.erase r, ((shiftedRowLen ν d i).factorial : ℝ) =
        ∏ i ∈ univ.erase r, ((shiftedRowLen (removeCorner ν r) d i).factorial : ℝ) :=
      prod_congr rfl fun i hi => by
        simp only [shiftedRowLen, rowLen_removeCorner ν hr,
          ite_eq_right (Fin.val_ne_of_ne (ne_of_mem_erase hi))]
    have h2 : shiftedRowLen ν d r = shiftedRowLen (removeCorner ν r) d r + 1 := by
      simp only [shiftedRowLen, rowLen_removeCorner ν hr, ite_eq_left]
      omega
    rw [h1, h2, Nat.factorial_succ, hx]
    simp only [h2]
    push_cast
    ring
  have hcard := card_removeCorner hr
  have hN : (ν.card.factorial : ℝ) = ν.card * ((removeCorner ν r).card.factorial : ℝ) := by
    rw [← hcard, Nat.factorial_succ]; push_cast; ring
  have E1 := hookDim_mul_prod_factorial (removeCorner ν r) hd'
  have E2 := hookDim_mul_prod_factorial ν hd
  rw [ha'] at E1
  rw [hfac] at E2
  have E3 := pairProd_update_mul x r (x r - 1)
  have hQ : ∏ j ∈ univ.erase r, (x r - x j) ≠ 0 := prod_ne_zero_iff.2 fun j hj => by
    rw [sub_ne_zero, hx]
    simp only
    exact_mod_cast ((strictAnti_shiftedRowLen ν d).injective.ne (ne_of_mem_erase hj)).symm
  have hA : 0 < ∏ i : Fin d, ((shiftedRowLen (removeCorner ν r) d i).factorial : ℝ) :=
    prod_pos fun _ _ => Nat.cast_pos.2 (Nat.factorial_pos _)
  change _ = _ * pairProd x at E2
  change hookDim _ * _ = hookDim ν * (x r * ∏ j ∈ univ.erase r, ((x r - 1 - x j) / (x r - x j)))
  rw [prod_div_distrib, mul_div_assoc', mul_div_assoc', eq_div_iff hQ]
  refine mul_right_cancel₀ hA.ne' ?_
  linear_combination ((ν.card : ℝ) * ∏ j ∈ univ.erase r, (x r - x j)) * E1 -
    ((∏ j ∈ univ.erase r, (x r - x j)) * pairProd (Function.update x r (x r - 1))) * hN +
    (ν.card.factorial : ℝ) * E3 - (∏ j ∈ univ.erase r, (x r - 1 - x j)) * E2

/-- `∑_i a_i = |ν| + (d choose 2)` for the shifted row lengths. -/
theorem sum_shiftedRowLen (ν : YoungDiagram) {d : ℕ} (hd : ν.colLen 0 ≤ d) :
    ∑ i : Fin d, shiftedRowLen ν d i = ν.card + d.choose 2 := by
  simp only [shiftedRowLen]
  rw [Fin.sum_univ_eq_sum_range (fun i => ν.rowLen i + (d - 1 - i)) d, sum_add_distrib,
    ← YoungAux.card_eq_sum_rowLen ν hd, sum_range_reflect (fun i => i) d, sum_range_id,
    Nat.choose_two_right]

/-- **Branching recurrence for `hookDim`**: `f^ν = ∑_{ν⁻ ⋖ ν} f^{ν⁻}`. -/
theorem hookDim_eq_sum_removable {ν : YoungDiagram} (hν : ν ≠ ⊥) :
    hookDim ν = ∑ ν' ∈ removableSubdiagrams ν, hookDim ν' := by
  set d := ν.colLen 0 with hd
  set x : Fin d → ℝ := fun i => (shiftedRowLen ν d i : ℝ) with hx
  have hN : (0 : ℝ) < ν.card := Nat.cast_pos.2 (card_pos_of_ne_bot hν)
  have hinj : Set.InjOn x (univ : Finset (Fin d)) := fun i _ j _ h =>
    (strictAnti_shiftedRowLen ν d).injective (Nat.cast_injective h)
  have hid := sum_mul_prod_sub_one_div univ x hinj
  have hsum : ∑ r : Fin d, x r - ((#(univ : Finset (Fin d))).choose 2 : ℝ) = ν.card := by
    rw [card_univ, Fintype.card_fin, hx]
    have := congrArg (Nat.cast : ℕ → ℝ) (sum_shiftedRowLen ν le_rfl)
    push_cast at this
    rw [this]; ring
  rw [hsum] at hid
  have hterm : ∀ r : Fin d, (if IsRemovableRow ν r then hookDim (removeCorner ν r) * ν.card
      else 0) = hookDim ν * (x r * ∏ j ∈ univ.erase r, ((x r - 1 - x j) / (x r - x j))) := by
    intro r
    split_ifs with hr
    · exact hookDim_removeCorner_mul ν le_rfl r hr
    · -- row `r + 1` has the same length, so the factor `j = r + 1` vanishes
      have hr' : ν.rowLen (r + 1) = ν.rowLen r :=
        le_antisymm (ν.rowLen_anti _ _ (Nat.le_succ _)) (not_lt.1 hr)
      have hpos : 0 < ν.rowLen r := by
        have := ν.mem_iff_lt_colLen.2 r.isLt
        exact ν.mem_iff_lt_rowLen.1 (ν.up_left_mem le_rfl (Nat.zero_le 0) this)
      have hr1 : (r : ℕ) + 1 < d := by
        by_contra hc
        have := (YoungAux.rowLen_eq_zero_iff ν (r + 1)).2 (by omega)
        omega
      have hmem : (⟨r + 1, hr1⟩ : Fin d) ∈ univ.erase r :=
        mem_erase.2 ⟨fun h => by simp [Fin.ext_iff] at h, mem_univ _⟩
      rw [prod_eq_zero hmem, mul_zero, mul_zero]
      rw [hx]
      simp only [shiftedRowLen, hr']
      have : d - 1 - (r : ℕ) = d - 1 - (r + 1) + 1 := by omega
      rw [this]
      push_cast
      ring
  rw [sum_removableSubdiagrams]
  refine mul_right_cancel₀ hN.ne' ?_
  calc hookDim ν * ν.card
      = ∑ r : Fin d, hookDim ν * (x r * ∏ j ∈ univ.erase r, ((x r - 1 - x j) / (x r - x j))) := by
        rw [← mul_sum, hid]
    _ = ∑ r : Fin d, (if IsRemovableRow ν r then hookDim (removeCorner ν r) * ν.card else 0) :=
        sum_congr rfl fun r _ => (hterm r).symm
    _ = ∑ r ∈ range d, (if IsRemovableRow ν r then hookDim (removeCorner ν r) * ν.card
          else 0) :=
        Fin.sum_univ_eq_sum_range (fun r => if IsRemovableRow ν r then
          hookDim (removeCorner ν r) * ν.card else 0) d
    _ = _ := by rw [← sum_filter, sum_mul]

/-- **The hook length formula**: `f^ν = |ν|! / ∏_{c ∈ ν} h(c)`. -/
theorem sytCount_eq_hookDim (ν : YoungDiagram) : (sytCount ν : ℝ) = hookDim ν := by
  induction h : ν.card using Nat.strong_induction_on generalizing ν with
  | _ n ih =>
    by_cases hν : ν = ⊥
    · subst hν; rw [sytCount_bot, hookDim_bot, Nat.cast_one]
    · rw [sytCount_eq_sum hν, hookDim_eq_sum_removable hν, Nat.cast_sum]
      exact sum_congr rfl fun ν' hν' =>
        ih _ (h ▸ card_lt_of_mem_removableSubdiagrams hν') ν' rfl

/-- The hook length formula in multiplicative form: `f^ν · ∏ h(c) = |ν|!`. -/
theorem sytCount_mul_prod_hookLength (ν : YoungDiagram) :
    sytCount ν * ∏ c ∈ ν.cells, hookLength ν c = ν.card.factorial := by
  have h := sytCount_eq_hookDim ν
  rw [hookDim, eq_div_iff (prod_hookLength_pos ν).ne'] at h
  exact_mod_cast h

theorem sytCount_pos (ν : YoungDiagram) : 0 < sytCount ν := by
  have := sytCount_eq_hookDim ν ▸ hookDim_pos ν
  exact_mod_cast this

end HookLength

/-! ### Excited diagrams -/

section Excited

/-- An **excited move** inside `ν`: a cell `(i, j) ∈ D` is replaced by `(i + 1, j + 1)` when the
three cells `(i + 1, j)`, `(i, j + 1)`, `(i + 1, j + 1)` lie in `ν` but not in `D`. -/
@[expose] def ExcitedMove (ν : YoungDiagram) (D D' : Finset (ℕ × ℕ)) : Prop :=
  ∃ c ∈ D, (c.1 + 1, c.2) ∈ ν.cells \ D ∧ (c.1, c.2 + 1) ∈ ν.cells \ D ∧
    (c.1 + 1, c.2 + 1) ∈ ν.cells \ D ∧ D' = insert (c.1 + 1, c.2 + 1) (D.erase c)

open Classical in
/-- The **excited diagrams** of `μ` inside `ν`: the subsets of `ν` reachable from `μ` by excited
moves inside `ν`. -/
noncomputable def excitedDiagrams (ν μ : YoungDiagram) : Finset (Finset (ℕ × ℕ)) :=
  ν.cells.powerset.filter fun D => Relation.ReflTransGen (ExcitedMove ν) μ.cells D

theorem ExcitedMove.subset {ν : YoungDiagram} {D D' : Finset (ℕ × ℕ)} (h : ExcitedMove ν D D')
    (hD : D ⊆ ν.cells) : D' ⊆ ν.cells := by
  obtain ⟨c, -, -, -, h3, rfl⟩ := h
  exact insert_subset (mem_sdiff.1 h3).1 ((erase_subset _ _).trans hD)

theorem ExcitedMove.card_eq {ν : YoungDiagram} {D D' : Finset (ℕ × ℕ)} (h : ExcitedMove ν D D') :
    #D' = #D := by
  obtain ⟨c, hc, -, -, h3, rfl⟩ := h
  rw [card_insert_of_notMem fun h' => (mem_sdiff.1 h3).2 (mem_of_mem_erase h'),
    card_erase_add_one hc]

theorem subset_of_reflTransGen {ν μ : YoungDiagram} (hμ : μ ≤ ν) {D : Finset (ℕ × ℕ)}
    (h : Relation.ReflTransGen (ExcitedMove ν) μ.cells D) : D ⊆ ν.cells := by
  induction h with
  | refl => exact YoungDiagram.cells_subset_iff.2 hμ
  | tail _ hm ih => exact hm.subset ih

theorem mem_excitedDiagrams {ν μ : YoungDiagram} (hμ : μ ≤ ν) {D : Finset (ℕ × ℕ)} :
    D ∈ excitedDiagrams ν μ ↔ Relation.ReflTransGen (ExcitedMove ν) μ.cells D := by
  classical
  unfold excitedDiagrams
  rw [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨subset_of_reflTransGen hμ h, h⟩⟩

theorem cells_mem_excitedDiagrams {ν μ : YoungDiagram} (hμ : μ ≤ ν) :
    μ.cells ∈ excitedDiagrams ν μ :=
  (mem_excitedDiagrams hμ).2 Relation.ReflTransGen.refl

theorem subset_of_mem_excitedDiagrams {ν μ : YoungDiagram} {D : Finset (ℕ × ℕ)}
    (h : D ∈ excitedDiagrams ν μ) : D ⊆ ν.cells := by
  classical
  unfold excitedDiagrams at h
  exact mem_powerset.1 (mem_filter.1 h).1

/-- Every excited diagram of `μ` has `|μ|` cells. -/
theorem card_of_mem_excitedDiagrams {ν μ : YoungDiagram} {D : Finset (ℕ × ℕ)}
    (h : D ∈ excitedDiagrams ν μ) : #D = μ.card := by
  classical
  unfold excitedDiagrams at h
  have h' := (mem_filter.1 h).2
  clear h
  induction h' with
  | refl => rfl
  | tail _ hm ih => rw [hm.card_eq, ih]

/-- Every hook of `ν` has length at most `ν_1 + ν'_1 - 1`. -/
theorem hookLength_le (ν : YoungDiagram) (c : ℕ × ℕ) :
    hookLength ν c ≤ ν.rowLen 0 + ν.colLen 0 - 1 := by
  have h1 := ν.rowLen_anti 0 c.1 (Nat.zero_le _)
  have h2 := ν.colLen_anti 0 c.2 (Nat.zero_le _)
  unfold hookLength
  omega

/-! #### Tracking the cells of `μ` along an excitation -/

/-- The cell `u` moved `d u` steps down the diagonal. -/
@[expose] def shiftDiag (d : ℕ × ℕ → ℕ) (u : ℕ × ℕ) : ℕ × ℕ :=
  (u.1 + d u, u.2 + d u)

/-- `E` is the image of `μ` under `shiftDiag d`, injectively, with `d` weakly increasing along the
rows and columns of `μ`. -/
structure IsExcitation (μ : YoungDiagram) (E : Finset (ℕ × ℕ)) (d : ℕ × ℕ → ℕ) : Prop where
  image_eq : μ.cells.image (shiftDiag d) = E
  injOn : Set.InjOn (shiftDiag d) μ.cells
  row_mono : ∀ i j, (i, j + 1) ∈ μ → d (i, j) ≤ d (i, j + 1)
  col_mono : ∀ i j, (i + 1, j) ∈ μ → d (i, j) ≤ d (i + 1, j)

theorem isExcitation_zero (μ : YoungDiagram) : IsExcitation μ μ.cells (fun _ => 0) where
  image_eq := by
    ext u
    simp [shiftDiag]
  injOn := fun u _ v _ h => by simpa [shiftDiag] using h
  row_mono := fun _ _ _ => le_rfl
  col_mono := fun _ _ _ => le_rfl

theorem IsExcitation.step {ν μ : YoungDiagram} {E E' : Finset (ℕ × ℕ)} {d : ℕ × ℕ → ℕ}
    (hE : IsExcitation μ E d) (hm : ExcitedMove ν E E') : ∃ d', IsExcitation μ E' d' := by
  obtain ⟨c, hc, h1, h2, h3, rfl⟩ := hm
  rw [mem_sdiff] at h1 h2 h3
  rw [← hE.image_eq] at hc
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hc
  have hEimg := hE.image_eq
  set d' := Function.update d u (d u + 1) with hd'
  have hφ : ∀ v, v ≠ u → shiftDiag d' v = shiftDiag d v := fun v hv => by
    simp only [shiftDiag, hd', Function.update_of_ne hv]
  have hφu : shiftDiag d' u = ((shiftDiag d u).1 + 1, (shiftDiag d u).2 + 1) := by
    simp only [shiftDiag, hd', Function.update_self]
    ext <;> simp only <;> ring
  have hnot : ∀ v ∈ μ.cells, shiftDiag d v ≠ ((shiftDiag d u).1 + 1, (shiftDiag d u).2 + 1) :=
    fun v hv h => h3.2 (hEimg ▸ mem_image.2 ⟨v, hv, h⟩)
  refine ⟨d', ⟨?_, ?_, ?_, ?_⟩⟩
  · -- the image
    rw [← insert_erase hu, image_insert, hφu, ← hEimg]
    congr 1
    ext w
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨v, ⟨hvu, hv⟩, rfl⟩
      exact ⟨fun h => hvu (hE.injOn hv hu ((hφ v hvu).symm.trans h)), v, hv, (hφ v hvu).symm⟩
    · rintro ⟨hw, v, hv, rfl⟩
      have hvu : v ≠ u := fun h => hw (h ▸ rfl)
      exact ⟨v, ⟨hvu, hv⟩, hφ v hvu⟩
  · -- injectivity
    intro v hv w hw h
    by_cases hvu : v = u
    · by_cases hwu : w = u
      · rw [hvu, hwu]
      · subst hvu
        rw [hφu, hφ w hwu] at h
        exact absurd h.symm (hnot w hw)
    · by_cases hwu : w = u
      · subst hwu
        rw [hφu, hφ v hvu] at h
        exact absurd h (hnot v hv)
      · rw [hφ v hvu, hφ w hwu] at h
        exact hE.injOn hv hw h
  · -- rows
    intro i j hij
    have hm := hE.row_mono i j hij
    have hij' : (i, j) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ j) hij
    by_cases h₁ : (i, j) = u
    · have h₂ : (i, j + 1) ≠ u := fun h => by rw [← h₁] at h; simp at h
      rw [hd', Function.update_of_ne h₂, h₁, Function.update_self]
      rcases Nat.lt_or_ge (d u) (d (i, j + 1)) with h | h
      · omega
      · exfalso
        subst h₁
        have heq : d (i, j + 1) = d (i, j) := le_antisymm (by omega) hm
        refine h2.2 (hEimg ▸ mem_image.2 ⟨(i, j + 1), hij, ?_⟩)
        simp only [shiftDiag, heq]
        exact Prod.ext (by simp only) (by simp only; ring)
    · rw [hd', Function.update_of_ne h₁]
      by_cases h₂ : (i, j + 1) = u
      · rw [h₂, Function.update_self]; rw [h₂] at hm; omega
      · rw [Function.update_of_ne h₂]; exact hm
  · -- columns
    intro i j hij
    have hm := hE.col_mono i j hij
    by_cases h₁ : (i, j) = u
    · have h₂ : (i + 1, j) ≠ u := fun h => by rw [← h₁] at h; simp at h
      rw [hd', Function.update_of_ne h₂, h₁, Function.update_self]
      rcases Nat.lt_or_ge (d u) (d (i + 1, j)) with h | h
      · omega
      · exfalso
        subst h₁
        have heq : d (i + 1, j) = d (i, j) := le_antisymm (by omega) hm
        refine h1.2 (hEimg ▸ mem_image.2 ⟨(i + 1, j), hij, ?_⟩)
        simp only [shiftDiag, heq]
        exact Prod.ext (by simp only; ring) (by simp only)
    · rw [hd', Function.update_of_ne h₁]
      by_cases h₂ : (i + 1, j) = u
      · rw [h₂, Function.update_self]; rw [h₂] at hm; omega
      · rw [Function.update_of_ne h₂]; exact hm

theorem exists_isExcitation {ν μ : YoungDiagram} {E : Finset (ℕ × ℕ)}
    (h : Relation.ReflTransGen (ExcitedMove ν) μ.cells E) : ∃ d, IsExcitation μ E d := by
  induction h with
  | refl => exact ⟨_, isExcitation_zero μ⟩
  | tail _ hm ih =>
    obtain ⟨d, hd⟩ := ih
    exact hd.step hm

theorem IsExcitation.row_mono' {μ : YoungDiagram} {E : Finset (ℕ × ℕ)} {d : ℕ × ℕ → ℕ}
    (hE : IsExcitation μ E d) (i j : ℕ) :
    ∀ n, (i, j + n) ∈ μ → d (i, j) ≤ d (i, j + n)
  | 0, _ => le_rfl
  | n + 1, h => (hE.row_mono' i j n (μ.up_left_mem le_rfl (by omega) h)).trans
      (hE.row_mono i (j + n) h)

theorem IsExcitation.col_mono' {μ : YoungDiagram} {E : Finset (ℕ × ℕ)} {d : ℕ × ℕ → ℕ}
    (hE : IsExcitation μ E d) (i j : ℕ) :
    ∀ n, (i + n, j) ∈ μ → d (i, j) ≤ d (i + n, j)
  | 0, _ => le_rfl
  | n + 1, h => (hE.col_mono' i j n (μ.up_left_mem (by omega) le_rfl h)).trans
      (hE.col_mono (i + n) j h)

end Excited

/-! ### Durfee rank and the stairs slicing -/

section Stairs

/-- The **Durfee rank** of `ν`: the number of its diagonal cells `(i, i)`. -/
@[expose] def durfeeRank (ν : YoungDiagram) : ℕ :=
  (ν.cells.filter fun c => c.1 = c.2).card

theorem lt_durfeeRank_of_mem {ν : YoungDiagram} {m : ℕ} (h : (m, m) ∈ ν) : m < durfeeRank ν := by
  have hsub : (range (m + 1)).image (fun t => (t, t)) ⊆ ν.cells.filter fun c => c.1 = c.2 := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hc
    rw [mem_range] at ht
    rw [mem_filter, YoungDiagram.mem_cells]
    exact ⟨ν.up_left_mem (by omega) (by omega) h, rfl⟩
  have := card_le_card hsub
  rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, card_range] at this
  exact this

theorem mem_of_lt_durfeeRank {ν : YoungDiagram} {m : ℕ} (h : m < durfeeRank ν) : (m, m) ∈ ν := by
  by_contra hm
  have hsub : (ν.cells.filter fun c => c.1 = c.2) ⊆ (range m).image (fun t => (t, t)) := by
    rintro ⟨c1, c2⟩ hc
    rw [mem_filter, YoungDiagram.mem_cells] at hc
    obtain ⟨hc', hc⟩ := hc
    simp only at hc
    subst hc
    refine mem_image.2 ⟨c1, mem_range.2 ?_, rfl⟩
    by_contra hc'
    exact hm (ν.up_left_mem (not_lt.1 hc') (not_lt.1 hc') ‹_›)
  have := card_le_card hsub
  rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, card_range] at this
  exact absurd h (not_lt.2 this)

theorem durfeeRank_sq_le (ν : YoungDiagram) : durfeeRank ν ^ 2 ≤ ν.card := by
  have hsub : range (durfeeRank ν) ×ˢ range (durfeeRank ν) ⊆ ν.cells := by
    intro c hc
    rw [mem_product, mem_range, mem_range] at hc
    rw [YoungDiagram.mem_cells]
    rcases le_total c.1 c.2 with h | h
    · exact ν.up_left_mem h le_rfl (mem_of_lt_durfeeRank hc.2)
    · exact ν.up_left_mem le_rfl h (mem_of_lt_durfeeRank hc.1)
  have := card_le_card hsub
  rwa [card_product, card_range, ← sq] at this

/-- The cells of the stairs slicing of a diagram: the `s`-th cell of the shifted row
`{(t, j) : j ≥ t}` (for `p = (t, true)`) or of the shifted column `{(i, t) : i > t}`
(for `p = (t, false)`). -/
@[expose] def pieceCell (p : ℕ × Bool) (s : ℕ) : ℕ × ℕ :=
  if p.2 then (p.1, p.1 + s) else (p.1 + 1 + s, p.1)

/-- The length `μ_t - t` of the shifted row `t`, or `μ'_t - t - 1` of the shifted column `t`. -/
@[expose] def pieceLen (μ : YoungDiagram) (p : ℕ × Bool) : ℕ :=
  if p.2 then μ.rowLen p.1 - p.1 else μ.colLen p.1 - p.1 - 1

theorem pieceCell_mem {μ : YoungDiagram} {p : ℕ × Bool} {s : ℕ} (hs : s < pieceLen μ p) :
    pieceCell p s ∈ μ := by
  obtain ⟨t, e⟩ := p
  cases e <;> simp only [pieceCell, pieceLen, Bool.false_eq_true, ↓reduceIte] at hs ⊢
  · exact μ.mem_iff_lt_colLen.2 (by omega)
  · exact μ.mem_iff_lt_rowLen.2 (by omega)

theorem pieceCell_injective (p : ℕ × Bool) : Function.Injective (pieceCell p) := by
  intro a b h
  obtain ⟨t, e⟩ := p
  cases e <;> simp only [pieceCell, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h <;> omega

theorem exists_pieceCell {μ : YoungDiagram} {u : ℕ × ℕ} (hu : u ∈ μ) :
    ∃ p : ℕ × Bool, p.1 < durfeeRank μ ∧ ∃ s < pieceLen μ p, pieceCell p s = u := by
  obtain ⟨i, j⟩ := u
  rcases le_or_gt i j with h | h
  · refine ⟨(i, true), lt_durfeeRank_of_mem (μ.up_left_mem le_rfl h hu), j - i, ?_, ?_⟩
    · have := μ.mem_iff_lt_rowLen.1 hu
      simp only [pieceLen, ↓reduceIte]; omega
    · simp only [pieceCell, ↓reduceIte, Prod.mk.injEq, true_and]; omega
  · refine ⟨(j, false), lt_durfeeRank_of_mem (μ.up_left_mem h.le le_rfl hu), i - j - 1, ?_, ?_⟩
    · have := μ.mem_iff_lt_colLen.1 hu
      simp only [pieceLen, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [pieceCell, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]; omega

/-- The stairs slicing partitions `μ`: `∑_p ℓ_p = |μ|`. -/
theorem sum_pieceLen (μ : YoungDiagram) :
    ∑ p : Fin (durfeeRank μ) × Bool, pieceLen μ (p.1, p.2) = μ.card := by
  set r := durfeeRank μ
  have hcells : μ.cells = (univ : Finset (Fin r × Bool)).biUnion
      (fun p => (range (pieceLen μ (p.1, p.2))).image (pieceCell (p.1, p.2))) := by
    ext u
    rw [mem_biUnion, YoungDiagram.mem_cells]
    constructor
    · intro hu
      obtain ⟨p, hp, s, hs, rfl⟩ := exists_pieceCell hu
      exact ⟨(⟨p.1, hp⟩, p.2), mem_univ _, mem_image.2 ⟨s, mem_range.2 hs, rfl⟩⟩
    · rintro ⟨p, -, hu⟩
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hu
      exact pieceCell_mem (mem_range.1 hs)
  rw [YoungDiagram.card, hcells, card_biUnion]
  · exact sum_congr rfl fun p _ => by
      rw [card_image_of_injective _ (pieceCell_injective _), card_range]
  · intro p _ q _ hpq
    rw [Function.onFun, disjoint_left]
    intro u hup huq
    obtain ⟨a, -, rfl⟩ := mem_image.1 hup
    obtain ⟨b, -, hb⟩ := mem_image.1 huq
    apply hpq
    obtain ⟨⟨t, ht⟩, e⟩ := p
    obtain ⟨⟨t', ht'⟩, e'⟩ := q
    unfold pieceCell at hb
    cases e <;> cases e' <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hb <;>
      first
      | (exfalso; omega)
      | (simp only [Prod.mk.injEq, Fin.mk.injEq, and_true]; omega)

/-- Two strictly increasing sequences of length `ℓ` with the same set of values agree. -/
theorem eq_of_image_range_eq {ℓ : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ a b, a < b → b < ℓ → f a < f b) (hg : ∀ a b, a < b → b < ℓ → g a < g b)
    (h : (range ℓ).image f = (range ℓ).image g) : ∀ s < ℓ, f s = g s := by
  -- `f s ≥ g s` for all `s`, by symmetry
  have key : ∀ {f g : ℕ → ℕ}, (∀ a b, a < b → b < ℓ → f a < f b) →
      (∀ a b, a < b → b < ℓ → g a < g b) → (range ℓ).image f = (range ℓ).image g →
      ∀ s < ℓ, g s ≤ f s := by
    intro f g hf hg h s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs
      obtain ⟨s₁, hs₁, he⟩ := mem_image.1 (h ▸ mem_image.2 ⟨s, mem_range.2 hs, rfl⟩ :
        f s ∈ (range ℓ).image g)
      rw [mem_range] at hs₁
      rcases lt_or_ge s₁ s with h₁ | h₁
      · -- `g s₁ ≤ f s₁ < f s = g s₁`
        have := ih s₁ h₁ hs₁
        have := hf s₁ s h₁ hs
        omega
      · rcases Nat.eq_or_lt_of_le h₁ with h₂ | h₂
        · rw [← he, h₂]
        · have := hg s s₁ h₂ hs₁
          omega
  intro s hs
  exact le_antisymm (key hg hf h.symm s hs) (key hf hg h s hs)

end Stairs

/-! ### Counting excited diagrams -/

section CountExcited

/-- The code of the excitation `d` on the piece `p`: the strictly increasing values
`d(u_s) + s` along the piece. -/
@[expose] def pieceCode (μ : YoungDiagram) (d : ℕ × ℕ → ℕ) (p : ℕ × Bool) : Finset ℕ :=
  (range (pieceLen μ p)).image fun s => d (pieceCell p s) + s

theorem IsExcitation.pieceCell_mono {μ : YoungDiagram} {E : Finset (ℕ × ℕ)} {d : ℕ × ℕ → ℕ}
    (hE : IsExcitation μ E d) (p : ℕ × Bool) {a b : ℕ} (hab : a ≤ b) (hb : b < pieceLen μ p) :
    d (pieceCell p a) ≤ d (pieceCell p b) := by
  have hmem := pieceCell_mem hb
  obtain ⟨t, e⟩ := p
  cases e <;> simp only [pieceCell, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  · have h := hE.col_mono' (t + 1 + a) t (b - a)
    rw [show t + 1 + a + (b - a) = t + 1 + b by omega] at h
    exact h hmem
  · have h := hE.row_mono' t (t + a) (b - a)
    rw [show t + a + (b - a) = t + b by omega] at h
    exact h hmem

theorem IsExcitation.add_lt_durfeeRank {ν μ : YoungDiagram} {E : Finset (ℕ × ℕ)}
    {d : ℕ × ℕ → ℕ} (hE : IsExcitation μ E d) (hEν : E ⊆ ν.cells) (p : ℕ × Bool) {s : ℕ}
    (hs : s < pieceLen μ p) : p.1 + d (pieceCell p s) < durfeeRank ν := by
  have h : shiftDiag d (pieceCell p s) ∈ ν :=
    (YoungDiagram.mem_cells _).1 (hEν (hE.image_eq ▸ mem_image.2 ⟨_, pieceCell_mem hs, rfl⟩))
  refine lt_durfeeRank_of_mem ?_
  obtain ⟨t, e⟩ := p
  cases e <;> simp only [shiftDiag, pieceCell, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    exact ν.up_left_mem (by omega) (by omega) h

theorem IsExcitation.pieceCode_mem {ν μ : YoungDiagram} {E : Finset (ℕ × ℕ)} {d : ℕ × ℕ → ℕ}
    (hE : IsExcitation μ E d) (hEν : E ⊆ ν.cells) {δ : ℕ} (hδ : durfeeRank ν ≤ δ)
    (p : ℕ × Bool) :
    pieceCode μ d p ∈ powersetCard (pieceLen μ p) (range (pieceLen μ p + δ - 1)) := by
  rw [mem_powersetCard]
  constructor
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    rw [mem_range] at hs ⊢
    have := hE.add_lt_durfeeRank hEν p hs
    omega
  · rw [pieceCode, card_image_of_injOn, card_range]
    intro a ha b hb hab
    rw [coe_range, Set.mem_Iio] at ha hb
    simp only at hab
    rcases lt_trichotomy a b with h | h | h
    · have := hE.pieceCell_mono p h.le hb; omega
    · exact h
    · have := hE.pieceCell_mono p h.le ha; omega

/-- A choice of the excitation behind an excited diagram. -/
noncomputable def excitationOf (μ : YoungDiagram) (E : Finset (ℕ × ℕ)) : ℕ × ℕ → ℕ :=
  Classical.epsilon (IsExcitation μ E)

theorem isExcitation_excitationOf {ν μ : YoungDiagram} (hμ : μ ≤ ν) {E : Finset (ℕ × ℕ)}
    (hE : E ∈ excitedDiagrams ν μ) : IsExcitation μ E (excitationOf μ E) :=
  Classical.epsilon_spec (exists_isExcitation ((mem_excitedDiagrams hμ).1 hE))

/-- **Stairs-slicing count**: the excited diagrams of `μ` inside `ν` number at most
`∏_p binom(ℓ_p + δ - 1, ℓ_p)` over the `2 r` shifted rows and columns of `μ`. -/
theorem card_excitedDiagrams_le_prod {ν μ : YoungDiagram} (hμ : μ ≤ ν) {δ : ℕ}
    (hδ : durfeeRank ν ≤ δ) :
    #(excitedDiagrams ν μ) ≤ ∏ p : Fin (durfeeRank μ) × Bool,
      (pieceLen μ (p.1, p.2) + δ - 1).choose (pieceLen μ (p.1, p.2)) := by
  set r := durfeeRank μ
  let code : Finset (ℕ × ℕ) → Fin r × Bool → Finset ℕ :=
    fun E p => pieceCode μ (excitationOf μ E) (p.1, p.2)
  let T := Fintype.piFinset fun p : Fin r × Bool =>
    powersetCard (pieceLen μ (p.1, p.2)) (range (pieceLen μ (p.1, p.2) + δ - 1))
  have hmaps : ∀ E ∈ excitedDiagrams ν μ, code E ∈ T := fun E hE =>
    Fintype.mem_piFinset.2 fun p => (isExcitation_excitationOf hμ hE).pieceCode_mem
      (subset_of_mem_excitedDiagrams hE) hδ (p.1, p.2)
  have hinj : Set.InjOn code (excitedDiagrams ν μ) := by
    intro E₁ h₁ E₂ h₂ h
    have e₁ := isExcitation_excitationOf hμ h₁
    have e₂ := isExcitation_excitationOf hμ h₂
    have hd : ∀ u ∈ μ.cells, excitationOf μ E₁ u = excitationOf μ E₂ u := by
      intro u hu
      obtain ⟨p, hp, s, hs, rfl⟩ := exists_pieceCell ((YoungDiagram.mem_cells _).1 hu)
      have hc := congrFun h (⟨p.1, hp⟩, p.2)
      have := eq_of_image_range_eq (f := fun s => excitationOf μ E₁ (pieceCell p s) + s)
        (g := fun s => excitationOf μ E₂ (pieceCell p s) + s)
        (fun a b hab hb => by
          have := e₁.pieceCell_mono p hab.le hb; omega)
        (fun a b hab hb => by
          have := e₂.pieceCell_mono p hab.le hb; omega) hc s hs
      omega
    rw [← e₁.image_eq, ← e₂.image_eq]
    exact image_congr fun u hu => by simp only [shiftDiag, hd u hu]
  have := card_le_card_of_injOn code hmaps hinj
  rw [Fintype.card_piFinset] at this
  simpa only [card_powersetCard, card_range] using this

end CountExcited

/-! ### The stairs-slicing bound -/

section StairsBound

/-- `∏_i y_i^{ℓ_i} / ℓ_i! ≤ (∑_i y_i)^{∑ ℓ_i} / (∑ ℓ_i)!`, one term of the multinomial theorem. -/
theorem prod_pow_div_factorial_le {ι : Type*} [Fintype ι] (y : ι → ℝ)
    (hy : ∀ i, 0 ≤ y i) (ℓ : ι → ℕ) :
    ∏ i, y i ^ ℓ i / ((ℓ i).factorial : ℝ) ≤
      (∑ i, y i) ^ (∑ i, ℓ i) / ((∑ i, ℓ i).factorial : ℝ) := by
  classical
  have hm := congrArg (Nat.cast : ℕ → ℝ) (Nat.multinomial_spec univ ℓ)
  push_cast at hm
  have hterm : (Nat.multinomial univ ℓ : ℝ) * ∏ i, y i ^ ℓ i ≤ (∑ i, y i) ^ (∑ i, ℓ i) := by
    rw [sum_pow_eq_sum_piAntidiag]
    exact single_le_sum (f := fun k => (Nat.multinomial univ k : ℝ) * ∏ i, y i ^ k i)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => pow_nonneg (hy i) _))
      (mem_piAntidiag.2 ⟨rfl, fun i _ => mem_univ i⟩)
  have hF : (0 : ℝ) < ∏ i, ((ℓ i).factorial : ℝ) :=
    prod_pos fun _ _ => Nat.cast_pos.2 (Nat.factorial_pos _)
  rw [prod_div_distrib, div_le_div_iff₀ hF (Nat.cast_pos.2 (Nat.factorial_pos _)), ← hm]
  nlinarith [mul_le_mul_of_nonneg_right hterm hF.le]

/-- **Stairs-slicing bound**: if `μ ≤ ν`, `|μ| = k ≥ 1` and the
Durfee rank of `ν` is at most `δ`, then `ν` contains at most `(e (1 + 2 δ / √k))^k` excited
diagrams of `μ`. -/
theorem card_excitedDiagrams_le {ν μ : YoungDiagram} (hμ : μ ≤ ν) {δ : ℕ}
    (hδ : durfeeRank ν ≤ δ) (hk : 1 ≤ μ.card) :
    (#(excitedDiagrams ν μ) : ℝ) ≤
      (Real.exp 1 * (1 + 2 * (δ : ℝ) / Real.sqrt (μ.card : ℝ))) ^ μ.card := by
  set k := μ.card with hkdef
  set r := durfeeRank μ with hr
  set ℓ : Fin r × Bool → ℕ := fun p => pieceLen μ (p.1, p.2) with hℓ
  have hsum : ∑ p, ℓ p = k := sum_pieceLen μ
  have h1 : (#(excitedDiagrams ν μ) : ℝ) ≤ ∏ p, (((ℓ p + δ - 1).choose (ℓ p) : ℕ) : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast card_excitedDiagrams_le_prod hμ hδ
  have h2 : ∏ p, (((ℓ p + δ - 1).choose (ℓ p) : ℕ) : ℝ) ≤
      ∏ p, ((ℓ p : ℝ) + δ) ^ ℓ p / ((ℓ p).factorial : ℝ) := by
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p _ => ?_
    refine (Nat.choose_le_pow_div (ℓ p) (ℓ p + δ - 1)).trans ?_
    gcongr
    have : ((ℓ p + δ - 1 : ℕ) : ℝ) ≤ ((ℓ p + δ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    simpa using this
  have h3 := prod_pow_div_factorial_le (fun p => (ℓ p : ℝ) + δ)
    (fun p => by positivity) ℓ
  rw [hsum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, ← Nat.cast_sum, hsum] at h3
  -- `(k + 2 r δ)^k / k! ≤ (e (1 + 2 δ / √k))^k`
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
  have hsqpos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hr' : (r : ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hk0.le]
    exact_mod_cast durfeeRank_sq_le μ
  have h4 : (k : ℝ) + (r * 2 : ℕ) * δ ≤ k * (1 + 2 * δ / Real.sqrt k) := by
    have e : (k : ℝ) * (1 + 2 * δ / Real.sqrt k) = k + 2 * δ * ((k : ℝ) / Real.sqrt k) := by
      ring
    rw [e, Real.div_sqrt]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hr' (by positivity : (0 : ℝ) ≤ 2 * δ)]
  have h5 : ((k : ℝ) + (r * 2 : ℕ) * δ) ^ k / (k.factorial : ℝ) ≤
      (k * (1 + 2 * δ / Real.sqrt k)) ^ k / (k.factorial : ℝ) := by
    gcongr
  have h6 : ((k : ℝ) * (1 + 2 * δ / Real.sqrt k)) ^ k / (k.factorial : ℝ) ≤
      (Real.exp 1 * (1 + 2 * δ / Real.sqrt k)) ^ k := by
    rw [mul_pow, mul_pow, mul_div_right_comm, ← Real.exp_natCast_mul, mul_one]
    gcongr
    exact Real.pow_div_factorial_le_exp _ hk0.le k
  exact h1.trans (h2.trans (h3.trans (h5.trans h6)))

/-- Every excited diagram contributes at most `(W + H - 1)^k` to the Naruse sum, so the Naruse sum
is at most `((W + H - 1) e (1 + 2 δ / √k))^k`. -/
theorem sum_excitedDiagrams_prod_hookLength_le {ν μ : YoungDiagram} (hμ : μ ≤ ν) {W H δ : ℕ}
    (hW : ν.rowLen 0 ≤ W) (hH : ν.colLen 0 ≤ H) (hδ : durfeeRank ν ≤ δ) (hk : 1 ≤ μ.card) :
    ∑ E ∈ excitedDiagrams ν μ, ∏ u ∈ E, (hookLength ν u : ℝ) ≤
      (((W + H - 1 : ℕ) : ℝ) * (Real.exp 1 * (1 + 2 * (δ : ℝ) / Real.sqrt (μ.card : ℝ)))) ^
        μ.card := by
  have hE : ∀ E ∈ excitedDiagrams ν μ, ∏ u ∈ E, (hookLength ν u : ℝ) ≤
      ((W + H - 1 : ℕ) : ℝ) ^ μ.card := fun E hE => by
    rw [← card_of_mem_excitedDiagrams hE, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun u _ => ?_
    have := hookLength_le ν u
    exact_mod_cast (by omega : hookLength ν u ≤ W + H - 1)
  refine (sum_le_sum hE).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (card_excitedDiagrams_le hμ hδ hk) (by positivity)

end StairsBound

/-! ### Naruse's formula and the skew-dimension bound -/

section NaruseBound

/-- **Naruse's skew hook length formula** for `μ ≤ ν` ([MPP 2018, Theorem 1.2]), as a
proposition:
`f^{ν/μ} / f^ν = (N^{\underline k})⁻¹ ∑_{E ∈ 𝓔(ν, μ)} ∏_{u ∈ E} h_ν(u)` with `N = |ν|`, `k = |μ|`.
This file proves it for `μ = ⊥` and `μ = ν` only. -/
def NaruseFormula (ν μ : YoungDiagram) : Prop :=
  (skewSYTCount ν μ : ℝ) / (sytCount ν : ℝ) =
    ((ν.card.descFactorial μ.card : ℝ))⁻¹ *
      ∑ E ∈ excitedDiagrams ν μ, ∏ u ∈ E, (hookLength ν u : ℝ)

theorem reflTransGen_eq_of_no_move {ν : YoungDiagram} {D : Finset (ℕ × ℕ)}
    (h : ∀ D', ¬ExcitedMove ν D D') {E : Finset (ℕ × ℕ)}
    (hE : Relation.ReflTransGen (ExcitedMove ν) D E) : E = D := by
  induction hE with
  | refl => rfl
  | tail _ hm ih => subst ih; exact absurd hm (h _)

theorem excitedDiagrams_bot (ν : YoungDiagram) : excitedDiagrams ν ⊥ = {∅} := by
  ext E
  rw [mem_excitedDiagrams bot_le, mem_singleton, YoungDiagram.cells_bot]
  refine ⟨reflTransGen_eq_of_no_move fun D' ⟨c, hc, _⟩ => notMem_empty c hc, ?_⟩
  rintro rfl
  exact Relation.ReflTransGen.refl

theorem excitedDiagrams_self (ν : YoungDiagram) : excitedDiagrams ν ν = {ν.cells} := by
  ext E
  rw [mem_excitedDiagrams le_rfl, mem_singleton]
  refine ⟨reflTransGen_eq_of_no_move fun D' ⟨c, _, _, _, h3, _⟩ =>
    (mem_sdiff.1 h3).2 (mem_sdiff.1 h3).1, ?_⟩
  rintro rfl
  exact Relation.ReflTransGen.refl

theorem naruseFormula_bot (ν : YoungDiagram) : NaruseFormula ν ⊥ := by
  have hpos : (sytCount ν : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (sytCount_pos ν).ne'
  have h0 : (⊥ : YoungDiagram).card = 0 := by
    rw [YoungDiagram.card, YoungDiagram.cells_bot, card_empty]
  rw [NaruseFormula, excitedDiagrams_bot, sum_singleton, prod_empty, ← sytCount, div_self hpos,
    h0, Nat.descFactorial_zero, Nat.cast_one, inv_one, mul_one]

theorem naruseFormula_self (ν : YoungDiagram) : NaruseFormula ν ν := by
  have h := sytCount_mul_prod_hookLength ν
  have hpos : (sytCount ν : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (sytCount_pos ν).ne'
  have hF : (ν.card.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  rw [NaruseFormula, excitedDiagrams_self, sum_singleton, skewSYTCount_self,
    Nat.descFactorial_self, Nat.cast_one]
  rw [← Nat.cast_prod, ← h]
  push_cast
  field_simp
  exact (div_self (prod_hookLength_pos ν).ne').symm

/-- **Stairs-slicing skew-dimension bound**, from the upper
bound in Naruse's formula: if `ν_1 ≤ W`, `ν'_1 ≤ H`, the Durfee rank of `ν` is at most `δ`, and
`μ ≤ ν` with `1 ≤ k = |μ| ≤ N = |ν|`, then
`f^{ν/μ} / f^ν ≤ (N^k / N^{\underline k}) ((e (W + H - 1) / N) (1 + 2 δ / √k))^k`. -/
theorem skewSYTCount_div_le_of_naruse_le {ν μ : YoungDiagram} {W H δ : ℕ}
    (hN : 1 ≤ ν.card) (hW : ν.rowLen 0 ≤ W) (hH : ν.colLen 0 ≤ H) (hδ : durfeeRank ν ≤ δ)
    (hμ : μ ≤ ν) (hk : 1 ≤ μ.card) (hkN : μ.card ≤ ν.card)
    (hNaruse : (skewSYTCount ν μ : ℝ) / (sytCount ν : ℝ) ≤
      ((ν.card.descFactorial μ.card : ℝ))⁻¹ *
        ∑ E ∈ excitedDiagrams ν μ, ∏ u ∈ E, (hookLength ν u : ℝ)) :
    (skewSYTCount ν μ : ℝ) / (sytCount ν : ℝ) ≤
      ((ν.card : ℝ) ^ μ.card / (ν.card.descFactorial μ.card : ℝ)) *
        (((Real.exp 1 * ((W + H - 1 : ℕ) : ℝ) / (ν.card : ℝ)) *
          (1 + 2 * (δ : ℝ) / Real.sqrt (μ.card : ℝ))) ^ μ.card) := by
  have hD : (0 : ℝ) < ν.card.descFactorial μ.card :=
    Nat.cast_pos.2 (Nat.descFactorial_pos.2 hkN)
  have hN0 : (0 : ℝ) < ν.card := Nat.cast_pos.2 hN
  refine hNaruse.trans ?_
  have hS := sum_excitedDiagrams_prod_hookLength_le hμ hW hH hδ hk
  have heq : ((ν.card : ℝ) ^ μ.card / (ν.card.descFactorial μ.card : ℝ)) *
      (((Real.exp 1 * ((W + H - 1 : ℕ) : ℝ) / (ν.card : ℝ)) *
        (1 + 2 * (δ : ℝ) / Real.sqrt (μ.card : ℝ))) ^ μ.card) =
      ((ν.card.descFactorial μ.card : ℝ))⁻¹ *
        (((W + H - 1 : ℕ) : ℝ) * (Real.exp 1 * (1 + 2 * (δ : ℝ) / Real.sqrt (μ.card : ℝ)))) ^
          μ.card := by
    rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow]
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left hS (inv_nonneg.2 hD.le)

/-- Skew-dimension bound from Naruse's formula `NaruseFormula ν μ`. -/
theorem skewSYTCount_div_le_of_naruseFormula {ν μ : YoungDiagram} {W H δ : ℕ}
    (hN : 1 ≤ ν.card) (hW : ν.rowLen 0 ≤ W) (hH : ν.colLen 0 ≤ H) (hδ : durfeeRank ν ≤ δ)
    (hμ : μ ≤ ν) (hk : 1 ≤ μ.card) (hkN : μ.card ≤ ν.card) (hNaruse : NaruseFormula ν μ) :
    (skewSYTCount ν μ : ℝ) / (sytCount ν : ℝ) ≤
      ((ν.card : ℝ) ^ μ.card / (ν.card.descFactorial μ.card : ℝ)) *
        (((Real.exp 1 * ((W + H - 1 : ℕ) : ℝ) / (ν.card : ℝ)) *
          (1 + 2 * (δ : ℝ) / Real.sqrt (μ.card : ℝ))) ^ μ.card) :=
  skewSYTCount_div_le_of_naruse_le hN hW hH hδ hμ hk hkN hNaruse.le

end NaruseBound

end Lieb
