/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.LineWinding
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval

/-! A transversal with a column cut varying by row detects the side of a simple lattice line
(pl:1504–1506). -/

public section

namespace FPPCurvature

open AhlbergHoffman.Planar
open scoped BigOperators

/-- The right side of the transversal, extended by constant column cuts beyond its end rows. -/
@[expose] def sideCutRight (a : ℤ → ℤ) (b c : ℤ) (p : ℤ × ℤ) : ℤ :=
  colRight (a (max (b + 1) (min c p.2)), 0) p

/-- The signed crossing of the part of the cut between face rows `b` and `c`. -/
@[expose] def sideCutCrossing (a : ℤ → ℤ) (b c : ℤ) (p q : ℤ × ℤ) : ℤ :=
  if b < p.2 ∧ p.2 ≤ c ∧ b < q.2 ∧ q.2 ≤ c then
    colRight (a q.2, 0) q - colRight (a p.2, 0) p
  else 0

private def sideCutCorrection (a : ℤ → ℤ) (b c : ℤ) (p : ℤ × ℤ) : ℤ :=
  colRight (a (b + 1), 0) p - sideCutRight a b c p

private theorem side_cut_correction_of_le {a : ℤ → ℤ} {b c : ℤ} {p : ℤ × ℤ}
    (hp : p.2 ≤ b + 1) : sideCutCorrection a b c p = 0 := by
  rw [sideCutCorrection, sideCutRight, max_eq_left ((min_le_right _ _).trans hp), sub_self]

private theorem side_cut_correction_of_ge {a : ℤ → ℤ} {b c : ℤ} {p : ℤ × ℤ}
    (hbc : b < c) (hp : c ≤ p.2) :
    sideCutCorrection a b c p = colRight (a (b + 1), 0) p - colRight (a c, 0) p := by
  rw [sideCutCorrection, sideCutRight, min_eq_left hp, max_eq_right (by omega)]

private theorem side_cut_crossing_diff (a : ℤ → ℤ) {b c : ℤ} (hbc : b < c)
    {p q : ℤ × ℤ} (hpq : squareLattice.Adj p q) :
    crossing p q (a c, c) - crossing p q (a (b + 1), b) =
      sideCutCrossing a b c p q + (sideCutCorrection a b c q - sideCutCorrection a b c p) := by
  have hcut (v : ℤ × ℤ) (hv : b < v.2) (hv' : v.2 ≤ c) :
      sideCutRight a b c v = colRight (a v.2, 0) v := by
    rw [sideCutRight, min_eq_right hv', max_eq_right (by omega)]
  by_cases hy : p.2 = q.2
  · rcases le_or_gt p.2 b with hb | hb
    · rw [crossing_eq_zero_of_snd_le (hb.trans hbc.le), crossing_eq_zero_of_snd_le hb,
        side_cut_correction_of_le (by omega), side_cut_correction_of_le (by omega)]
      simp only [sideCutCrossing, not_lt.mpr hb, false_and, ite_false, sub_self, add_zero]
    · rcases le_or_gt p.2 c with hc | hc
      · have hbq : b < q.2 := by omega
        have hcq : q.2 ≤ c := by omega
        rw [crossing_eq_zero_of_snd_le hc, crossing_eq_colRight_sub hpq hb]
        simp only [sideCutCrossing, hb, hc, hbq, hcq, true_and, ite_true, sideCutCorrection]
        rw [hcut p hb hc, hcut q hbq hcq]
        simp only [colRight]
        omega
      · rw [crossing_eq_colRight_sub hpq hc, crossing_eq_colRight_sub hpq hb,
          side_cut_correction_of_ge hbc hc.le, side_cut_correction_of_ge hbc (by omega)]
        simp only [sideCutCrossing, not_le.mpr hc, false_and, and_false, ite_false, zero_add]
        simp only [colRight]
        omega
  · have hs : p.1 = q.1 ∧ -1 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 1 := by
      rw [squareLattice_adj_iff] at hpq
      rcases hpq with h | h | h | h
      · omega
      · obtain ⟨hx, h⟩ := h
        exact ⟨hx.symm, by omega, by omega⟩
      · omega
      · obtain ⟨hx, h⟩ := h
        exact ⟨hx.symm, by omega, by omega⟩
    obtain ⟨hsub₁, hsub₂⟩ := hs.2
    rw [crossing_eq_zero_of_fst_eq hs.1, crossing_eq_zero_of_fst_eq hs.1, sub_self]
    have he (k : ℤ) : colRight (k, 0) p = colRight (k, 0) q := by
      simp only [colRight, hs.1]
    by_cases hw : b < p.2 ∧ p.2 ≤ c ∧ b < q.2 ∧ q.2 ≤ c
    · rw [sideCutCrossing, ite_eq_left hw]
      simp only [sideCutCorrection, he, hcut p hw.1 hw.2.1, hcut q hw.2.2.1 hw.2.2.2]
      omega
    · rw [sideCutCrossing, ite_eq_right hw, zero_add]
      rcases le_or_gt p.2 b with hp | hp
      · rw [side_cut_correction_of_le (by omega), side_cut_correction_of_le (by omega), sub_self]
      rcases le_or_gt q.2 b with hq | hq
      · rw [side_cut_correction_of_le (by omega), side_cut_correction_of_le (by omega), sub_self]
      have hpc : c ≤ p.2 := by omega
      have hqc : c ≤ q.2 := by omega
      rw [side_cut_correction_of_ge hbc hpc, side_cut_correction_of_ge hbc hqc, he, he, sub_self]

/-- If the finite cut captures precisely the cut transitions of a subarc, its winding jump
is the change in the right-side indicator along that subarc. -/
theorem side_isLeftOf_of_cut_crossing {ℓ : ℤ → ℤ × ℤ}
    (hℓ : IsLine squareLattice ℓ) (hfin : ColumnFinite ℓ)
    (hrow : ∀ a : ℤ, {k : ℤ | (ℓ k).2 = a}.Finite)
    {i j b c : ℤ} {a : ℤ → ℤ} (hij : i ≤ j) (hbc : b < c)
    (hi : colRight (a (ℓ i).2, 0) (ℓ i) = 0) (hj : colRight (a (ℓ j).2, 0) (ℓ j) = 1)
    (hends : (a (b + 1), b) ∉ Set.range ℓ ∧ (a c, c) ∉ Set.range ℓ)
    (hwindow : ∀ k : ℤ,
      sideCutCrossing a b c (ℓ k) (ℓ (k + 1)) =
        if i ≤ k ∧ k < j then colRight (a (ℓ (k + 1)).2, 0) (ℓ (k + 1)) - colRight (a (ℓ k).2, 0) (ℓ
        k)
        else 0) :
    IsLeftOf ℓ (a c, c) := by
  let F (k : ℤ) := colRight (a (ℓ k).2, 0) (ℓ k)
  let G (k : ℤ) := sideCutCorrection a b c (ℓ k)
  let J (k : ℤ) := sideCutCrossing a b c (ℓ k) (ℓ (k + 1))
  have hG : (Function.support G).Finite := by
    let V := (Finset.Icc (b + 1) c : Finset ℤ)
    have hv : {k : ℤ | (ℓ k).2 ∈ V}.Finite :=
      V.finite_toSet.preimage' (f := fun k : ℤ => (ℓ k).2) fun d _ => hrow d
    have hc : {k : ℤ | (ℓ k).1 ∈ Finset.Icc (min (a (b + 1)) (a c)) (max (a (b + 1)) (a c))}.Finite
    :=
      (Finset.Icc (min (a (b + 1)) (a c)) (max (a (b + 1)) (a c))).finite_toSet.preimage'
        (f := fun k : ℤ => (ℓ k).1) fun d _ => hfin d
    apply (hv.union hc).subset
    intro k hk
    by_contra hb
    have hv' : (ℓ k).2 ∉ V := fun h => hb (Or.inl h)
    have hc' : (ℓ k).1 ∉ Finset.Icc (min (a (b + 1)) (a c)) (max (a (b + 1)) (a c)) :=
      fun h => hb (Or.inr h)
    simp only [V, Finset.mem_Icc, not_and_or, not_le] at hv' hc'
    apply hk
    rcases hv' with hv' | hv'
    · exact side_cut_correction_of_le (by omega)
    · dsimp only [G]
      rw [side_cut_correction_of_ge hbc hv'.le, colRight, colRight]
      rcases hc' with hc' | hc'
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), sub_self]
  have hGs : (Function.support (fun k : ℤ => G (k + 1))).Finite := by
    exact hG.preimage_embedding (Equiv.addRight (1 : ℤ)).toEmbedding
  have hJ : Function.support J ⊆ ↑((Finset.range (j - i).toNat).image
      (fun k : ℕ => i + (k : ℤ))) := by
    intro k hk
    have hm : i ≤ k ∧ k < j := by
      by_contra hm
      exact hk (by
        change sideCutCrossing a b c (ℓ k) (ℓ (k + 1)) = 0
        rw [hwindow, ite_eq_right hm])
    exact Finset.mem_image.mpr ⟨(k - i).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have hsumJ : (∑ᶠ k, J k) = F j - F i := by
    rw [finsum_eq_sum_of_support_subset J hJ, Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hterm (k : ℕ) (hk : k ∈ Finset.range (j - i).toNat) :
        J (i + (k : ℤ)) = F (i + (↑(k + 1) : ℤ)) - F (i + (k : ℤ)) := by
      have hk' := Finset.mem_range.mp hk
      dsimp only [J]
      rw [hwindow, ite_eq_left (by omega)]
      push_cast
      rw [add_assoc]
    rw [Finset.sum_congr rfl hterm]
    let f (k : ℕ) := F (i + (k : ℤ))
    change (∑ k ∈ Finset.range (j - i).toNat, (f (k + 1) - f k)) = _
    rw [Finset.sum_range_sub]
    have he : i + (↑(j - i).toNat : ℤ) = j := by omega
    simp only [f, he, Nat.cast_zero, add_zero]
  have hfiniteCross (d : ℤ × ℤ) : (Function.support
      (fun k : ℤ => crossing (ℓ k) (ℓ (k + 1)) d)).Finite :=
    ((hfin d.1).union (hfin (d.1 + 1))).subset fun k hk => crossing_ne_zero_fst hk
  have hwinding : lineWinding ℓ (a c, c) - lineWinding ℓ (a (b + 1), b) = 1 := by
    unfold lineWinding
    rw [← finsum_sub_distrib (hfiniteCross _) (hfiniteCross _)]
    have he (k : ℤ) := side_cut_crossing_diff a hbc (hℓ.adj k)
    simp_rw [he]
    change (∑ᶠ k, (J k + (G (k + 1) - G k))) = _
    have hdiff : (Function.support (fun k : ℤ => G (k + 1) - G k)).Finite :=
      (hGs.union hG).subset (fun k hk => by
        by_contra hn
        have h₁ : G (k + 1) = 0 := by
          by_contra he
          exact hn (Or.inl he)
        have h₂ : G k = 0 := by
          by_contra he
          exact hn (Or.inr he)
        exact hk (by change G (k + 1) - G k = 0; rw [h₁, h₂, sub_zero]))
    rw [finsum_add_distrib ((Finset.finite_toSet _).subset hJ) hdiff,
      finsum_sub_distrib hGs hG, hsumJ]
    have hh : (∑ᶠ k : ℤ, G (k + 1)) = ∑ᶠ k : ℤ, G k :=
      finsum_comp_equiv (Equiv.addRight (1 : ℤ))
    rw [hh]
    change colRight (a (ℓ j).2, 0) (ℓ j) - colRight (a (ℓ i).2, 0) (ℓ i) + _ = _
    rw [hi, hj, sub_self, sub_zero, add_zero]
  rcases isLeftOf_or_isRightOf hℓ hends.2 with hl | hr
  · exact hl
  · have hu := IsRightOf.lineWinding_eq hℓ hfin hr
    rcases isLeftOf_or_isRightOf hℓ hends.1 with hlow | hlow
    · have hlow' := IsLeftOf.lineWinding_eq hℓ hfin hlow
      omega
    · have hlow' := IsRightOf.lineWinding_eq hℓ hfin hlow
      omega

end FPPCurvature
