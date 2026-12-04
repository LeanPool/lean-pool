/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.ThmA5b

/-!
# Theorem B, upper bound in the trace-zero case: n(α) ≤ d, hence μ(e^α) ≤ d².
-/

@[expose] public section

open Polynomial Module NumberField

namespace ExpAlpha

/-- if the coefficient of `x^(d-1)` vanishes, the roots sum to zero -/
theorem sum_rootsK (p : ℚ[X]) (hm : p.Monic) (h0 : p.nextCoeff = 0) : (rootsK p).sum = 0 := by
  classical
  have hq : (p.map (algebraMap ℚ p.SplittingField)).Monic := hm.map _
  have hcard : Multiset.card (p.map (algebraMap ℚ p.SplittingField)).roots
      = (p.map (algebraMap ℚ p.SplittingField)).natDegree :=
    splits_iff_card_roots.mp (SplittingField.splits p)
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq hcard
  have h1 := Polynomial.multiset_prod_X_sub_C_nextCoeff
    (p.map (algebraMap ℚ p.SplittingField)).roots
  rw [hprod, Polynomial.nextCoeff_map (algebraMap ℚ p.SplittingField).injective, h0,
    map_zero] at h1
  unfold rootsK
  rw [aroots_def]
  exact neg_eq_zero.mp h1.symm

/-- a degenerate layer: if there is one `k`-subset and its sum is `0`, then `Mk p k = {0}` -/
theorem Mk_eq_singleton (p : ℚ[X]) (k : ℕ) (hk : (p.natDegree).choose k = 1)
    (h : ∀ t : Multiset p.SplittingField, t ≤ rootsK p → Multiset.card t = k → t.sum = 0) :
    Mk p k = {0} := by
  classical
  have hc : Multiset.card (Mk p k) = 1 := by rw [card_Mk, card_rootsK, hk]
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc
  have hmem : a ∈ Mk p k := by
    rw [ha]
    exact Multiset.mem_singleton_self a
  unfold Mk at hmem
  obtain ⟨t, ht, hta⟩ := Multiset.mem_map.mp hmem
  obtain ⟨h1, h2⟩ := Multiset.mem_powersetCard.mp ht
  rw [ha, ← hta, h t h1 h2]

theorem Mk_zero (p : ℚ[X]) : Mk p 0 = {0} := by
  classical
  apply Mk_eq_singleton p 0 (Nat.choose_zero_right _)
  intro t _ h2
  rw [Multiset.card_eq_zero.mp h2, Multiset.sum_zero]

theorem Mk_top (p : ℚ[X]) (hm : p.Monic) (h0 : p.nextCoeff = 0) : Mk p p.natDegree = {0} := by
  classical
  apply Mk_eq_singleton p p.natDegree (Nat.choose_self _)
  intro t h1 h2
  have e : t = rootsK p := Multiset.eq_of_le_of_card_le h1 (by rw [h2, card_rootsK])
  rw [e, sum_rootsK p hm h0]

/-- trace zero: `E_d = E_0` on the level of coefficient vectors -/
theorem cvec_top (p : ℚ[X]) (hm : p.Monic) (h0 : p.nextCoeff = 0) :
    cvec p p.natDegree = cvec p 0 := by
  classical
  unfold cvec
  rw [Mk_top p hm h0, Mk_zero p]

theorem finrank_cvec_le (p : ℚ[X]) (hm : p.Monic) (hd : 1 ≤ p.natDegree) (h0 : p.nextCoeff = 0) :
    finrank ℚ (Submodule.span ℚ (Set.range (fun k : Fin (p.natDegree + 1) => cvec p k)))
      ≤ p.natDegree := by
  classical
  have e := cvec_top p hm h0
  have hsub : Set.range (fun k : Fin (p.natDegree + 1) => cvec p k)
      ⊆ Set.range (fun k : Fin p.natDegree => cvec p k) := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : (k : ℕ) < p.natDegree
    · exact ⟨⟨k, hk⟩, rfl⟩
    · have hkd : (k : ℕ) = p.natDegree := by
        have := k.isLt
        omega
      refine ⟨⟨0, hd⟩, ?_⟩
      change cvec p 0 = cvec p (k : ℕ)
      rw [hkd, e]
  have h1 : finrank ℚ (Submodule.span ℚ (Set.range (fun k : Fin (p.natDegree + 1) => cvec p k)))
      ≤ finrank ℚ (Submodule.span ℚ (Set.range (fun k : Fin p.natDegree => cvec p k))) :=
    Submodule.finrank_mono (Submodule.span_mono hsub)
  have h2 := finrank_range_le_card (R := ℚ) (fun k : Fin p.natDegree => cvec p k)
  rw [Fintype.card_fin] at h2
  exact le_trans h1 h2

/-- **Theorem B, upper bound.**  If the trace of `α` is zero then `n(α) ≤ d`. -/
theorem nA_le_of_trace_zero (α : ℝ) (hα : IsIntegral ℚ α) (h0 : (minpoly ℚ α).nextCoeff = 0) :
    nA α ≤ (minpoly ℚ α).natDegree :=
  finrank_cvec_le (minpoly ℚ α) (minpoly.monic hα) (minpoly.natDegree_pos hα) h0

/-- Theorem A with any upper bound `m ≥ n(α)` in the exponent -/
theorem theoremA_of_le (α : ℝ) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (m : ℕ) (hm : nA α ≤ m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      c / (q : ℝ) ^ (((((minpoly ℚ α).natDegree * m : ℕ)) : ℝ) + ε)
        ≤ |Real.exp α - (p : ℝ) / (q : ℝ)| := by
  classical
  obtain ⟨c, hc, h⟩ := theoremA α hα hα0 ε hε
  refine ⟨c, hc, ?_⟩
  intro p q hq
  have hQ1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : (minpoly ℚ α).natDegree * nA α ≤ (minpoly ℚ α).natDegree * m :=
    Nat.mul_le_mul_left _ hm
  have h2 : ((((minpoly ℚ α).natDegree * nA α : ℕ)) : ℝ)
      ≤ ((((minpoly ℚ α).natDegree * m : ℕ)) : ℝ) := by exact_mod_cast h1
  have hle : ((((minpoly ℚ α).natDegree * nA α : ℕ)) : ℝ) + ε
      ≤ ((((minpoly ℚ α).natDegree * m : ℕ)) : ℝ) + ε := by linarith
  have hpow : (q : ℝ) ^ (((((minpoly ℚ α).natDegree * nA α : ℕ)) : ℝ) + ε)
      ≤ (q : ℝ) ^ (((((minpoly ℚ α).natDegree * m : ℕ)) : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 hle
  have hpos : 0 < (q : ℝ) ^ (((((minpoly ℚ α).natDegree * nA α : ℕ)) : ℝ) + ε) :=
    Real.rpow_pos_of_pos (by linarith) _
  exact (div_le_div₀ hc.le le_rfl hpos hpow).trans (h p q hq)

/-- **Corollary (trace zero).**  If the coefficient of `x^(d-1)` in the minimal polynomial of `α`
is zero, then `μ(e^α) ≤ d²`. -/
theorem theoremA_trace_zero (α : ℝ) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0)
    (h0 : (minpoly ℚ α).nextCoeff = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      c / (q : ℝ) ^ (((((minpoly ℚ α).natDegree * (minpoly ℚ α).natDegree : ℕ)) : ℝ) + ε)
        ≤ |Real.exp α - (p : ℝ) / (q : ℝ)| :=
  theoremA_of_le α hα hα0 _ (nA_le_of_trace_zero α hα h0) ε hε

end ExpAlpha
