/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.ThmA5a
public import Mathlib.RingTheory.Trace.Basic

/-!
# Theorem B (a): if the trace of α is not zero then n(α) = d + 1.
-/

@[expose] public section

open Polynomial Module NumberField IntermediateField

namespace ExpAlpha

/-- `d · Tr(r) = [K:ℚ] · (-a_{d-1})` for every root `r` of an irreducible monic `p` -/
theorem trace_root (p : ℚ[X]) (hp : Irreducible p) (hm : p.Monic) (r : p.SplittingField)
    (hr : r ∈ rootsK p) :
    (p.natDegree : ℚ) * Algebra.trace ℚ p.SplittingField r
      = (finrank ℚ p.SplittingField : ℚ) * -p.nextCoeff := by
  classical
  have hroot : aeval r p = 0 := by
    unfold rootsK at hr
    exact (mem_aroots.mp hr).2
  have hmin : p = minpoly ℚ r := minpoly.eq_of_irreducible_of_monic hp hroot hm
  have hint : IsIntegral ℚ r := by
    exact Algebra.IsIntegral.isIntegral r
  have h1 := trace_eq_finrank_mul_minpoly_nextCoeff ℚ r
  have h2 : finrank ℚ ℚ⟮r⟯ = (minpoly ℚ r).natDegree := IntermediateField.adjoin.finrank hint
  have hdeg : (minpoly ℚ r).natDegree = p.natDegree := congrArg natDegree hmin.symm
  have hnc : (minpoly ℚ r).nextCoeff = p.nextCoeff := congrArg nextCoeff hmin.symm
  have h3 : finrank ℚ ℚ⟮r⟯ * finrank ℚ⟮r⟯ p.SplittingField = finrank ℚ p.SplittingField :=
    Module.finrank_mul_finrank ℚ ℚ⟮r⟯ p.SplittingField
  have e1 : (p.natDegree : ℚ) = (finrank ℚ ℚ⟮r⟯ : ℚ) := by
    rw [h2, hdeg]
  have e3 : (finrank ℚ p.SplittingField : ℚ)
      = (finrank ℚ ℚ⟮r⟯ : ℚ) * (finrank ℚ⟮r⟯ p.SplittingField : ℚ) := by
    exact_mod_cast h3.symm
  rw [h1, hnc, e1, e3]
  ring

/-- `d · Tr(sum of a sub-multiset t of the roots) = |t| · [K:ℚ] · (-a_{d-1})` -/
theorem trace_sum (p : ℚ[X]) (hp : Irreducible p) (hm : p.Monic) (t : Multiset p.SplittingField)
    (ht : t ≤ rootsK p) :
    (p.natDegree : ℚ) * Algebra.trace ℚ p.SplittingField t.sum
      = (Multiset.card t : ℚ) * ((finrank ℚ p.SplittingField : ℚ) * -p.nextCoeff) := by
  classical
  revert ht
  refine Multiset.induction_on t ?_ ?_
  · intro _
    simp
  · intro a s ih ht
    have ha : a ∈ rootsK p := Multiset.mem_of_le ht (Multiset.mem_cons_self a s)
    have hs : s ≤ rootsK p := le_trans (Multiset.le_cons_self s a) ht
    rw [Multiset.sum_cons, map_add, mul_add, trace_root p hp hm a ha, ih hs, Multiset.card_cons]
    push_cast
    ring

/-- trace ≠ 0: the layers `Mk p k` are pairwise disjoint, so the `cvec p k` are independent -/
theorem cvec_linearIndependent (p : ℚ[X]) (hp : Irreducible p) (hm : p.Monic)
    (h0 : p.nextCoeff ≠ 0) :
    LinearIndependent ℚ (fun k : Fin (p.natDegree + 1) => cvec p k) := by
  classical
  have hfr : 0 < finrank ℚ p.SplittingField := Module.finrank_pos
  have hfr' : (finrank ℚ p.SplittingField : ℚ) ≠ 0 := by exact_mod_cast hfr.ne'
  have hc0 : ((finrank ℚ p.SplittingField : ℚ) * -p.nextCoeff) ≠ 0 :=
    mul_ne_zero hfr' (neg_ne_zero.mpr h0)
  have key : ∀ (j k : ℕ) (β : p.SplittingField), β ∈ Mk p j → β ∈ Mk p k → j = k := by
    intro j k β hj hk
    unfold Mk at hj hk
    obtain ⟨t, ht, e1⟩ := Multiset.mem_map.mp hj
    obtain ⟨u, hu, e2⟩ := Multiset.mem_map.mp hk
    obtain ⟨ht1, ht2⟩ := Multiset.mem_powersetCard.mp ht
    obtain ⟨hu1, hu2⟩ := Multiset.mem_powersetCard.mp hu
    have a1 := trace_sum p hp hm t ht1
    have a2 := trace_sum p hp hm u hu1
    rw [e1, ht2] at a1
    rw [e2, hu2] at a2
    have h5 : (j : ℚ) * ((finrank ℚ p.SplittingField : ℚ) * -p.nextCoeff)
        = (k : ℚ) * ((finrank ℚ p.SplittingField : ℚ) * -p.nextCoeff) := a1.symm.trans a2
    have h6 : (j : ℚ) = (k : ℚ) := mul_right_cancel₀ hc0 h5
    exact_mod_cast h6
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hne : Mk p (k : ℕ) ≠ 0 := by
    intro h
    have hc := card_Mk p (k : ℕ)
    rw [h, Multiset.card_zero, card_rootsK] at hc
    have hpos := Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)
    omega
  obtain ⟨β, hβ⟩ := Multiset.exists_mem_of_ne_zero hne
  have hβB : β ∈ BK p := Mk_sub p (k : ℕ) β hβ
  have h1 := congrFun hg ⟨β, hβB⟩
  rw [Finset.sum_apply] at h1
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single k] at h1
  · have hpos : cvec p (k : ℕ) ⟨β, hβB⟩ ≠ 0 := by
      change ((Multiset.count β (Mk p (k : ℕ)) : ℕ) : ℚ) ≠ 0
      have hcp := Multiset.count_pos.mpr hβ
      exact_mod_cast hcp.ne'
    exact (mul_eq_zero.mp h1).resolve_right hpos
  · intro j _ hjk
    have hz : cvec p (j : ℕ) ⟨β, hβB⟩ = 0 := by
      change ((Multiset.count β (Mk p (j : ℕ)) : ℕ) : ℚ) = 0
      have hnm : β ∉ Mk p (j : ℕ) := fun h => hjk (Fin.ext (key (j : ℕ) (k : ℕ) β h hβ))
      rw [Multiset.count_eq_zero.mpr hnm, Nat.cast_zero]
    rw [hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- **Theorem B (a).**  If the trace of `α` is not zero then `n(α) = d + 1`. -/
theorem nA_eq_of_trace_ne_zero (α : ℝ) (hα : IsIntegral ℚ α)
    (h0 : (minpoly ℚ α).nextCoeff ≠ 0) : nA α = (minpoly ℚ α).natDegree + 1 := by
  classical
  have h := finrank_span_eq_card (cvec_linearIndependent (minpoly ℚ α) (minpoly.irreducible hα)
    (minpoly.monic hα) h0)
  rw [Fintype.card_fin] at h
  exact h

end ExpAlpha
