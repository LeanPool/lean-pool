/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.PolyLemmas
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar

/-!
# Batch 5: nonvanishing of the Wronskian determinant of exponential polynomials (paper, Lemma
3.4, first step). Functions are phi_alpha = P_alpha * exp(omega_alpha x); their m-th derivative
is (Q m alpha) * exp(omega_alpha x).
-/

@[expose] public section

open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]


theorem natDegree_leadingCoeff_derivative (g : K[X]) (hk : g.natDegree ≠ 0) :
    (derivative g).natDegree = g.natDegree - 1 ∧
      (derivative g).leadingCoeff = g.leadingCoeff * g.natDegree := by
  classical
  have hg0 : g ≠ 0 := by
    intro h
    rw [h] at hk
    simp at hk
  have e : g.natDegree - 1 + 1 = g.natDegree := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)
  have e' : ((g.natDegree - 1 : ℕ) : K) + 1 = (g.natDegree : K) := by exact_mod_cast e
  have hc : (derivative g).coeff (g.natDegree - 1) = g.leadingCoeff * g.natDegree := by
    rw [coeff_derivative, e, e', coeff_natDegree]
  have hne : (derivative g).coeff (g.natDegree - 1) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hg0) (Nat.cast_ne_zero.mpr hk)
  have hd : (derivative g).natDegree = g.natDegree - 1 :=
    le_antisymm (natDegree_derivative_le g) (le_natDegree_of_ne_zero hne)
  refine ⟨hd, ?_⟩
  rw [← coeff_natDegree, hd]
  exact hc

theorem eq_zero_of_wronskian_eq_zero_of_coeff (a g : K[X]) (ha : a ≠ 0)
    (h : a * derivative g = derivative a * g) (hg : g.coeff a.natDegree = 0) : g = 0 := by
  classical
  by_contra hg0
  by_cases hk : g.natDegree = 0
  · have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hk
    have hdg : derivative g = 0 := by rw [hgC]; simp
    rw [hdg, mul_zero] at h
    have hda : derivative a = 0 := by
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact h1
      · exact absurd h1 hg0
    have hn : a.natDegree = 0 := Polynomial.derivative_eq_zero.mp hda
    rw [hn] at hg
    apply hg0
    rw [hgC, hg]
    simp
  · by_cases hn : a.natDegree = 0
    · have hda : derivative a = 0 := by
        rw [eq_C_of_natDegree_eq_zero hn]; simp
      rw [hda, zero_mul] at h
      have hdg : derivative g = 0 := (mul_eq_zero.mp h).resolve_left ha
      exact hk (Polynomial.derivative_eq_zero.mp hdg)
    · obtain ⟨hd1, hl1⟩ := natDegree_leadingCoeff_derivative g hk
      obtain ⟨hd2, hl2⟩ := natDegree_leadingCoeff_derivative a hn
      have c1 := coeff_mul_degree_add_degree a (derivative g)
      have c2 := coeff_mul_degree_add_degree (derivative a) g
      rw [hd1, hl1] at c1
      rw [hd2, hl2] at c2
      have eidx : a.natDegree + (g.natDegree - 1) = a.natDegree - 1 + g.natDegree := by omega
      rw [eidx, h, c2] at c1
      have hla : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
      have hlg : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
      have hkn : (a.natDegree : K) = g.natDegree := by
        have h3 : a.leadingCoeff * g.leadingCoeff * (a.natDegree : K)
            = a.leadingCoeff * g.leadingCoeff * (g.natDegree : K) := by
          linear_combination c1
        exact mul_left_cancel₀ (mul_ne_zero hla hlg) h3
      have hkn' : a.natDegree = g.natDegree := Nat.cast_injective hkn
      rw [hkn'] at hg
      exact hlg hg

theorem eq_C_mul_of_wronskian_eq_zero (a b : K[X]) (ha : a ≠ 0)
    (h : a * derivative b = derivative a * b) : ∃ κ : K, b = C κ * a := by
  classical
  have hla : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
  have key : C a.leadingCoeff * b - C (b.coeff a.natDegree) * a = 0 := by
    apply eq_zero_of_wronskian_eq_zero_of_coeff a _ ha
    · rw [map_sub, derivative_C_mul, derivative_C_mul]
      linear_combination (C a.leadingCoeff) * h
    · rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_natDegree]
      ring
  refine ⟨b.coeff a.natDegree / a.leadingCoeff, ?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hla)
  rw [sub_eq_zero.mp key, ← mul_assoc, ← C_mul]
  have e : a.leadingCoeff * (b.coeff a.natDegree / a.leadingCoeff) = b.coeff a.natDegree := by
    field_simp
  rw [e]

variable {ι : Type*} [Fintype ι]

/-- Polynomial factor of the `m`-th derivative of `P α(x) exp(ω α x)`. -/
noncomputable def Q (ω : ι → K) (P : ι → K[X]) (m : ℕ) (α : ι) : K[X] :=
  (twist (ω α))^[m] (P α)

omit [Fintype ι] [CharZero K] in
theorem Q_zero (ω : ι → K) (P : ι → K[X]) (α : ι) : Q ω P 0 α = P α := rfl

omit [Fintype ι] [CharZero K] in
theorem Q_succ (ω : ι → K) (P : ι → K[X]) (m : ℕ) (α : ι) :
    Q ω P (m + 1) α = derivative (Q ω P m α) + C (ω α) * Q ω P m α := by
  classical
  unfold Q
  rw [Function.iterate_succ_apply']
  rfl

/-- The derivative of a polynomial coefficient minus its exponent times that coefficient. -/
noncomputable def ctOf (ω : ι → K) (c : ι → K[X]) (α : ι) : K[X] :=
  derivative (c α) - C (ω α) * c α

/-- The coefficients obtained by eliminating index `β` from the differentiated relation. -/
noncomputable def vOf (ω : ι → K) (c : ι → K[X]) (β α : ι) : K[X] :=
  c β * ctOf ω c α - ctOf ω c β * c α

omit [CharZero K] in
theorem rel_derivative (ω : ι → K) (P : ι → K[X]) (c : ι → K[X]) (m : ℕ)
    (h0 : ∑ α, c α * Q ω P m α = 0) (h1 : ∑ α, c α * Q ω P (m + 1) α = 0) :
    ∑ α, ctOf ω c α * Q ω P m α = 0 := by
  classical
  have hd : derivative (∑ α, c α * Q ω P m α) = 0 := by rw [h0]; simp
  rw [map_sum] at hd
  have e : ∑ α, ctOf ω c α * Q ω P m α
      = ∑ α, derivative (c α * Q ω P m α) - ∑ α, c α * Q ω P (m + 1) α := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro α _
    rw [derivative_mul, Q_succ]
    unfold ctOf
    ring
  rw [e, hd, h1, sub_zero]

open Classical in
theorem exists_const_rel_aux (ω : ι → K) (P : ι → K[X]) :
    ∀ (s : ℕ) (c : ι → K[X]), (Finset.univ.filter (fun α => c α ≠ 0)).card = s → c ≠ 0 →
      (∀ m < s, ∑ α, c α * Q ω P m α = 0) →
      ∃ κ : ι → K, κ ≠ 0 ∧ (∀ α β, κ α ≠ 0 → κ β ≠ 0 → ω α = ω β) ∧
        ∑ α, C (κ α) * P α = 0 := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro c hs hc hrel
  obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
    by_contra hcon
    exact hc (funext fun α => by
      by_contra h
      exact hcon ⟨α, h⟩)
  have hspos : 0 < s := by
    rw [← hs]
    exact Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩
  have hct : ∀ m, m + 1 < s → ∑ α, ctOf ω c α * Q ω P m α = 0 := fun m hm =>
    rel_derivative ω P c m (hrel m (by omega)) (hrel (m + 1) hm)
  have hv : ∀ m, m + 1 < s → ∑ α, vOf ω c β α * Q ω P m α = 0 := by
    intro m hm
    have e : ∑ α, vOf ω c β α * Q ω P m α
        = c β * ∑ α, ctOf ω c α * Q ω P m α - ctOf ω c β * ∑ α, c α * Q ω P m α := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro α _
      unfold vOf
      ring
    rw [e, hct m hm, hrel m (by omega)]
    simp
  by_cases hv0 : vOf ω c β = 0
  · -- all c α are proportional to c β
    have hw : ∀ α, c β * derivative (c α) - derivative (c β) * c α
        = C (ω α - ω β) * (c α * c β) := by
      intro α
      have h1 := congrFun hv0 α
      simp only [vOf, ctOf, Pi.zero_apply] at h1
      rw [C_sub]
      linear_combination h1
    have hω : ∀ α, c α ≠ 0 → ω α = ω β := by
      intro α hα
      by_contra hne
      have hl : ω α - ω β ≠ 0 := sub_ne_zero.mpr hne
      have hW : wronskian (c β) (c α) = C (ω α - ω β) * (c α * c β) := by
        rw [wronskian]
        linear_combination hw α
      have hne0 : wronskian (c β) (c α) ≠ 0 := by
        rw [hW]
        exact mul_ne_zero (C_ne_zero.mpr hl) (mul_ne_zero hα hβ)
      have hdeg := natDegree_wronskian_lt_add hne0
      rw [hW, natDegree_C_mul hl, natDegree_mul hα hβ] at hdeg
      omega
    have hprop : ∀ α, ∃ κ : K, c α = C κ * c β := by
      intro α
      apply eq_C_mul_of_wronskian_eq_zero (c β) (c α) hβ
      by_cases hα : c α = 0
      · simp [hα]
      · have h2 := hw α
        rw [hω α hα, sub_self, C_0, zero_mul] at h2
        linear_combination h2
    choose κ hκ using hprop
    have key : ∀ α, κ α ≠ 0 → c α ≠ 0 := by
      intro α hα h
      have h2 := hκ α
      rw [h] at h2
      rcases mul_eq_zero.mp h2.symm with h3 | h3
      · exact hα (C_eq_zero.mp h3)
      · exact hβ h3
    refine ⟨κ, ?_, ?_, ?_⟩
    · intro h0
      have h1 : κ β = 0 := by rw [h0]; rfl
      have h2 := hκ β
      rw [h1, C_0, zero_mul] at h2
      exact hβ h2
    · intro α γ hα hγ
      exact (hω α (key α hα)).trans (hω γ (key γ hγ)).symm
    · have h0 := hrel 0 hspos
      simp only [Q_zero] at h0
      have h3 : c β * ∑ α, C (κ α) * P α = 0 := by
        rw [Finset.mul_sum, ← h0]
        apply Finset.sum_congr rfl
        intro α _
        linear_combination (-(P α)) * hκ α
      exact (mul_eq_zero.mp h3).resolve_left hβ
  · -- strictly smaller support: use the induction hypothesis
    have hsub : Finset.univ.filter (fun α => vOf ω c β α ≠ 0)
        ⊆ Finset.univ.filter (fun α => c α ≠ 0) := by
      intro α hα
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h0
      apply (Finset.mem_filter.mp hα).2
      unfold vOf ctOf
      rw [h0]
      simp
    have hlt : (Finset.univ.filter (fun α => vOf ω c β α ≠ 0)).card < s := by
      rw [← hs]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hsub]
      refine ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩, ?_⟩
      intro hmem
      exact (Finset.mem_filter.mp hmem).2 (by unfold vOf; ring)
    exact ih _ hlt (vOf ω c β) rfl hv0 (fun m hm => hv m (by omega))

/-- If the polynomials `P α` are linearly independent within each class of equal `ω`,
the Wronskian determinant `det ((d/dx + ω_α)^m P_α)` is not zero. -/
theorem det_Q_ne_zero {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X])
    (hind : ∀ κ : Fin d → K, (∀ α β, κ α ≠ 0 → κ β ≠ 0 → ω α = ω β) →
      ∑ α, C (κ α) * P α = 0 → κ = 0) :
    (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hc, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrel : ∀ m < (Finset.univ.filter (fun α => c α ≠ 0)).card,
      ∑ α, c α * Q ω P m α = 0 := by
    intro m hm
    have hcard : (Finset.univ.filter (fun α => c α ≠ 0)).card ≤ d :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    have hmd : m < d := lt_of_lt_of_le hm hcard
    have h1 := congrFun hmul ⟨m, hmd⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro α _
    ring
  obtain ⟨κ, hκ0, hκω, hκP⟩ := exists_const_rel_aux ω P _ c rfl hc hrel
  exact hκ0 (hind κ hκω hκP)

end ExpAlpha
