/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.Complement
public import LeanPool.ExpAlpha.Family
public import LeanPool.ExpAlpha.WronskianSub
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Wronskian lemma for families that may be linearly dependent.
-/

@[expose] public section

open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]

theorem sum_eq_sum_fin {M : Type*} [AddCommMonoid M] {d : ℕ} (s : Finset ι) (σ : Fin d ≃ s)
    (f : ι → M) (hf : ∀ a, a ∉ s → f a = 0) : ∑ a, f a = ∑ j, f (σ j) := by
  classical
  have h1 : ∑ a ∈ s, f a = ∑ a, f a :=
    Finset.sum_subset (Finset.subset_univ s) (fun a _ ha => hf a ha)
  rw [← h1, ← Finset.sum_coe_sort s f]
  exact (Equiv.sum_comp σ (fun x : s => f x)).symm

open Classical in
/-- extension by zero from `s ≃ Fin d` to `ι` -/
noncomputable def extL {d : ℕ} (s : Finset ι) (σ : Fin d ≃ s) : (Fin d → K) →ₗ[K] (ι → K) where
  toFun lam a := if h : a ∈ s then lam (σ.symm ⟨a, h⟩) else 0
  map_add' := by
    intro x y
    funext a
    by_cases h : a ∈ s <;> simp [h]
  map_smul' := by
    intro c x
    funext a
    by_cases h : a ∈ s <;> simp [h]

omit [Fintype ι] [CharZero K] in
theorem extL_apply_notMem {d : ℕ} (s : Finset ι) (σ : Fin d ≃ s) (lam : Fin d → K) (a : ι)
    (ha : a ∉ s) : extL s σ lam a = 0 := by
  classical
  change (if h : a ∈ s then lam (σ.symm ⟨a, h⟩) else 0) = 0
  rw [dite_eq_right ha]

omit [Fintype ι] [CharZero K] in
theorem extL_apply_mem {d : ℕ} (s : Finset ι) (σ : Fin d ≃ s) (lam : Fin d → K) (j : Fin d) :
    extL s σ lam (σ j) = lam j := by
  classical
  have h : ((σ j : s) : ι) ∈ s := (σ j).property
  change (if h : ((σ j : s) : ι) ∈ s then lam (σ.symm ⟨_, h⟩) else 0) = lam j
  rw [dite_eq_left h]
  exact congrArg lam (σ.symm_apply_apply j)

omit [Fintype ι] [CharZero K] in
theorem extL_comp {d : ℕ} (s : Finset ι) (σ : Fin d ≃ s) (μ : ι → K)
    (hμ : ∀ a, a ∉ s → μ a = 0) : extL s σ (fun j => μ (σ j)) = μ := by
  classical
  funext a
  by_cases h : a ∈ s
  · change (if h : a ∈ s then (fun j => μ (σ j)) (σ.symm ⟨a, h⟩) else 0) = μ a
    rw [dite_eq_left h]
    change μ (σ (σ.symm ⟨a, h⟩)) = μ a
    rw [Equiv.apply_symm_apply]
  · rw [extL_apply_notMem s σ _ a h, hμ a h]

omit [Fintype ι] [CharZero K] in
theorem Q_comp_index {κ : Type*} (ω : ι → K) (P : ι → K[X]) (f : κ → ι) (m : ℕ) (j : κ) :
    Q (fun j => ω (f j)) (fun j => P (f j)) m j = Q ω P m (f j) := rfl

omit [CharZero K] in
theorem extL_mem_vanishG {d : ℕ} (ω : ι → K) (P : ι → K[X]) (s : Finset ι) (σ : Fin d ≃ s)
    (x0 : K) (T : ℕ) (lam' : Fin d → K) :
    extL s σ lam' ∈ vanishG ω P x0 T ↔
      lam' ∈ vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) x0 T := by
  classical
  constructor
  · intro h m hm
    have h1 := h m hm
    have h2 := sum_eq_sum_fin s σ (fun a => extL s σ lam' a * (Q ω P m a).eval x0) (by
      intro a ha
      rw [extL_apply_notMem s σ lam' a ha, zero_mul])
    rw [h2] at h1
    simp only [extL_apply_mem] at h1
    simpa only [Q_comp_index] using h1
  · intro h m hm
    have h1 := h m hm
    simp only [Q_comp_index] at h1
    have h2 := sum_eq_sum_fin s σ (fun a => extL s σ lam' a * (Q ω P m a).eval x0) (by
      intro a ha
      rw [extL_apply_notMem s σ lam' a ha, zero_mul])
    rw [h2]
    simpa only [extL_apply_mem] using h1

/-- **Lemma 3.4 for arbitrary families.**  `d` = number of independent functions,
`e` = number of independent combinations vanishing to order `T` at `0`, modulo relations. -/
theorem wronskian_lemma_gen (ω : ι → K) (P : ι → K[X]) (H : ℕ)
    (hdeg : ∀ a, (P a).natDegree ≤ H) (T d e : ℕ)
    (hd : d + finrank K (relSub ω P) = Fintype.card ι)
    (he : e + finrank K (relSub ω P) = finrank K (vanishG ω P 0 T)) :
    e * (T - (d - 1)) ≤ d * H ∧
    ∀ x0 : K, x0 ≠ 0 →
      vanishG ω P x0 (d * H - e * (T - (d - 1)) + (d - 1) + 1) ≤ relSub ω P := by
  classical
  obtain ⟨s, hind, hsurj, hcard⟩ := exists_coord_complement (relSub ω P)
  have hsd : Fintype.card s = d := by
    rw [Fintype.card_coe]
    omega
  let σ : Fin d ≃ s := (Fintype.equivFinOfCardEq hsd).symm
  have hind' : ∀ κ : Fin d → K, (∀ α β, κ α ≠ 0 → κ β ≠ 0 → ω (σ α) = ω (σ β)) →
      ∑ α, C (κ α) * P (σ α) = 0 → κ = 0 := by
    intro κ hcl hsum
    have hmem : extL s σ κ ∈ relSub ω P := by
      intro u
      have h2 := sum_eq_sum_fin s σ (fun a => if ω a = u then C (extL s σ κ a) * P a else 0) (by
        intro a ha
        rw [extL_apply_notMem s σ κ a ha]
        simp)
      rw [h2]
      simp only [extL_apply_mem]
      by_cases hex : ∃ j0, κ j0 ≠ 0 ∧ ω (σ j0) = u
      · obtain ⟨j0, hj0, hu⟩ := hex
        refine Eq.trans ?_ hsum
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : κ j = 0
        · simp [hj]
        · rw [ite_eq_left ((hcl j j0 hj hj0).trans hu)]
      · apply Finset.sum_eq_zero
        intro j _
        by_cases hj : ω (σ j) = u
        · have hκj : κ j = 0 := by
            by_contra h
            exact hex ⟨j, h, hj⟩
          simp [hκj]
        · rw [ite_eq_right hj]
    have h0 := hind _ hmem (fun a ha => extL_apply_notMem s σ κ a ha)
    funext j
    have h3 := congrFun h0 (σ j)
    rw [extL_apply_mem] at h3
    exact h3
  have hsub := wronskian_lemma_sub (fun j => ω (σ j)) (fun j => P (σ j)) H
    (fun j => hdeg (σ j)) hind' T
  have hdecomp : ∀ (x0 : K) (T' : ℕ) (lam : ι → K), lam ∈ vanishG ω P x0 T' →
      ∃ κ' ∈ relSub ω P, ∃ lam' ∈ vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) x0 T',
        lam = κ' + extL s σ lam' := by
    intro x0 T' lam hlam
    obtain ⟨κ', hκ', hag⟩ := hsurj lam
    have hμ : lam - κ' ∈ vanishG ω P x0 T' :=
      Submodule.sub_mem _ hlam (relSub_le_vanishG ω P x0 T' hκ')
    have hsupp : ∀ a, a ∉ s → (lam - κ') a = 0 := fun a ha => by
      rw [Pi.sub_apply, hag a ha, sub_self]
    have hext : extL s σ (fun j => (lam - κ') (σ j)) = lam - κ' := extL_comp s σ _ hsupp
    refine ⟨κ', hκ', fun j => (lam - κ') (σ j), ?_, ?_⟩
    · rw [← extL_mem_vanishG, hext]
      exact hμ
    · rw [hext]
      abel
  have hee : e ≤ finrank K (vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) 0 T) := by
    have hle : vanishG ω P 0 T ≤
        relSub ω P ⊔ (vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) 0 T).map (extL s σ) := by
      intro lam hlam
      obtain ⟨κ', hκ', lam', hlam', rfl⟩ := hdecomp 0 T lam hlam
      exact Submodule.add_mem_sup hκ' (Submodule.mem_map_of_mem hlam')
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (relSub ω P)
      ((vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) 0 T).map (extL s σ))
    have h3 := Submodule.finrank_map_le (extL s σ)
      (vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) 0 T)
    omega
  obtain ⟨ha, hb⟩ := hsub
  have hmul := Nat.mul_le_mul_right (T - (d - 1)) hee
  refine ⟨le_trans hmul ha, ?_⟩
  intro x0 hx0 lam hlam
  obtain ⟨κ', hκ', lam', hlam', rfl⟩ := hdecomp x0 _ lam hlam
  have hbot := hb x0 hx0
  have hlam0 : lam' = 0 := by
    have hmem : lam' ∈ vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) x0
        (d * H - finrank K (vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) 0 T) * (T - (d - 1)) +
          (d - 1) + 1) := by
      intro m hm
      apply hlam' m
      omega
    rw [hbot] at hmem
    exact (Submodule.mem_bot K).mp hmem
  rw [hlam0, map_zero, add_zero]
  exact hκ'

end ExpAlpha
