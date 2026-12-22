/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop7_1.Defs

/-! # Nested cell coordinates for Lemma 7.3 -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop71

open Finset

variable {Ω : Type}

namespace L73

open Classical in
theorem dcell_nonneg {t : ℝ} (ht : 0 ≤ t) (j : ℕ) : 0 ≤ Covariance.dcell j t := by
  unfold Covariance.dcell
  exact Int.floor_nonneg.2 (by positivity)

open Classical in
theorem ccell_zero (t : ℝ) : ccell 0 t = 0 := by
  unfold ccell
  split_ifs with ht
  · have : Covariance.dcell 0 t = 0 := by
      unfold Covariance.dcell
      rw [pow_zero, one_mul, Int.floor_eq_iff]
      exact ⟨by exact_mod_cast ht.1, by simpa using ht.2⟩
    rw [this]; rfl
  · rfl

open Classical in
theorem ccell_parent (j : ℕ) (t : ℝ) : ccell (j + 1) t / 2 = ccell j t := by
  unfold ccell
  split_ifs with ht
  · have h1 : Covariance.dcell (j + 1) t / 2 = Covariance.dcell j t := by
      unfold Covariance.dcell
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, ← Int.floor_div_natCast]
      congr 1
      push_cast
      ring
    have h0 := dcell_nonneg ht.1 (j + 1)
    rw [← h1]
    omega
  · rfl

open Classical in
theorem ccell_cast {t : ℝ} (ht : 0 ≤ t ∧ t < 1) (j : ℕ) :
    ((ccell j t : ℕ) : ℤ) = Covariance.dcell j t := by
  unfold ccell
  rw [ite_eq_left ht, Int.toNat_of_nonneg (dcell_nonneg ht.1 j)]

open Classical in
theorem dyadic_ccell (u : Ω → ℝ) : MutualInfo.DyadicCells (fun j f => ccell j (u f)) :=
  ⟨fun _ => ccell_zero _, fun k _ => ccell_parent k _⟩

open Classical in
theorem gc_mono {t : ℝ} {k : ℤ} {v v' : ℝ} (h : gc t (k - 1) v = gc t (k - 1) v') :
    gc t k v = gc t k v' := by
  unfold gc at *
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have := Covariance.gcell_mono hpos h 1
  have e : (2 : ℝ) ^ (1 : ℕ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
    rw [pow_one, ← zpow_one_add₀ (two_ne_zero), add_sub_cancel]
  rw [e] at this
  exact this

section Det

variable (x y S : Ω → ℝ) (θW θZ : ℕ → ℝ) (B r : ℕ)

open Classical in
theorem Xn_anc (j d : ℕ) (f : Ω) : Xn x (j + d) f / 2 ^ d = Xn x j f :=
  (dyadic_ccell x).anc j f d

open Classical in
theorem Sn_anc (i d : ℕ) (f : Ω) : Sn S (i + d) f / 2 ^ d = Sn S i f :=
  (dyadic_ccell S).anc i f d

open Classical in
theorem hU : ∀ j i, MutualInfo.Determines (lU x y S θW B j (i + 1)) (lU x y S θW B j i) := by
  intro j i f f' h
  simp only [lU, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · have a1 := Sn_anc S i 1 f
    have a2 := Sn_anc S i 1 f'
    rw [← a1, ← a2, h2]
  · apply gc_mono
    have e : (B : ℤ) - (i : ℤ) - (j : ℤ) - 1 = (B : ℤ) - ((i + 1 : ℕ) : ℤ) - (j : ℤ) := by
      push_cast; ring
    rw [e]; exact h3

open Classical in
theorem hU0 : ∀ j, MutualInfo.Determines (lU x y S θW B j 0) (Xn x j) := by
  intro j f f' h
  simp only [lU, Prod.mk.injEq] at h
  exact h.1

open Classical in
theorem hA : ∀ j i, MutualInfo.Determines (lU x y S θW B j (i + (B + r))) (lA x y S θW r j i) := by
  intro j i f f' h
  simp only [lU, lA, Prod.mk.injEq] at h ⊢
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · have a1 := Sn_anc S (i + r) B f
    have a2 := Sn_anc S (i + r) B f'
    rw [show i + r + B = i + (B + r) by ring] at a1 a2
    rw [← a1, ← a2, h2]
  · have e : (B : ℤ) - ((i + (B + r) : ℕ) : ℤ) - (j : ℤ) = -((i + j + r : ℕ) : ℤ) := by
      push_cast; ring
    rw [e] at h3; exact h3

open Classical in
theorem hV : ∀ i j, MutualInfo.Determines (lV x y S θZ B i (j + 1)) (lV x y S θZ B i j) := by
  intro i j f f' h
  simp only [lV, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · have a1 := Xn_anc x j 1 f
    have a2 := Xn_anc x j 1 f'
    rw [← a1, ← a2, h2]
  · apply gc_mono
    have e : (B : ℤ) - (i : ℤ) - (j : ℤ) - 1 = (B : ℤ) - (i : ℤ) - ((j + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e]; exact h3

open Classical in
theorem hV0 : ∀ i, MutualInfo.Determines (lV x y S θZ B i 0) (Sn S i) := by
  intro i f f' h
  simp only [lV, Prod.mk.injEq] at h
  exact h.1

open Classical in
theorem hY : ∀ i j, MutualInfo.Determines (lV x y S θZ B i (j + (B + r))) (lY x y S θZ r i j) := by
  intro i j f f' h
  simp only [lV, lY, Prod.mk.injEq] at h ⊢
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · have a1 := Xn_anc x (j + r) B f
    have a2 := Xn_anc x (j + r) B f'
    rw [show j + r + B = j + (B + r) by ring] at a1 a2
    rw [← a1, ← a2, h2]
  · have e : (B : ℤ) - (i : ℤ) - ((j + (B + r) : ℕ) : ℤ) = -((i + j + r : ℕ) : ℤ) := by
      push_cast; ring
    rw [e] at h3; exact h3

open Classical in
theorem hG : ∀ i j, MutualInfo.Determines (lG x y S θW B r i j) (Sn S i) := by
  intro i j f f' h
  simp only [lG, Prod.mk.injEq] at h
  exact h.1

end Det

open Classical in
theorem sum3_rev {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (F : α → β → γ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, F a b c = ∑ c ∈ u, ∑ b ∈ t, ∑ a ∈ s, F a b c := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, F a b c = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, F a b c := Finset.sum_comm
    _ = ∑ c ∈ u, ∑ b ∈ t, ∑ a ∈ s, F a b c :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm

open Classical in
theorem sum3_rot {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (F : α → β → γ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, F a b c = ∑ b ∈ t, ∑ c ∈ u, ∑ a ∈ s, F a b c := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, F a b c = ∑ b ∈ t, ∑ a ∈ s, ∑ c ∈ u, F a b c :=
        Finset.sum_comm
    _ = ∑ b ∈ t, ∑ c ∈ u, ∑ a ∈ s, F a b c :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm

end L73

open Classical in
open L73 in
theorem lemma7_3 {ρ : Type} [Fintype Ω] {σ : Ω → ℝ} {P : Ω → ρ} {x y S : Ω → ℝ} {n : Ω →
    ℕ} {balanced : ℕ → ℤ → Prop}
    {K : ℕ} (hH : Hyp σ P x y S n balanced K) {Λ : ℝ} (hΛ : 0 ≤ Λ) (θW θZ : ℕ → ℝ)
    (B r Imax Jmax : ℕ) :
    ∑ f, σ f * ∑ i ∈ range Imax, ∑ j ∈ range Jmax,
      (if balanced i (scell S i f) ∧ Admissible σ x Λ K j f then Dij σ x y S θW θZ B r i j f
        else 0) ≤
      ((B + r : ℕ) : ℝ) * (r * (Λ * K) + 2 ^ (r + 1) / Real.log 2 + r * K) := by
  have hμ := hH.nonneg
  have hμ1 := hH.total
  have hX : MutualInfo.DyadicCells (Xn x) := dyadic_ccell x
  have hSd : MutualInfo.DyadicCells (Sn S) := dyadic_ccell S
  have hΛK : 0 ≤ Λ * (K : ℝ) := mul_nonneg hΛ (Nat.cast_nonneg K)
  have hθ : (0 : ℝ) < (2 : ℝ) ^ (-(Λ * K)) := Real.rpow_pos_of_pos two_pos _
  have hθ1 : (2 : ℝ) ^ (-(Λ * K)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hlog : Real.logb 2 (1 / (2 : ℝ) ^ (-(Λ * K))) = Λ * K := by
    rw [one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.logb_rpow (by norm_num)
      (by norm_num)]
  have hmass : ∀ (j : ℕ) (b : ℕ),
      Covariance.mass σ {f' | xcell x (j + 1) f' = (b : ℤ)} = MutualInfo.mass σ (Xn x (j +
          1)) b := by
    intro j b
    unfold Covariance.mass MutualInfo.mass
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Set.indicator_apply]
    have hc := ccell_cast (hH.x_mem ω) (j + 1)
    have hiff : ω ∈ {f' | xcell x (j + 1) f' = (b : ℤ)} ↔ Xn x (j + 1) ω = b := by
      rw [Set.mem_ofPred_eq]
      unfold xcell
      change Covariance.dcell (j + 1) (x ω) = (b : ℤ) ↔ ccell (j + 1) (x ω) = b
      rw [← hc]
      exact_mod_cast Iff.rfl
    by_cases h : Xn x (j + 1) ω = b
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
  have hadm : ∀ j f, Admissible σ x Λ K j f →
      (MutualInfo.ofCells hμ hμ1 (Xn x) hX).HeavyPair ((2 : ℝ) ^ (-(Λ * K))) j (Xn x j f) := by
    intro j f ha
    have hc := ccell_cast (hH.x_mem f) j
    have e1 : (2 : ℤ) * xcell x j f = ((2 * Xn x j f : ℕ) : ℤ) := by
      unfold xcell; push_cast; unfold Xn; rw [hc]
    have e2 : (2 : ℤ) * xcell x j f + 1 = ((2 * Xn x j f + 1 : ℕ) : ℤ) := by
      unfold xcell; push_cast; unfold Xn; rw [hc]
    obtain ⟨h1, h2⟩ := ha
    rw [e1, hmass] at h1
    rw [e2, hmass] at h2
    exact ⟨h1, h2⟩
  have hmaj : ∀ i f, balanced i (scell S i f) → (fun i (k : ℕ) => balanced i (k : ℤ)) i
      (Sn S i f) := by
    intro i f h
    change balanced i ((ccell i (S f) : ℕ) : ℤ)
    rw [ccell_cast (hH.S_mem f) i]
    exact h
  have hK : ∀ ω, ∑ i ∈ range Imax,
      (if (fun i (k : ℕ) => balanced i (k : ℤ)) i (Sn S i ω) then (1 : ℝ) else 0) ≤ (K : ℝ) := by
    intro ω
    rw [Finset.sum_boole]
    have hsub : (range Imax).filter (fun i => (fun i (k : ℕ) => balanced i (k : ℤ)) i (Sn S i ω)) ⊆
        (range (n ω)).filter (fun i => balanced i (scell S i ω)) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have hm : balanced i (scell S i ω) := by
        have := hi.2
        simp only at this
        unfold Sn at this
        rw [ccell_cast (hH.S_mem ω) i] at this
        exact this
      exact ⟨Finset.mem_range.2 (hH.balanced_lt ω i hm), hm⟩
    have := (Finset.card_le_card hsub).trans (hH.balanced_K ω)
    exact_mod_cast this
  have h1 := MutualInfo.first_terms_le hμ hμ1 (Xn x) hX hθ hθ1 r (B + r) Jmax Imax
    (lU x y S θW B) (lA x y S θW r) (hU x y S θW B) (hU0 x y S θW B) (hA x y S θW B r)
  have h2 := MutualInfo.second_terms_le hμ (Sn S) hSd (fun i (k : ℕ) => balanced i (k : ℤ)) r
      (B + r)
    Imax Jmax hK (lV x y S θZ B) (lY x y S θZ r) (lG x y S θW B r) (hV x y S θZ B)
    (hV0 x y S θZ B) (hY x y S θZ B r) (hG x y S θW B r)
  rw [hlog] at h1
  rw [hμ1, mul_one] at h2
  refine (le_trans ?_ (add_le_add h1 h2)).trans (le_of_eq (by ring))
  calc ∑ f, σ f * ∑ i ∈ range Imax, ∑ j ∈ range Jmax,
        (if balanced i (scell S i f) ∧ Admissible σ x Λ K j f then Dij σ x y S θW θZ B r i j f
          else 0)
      = ∑ f, ∑ i ∈ range Imax, ∑ j ∈ range Jmax, σ f *
          (if balanced i (scell S i f) ∧ Admissible σ x Λ K j f then Dij σ x y S θW θZ B r i j f
            else 0) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ f ∈ univ, ∑ i ∈ range Imax, ∑ j ∈ range Jmax,
          ((if (MutualInfo.ofCells hμ hμ1 (Xn x) hX).HeavyPair ((2 : ℝ) ^ (-(Λ * K))) j (Xn x j f)
              then σ f else 0) *
              MutualInfo.klCond σ (lA x y S θW r j i) (Xn x (j + r)) (lU x y S θW B j i) f +
            (if (fun i (k : ℕ) => balanced i (k : ℤ)) i (Sn S i f) then σ f else 0) *
              MutualInfo.condExp σ (lG x y S θW B r i j) (fun f' =>
                if lV x y S θZ B i j f' = lV x y S θZ B i j f then
                  MutualInfo.klCond σ (Sn S (i + r)) (lY x y S θZ r i j) (lV x y S θZ B i j) f'
                else 0) f) := by
        refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => ?_
        have d1 := MutualInfo.klCond_nonneg hμ (lA x y S θW r j i) (Xn x (j + r))
            (lU x y S θW B j i) f
        have d2 := MutualInfo.second_term_nonneg hμ (lG x y S θW B r i j) (Sn S (i + r))
          (lY x y S θZ r i j) (lV x y S θZ B i j) f
        by_cases hc : balanced i (scell S i f) ∧ Admissible σ x Λ K j f
        · rw [ite_eq_left hc, ite_eq_left (hadm j f hc.2), ite_eq_left (hmaj i f hc.1)]
          unfold Dij
          rw [mul_add]
        · rw [ite_eq_right hc, mul_zero]
          refine add_nonneg (mul_nonneg ?_ d1) (mul_nonneg ?_ d2)
          · split_ifs
            · exact hμ f
            · exact le_rfl
          · split_ifs
            · exact hμ f
            · exact le_rfl
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · exact sum3_rev _ _ _ _
        · exact sum3_rot _ _ _ _

end Prop71
end Halving
