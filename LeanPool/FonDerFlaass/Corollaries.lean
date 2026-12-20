/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
public import LeanPool.FonDerFlaass.MultipleOfThree

/-! # Corollaries -/

@[expose] public section

noncomputable section

/-!
Standalone corollaries of `Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture`
extending the exact `3 * n` bound to arbitrary vertex counts `N : ℕ` by padding with
`r ∈ {0, 1, 2}` isolated vertices.

This file is an optional packaging extension and does not modify any of the 75
frozen upstream proof modules.
-/

namespace FonDerFlaassCorollaries

open scoped Classical in
private theorem two_mul_half_prod (m : ℕ) : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [h]
    omega

open scoped Classical in
private theorem six_mul_choose_three (N : ℕ) :
    6 * N.choose 3 = N * (N - 1) * (N - 2) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ', Nat.mul_add, ih, Nat.choose_two_right]
    by_cases hk : k < 2
    · interval_cases k <;> rfl
    · have hk1 : 1 ≤ k := by omega
      have hk2 : 2 ≤ k := by omega
      have hdiv : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        have h := two_mul_half_prod (k - 1)
        have hk' : k - 1 + 1 = k := by omega
        rwa [hk'] at h
      have h6 : 6 * (k * (k - 1) / 2) = 3 * (k * (k - 1)) := by omega
      rw [h6]
      have hz : ((3 * (k * (k - 1)) + k * (k - 1) * (k - 2) : ℕ) : ℤ) =
          (((k + 1) * (k + 1 - 1) * (k + 1 - 2) : ℕ) : ℤ) := by
        have hk3 : 1 ≤ k + 1 := by omega
        have hk4 : 2 ≤ k + 1 := by omega
        push_cast [Nat.cast_sub hk1, Nat.cast_sub hk2, Nat.cast_sub hk3, Nat.cast_sub hk4]
        ring
      exact_mod_cast hz

open scoped Classical in
/--
Exact ceiling bound for arbitrary vertex count `N : ℕ`:
padding `Γ` with `3 * ⌈N / 3⌉ - N ∈ {0, 1, 2}` isolated vertices introduces neither
an induced directed four-cycle nor any new FDF triple.
-/
theorem target_fon_der_flaass_any_N (N : ℕ) (Γ : Fin N → Fin N → Prop)
    (hloop : ∀ u, ¬ Γ u u)
    (hasym : ∀ u v, Γ u v → ¬ Γ v u)
    (hclean : ¬ ∃ a b c d : Fin N,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Γ a b ∧ Γ b c ∧ Γ c d ∧ Γ d a ∧ ¬ Γ a c ∧ ¬ Γ c a ∧ ¬ Γ b d ∧ ¬ Γ d b) :
    let n := (N + 2) / 3
    let FDF : Finset (Finset (Fin N)) :=
      ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
        (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
        (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
    2 * FDF.card ≤ n ^ 2 * (5 * n - 3) := by
  intro n FDF
  have hNle : N ≤ 3 * n := by dsimp [n]; omega
  let emb : Fin N ↪ Fin (3 * n) :=
    ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hNle⟩,
     fun i j h => Fin.ext (congrArg (fun x : Fin (3 * n) => x.val) h)⟩
  let Γ' : Fin (3 * n) → Fin (3 * n) → Prop :=
    fun u v => ∃ hu : u.val < N, ∃ hv : v.val < N, Γ ⟨u.val, hu⟩ ⟨v.val, hv⟩
  have hloop' : ∀ u, ¬ Γ' u u := by
    rintro u ⟨hu, _, h⟩
    exact hloop ⟨u.val, hu⟩ h
  have hasym' : ∀ u v, Γ' u v → ¬ Γ' v u := by
    rintro u v ⟨hu, hv, huv⟩ ⟨_, _, hvu⟩
    exact hasym ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv hvu
  have hclean' : ¬ ∃ a b c d : Fin (3 * n),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Γ' a b ∧ Γ' b c ∧ Γ' c d ∧ Γ' d a ∧
      ¬ Γ' a c ∧ ¬ Γ' c a ∧ ¬ Γ' b d ∧ ¬ Γ' d b := by
    rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd,
      ⟨ha, hb, gab⟩, ⟨_, hc, gbc⟩, ⟨_, hd, gcd⟩, ⟨_, _, gda⟩,
      hnac, hnca, hnbd, hndb⟩
    apply hclean
    refine ⟨⟨a.val, ha⟩, ⟨b.val, hb⟩, ⟨c.val, hc⟩, ⟨d.val, hd⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, gab, gbc, gcd, gda, ?_, ?_, ?_, ?_⟩
    · intro h; exact hab (Fin.ext (congrArg (fun x : Fin N => x.val) h))
    · intro h; exact hac (Fin.ext (congrArg (fun x : Fin N => x.val) h))
    · intro h; exact had (Fin.ext (congrArg (fun x : Fin N => x.val) h))
    · intro h; exact hbc (Fin.ext (congrArg (fun x : Fin N => x.val) h))
    · intro h; exact hbd (Fin.ext (congrArg (fun x : Fin N => x.val) h))
    · intro h; exact hcd (Fin.ext (congrArg (fun x : Fin N => x.val) h))
    · intro h; exact hnac ⟨ha, hc, h⟩
    · intro h; exact hnca ⟨hc, ha, h⟩
    · intro h; exact hnbd ⟨hb, hd, h⟩
    · intro h; exact hndb ⟨hd, hb, h⟩
  have hmain :=
    Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture n Γ' hloop' hasym' hclean'
  dsimp only at hmain
  let FDF' : Finset (Finset (Fin (3 * n))) :=
    ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3).filter (fun e =>
      (∀ u ∈ e, ∃ v ∈ e, Γ' u v ∨ Γ' v u) ∧
      (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ' u v → Γ' u w → v = w))
  let mapSet : Finset (Fin N) ↪ Finset (Fin (3 * n)) :=
    ⟨fun e => e.map emb, fun e₁ e₂ h => by
      dsimp only at h
      ext x
      constructor
      · intro hx
        have h1 : emb x ∈ e₂.map emb := h ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp h1
        exact emb.injective hyx ▸ hy
      · intro hx
        have h2 : emb x ∈ e₁.map emb := h.symm ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp h2
        exact emb.injective hyx ▸ hy⟩
  have hsub : FDF.map mapSet ⊆ FDF' := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
    obtain ⟨heP, heConn, heOut⟩ := Finset.mem_filter.mp he
    obtain ⟨_, heCard⟩ := Finset.mem_powersetCard.mp heP
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨fun _ _ => Finset.mem_univ _, ?_⟩, ?_, ?_⟩
    · change (e.map emb).card = 3
      rw [Finset.card_map]
      exact heCard
    · intro u hu
      obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v₀, hv₀, huv⟩ := heConn u₀ hu₀
      refine ⟨emb v₀, Finset.mem_map.mpr ⟨v₀, hv₀, rfl⟩, ?_⟩
      rcases huv with h | h
      · exact Or.inl ⟨u₀.isLt, v₀.isLt, h⟩
      · exact Or.inr ⟨v₀.isLt, u₀.isLt, h⟩
    · intro u hu v hv w hw huv huw
      obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_map.mp hw
      rcases huv with ⟨_, _, huv'⟩
      rcases huw with ⟨_, _, huw'⟩
      have hvw : v₀ = w₀ := heOut u₀ hu₀ v₀ hv₀ w₀ hw₀ huv' huw'
      rw [hvw]
  have hcard : FDF.card ≤ FDF'.card := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_map] at h
  exact Nat.le_trans (Nat.mul_le_mul_left 2 hcard) hmain

open scoped Classical in
/--
Explicit polynomial upper bound for all `N : ℕ`:
`54 * FDF.card ≤ (N + 2) ^ 2 * (5 * N + 1)`, i.e.
`|FDF(Γ)| ≤ (5 / 9) * choose(N, 3) + O(N ^ 2)`.
-/
theorem target_fon_der_flaass_poly_any_N (N : ℕ) (Γ : Fin N → Fin N → Prop)
    (hloop : ∀ u, ¬ Γ u u)
    (hasym : ∀ u v, Γ u v → ¬ Γ v u)
    (hclean : ¬ ∃ a b c d : Fin N,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Γ a b ∧ Γ b c ∧ Γ c d ∧ Γ d a ∧ ¬ Γ a c ∧ ¬ Γ c a ∧ ¬ Γ b d ∧ ¬ Γ d b) :
    let FDF : Finset (Finset (Fin N)) :=
      ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
        (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
        (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
    54 * FDF.card ≤ (N + 2) ^ 2 * (5 * N + 1) := by
  intro FDF
  have h1 := target_fon_der_flaass_any_N N Γ hloop hasym hclean
  set n := (N + 2) / 3
  change 2 * FDF.card ≤ n ^ 2 * (5 * n - 3) at h1
  by_cases hN : N = 0
  · subst N
    have hn0 : n = 0 := rfl
    rw [hn0] at h1
    omega
  · have hn1 : 1 ≤ n := by dsimp [n]; omega
    have h3n : 3 * n ≤ N + 2 := by dsimp [n]; omega
    have hsub : 3 ≤ 5 * n := by omega
    have h2 : 54 * FDF.card ≤ 27 * (n ^ 2 * (5 * n - 3)) := by omega
    have h3 : ((54 * FDF.card : ℕ) : ℤ) ≤ (((N + 2) ^ 2 * (5 * N + 1) : ℕ) : ℤ) := by
      have h2z : ((54 * FDF.card : ℕ) : ℤ) ≤ ((27 * (n ^ 2 * (5 * n - 3)) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr h2
      have h3nz : (3 * (n : ℤ)) ≤ (N : ℤ) + 2 := by omega
      have hn1z : (1 : ℤ) ≤ (n : ℤ) := by omega
      push_cast [Nat.cast_sub hsub] at h2z ⊢
      have hpoly : 27 * ((n : ℤ) ^ 2 * (5 * (n : ℤ) - 3)) ≤
          ((N : ℤ) + 2) ^ 2 * (5 * (N : ℤ) + 1) := by
        have ha : (3 * (n : ℤ)) ^ 2 ≤ ((N : ℤ) + 2) ^ 2 := by nlinarith
        have hb : 5 * (3 * (n : ℤ)) - 9 ≤ 5 * (N : ℤ) + 1 := by omega
        have hc : (0 : ℤ) ≤ 5 * (3 * (n : ℤ)) - 9 := by omega
        nlinarith
      exact le_trans h2z hpoly
    exact Int.ofNat_le.mp h3

open scoped Classical in
/--
Explicit complement `(3, 4)`-graph density bound for all `N : ℕ`:
`4 * N * (N - 1) * (N - 2) ≤ 54 * H.card + (36 * N ^ 2 + 14 * N + 4)`,
which for `N ≥ 3` yields `|H| / choose(N, 3) ≥ 4 / 9 - (36 * N ^ 2 + 14 * N + 4) / (9 * N * (N -
1) * (N - 2))`.
-/
theorem target_fon_der_flaass_complement_density (N : ℕ) (Γ : Fin N → Fin N → Prop)
    (hloop : ∀ u, ¬ Γ u u)
    (hasym : ∀ u v, Γ u v → ¬ Γ v u)
    (hclean : ¬ ∃ a b c d : Fin N,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Γ a b ∧ Γ b c ∧ Γ c d ∧ Γ d a ∧ ¬ Γ a c ∧ ¬ Γ c a ∧ ¬ Γ b d ∧ ¬ Γ d b) :
    let H : Finset (Finset (Fin N)) :=
      ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
        ¬ ((∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
           (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w)))
    4 * (N * (N - 1) * (N - 2)) ≤ 54 * H.card + (36 * N ^ 2 + 14 * N + 4) := by
  intro H
  let P : Finset (Fin N) → Prop := fun e =>
    (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
    (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w)
  have hpoly := target_fon_der_flaass_poly_any_N N Γ hloop hasym hclean
  have hsplit : (((Finset.univ : Finset (Fin N)).powersetCard 3).filter P).card + H.card =
      ((Finset.univ : Finset (Fin N)).powersetCard 3).card :=
    Finset.card_filter_add_card_filter_not P
  have htot : ((Finset.univ : Finset (Fin N)).powersetCard 3).card = N.choose 3 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoose := six_mul_choose_three N
  have h9 : 54 * (((Finset.univ : Finset (Fin N)).powersetCard 3).filter P).card + 54 * H.card =
      9 * (N * (N - 1) * (N - 2)) := by
    rw [← Nat.mul_add, hsplit, htot]
    omega
  change 54 * (((Finset.univ : Finset (Fin N)).powersetCard 3).filter P).card ≤ _ at hpoly
  by_cases hN2 : N < 2
  · have hzero : N * (N - 1) * (N - 2) = 0 := by
      interval_cases N <;> rfl
    rw [hzero]
    omega
  · have hsub1 : 1 ≤ N := by omega
    have hsub2 : 2 ≤ N := by omega
    have h5z : (((N + 2) ^ 2 * (5 * N + 1) : ℕ) : ℤ) =
        ((5 * (N * (N - 1) * (N - 2)) + (36 * N ^ 2 + 14 * N + 4) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hsub1, Nat.cast_sub hsub2]
      ring
    have h5 : (N + 2) ^ 2 * (5 * N + 1) =
        5 * (N * (N - 1) * (N - 2)) + (36 * N ^ 2 + 14 * N + 4) := by
      exact_mod_cast h5z
    omega

end FonDerFlaassCorollaries
