/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.Bounds
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordPart
public import LeanPool.FonDerFlaass.MultipleOfThree.OuterDeficit

/-!
# Balanced tripartite shadows and Ferrers nesting equivalence

On any complete multipartite shadow, absence of an induced directed four - cycle
is equivalent to Ferrers nesting of out - neighborhoods between every pair of
parts (`clean_iff_nested`). On a balanced complete tripartite shadow,
simultaneously being clean and attaining the sharp bound is equivalent to
Ferrers nesting together with every out - degree lying in `{⌈N / 3⌉ - 1, ⌈N / 3⌉}`
(`balanced_structure_iff`).
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V I : Type} {N : ℕ}

open scoped Classical in
/-- Upper threshold `⌈N/3⌉`. -/
def high (N : ℕ) : ℤ := ↑((N + 2) / 3)

open scoped Classical in
/-- Residue deficit `3⌈N/3⌉ - N ∈ {0, 1, 2}`. -/
def shift (N : ℕ) : ℤ := 3 * high N - N

open scoped Classical in
/-- Lower threshold `N - 2⌈N/3⌉`. -/
def center (N : ℕ) : ℤ := N - 2 * high N

open scoped Classical in
/-- Shadow excess in the normalization of the frozen global count. -/
def shadow3 (G : V → V → Prop) (S : Finset V) (n : ℤ) : ℤ :=
  h3 G S n + 6 * n ^ 3 - 6 * n * ((S.card : ℤ) - 2 * n) ^ 2

open scoped Classical in
theorem bound_cast_high (N : ℕ) :
    (fdfExactBound2 N : ℤ) = N * (high N ^ 2 - high N) +
      2 * high N * center N ^ 2 - shift N * (shift N - 1) := by
  unfold center shift high
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, N = 3 * k ∨ N = 3 * k + 1 ∨ N = 3 * k + 2 :=
    ⟨N / 3, by omega⟩
  · rw [cast_fdfExactBound2_mul3, show (3 * k + 2) / 3 = k by omega]
    push_cast; ring
  · rw [cast_fdfExactBound2_mul3_add1, show (3 * k + 1 + 2) / 3 = k + 1 by omega]
    push_cast; ring
  · rw [cast_fdfExactBound2_mul3_add2, show (3 * k + 2 + 2) / 3 = k + 1 by omega]
    push_cast; ring

open scoped Classical in
/-- Exact reduction of the all-order count difference to `shadow3` and out-degree dispersion. -/
theorem reduction_high (G : Fin N → Fin N → Prop) (ho : oriented G) :
    3 * (2 * ((FDF N G).card : ℤ) - fdfExactBound2 N) =
      shadow3 G univ (high N) + 3 * shift N * (shift N - 1) - 3 * deficit G univ (high N) := by
  have hc := globalSum3_eq univ G ho
  rw [globalCount_eq] at hc
  rw [bound_cast_high, shadow3, h3, globalDeficit_eq, card_univ, Fintype.card_fin]
  unfold FDF center
  linarith only [hc]

open scoped Classical in
/-- Canonical balanced part sizes `⌊(N+2)/3⌋, ⌊(N+1)/3⌋, ⌊N/3⌋`. -/
def partSize (N : ℕ) (i : Fin 3) : ℕ := (N + 2 - i.val) / 3

open scoped Classical in
theorem partSizes_eq (N : ℕ) :
    partSize N 0 = (N + 2) / 3 ∧ partSize N 1 = (N + 1) / 3 ∧ partSize N 2 = N / 3 ∧
    partSize N 0 + partSize N 1 + partSize N 2 = N := by
  simp only [partSize, Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl]
  omega

open scoped Classical in
theorem partSize_range (N : ℕ) (i : Fin 3) :
    (partSize N i : ℤ) = high N ∨ (partSize N i : ℤ) = high N - 1 := by
  unfold partSize high
  omega

open scoped Classical in
/-- A vertex labeling into three parts whose class sizes are balanced. -/
def Balanced (p : Fin N → Fin 3) : Prop :=
  ∀ i, ((univ : Finset (Fin N)).filter fun v => p v = i).card = partSize N i

open scoped Classical in
/-- Complete tripartite undirected shadow associated with a labeling `p`. -/
def Tripartite (G : Fin N → Fin N → Prop) (p : Fin N → Fin 3) : Prop :=
  ∀ u v, adj G u v ↔ p u ≠ p v

open scoped Classical in
theorem part_sum {p : Fin N → Fin 3} (hp : Balanced p) (f : Fin 3 → ℤ) :
    ∑ v, f (p v) = (partSize N 0 : ℤ) * f 0 + partSize N 1 * f 1 + partSize N 2 * f 2 := by
  have cell (i : Fin 3) : (∑ v, if p v = i then f i else 0) = (partSize N i : ℤ) * f i := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, hp i]
  rw [← cell, ← cell, ← cell, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  have h : p v = 0 ∨ p v = 1 ∨ p v = 2 := by omega
  rcases h with h | h | h <;> simp [h]

open scoped Classical in
theorem tripartite_shadow_degree {p : Fin N → Fin 3} {G : Fin N → Fin N → Prop}
    (hp : Balanced p) (ht : Tripartite G p) (v : Fin N) :
    deg (adj G) univ v = (N : ℤ) - partSize N (p v) := by
  have h := coord_class_card G univ v
  have he : coordClass G univ v = univ.filter fun u => p u = p v := by
    ext u
    simp [coordClass, ht v u, eq_comm]
  rw [he, hp, card_univ, Fintype.card_fin] at h
  omega

open scoped Classical in
theorem tripartite_shadow {p : Fin N → Fin 3} {G : Fin N → Fin N → Prop}
    (ho : oriented G) (hp : Balanced p) (ht : Tripartite G p) (n : ℤ) :
    shadow3 G univ n = -3 * ((partSize N 0 : ℤ) - (N - 2 * n)) *
      ((partSize N 1 : ℤ) - (N - 2 * n)) * ((partSize N 2 : ℤ) - (N - 2 * n)) := by
  have hf : coordFlat G univ := by
    intro x _ y _ h z _
    have he : p x = p y := by by_contra hn; exact h ((ht x y).mpr hn)
    rw [ht, ht, he]
  have hl := links_diag ho (univ : Finset (Fin N))
  change arcs (adj G) univ = _ at hl
  have ht6 := coord_flat_tri G univ hf
  change _ = _ - _ * arcs (adj G) univ at ht6
  have hsum : (N : ℤ) = (partSize N 0 : ℤ) + partSize N 1 + partSize N 2 := by
    exact_mod_cast (partSizes_eq N).2.2.2.symm
  rw [shadow3, h3, ht6, card_univ, Fintype.card_fin]
  unfold squares
  unfold arcs at hl ⊢
  simp_rw [tripartite_shadow_degree hp ht] at hl ⊢
  rw [part_sum hp (fun i => (N : ℤ) - partSize N i)] at hl
  rw [part_sum hp (fun i => ((N : ℤ) - partSize N i) ^ 2),
      part_sum hp (fun i => (N : ℤ) - partSize N i)]
  rw [hsum] at hl ⊢
  linarith only [congrArg (fun x : ℤ => n * x) hl]

open scoped Classical in
theorem balanced_gap {p : Fin N → Fin 3} {G : Fin N → Fin N → Prop}
    (ho : oriented G) (hp : Balanced p) (ht : Tripartite G p) :
    2 * ((FDF N G).card : ℤ) + deficit G univ (high N) = fdfExactBound2 N := by
  have h := reduction_high G ho
  rw [tripartite_shadow ho hp ht] at h
  have he : -3 * ((partSize N 0 : ℤ) - (N - 2 * high N)) *
      ((partSize N 1 : ℤ) - (N - 2 * high N)) * ((partSize N 2 : ℤ) - (N - 2 * high N)) +
      3 * shift N * (shift N - 1) = 0 := by
    obtain ⟨h0, h1, h2, _⟩ := partSizes_eq N
    rw [h0, h1, h2, shift, high]
    obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, N = 3 * k ∨ N = 3 * k + 1 ∨ N = 3 * k + 2 :=
      ⟨N / 3, by omega⟩
    all_goals
      simp only [show (3 * k) / 3 = k by omega, show (3 * k + 1) / 3 = k by omega,
        show (3 * k + 2) / 3 = k by omega,
        show (3 * k + 1 + 2) / 3 = k + 1 by omega,
        show (3 * k + 2 + 2) / 3 = k + 1 by omega]
      push_cast; ring
  omega

open scoped Classical in
/-- On a balanced complete tripartite shadow, attaining the exact bound is
equivalent to every out - degree lying in `{⌈N / 3⌉ - 1, ⌈N / 3⌉}`. -/
theorem balanced_equality_iff {p : Fin N → Fin 3} {G : Fin N → Fin N → Prop}
    (ho : oriented G) (hp : Balanced p) (ht : Tripartite G p) :
    2 * (FDF N G).card = fdfExactBound2 N ↔
      ∀ v, deg G univ v = high N ∨ deg G univ v = high N - 1 := by
  have hg := balanced_gap ho hp ht
  constructor
  · intro he v
    have hd : deficit G univ (high N) = 0 := by omega
    let f (u : Fin N) := (high N - deg G univ u) * (high N - deg G univ u - 1)
    have hn (u : Fin N) (_ : u ∈ univ) : 0 ≤ f u := by
      dsimp [f]
      by_cases h : deg G univ u < high N
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hz := (sum_eq_zero_iff_of_nonneg hn).mp hd v (mem_univ _)
    rcases mul_eq_zero.mp hz with h | h <;> omega
  · intro h
    have hd : deficit G univ (high N) = 0 := by
      refine sum_eq_zero fun v _ => ?_
      rcases h v with hv | hv <;> rw [hv] <;> ring
    omega

open scoped Classical in
/-- Out-neighborhoods of vertices in one part, restricted to any target part,
form a chain under inclusion (Ferrers nesting). -/
def Nested (G : V → V → Prop) (p : V → I) : Prop :=
  ∀ a c, p a = p c → ∀ i,
    (∀ b, p b = i → G a b → G c b) ∨ (∀ d, p d = i → G c d → G a d)

open scoped Classical in
/-- On any complete multipartite shadow, being induced directed four-cycle-free is equivalent to
Ferrers nesting between every pair of parts. -/
theorem clean_iff_nested {G : V → V → Prop} {p : V → I} (ho : oriented G)
    (hp : ∀ a b, adj G a b ↔ p a ≠ p b) : clean G ↔ Nested G p := by
  constructor
  · intro hc a c hac i
    by_contra! h
    obtain ⟨⟨b, hb, hab, hcb⟩, ⟨d, hd, hcd, had⟩⟩ := h
    have hab' := (hp a b).mp (Or.inl hab)
    have hcd' := (hp c d).mp (Or.inl hcd)
    have hbc : G b c := ((hp c b).mpr (by rwa [← hac])).resolve_left hcb
    have hda : G d a := ((hp a d).mpr (by rwa [hac])).resolve_left had
    have hnac : ¬adj G a c := fun he => (hp a c).mp he hac
    have hnbd : ¬adj G b d := fun he => (hp b d).mp he (hb.trans hd.symm)
    apply hc
    refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, ?_, ?_, hab, hbc, hcd, hda,
      fun h => hnac (.inl h), fun h => hnac (.inr h),
      fun h => hnbd (.inl h), fun h => hnbd (.inr h)⟩
    all_goals grind only
  · rintro hn ⟨a, b, c, d, _, _, _, _, _, _, hab, hbc, hcd, hda, hac, hca, hbd, hdb⟩
    have he : p a = p c := by
      by_contra h; exact ((hp a c).mpr h).elim hac hca
    have he' : p b = p d := by
      by_contra h; exact ((hp b d).mpr h).elim hbd hdb
    rcases hn a c he (p d) with h | h
    · exact ho.2 b c hbc (h b he' hab)
    · exact ho.2 d a hda (h d rfl hcd)

open scoped Classical in
/-- Complete characterization of clean extremizers on any balanced complete
tripartite shadow. -/
theorem balanced_structure_iff {p : Fin N → Fin 3} {G : Fin N → Fin N → Prop}
    (ho : oriented G) (hp : Balanced p) (ht : Tripartite G p) :
    (clean G ∧ 2 * (FDF N G).card = fdfExactBound2 N) ↔
      Nested G p ∧ ∀ v, deg G univ v = high N ∨ deg G univ v = high N - 1 :=
  and_congr (clean_iff_nested ho ht) (balanced_equality_iff ho hp ht)

end FonDerFlaassV2
