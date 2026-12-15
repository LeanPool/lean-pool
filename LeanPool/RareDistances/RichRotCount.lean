/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
Counting lemmas for the proof of `rich_rotations_circle` (see `RichRotations.lean`):
Cauchy–Schwarz for finite sums, double counting for a family of finite sets, the
"collision" inequality for such a family, averaging, and the two purely combinatorial
selection steps of the proof.
-/

@[expose] public section

open Finset

namespace RareDistances.RichRot

variable {ι β γ : Type*}

open scoped Classical in
/-- Cauchy–Schwarz: `(∑ f)² ≤ #s * ∑ f²`. -/
lemma sq_sum_le_card_mul (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ #s * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

open scoped Classical in
/-- Double counting of the incidences between `s` and `t` given by `x ∈ E i`. -/
lemma sum_card_eq_sum_card_filter (s : Finset ι) (t : Finset β) (E : ι → Finset β)
    (hE : ∀ i ∈ s, E i ⊆ t) :
    ∑ i ∈ s, #(E i) = ∑ x ∈ t, #(s.filter fun i => x ∈ E i) := by
  have h1 : ∀ i ∈ s, #(E i) = ∑ x ∈ t, if x ∈ E i then 1 else 0 := by
    intro i hi
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨hE i hi h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

open scoped Classical in
/-- The collision inequality for a family `E i ⊆ t`, `i ∈ s`:
`(∑ᵢ #(E i))² ≤ #t * ∑ᵢ ∑ⱼ #(E i ∩ E j)`. -/
lemma sq_sum_card_le (s : Finset ι) (t : Finset β) (E : ι → Finset β)
    (hE : ∀ i ∈ s, E i ⊆ t) :
    (∑ i ∈ s, #(E i)) ^ 2 ≤ #t * ∑ i ∈ s, ∑ j ∈ s, #(E i ∩ E j) := by
  have h1 := sum_card_eq_sum_card_filter s t E hE
  have h2 : ∑ i ∈ s, ∑ j ∈ s, #(E i ∩ E j) =
      ∑ x ∈ t, #(s.filter fun i => x ∈ E i) ^ 2 := by
    rw [← Finset.sum_product']
    rw [sum_card_eq_sum_card_filter (s ×ˢ s) t (fun p => E p.1 ∩ E p.2)
      (fun p hp => inter_subset_left.trans (hE p.1 (mem_product.1 hp).1))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_inter]
    tauto
  rw [h1, h2]
  have h := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℕ))
    (fun x => #(s.filter fun i => x ∈ E i))
  simpa using h

open scoped Classical in
/-- Averaging: some term is at least the mean. -/
lemma exists_sum_le_card_mul {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    ∃ i ∈ s, ∑ j ∈ s, f j ≤ #s * f i := by
  by_contra hcon
  push Not at hcon
  have h := Finset.sum_lt_sum_of_nonempty hs hcon
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  exact lt_irrefl _ h

open scoped Classical in
/-- Averaging, in the form used below: if `∑ f ≥ N * A` with `A > 0` and `#s ≤ N`, then some
term is at least `A`. -/
lemma exists_le_of_mul_le_sum {s : Finset ι} (f : ι → ℝ) {N A : ℝ} (hA : 0 < A) (hN : 0 < N)
    (hsN : (#s : ℝ) ≤ N) (h : N * A ≤ ∑ i ∈ s, f i) : ∃ i ∈ s, A ≤ f i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sum_empty] at h
    have := mul_pos hN hA
    linarith
  · obtain ⟨i, hi, hle⟩ := exists_sum_le_card_mul hs f
    refine ⟨i, hi, ?_⟩
    by_contra hlt
    push Not at hlt
    have hpos : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
    have h1 := mul_lt_mul_of_pos_left hlt hpos
    have h2 := mul_le_mul_of_nonneg_right hsN hA.le
    linarith

open scoped Classical in
/-- **Step 2.** If `ν g g' h ≤ m` and `∑ ν ≥ δ m #S³`, with `δ #S ≥ 2`, then there are
`g ≠ g'` in `S` such that `ν g g' h ≥ δ m / 4` for at least `δ #S / 4` elements `h ∈ S`. -/
lemma step2 (S : Finset ι) (ν : ι → ι → ι → ℝ) {m δ : ℝ}
    (hνm : ∀ g g' h, ν g g' h ≤ m) (hm : 0 < m) (hδ : 0 < δ)
    (hW : δ * m * (#S : ℝ) ^ 3 ≤ ∑ g ∈ S, ∑ g' ∈ S, ∑ h ∈ S, ν g g' h)
    (hn : 2 ≤ δ * #S) :
    ∃ g ∈ S, ∃ g' ∈ S, g ≠ g' ∧
      δ / 4 * #S ≤ #(S.filter fun h => δ * m / 4 ≤ ν g g' h) := by
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = #S := ⟨_, rfl⟩
  rw [← hn_def] at hW hn ⊢
  have hn0 : 0 < n := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hδ.le h
    linarith
  obtain ⟨g, hg, hgA⟩ := exists_le_of_mul_le_sum (s := S)
    (fun g => ∑ g' ∈ S, ∑ h ∈ S, ν g g' h) (N := n) (A := δ * m * n ^ 2) (by positivity) hn0
    hn_def.ge (le_of_eq_of_le (by ring) hW)
  have hdiag : ∑ h ∈ S, ν g g h ≤ n * m := by
    calc ∑ h ∈ S, ν g g h ≤ ∑ _h ∈ S, m := Finset.sum_le_sum fun h _ => hνm g g h
      _ = n * m := by rw [Finset.sum_const, nsmul_eq_mul, hn_def]
  have hsplit := Finset.add_sum_erase S (fun g' => ∑ h ∈ S, ν g g' h) hg
  have herase : n * (δ * m * n / 2) ≤ ∑ g' ∈ S.erase g, ∑ h ∈ S, ν g g' h := by
    have h0 : 0 ≤ n * m * (δ * n - 2) := mul_nonneg (mul_pos hn0 hm).le (by linarith)
    nlinarith
  obtain ⟨g', hg', hg'A⟩ := exists_le_of_mul_le_sum (s := S.erase g)
    (fun g' => ∑ h ∈ S, ν g g' h) (N := n) (A := δ * m * n / 2) (by positivity) hn0
    (by rw [hn_def]; exact_mod_cast Finset.card_erase_le) herase
  refine ⟨g, hg, g', Finset.mem_of_mem_erase hg', (Finset.ne_of_mem_erase hg').symm, ?_⟩
  obtain ⟨H, hH⟩ : ∃ H : Finset ι, H = S.filter fun h => δ * m / 4 ≤ ν g g' h := ⟨_, rfl⟩
  rw [← hH]
  have hsum : ∑ h ∈ S, ν g g' h ≤ #H * m + n * (δ * m / 4) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun h => δ * m / 4 ≤ ν g g' h), ← hH]
    have h1 : ∑ h ∈ H, ν g g' h ≤ #H * m := by
      calc ∑ h ∈ H, ν g g' h ≤ ∑ _h ∈ H, m := Finset.sum_le_sum fun h _ => hνm g g' h
        _ = #H * m := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ h ∈ S.filter (fun h => ¬ δ * m / 4 ≤ ν g g' h), ν g g' h ≤
        n * (δ * m / 4) := by
      calc ∑ h ∈ S.filter (fun h => ¬ δ * m / 4 ≤ ν g g' h), ν g g' h
          ≤ ∑ _h ∈ S.filter (fun h => ¬ δ * m / 4 ≤ ν g g' h), (δ * m / 4) :=
            Finset.sum_le_sum fun h hh => (not_le.1 (Finset.mem_filter.1 hh).2).le
        _ = #(S.filter (fun h => ¬ δ * m / 4 ≤ ν g g' h)) * (δ * m / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ n * (δ * m / 4) := by
            have hc : (#(S.filter (fun h => ¬ δ * m / 4 ≤ ν g g' h)) : ℝ) ≤ n := by
              rw [hn_def]; exact_mod_cast Finset.card_filter_le _ _
            exact mul_le_mul_of_nonneg_right hc (by positivity)
    linarith
  have hfin : δ / 4 * n * m ≤ #H * m := by
    nlinarith
  exact le_of_mul_le_mul_right hfin hm

open scoped Classical in
/-- **Step 4** (combinatorial part). Sets `E h ⊆ P`, `h ∈ H`, each of size at least `r`, such
that two of them with different labels `ω` meet in at most two points: then some label
`ω h₀` is shared by at least `#H (r² - 2 #P) / #P²` elements of `H`. -/
lemma step4 (H : Finset ι) (P : Finset β) (E : ι → Finset β) (ω : ι → γ) (r : ℝ)
    (hEP : ∀ h ∈ H, E h ⊆ P) (hr : ∀ h ∈ H, r ≤ #(E h))
    (hrig : ∀ h ∈ H, ∀ h' ∈ H, ω h ≠ ω h' → #(E h ∩ E h') ≤ 2)
    (hH : H.Nonempty) (hr0 : 0 ≤ r) :
    ∃ h₀ ∈ H, #H * (r ^ 2 - 2 * #P) ≤
      (#P : ℝ) ^ 2 * #(H.filter fun h => ω h = ω h₀) := by
  have hcol := sq_sum_card_le H P E hEP
  have hcolR : (∑ h ∈ H, (#(E h) : ℝ)) ^ 2 ≤
      #P * ∑ h ∈ H, ∑ h' ∈ H, (#(E h ∩ E h') : ℝ) := by
    exact_mod_cast hcol
  have h1 : #H * r ≤ ∑ h ∈ H, (#(E h) : ℝ) := by
    calc #H * r = ∑ _h ∈ H, r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ H, (#(E h) : ℝ) := Finset.sum_le_sum hr
  have h2 : ∀ h ∈ H, ∑ h' ∈ H, (#(E h ∩ E h') : ℝ) ≤
      2 * #H + #P * #(H.filter fun h' => ω h' = ω h) := by
    intro h hh
    calc ∑ h' ∈ H, (#(E h ∩ E h') : ℝ)
        ≤ ∑ h' ∈ H, (2 + if ω h' = ω h then (#P : ℝ) else 0) := by
          refine Finset.sum_le_sum fun h' hh' => ?_
          split_ifs with heq
          · have h3 : #(E h ∩ E h') ≤ #P :=
              Finset.card_le_card (inter_subset_left.trans (hEP h hh))
            have h4 : (#(E h ∩ E h') : ℝ) ≤ #P := by exact_mod_cast h3
            linarith
          · have h3 : #(E h ∩ E h') ≤ 2 := hrig h hh h' hh' (fun e => heq e.symm)
            have h4 : (#(E h ∩ E h') : ℝ) ≤ 2 := by exact_mod_cast h3
            linarith
      _ = 2 * #H + #P * #(H.filter fun h' => ω h' = ω h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
            Finset.sum_const, Finset.sum_const_zero, nsmul_eq_mul]
          ring
  have h3 : ∑ h ∈ H, ∑ h' ∈ H, (#(E h ∩ E h') : ℝ) ≤
      2 * (#H : ℝ) ^ 2 + #P * ∑ h ∈ H, (#(H.filter fun h' => ω h' = ω h) : ℝ) := by
    calc ∑ h ∈ H, ∑ h' ∈ H, (#(E h ∩ E h') : ℝ)
        ≤ ∑ h ∈ H, (2 * (#H : ℝ) + #P * #(H.filter fun h' => ω h' = ω h)) :=
          Finset.sum_le_sum h2
      _ = 2 * (#H : ℝ) ^ 2 + #P * ∑ h ∈ H, (#(H.filter fun h' => ω h' = ω h) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
  obtain ⟨h₀, hh₀, hle⟩ := exists_sum_le_card_mul hH
    (fun h => (#(H.filter fun h' => ω h' = ω h) : ℝ))
  refine ⟨h₀, hh₀, ?_⟩
  have hHpos : (0 : ℝ) < #H := by exact_mod_cast hH.card_pos
  have hP0 : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = #(H.filter fun h' => ω h' = ω h₀) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ h ∈ H, (#(H.filter fun h' => ω h' = ω h) : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ h ∈ H, ∑ h' ∈ H, (#(E h ∩ E h') : ℝ) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ h ∈ H, (#(E h) : ℝ) := ⟨_, rfl⟩
  rw [← hK]
  rw [← hQ, ← hK] at hle
  rw [← hQ, ← hB] at h3
  rw [← hB, ← hA] at hcolR
  rw [← hA] at h1
  have h5 : (#H * r) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h6 : (#P : ℝ) * B ≤ #P * (2 * (#H : ℝ) ^ 2 + #P * Q) :=
    mul_le_mul_of_nonneg_left h3 hP0
  have h7 : (#P : ℝ) * (#P * Q) ≤ #P * (#P * (#H * K)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hP0) hP0
  have h8 : (#H : ℝ) * (#H * (r ^ 2 - 2 * #P)) ≤ #H * ((#P : ℝ) ^ 2 * K) := by
    nlinarith
  exact le_of_mul_le_mul_left h8 hHpos

end RareDistances.RichRot
