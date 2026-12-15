/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Proof of the incidence bound (2), of the kind introduced by Elekes, Nathanson and Ruzsa,
part 1: the combinatorial lemma.

The argument is, in essence, that of Ruzsa, Shakan, Solymosi and Szemerédi, "On distinct
consecutive differences". Let `a 0 < a 1 < ⋯ < a r` and `b 0 < b 1 < ⋯ < b r` be real numbers
such that the `r` difference vectors `(a (i+1) - a i, b (i+1) - b i)` are pairwise distinct,
and let `U, V, G₁, G₂` be finite sets of reals with `a i + u ∈ G₁` and `b i + v ∈ G₂` for all
`i ≤ r`, `u ∈ U`, `v ∈ V`. Then

  `r ^ 3 * (#U * #V) ≤ 32 * (#G₁ * #G₂) ^ 2`     (`key_seq`).

For a triple `(i, u, v)` let `α` be the number of elements of `G₁` in `(a i + u, a (i+1) + u]`
and `β` the number of elements of `G₂` in `(b i + v, b (i+1) + v]`. The quadruple
`(a i + u, b i + v, α, β)` determines `(i, u, v)`, and for fixed `u` (resp. `v`) the numbers
`α` (resp. `β`) sum to at most `#G₁` (resp. `#G₂`) over `i`, so at least half of the triples
have `α ≤ 4 #G₁ / r` and `β ≤ 4 #G₂ / r`.

`key_finset` is the same statement for the graph of a function over a finite set.
-/

@[expose] public section

open Finset

namespace RareDistances.ENRElem

/-! ### Counting the elements of a finite set in a half-open interval -/

open scoped Classical in
/-- The number of elements of `G` in the half-open interval `(x, y]`. -/
noncomputable def cnt (G : Finset ℝ) (x y : ℝ) : ℕ := #(G.filter fun z => x < z ∧ z ≤ y)

open scoped Classical in
theorem cnt_le (G : Finset ℝ) (x y : ℝ) : cnt G x y ≤ #G := card_filter_le _ _

open scoped Classical in
theorem cnt_pos {G : Finset ℝ} {x y : ℝ} (hy : y ∈ G) (hxy : x < y) : 0 < cnt G x y :=
  card_pos.2 ⟨y, mem_filter.2 ⟨hy, hxy, le_rfl⟩⟩

open scoped Classical in
theorem cnt_lt {G : Finset ℝ} {x y y' : ℝ} (hy' : y' ∈ G) (hxy : x ≤ y) (hyy' : y < y') :
    cnt G x y < cnt G x y' := by
  apply card_lt_card
  refine ⟨fun z hz => ?_, fun h => ?_⟩
  · obtain ⟨hz1, hz2, hz3⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨hz1, hz2, hz3.trans hyy'.le⟩
  · have h1 := h (mem_filter.2 ⟨hy', lt_of_le_of_lt hxy hyy', le_rfl⟩)
    have h2 := (mem_filter.1 h1).2.2
    linarith

open scoped Classical in
/-- The right end point `y ∈ G` of `(x, y]` is determined by `x` and the number of elements
of `G` in `(x, y]`. -/
theorem cnt_inj {G : Finset ℝ} {x y y' : ℝ} (hy : y ∈ G) (hy' : y' ∈ G) (hxy : x ≤ y)
    (hxy' : x ≤ y') (h : cnt G x y = cnt G x y') : y = y' := by
  rcases lt_trichotomy y y' with hlt | heq | hgt
  · exact absurd h (cnt_lt hy' hxy hlt).ne
  · exact heq
  · exact absurd h (cnt_lt hy hxy' hgt).ne'

open scoped Classical in
theorem cnt_add_le (G : Finset ℝ) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    cnt G x y + cnt G y z ≤ cnt G x z := by
  unfold cnt
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨h1, h2, h3.trans hyz⟩
    · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨h1, lt_of_le_of_lt hxy h2, h3⟩
  · rw [disjoint_left]
    intro w hw hw'
    have h1 := (mem_filter.1 hw).2.2
    have h2 := (mem_filter.1 hw').2.1
    linarith

open scoped Classical in
theorem sum_cnt_le (G : Finset ℝ) (c : ℕ → ℝ) :
    ∀ r : ℕ, (∀ i j, i ≤ j → j ≤ r → c i ≤ c j) →
      ∑ i ∈ range r, cnt G (c i) (c (i + 1)) ≤ cnt G (c 0) (c r)
  | 0, _ => by simp
  | r + 1, h => by
    rw [sum_range_succ]
    have ih := sum_cnt_le G c r fun i j hij hj => h i j hij (Nat.le_succ_of_le hj)
    have h1 := cnt_add_le G (h 0 r (Nat.zero_le _) (Nat.le_succ _))
      (h r (r + 1) (Nat.le_succ _) le_rfl)
    linarith

open scoped Classical in
/-- `cntA G c i u` is the number of elements of `G` in `(c i + u, c (i+1) + u]`. -/
noncomputable def cntA (G : Finset ℝ) (c : ℕ → ℝ) (i : ℕ) (u : ℝ) : ℕ :=
  cnt G (c i + u) (c (i + 1) + u)

open scoped Classical in
theorem sum_cntA_le (G : Finset ℝ) {c : ℕ → ℝ} {r : ℕ}
    (hc : ∀ i j, i < j → j ≤ r → c i < c j) (u : ℝ) :
    ∑ i ∈ range r, cntA G c i u ≤ #G := by
  refine (sum_cnt_le G (fun i => c i + u) r fun i j hij hj => ?_).trans (cnt_le _ _ _)
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have := hc i j hlt hj
    linarith

open scoped Classical in
theorem cntA_pos {G : Finset ℝ} {c : ℕ → ℝ} {r : ℕ} {U : Finset ℝ}
    (hc : ∀ i j, i < j → j ≤ r → c i < c j) (hG : ∀ i ≤ r, ∀ u ∈ U, c i + u ∈ G)
    {i : ℕ} (hi : i < r) {u : ℝ} (hu : u ∈ U) : 1 ≤ cntA G c i u := by
  have h1 := hc i (i + 1) (Nat.lt_succ_self i) hi
  exact cnt_pos (hG (i + 1) hi u hu) (by linarith)

open scoped Classical in
theorem cntA_inj {G : Finset ℝ} {c : ℕ → ℝ} {r : ℕ} {U : Finset ℝ}
    (hc : ∀ i j, i < j → j ≤ r → c i < c j) (hG : ∀ i ≤ r, ∀ u ∈ U, c i + u ∈ G)
    {i j : ℕ} (hi : i < r) (hj : j < r) {u u' : ℝ} (hu : u ∈ U) (hu' : u' ∈ U)
    (h0 : c i + u = c j + u') (h : cntA G c i u = cntA G c j u') :
    c (i + 1) + u = c (j + 1) + u' := by
  have h1 := hc i (i + 1) (Nat.lt_succ_self i) hi
  have h2 := hc j (j + 1) (Nat.lt_succ_self j) hj
  unfold cntA at h
  rw [← h0] at h
  exact cnt_inj (hG (i + 1) hi u hu) (hG (j + 1) hj u' hu') (by linarith) (by linarith) h

/-! ### Markov's inequality -/

open scoped Classical in
theorem markov (r k : ℕ) (h : ℕ → ℕ) :
    (k + 1) * #((range r).filter fun i => k < h i) ≤ ∑ i ∈ range r, h i := by
  calc (k + 1) * #((range r).filter fun i => k < h i)
      = #((range r).filter fun i => k < h i) • (k + 1) := by rw [smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ (range r).filter fun i => k < h i, h i :=
        card_nsmul_le_sum _ _ _ fun i hi => (mem_filter.1 hi).2
    _ ≤ ∑ i ∈ range r, h i := sum_le_sum_of_subset (filter_subset _ _)

open scoped Classical in
theorem card_bad_le {ι : Type*} (r k M : ℕ) (W : Finset ι) (h : ℕ → ι → ℕ)
    (hM : ∀ w ∈ W, ∑ i ∈ range r, h i w ≤ M) :
    (k + 1) * #((range r ×ˢ W).filter fun t => k < h t.1 t.2) ≤ M * #W := by
  have e : #((range r ×ˢ W).filter fun t => k < h t.1 t.2) =
      ∑ w ∈ W, #((range r).filter fun i => k < h i w) := by
    rw [card_filter, sum_product, sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [card_filter]
  rw [e, mul_sum]
  calc ∑ w ∈ W, (k + 1) * #((range r).filter fun i => k < h i w)
      ≤ ∑ w ∈ W, M := sum_le_sum fun w hw => (markov r k fun i => h i w).trans (hM w hw)
    _ = M * #W := by rw [sum_const, smul_eq_mul, mul_comm]

/-! ### The final arithmetic -/

open scoped Classical in
theorem arith {r N g₁ g₂ α β good bad₁ bad₂ : ℕ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (a1 : 4 * g₁ ≤ r * (α + 1)) (a2 : 4 * g₂ ≤ r * (β + 1))
    (a3 : α * r ≤ 4 * g₁) (a4 : β * r ≤ 4 * g₂)
    (h1 : (α + 1) * bad₁ ≤ g₁ * N) (h2 : (β + 1) * bad₂ ≤ g₂ * N)
    (h3 : r * N ≤ good + bad₁ + bad₂) (h4 : good ≤ g₁ * (g₂ * (α * β))) :
    r ^ 3 * N ≤ 32 * (g₁ * g₂) ^ 2 := by
  have b1 : 4 * bad₁ ≤ r * N := by
    have h : g₁ * (4 * bad₁) ≤ g₁ * (r * N) := by
      calc g₁ * (4 * bad₁) = (4 * g₁) * bad₁ := by ring
        _ ≤ (r * (α + 1)) * bad₁ := Nat.mul_le_mul_right _ a1
        _ = r * ((α + 1) * bad₁) := by ring
        _ ≤ r * (g₁ * N) := Nat.mul_le_mul_left _ h1
        _ = g₁ * (r * N) := by ring
    exact Nat.le_of_mul_le_mul_left h hg₁
  have b2 : 4 * bad₂ ≤ r * N := by
    have h : g₂ * (4 * bad₂) ≤ g₂ * (r * N) := by
      calc g₂ * (4 * bad₂) = (4 * g₂) * bad₂ := by ring
        _ ≤ (r * (β + 1)) * bad₂ := Nat.mul_le_mul_right _ a2
        _ = r * ((β + 1) * bad₂) := by ring
        _ ≤ r * (g₂ * N) := Nat.mul_le_mul_left _ h2
        _ = g₂ * (r * N) := by ring
    exact Nat.le_of_mul_le_mul_left h hg₂
  have b3 : r * N ≤ 2 * good := by linarith
  calc r ^ 3 * N = r * r * (r * N) := by ring
    _ ≤ r * r * (2 * good) := Nat.mul_le_mul_left _ b3
    _ ≤ r * r * (2 * (g₁ * (g₂ * (α * β)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
    _ = 2 * (g₁ * g₂) * ((α * r) * (β * r)) := by ring
    _ ≤ 2 * (g₁ * g₂) * ((4 * g₁) * (4 * g₂)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul a3 a4)
    _ = 32 * (g₁ * g₂) ^ 2 := by ring

/-! ### The combinatorial lemma -/

open scoped Classical in
/-- **The combinatorial lemma**, for sequences. -/
theorem key_seq {r : ℕ} {a b : ℕ → ℝ} {U V G₁ G₂ : Finset ℝ}
    (ha : ∀ i j, i < j → j ≤ r → a i < a j) (hb : ∀ i j, i < j → j ≤ r → b i < b j)
    (hE : ∀ i j, i < j → j < r → a (i + 1) - a i = a (j + 1) - a j →
      b (i + 1) - b i ≠ b (j + 1) - b j)
    (hG₁ : ∀ i ≤ r, ∀ u ∈ U, a i + u ∈ G₁) (hG₂ : ∀ i ≤ r, ∀ v ∈ V, b i + v ∈ G₂) :
    r ^ 3 * (#U * #V) ≤ 32 * (#G₁ * #G₂) ^ 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  have hg₁ : 0 < #G₁ := card_pos.2 ⟨_, hG₁ 0 (Nat.zero_le _) u₀ hu₀⟩
  have hg₂ : 0 < #G₂ := card_pos.2 ⟨_, hG₂ 0 (Nat.zero_le _) v₀ hv₀⟩
  have h1 := card_bad_le r (4 * #G₁ / r) #G₁ (U ×ˢ V) (fun i w => cntA G₁ a i w.1)
    fun w _ => sum_cntA_le G₁ ha w.1
  have h2 := card_bad_le r (4 * #G₂ / r) #G₂ (U ×ˢ V) (fun i w => cntA G₂ b i w.2)
    fun w _ => sum_cntA_le G₂ hb w.2
  have h3 : r * #(U ×ˢ V) ≤
      #((range r ×ˢ (U ×ˢ V)).filter fun t =>
        cntA G₁ a t.1 t.2.1 ≤ 4 * #G₁ / r ∧ cntA G₂ b t.1 t.2.2 ≤ 4 * #G₂ / r) +
      #((range r ×ˢ (U ×ˢ V)).filter fun t => 4 * #G₁ / r < cntA G₁ a t.1 t.2.1) +
      #((range r ×ˢ (U ×ˢ V)).filter fun t => 4 * #G₂ / r < cntA G₂ b t.1 t.2.2) := by
    have hsub : range r ×ˢ (U ×ˢ V) ⊆
        ((range r ×ˢ (U ×ˢ V)).filter fun t =>
          cntA G₁ a t.1 t.2.1 ≤ 4 * #G₁ / r ∧ cntA G₂ b t.1 t.2.2 ≤ 4 * #G₂ / r) ∪
        ((range r ×ˢ (U ×ˢ V)).filter fun t => 4 * #G₁ / r < cntA G₁ a t.1 t.2.1) ∪
        ((range r ×ˢ (U ×ˢ V)).filter fun t => 4 * #G₂ / r < cntA G₂ b t.1 t.2.2) := by
      intro t ht
      by_cases c1 : 4 * #G₁ / r < cntA G₁ a t.1 t.2.1
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨ht, c1⟩))
      · by_cases c2 : 4 * #G₂ / r < cntA G₂ b t.1 t.2.2
        · exact mem_union_right _ (mem_filter.2 ⟨ht, c2⟩)
        · exact mem_union_left _ (mem_union_left _
            (mem_filter.2 ⟨ht, not_lt.1 c1, not_lt.1 c2⟩))
    calc r * #(U ×ˢ V) = #(range r ×ˢ (U ×ˢ V)) := by simp only [card_product, card_range]
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
  have h4 : #((range r ×ˢ (U ×ˢ V)).filter fun t =>
        cntA G₁ a t.1 t.2.1 ≤ 4 * #G₁ / r ∧ cntA G₂ b t.1 t.2.2 ≤ 4 * #G₂ / r) ≤
      #G₁ * (#G₂ * ((4 * #G₁ / r) * (4 * #G₂ / r))) := by
    have h : #((range r ×ˢ (U ×ˢ V)).filter fun t =>
          cntA G₁ a t.1 t.2.1 ≤ 4 * #G₁ / r ∧ cntA G₂ b t.1 t.2.2 ≤ 4 * #G₂ / r) ≤
        #(G₁ ×ˢ (G₂ ×ˢ (Icc 1 (4 * #G₁ / r) ×ˢ Icc 1 (4 * #G₂ / r)))) := by
      apply card_le_card_of_injOn (fun t : ℕ × ℝ × ℝ =>
        (a t.1 + t.2.1, b t.1 + t.2.2, cntA G₁ a t.1 t.2.1, cntA G₂ b t.1 t.2.2))
      · intro t ht
        obtain ⟨ht1, ht2, ht3⟩ := mem_filter.1 (mem_coe.1 ht)
        obtain ⟨hi, hw⟩ := mem_product.1 ht1
        obtain ⟨hu, hv⟩ := mem_product.1 hw
        have hi' : t.1 < r := mem_range.1 hi
        refine mem_coe.2 (mem_product.2 ⟨hG₁ _ hi'.le _ hu, mem_product.2
          ⟨hG₂ _ hi'.le _ hv, mem_product.2 ⟨mem_Icc.2 ⟨?_, ht2⟩, mem_Icc.2 ⟨?_, ht3⟩⟩⟩⟩)
        · exact cntA_pos ha hG₁ hi' hu
        · exact cntA_pos hb hG₂ hi' hv
      · rintro ⟨i, u, v⟩ ht ⟨j, u', v'⟩ ht' heq
        obtain ⟨ht1, -⟩ := mem_filter.1 (mem_coe.1 ht)
        obtain ⟨hi, hw⟩ := mem_product.1 ht1
        obtain ⟨hu, hv⟩ := mem_product.1 hw
        obtain ⟨ht1', -⟩ := mem_filter.1 (mem_coe.1 ht')
        obtain ⟨hj, hw'⟩ := mem_product.1 ht1'
        obtain ⟨hu', hv'⟩ := mem_product.1 hw'
        simp only [Prod.mk.injEq] at heq
        obtain ⟨e1, e2, e3, e4⟩ := heq
        simp only at hi hj hu hv hu' hv'
        have hi' : i < r := mem_range.1 hi
        have hj' : j < r := mem_range.1 hj
        have e5 := cntA_inj ha hG₁ hi' hj' hu hu' e1 e3
        have e6 := cntA_inj hb hG₂ hi' hj' hv hv' e2 e4
        have hij : i = j := by
          rcases lt_trichotomy i j with h | h | h
          · exact absurd (by linarith) (hE i j h hj' (by linarith))
          · exact h
          · exact absurd (by linarith) (hE j i h hi' (by linarith))
        subst hij
        have eu : u = u' := by linarith
        have ev : v = v' := by linarith
        rw [eu, ev]
    simpa [card_product] using h
  have key := arith hg₁ hg₂ (Nat.lt_mul_div_succ _ hr).le (Nat.lt_mul_div_succ _ hr).le
    (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _) h1 h2 h3 h4
  rwa [card_product] at key

open scoped Classical in
/-- **The combinatorial lemma**, for the graph of a function `g` over a finite set `P`. -/
theorem key_finset {P U V G₁ G₂ : Finset ℝ} {g : ℝ → ℝ}
    (hmono : ∀ x ∈ P, ∀ y ∈ P, x < y → g x < g y)
    (hdist : ∀ x ∈ P, ∀ x' ∈ P, ∀ y ∈ P, ∀ y' ∈ P, x < x' → x < y → x' - x = y' - y →
      g x' - g x ≠ g y' - g y)
    (hG₁ : ∀ x ∈ P, ∀ u ∈ U, x + u ∈ G₁) (hG₂ : ∀ x ∈ P, ∀ v ∈ V, g x + v ∈ G₂) :
    (#P - 1) ^ 3 * (#U * #V) ≤ 32 * (#G₁ * #G₂) ^ 2 := by
  rcases Nat.eq_zero_or_pos #P with h0 | hpos
  · simp [h0]
  obtain ⟨r, hr⟩ : ∃ r, #P = r + 1 := ⟨#P - 1, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hr, Nat.add_sub_cancel]
  obtain ⟨a, a_mem, a_lt⟩ : ∃ a : ℕ → ℝ, (∀ i ≤ r, a i ∈ P) ∧
      ∀ i j, i < j → j ≤ r → a i < a j := by
    refine ⟨fun i => if h : i < r + 1 then P.orderEmbOfFin hr ⟨i, h⟩ else 0, ?_, ?_⟩
    · intro i hi
      change (if h : i < r + 1 then P.orderEmbOfFin hr ⟨i, h⟩ else 0) ∈ P
      rw [dite_eq_left (Nat.lt_succ_of_le hi)]
      exact P.orderEmbOfFin_mem hr _
    · intro i j hij hj
      change (if h : i < r + 1 then P.orderEmbOfFin hr ⟨i, h⟩ else 0) <
        (if h : j < r + 1 then P.orderEmbOfFin hr ⟨j, h⟩ else 0)
      rw [dite_eq_left (Nat.lt_succ_of_le (hij.le.trans hj)),
        dite_eq_left (Nat.lt_succ_of_le hj)]
      exact (P.orderEmbOfFin hr).strictMono (Fin.mk_lt_mk.2 hij)
  exact key_seq (a := a) (b := fun i => g (a i)) a_lt
    (fun i j hij hj => hmono _ (a_mem i (hij.le.trans hj)) _ (a_mem j hj) (a_lt i j hij hj))
    (fun i j hij hj h => hdist _ (a_mem i (hij.le.trans hj.le)) _ (a_mem (i + 1) (hij.trans hj))
      _ (a_mem j hj.le) _ (a_mem (j + 1) hj) (a_lt i (i + 1) (Nat.lt_succ_self i) (hij.trans hj))
      (a_lt i j hij hj.le) h)
    (fun i hi u hu => hG₁ _ (a_mem i hi) u hu) (fun i hi v hv => hG₂ _ (a_mem i hi) v hv)

end RareDistances.ENRElem
