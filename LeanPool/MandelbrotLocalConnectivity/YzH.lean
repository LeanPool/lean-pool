/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Basic
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Push
meta import Mathlib.Tactic.Ring

/-! # Tableaux: the critical rings have enough descendants

Pure combinatorics of an array `a i n` ("the point `i` of the critical orbit is in the critical
piece of depth `n`") with Milnor's three rules [Milnor, *Local connectivity of Julia sets*,
math/9207220, section 1]. Paper proof: `notes-review/Yoccoz-proof.md`, section 7.
* `Tab a`: the rules; `Ch a n k`: the ring of depth `n + k` is a child of the ring of depth `n`;
* `Tab.two_of_ex`, `Tab.ex_child`, `Tab.two_of_not_ex`: Milnor's Lemma 1;
* `Tab.div`: **if the tableau is recurrent and not periodic, the sum of `2^{-generation}` over the
  descendants of a ring diverges**. -/

@[expose] public section

open Set Filter

namespace MLC.Yoc

/--
the ring of depth `n + k` is a child of that of depth `n`: `f^k` maps it onto the ring of depth
`n`, and on the way it does not meet the critical pieces
-/
def Ch (a : ℕ → ℕ → Prop) (n k : ℕ) : Prop :=
  0 < k ∧ a k (n + 1) ∧ ∀ j, 0 < j → j < k → ¬a j (n + k - j)

/-- the tableau rules -/
structure Tab (a : ℕ → ℕ → Prop) : Prop where
  zero : ∀ n, a 0 n
  anti : ∀ {i m n}, m ≤ n → a i n → a i m
  copy : ∀ {i j n}, a i (n + j) → (a (i + j) n ↔ a j n)
  semi : ∀ {i k n}, Ch a n k → a i (n + k) → ¬ a i (n + k + 1) → ¬ a (i + k) (n + 1)
  recur : ∀ n, ∃ i, 0 < i ∧ a i n
  nonper : ∀ i, 0 < i → ∃ n, ¬ a i n

/-- a ring without points of the critical orbit -/
def Exc (a : ℕ → ℕ → Prop) (n : ℕ) : Prop := ∀ i, a i n → a i (n + 1)

/-- descendants of `n₀` of generation `g` -/
inductive Dsc (a : ℕ → ℕ → Prop) (n₀ : ℕ) : ℕ → ℕ → Prop
  | zero : Dsc a n₀ 0 n₀
  | succ {g m k : ℕ} : Dsc a n₀ g m → Ch a m k → Dsc a n₀ (g + 1) (m + k)

variable {a : ℕ → ℕ → Prop} {n k : ℕ}

namespace Tab
variable (T : Tab a)
include T

/-- the parent is determined by the child -/
lemma parent {n' k' : ℕ} (h : Ch a n k) (h' : Ch a n' k') (e : n + k = n' + k') :
    n = n' ∧ k = k' := by
  rcases lt_trichotomy k k' with h1 | h1 | h1
  · exact absurd (T.anti (by omega) h.2.1) (h'.2.2 k h.1 h1)
  · exact ⟨by omega, h1⟩
  · exact absurd (T.anti (by omega) h'.2.1) (h.2.2 k' h'.1 h1)

lemma far (B n : ℕ) : ∃ i, B < i ∧ a i n := by
  have : ∀ᶠ m in atTop, ∀ i ∈ {i | i ≤ B}, 0 < i → ¬ a i m := by
    refine (eventually_all_finite (finite_le_nat B)).2 fun i _ => ?_
    by_cases hi : 0 < i
    · obtain ⟨m, hm⟩ := T.nonper i hi
      filter_upwards [eventually_ge_atTop m] with m' h _ h' using hm (T.anti h h')
    · exact Eventually.of_forall fun m h => (hi h).elim
  obtain ⟨m, h1, h2⟩ := (this.and (eventually_ge_atTop n)).exists
  obtain ⟨i, hi, hi'⟩ := T.recur m
  exact ⟨i, not_le.1 fun h => h1 i h hi hi', T.anti h2 hi'⟩

/--
march to the right at depth `n` until the next critical ring, then down along the diagonal
-/
lemma march {C : ℕ} (h : ∀ j, 0 < j → j ≤ C → ¬a j (n + C + 1 - j)) :
    ∃ m, C < m ∧ Ch a n m := by
  classical
  have hex := T.far C (n + 1)
  refine
    ⟨Nat.find hex, (Nat.find_spec hex).1,
      ⟨by have := (Nat.find_spec hex).1; omega, (Nat.find_spec hex).2, fun j h1 h2 h3 =>
        ?_⟩⟩
  have h4 := (Nat.find_spec hex).1
  by_cases hj : j ≤ C
  · exact h j h1 hj (T.anti (by omega) h3)
  · exact Nat.find_min hex h2 ⟨by omega, T.anti (by omega) h3⟩

lemma child (n : ℕ) : ∃ k, Ch a n k := by
  obtain ⟨m, -, h⟩ := T.march (n := n) (C := 0) fun j h1 h2 => by omega
  exact ⟨m, h⟩

/-- an excellent ring has two children -/
theorem two_of_ex (hE : Exc a n) : ∃ k k', k < k' ∧ Ch a n k ∧ Ch a n k' := by
  classical
  have hex := T.far 0 (n + 1)
  obtain ⟨hk0, hk1⟩ := Nat.find_spec hex
  have hmin : ∀ j, 0 < j → j < Nat.find hex → ¬a j n := fun j h1 h2 h3 =>
    Nat.find_min hex h2 ⟨h1, hE j h3⟩
  set k := Nat.find hex with hk
  have hCh : Ch a n k :=
    ⟨hk0, hk1, fun j h1 h2 h3 => hmin j h1 h2 (T.anti (by omega) h3)⟩
      -- the semicritical depth `d` of the column `k`
  have hd := T.nonper k hk0
  obtain ⟨d, hd1, hd2⟩ : ∃ d, a k d ∧ ¬a k (d + 1) :=
    by
    have h1 := Nat.find_spec hd
    have h2 : Nat.find hd ≠ 0 := fun h => h1 (h ▸ T.anti (Nat.zero_le _) hk1)
    refine
      ⟨Nat.find hd - 1, not_not.1 (Nat.find_min hd (by omega)), by
        rwa [Nat.sub_add_cancel (by omega)]⟩
  have hdn : n < d := by by_contra h; exact hd2 (T.anti (by omega) hk1)
  set L := d + k with hL
  have hSC :
    ∀ u, 1 ≤ u → u * k + n ≤ L → a (u * k) (L - u * k) ∧ ¬a (u * k) (L - u * k + 1) :=
    fun u hu => by
    induction u, hu using Nat.le_induction with
    | base => intro _; rw [one_mul, hL, Nat.add_sub_cancel]; exact ⟨hd1, hd2⟩
    | succ u hu ih =>
      intro h
      rw [add_mul, one_mul] at h ⊢
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨D, hD⟩ : ∃ D, L - u * k = D + k := ⟨L - u * k - k, by omega⟩
      have hDn : n ≤ D := by omega
      have hDd : D < d := by have := Nat.le_mul_of_pos_left k (show 0 < u by omega); omega
      rw [show L - (u * k + k) = D by omega]
      rw [hD] at h1 h2
      exact
        ⟨(T.copy h1).2 (T.anti hDd.le hd1),
          T.semi
            ⟨hk0, T.anti hDd hd1, fun j h3 h4 h5 => hmin j h3 h4 (T.anti (by omega) h5)⟩ h1
            h2⟩
          -- the last multiple of `k`
  obtain ⟨v, s, hv, hs0, hs, hvs⟩ : ∃ v s, 1 ≤ v ∧ 0 < s ∧ s < k ∧ L = n + (v * k + s) :=
    by
    have h1 := Nat.div_add_mod' (L - n) k
    have h2 := Nat.mod_lt (L - n) hk0
    have hv : 1 ≤ (L - n) / k := (Nat.one_le_div_iff hk0).2 (by omega)
    refine ⟨(L - n) / k, (L - n) % k, hv, ?_, h2, by omega⟩
    by_contra h0
    obtain ⟨h3, h4⟩ := hSC _ hv (by omega)
    rw [show L - (L - n) / k * k = n by omega] at h3 h4
    exact h4 (hE _ h3)
  obtain ⟨m, hm, hm'⟩ :=
    T.march (n := n) (C := v * k + s) fun j h1 h2 h3 =>
      by
      rw [show n + (v * k + s) + 1 - j = L - j + 1 by omega] at h3
      have h4 := Nat.div_add_mod' j k
      have h5 := Nat.mod_lt j hk0
      set u := j / k with hu
      set e := j % k with he
      have h8 : ∀ hu0 : 1 ≤ u, a (u * k) (L - u * k) ∧ ¬a (u * k) (L - u * k + 1) :=
        fun hu0 => hSC u hu0 (by omega)
      rcases Nat.eq_zero_or_pos e with h6 | h6
      · have hu0 : 1 ≤ u := by
          by_contra h; have : u = 0 := Nat.lt_one_iff.1 (not_le.1 h)
          rw [this] at h4; omega
        have h7 := (h8 hu0).2
        rw [show u * k = j by omega] at h7
        exact h7 h3
      · have h7 : a (u * k) (L - j + e) :=
          by
          rcases Nat.eq_zero_or_pos u with h | h
          · rw [h, zero_mul]; exact T.zero _
          · rw [show L - j + e = L - u * k by omega]; exact (h8 h).1
        have h9 := (T.copy h7).1 (by rw [h4]; exact T.anti (Nat.le_succ _) h3)
        exact hmin e h6 h5 (T.anti (by omega) h9)
  exact ⟨k, m, by have := Nat.le_mul_of_pos_left k (show 0 < v by omega); omega, hCh, hm'⟩

omit T in
/-- the children of an excellent ring are excellent -/
theorem ex_child (T : Tab a) (hE : Exc a n) (h : Ch a n k) : Exc a (n + k) := fun i hi => by
  by_contra h1
  exact T.semi h hi h1 (hE _ ((T.copy hi).2 (T.anti (Nat.le_succ n) h.2.1)))

/-- **only children are excellent** -/
theorem two_of_not_ex (h : Ch a n k) (hE : ¬Exc a (n + k)) : ∃ k', k < k' ∧ Ch a n k' := by
  classical
  have hex : ∃ i, a i (n + k) ∧ ¬a i (n + k + 1) := by
    unfold Exc at hE; push Not at hE
    exact hE
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
  set i := Nat.find hex with hi
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 => h2 (h0 ▸ T.zero _)
  have hk0 := h.1
  obtain ⟨m, hm, hm'⟩ :=
    T.march (n := n) (C := i + k) fun j h3 h4 h5 =>
      by
      rcases lt_trichotomy j i with h6 | h6 | h6
      · obtain ⟨e, he⟩ : ∃ e, i = j + e := ⟨i - j, by omega⟩
        have e1 := T.copy (i := j) (j := e) (n := n + k + 1) (T.anti (by omega) h5)
        have e2 := T.copy (i := j) (j := e) (n := n + k) (T.anti (by omega) h5)
        rw [← he] at e1 e2
        exact hmin e (by omega) ⟨e2.1 h1, fun h => h2 (e1.2 h)⟩
      · rw [h6, show n + (i + k) + 1 - i = n + k + 1 by omega] at h5; exact h2 h5
      · rcases h4.eq_or_lt with h7 | h7
        · rw [h7, show n + (i + k) + 1 - (i + k) = n + 1 by omega] at h5
          exact T.semi h h1 h2 h5
        · obtain ⟨e, he⟩ : ∃ e, j = i + e := ⟨j - i, by omega⟩
          have h8 :=
            (T.copy (i := i) (j := e) (n := n + k - e)
                  (by rw [show n + k - e + e = n + k by omega]; exact h1)).1
              (by rw [← he]; exact T.anti (by omega) h5)
          exact h.2.2 e (by omega) (by omega) h8
  exact ⟨m, by omega, hm'⟩

omit T in
lemma _root_.MLC.Yoc.Dsc.ge {n₀ g m : ℕ} (h : Dsc a n₀ g m) : n₀ + g ≤ m := by
  induction h with
  | zero => exact le_rfl
  | succ _ h2 ih => have := h2.1; omega

omit T in
lemma _root_.MLC.Yoc.Dsc.trans {n₀ g m g' m' : ℕ} (h : Dsc a n₀ g m) (h' : Dsc a m g' m') :
    Dsc a n₀ (g + g') m' := by
  induction h' with
  | zero => exact h
  | succ _ h2 ih => exact ih.succ h2

/-- the generation is determined by the depth -/
theorem gen {n₀ g m g' : ℕ} (h : Dsc a n₀ g m) (h' : Dsc a n₀ g' m) : g = g' := by
  induction h generalizing g' with
  | zero =>
    have := h'.ge; omega
  | @succ g m k h1 h2 ih =>
    generalize hq : m + k = q at h'
    cases h' with
    | zero => have := h1.ge; have := h2.1; omega
    | @succ g₁ m₁ k₁ h3 h4 =>
      obtain ⟨rfl, rfl⟩ := T.parent h2 h4 hq
      rw [ih h3]

/--
a ring all of whose descendants have two children has `2^i` descendants of generation `i` -/
lemma many {e : ℕ} (h : ∀ i m, Dsc a e i m → ∃ k k', k < k' ∧ Ch a m k ∧ Ch a m k')
    (i : ℕ) : ∃ B : Finset ℕ, (∀ m ∈ B, Dsc a e i m) ∧ B.card = 2 ^ i := by
  classical
    induction i with
  | zero =>
    exact
      ⟨{ e }, by simp only [Finset.mem_singleton]; rintro m rfl; exact Dsc.zero, by simp⟩
  | succ i ih =>
    obtain ⟨B, hB, hc⟩ := ih
    choose! k k' hk1 hk2 hk3 using h i
    let F : ℕ × Bool → ℕ := fun q => q.1 + (if q.2 then k q.1 else k' q.1)
    have hF :
      ∀ q ∈ B ×ˢ (Finset.univ : Finset Bool), Ch a q.1 (if q.2 then k q.1 else k' q.1) :=
      fun q hq => by
      have := hB _ (Finset.mem_product.1 hq).1
      split_ifs
      exacts [hk2 _ this, hk3 _ this]
    refine ⟨(B ×ˢ Finset.univ).image F, fun m hm => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
      exact (hB _ (Finset.mem_product.1 hq).1).succ (hF q hq)
    · rw [Finset.card_image_of_injOn, Finset.card_product, hc]
      · simp [pow_succ]
      · rintro ⟨m, b⟩ hq ⟨m', b'⟩ hq' e
        obtain ⟨h1, h2⟩ := T.parent (hF _ hq) (hF _ hq') e
        simp only at h1 h2
        subst h1
        have := hk1 m (hB _ (Finset.mem_product.1 hq).1)
        cases b <;> cases b' <;> simp at h2 ⊢ <;> omega

/-- a descendant all of whose descendants have two children -/
lemma root (n₀ : ℕ) :
    ∃ g e, Dsc a n₀ g e ∧ ∀ i m, Dsc a e i m → ∃ k k', k < k' ∧ Ch a m k ∧ Ch a m k' :=
  by
  by_cases h : ∀ i m, Dsc a n₀ i m → ∃ k k', k < k' ∧ Ch a m k ∧ Ch a m k'
  · exact ⟨0, n₀, Dsc.zero, h⟩
  · push Not at h
    obtain ⟨g, m, hm, h1⟩ := h
    obtain ⟨k, hk⟩ := T.child m
    have hE : Exc a (m + k) := by
      by_contra hE
      obtain ⟨k', h2, h3⟩ := T.two_of_not_ex hk hE
      exact h1 k k' h2 hk h3
    refine ⟨g + 1, m + k, hm.succ hk, fun i m' h2 => T.two_of_ex ?_⟩
    induction h2 with
    | zero => exact hE
    | succ _ h4 ih => exact ex_child T ih h4

/-- **the sum over the descendants diverges** -/
theorem div (n₀ : ℕ) {N : ℕ → ℕ} (hN : ∀ g k, Dsc a n₀ (g + 1) (n₀ + k + 1) → N k = 2 ^ g) :
    ¬Summable fun k : {k | ∃ g, Dsc a n₀ (g + 1) (n₀ + k + 1)} => (1 : ℝ) / N k := by
  classical
  intro hs
  obtain ⟨g₀, e, he, h2⟩ := T.root n₀
  set S : Set ℕ := {k | ∃ g, Dsc a n₀ (g + 1) (n₀ + k + 1)} with hS
  have hs' : Summable (S.indicator fun k => (1 : ℝ) / N k) :=
    summable_subtype_iff_indicator.1 hs
  have h0 : ∀ k, 0 ≤ S.indicator (fun k => (1 : ℝ) / N k) k := fun k =>
    indicator_nonneg (fun _ _ => by positivity) k
  choose B hB hc using T.many h2
  have hD : ∀ i, ∀ m ∈ B (i + 1), Dsc a n₀ (g₀ + i + 1) (n₀ + (m - (n₀ + 1)) + 1) :=
    fun i m hm => by
    have h3 := he.trans (hB _ m hm)
    have := h3.ge
    rw [show n₀ + (m - (n₀ + 1)) + 1 = m by omega]; exact h3
  let C : ℕ → Finset ℕ := fun i => (B (i + 1)).image fun m => m - (n₀ + 1)
  have hsum : ∀ i, 2 / (2 : ℝ) ^ g₀ ≤ ∑ k ∈ C i, S.indicator (fun k => (1 : ℝ) / N k) k :=
    fun i =>
    by
    have h3 : ∀ k ∈ C i, S.indicator (fun k => (1 : ℝ) / N k) k = 1 / 2 ^ (g₀ + i) :=
      fun k hk => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
      have h4 := hD i m hm
      rw [indicator_of_mem (show m - (n₀ + 1) ∈ S from ⟨_, h4⟩), hN _ _ h4]; push_cast; rfl
    have h5 : (C i).card = 2 ^ (i + 1) :=
      by
      rw [Finset.card_image_of_injOn, hc]
      intro m hm m' hm' e'
      have := (he.trans (hB _ m hm)).ge; have := (he.trans (hB _ m' hm')).ge
      simp only at e'; omega
    rw [Finset.sum_congr rfl h3, Finset.sum_const, h5, nsmul_eq_mul]
    push_cast
    refine le_of_eq ?_
    rw [pow_add (2 : ℝ) g₀ i, pow_succ]; field_simp
  obtain ⟨M, hM⟩ :=
    exists_nat_gt ((∑' k, S.indicator (fun k => (1 : ℝ) / N k) k) / (2 / (2 : ℝ) ^ g₀))
  rw [div_lt_iff₀ (by positivity)] at hM
  have h6 :
    (M : ℝ) * (2 / (2 : ℝ) ^ g₀) ≤
      ∑ k ∈ (Finset.range M).biUnion C, S.indicator (fun k => (1 : ℝ) / N k) k :=
    by
    rw [Finset.sum_biUnion]
    · calc
        (M : ℝ) * (2 / (2 : ℝ) ^ g₀) = ∑ _i ∈ Finset.range M, 2 / (2 : ℝ) ^ g₀ := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => hsum i
    · intro i _ j _ hij
      refine Finset.disjoint_left.2 fun k hk hk' => hij ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨m', hm', e'⟩ := Finset.mem_image.1 hk'
      have h7 := hD j m' hm'
      rw [e'] at h7
      have := T.gen (hD i m hm) h7
      omega
  exact absurd (h6.trans (hs'.sum_le_tsum _ fun k _ => h0 k)) (not_le.2 hM)

end Tab
end MLC.Yoc
