/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import LeanPool.Shannon1949.Equivocation

/-!
# Perfect and ideal secrecy

Sections 10, 17 and 18 of the paper.

* `theorem6`: perfect secrecy holds if and only if `P_M(E) = P(E)` for all `M` and `E`.
* `card_le_card_of_perfect`: then there are at least as many keys as messages.
* `perfect_iff_latin_square`: when there are as many keys as messages and cryptograms, the perfect
  systems are the Latin squares with equally likely keys.
* `vernam_perfect`: the example of Fig. 5.
* `theorem12`: `T` is strongly ideal if and only if every `T_i⁻¹ T_j` preserves the probabilities
  of the messages.
* `theorem13`: if all messages are equally likely, any closed cipher is strongly ideal.
-/

@[expose] public section

open Finset Real

namespace Shannon1949

theorem toReal_ne_zero {α : Type*} {p : PMF α} {a : α} : (p a).toReal ≠ 0 ↔ a ∈ p.support := by
  rw [PMF.mem_support_iff, Ne, ENNReal.toReal_eq_zero_iff, or_iff_left (PMF.apply_ne_top p a)]

/-- All elements equally likely. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) <| by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)

theorem uniform_toReal {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    (uniform α a).toReal = (Fintype.card α : ℝ)⁻¹ := by
  simp [uniform]

namespace SecrecySystem

variable {M K E : Type*} (T : SecrecySystem M K E) (q : PMF M)

/-- `P_M(E)`: the total probability of the keys that encipher the message `m` into the
cryptogram `e` (p. 680). -/
noncomputable def likelihood (m : M) (e : E) : ℝ := prob T.key (fun k => T.enc k m) e

theorem likelihood_nonneg (m : M) (e : E) : 0 ≤ T.likelihood m e := prob_nonneg ..

section

variable [Fintype K] [Finite K]

omit [Finite K] in
theorem likelihood_eq [DecidableEq E] (m : M) (e : E) :
    T.likelihood m e = ∑ k with T.enc k m = e, (T.key k).toReal := by
  simp_rw [likelihood, ← prob_id T.key]
  exact prob_comp T.key id (fun k => T.enc k m) e

omit [Fintype K] in
theorem likelihood_ne_zero {m : M} {e : E} :
    T.likelihood m e ≠ 0 ↔ ∃ k ∈ T.key.support, T.enc k m = e := by
  let _ := Fintype.ofFinite K
  classical
  rw [likelihood_eq, Ne, sum_eq_zero_iff_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
  push Not
  exact exists_congr fun k => by rw [toReal_ne_zero, mem_filter]; simp [and_comm]

variable [Fintype M] [Finite M]

omit [Finite K] [Finite M] in
theorem prob_comp_space {α : Type*} [DecidableEq α] (f : K × M → α) (a : α) :
    prob (T.space q) f a =
      ∑ k, ∑ m, if f (k, m) = a then (T.key k).toReal * (q m).toReal else 0 := by
  rw [show f = fun p => f (p.1, p.2) from rfl, prob_comp (T.space q) (fun p => (p.1, p.2)) f,
    sum_filter, Fintype.sum_prod_type]
  simp_rw [prob_key_message]

omit [Fintype K] [Fintype M] in
/-- `P(M, E) = P(M) P_M(E)`. -/
theorem prob_message_crypt (m : M) (e : E) :
    prob (T.space q) (fun p => (p.2, T.crypt p)) (m, e) = (q m).toReal * T.likelihood m e := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  classical
  rw [prob_comp_space, likelihood_eq, sum_filter, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single m]
  · simp [crypt, mul_comm]
  · intro m' _ h
    simp [h]
  · simp

omit [Fintype K] in
/-- `P(E) = ∑ P(M) P_M(E)`. -/
theorem prob_crypt [Finite E] (e : E) :
    prob (T.space q) T.crypt e = ∑ m, (q m).toReal * T.likelihood m e := by
  let _ := Fintype.ofFinite K
  rw [← sum_prob_left (T.space q) Prod.snd T.crypt e]
  exact sum_congr rfl fun m _ => T.prob_message_crypt q m e

omit [Fintype K] [Fintype M] in
/-- `P(K, E) = P(K) P(T_K⁻¹ E)`. -/
theorem prob_key_crypt (k : K) (e : E) :
    prob (T.space q) (fun p => (p.1, T.crypt p)) (k, e) =
      (T.key k).toReal * prob q (T.enc k) e := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  classical
  have h : prob q (T.enc k) e = ∑ m, if T.enc k m = e then (q m).toReal else 0 := by
    rw [← sum_filter]
    simp_rw [← prob_id q]
    exact prob_comp q id (T.enc k) e
  rw [prob_comp_space, h, mul_sum, sum_eq_single k]
  · simp [crypt]
  · intro k' _ h
    simp [h]
  · simp

/-! ### Perfect secrecy -/

/-- Perfect secrecy (p. 679): "for all `E` the a posteriori probabilities are equal to the a priori
probabilities independently of the values of these". -/
def Perfect : Prop :=
  ∀ q : PMF M, ∀ e, prob (T.space q) T.crypt e ≠ 0 →
    ∀ m, post (T.space q) Prod.snd T.crypt e m = (q m).toReal

variable [Finite E] {T}

omit [Fintype K] [Fintype M] in
theorem perfect_iff_likelihood : T.Perfect ↔ ∀ m m' e, T.likelihood m e = T.likelihood m' e := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  constructor
  · intro h m₁ m₂ e
    have : Nonempty M := ⟨m₁⟩
    have key : ∀ m, T.likelihood m e = prob (T.space (uniform M)) T.crypt e := by
      intro m
      have hq : (uniform M m).toReal ≠ 0 := by simp [uniform_toReal]
      have hm := T.prob_message_crypt (uniform M) m e
      by_cases he : prob (T.space (uniform M)) T.crypt e = 0
      · have := (prob_pair_le_right (T.space (uniform M)) Prod.snd T.crypt m e).trans_eq he
        rw [hm] at this
        have h0 := le_antisymm this (mul_nonneg ENNReal.toReal_nonneg (T.likelihood_nonneg ..))
        rw [he, (mul_eq_zero.1 h0).resolve_left hq]
      · have := h (uniform M) e he m
        rw [post, hm, div_eq_iff he] at this
        exact mul_left_cancel₀ hq this
    rw [key, key]
  · intro h q e he m
    have hP : prob (T.space q) T.crypt e = T.likelihood m e := by
      rw [prob_crypt]
      simp_rw [h _ m]
      rw [← sum_mul, sum_toReal, one_mul]
    rw [post, prob_message_crypt, hP, mul_div_assoc, div_self (hP ▸ he), mul_one]

omit [Fintype K] [Fintype M] in
/-- **Theorem 6** (p. 680). A necessary and sufficient condition for perfect secrecy is that
`P_M(E) = P(E)` for all `M` and `E`. "That is, `P_M(E)` must be independent of `M`", which is
`perfect_iff_likelihood`. -/
theorem theorem6 : T.Perfect ↔
    ∀ (q : PMF M) (m : M) (e : E), T.likelihood m e = prob (T.space q) T.crypt e := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  rw [perfect_iff_likelihood]
  constructor
  · intro h q m e
    rw [prob_crypt]
    simp_rw [h _ m]
    rw [← sum_mul, sum_toReal, one_mul]
  · intro h m m' e
    have : Nonempty M := ⟨m⟩
    rw [h (uniform M), h (uniform M) m']

omit [Fintype K] [Fintype M] in
/-- "The number of different keys is at least as great as the number of `M`'s" (p. 681). Only keys
of positive probability count. -/
theorem card_le_card_of_perfect (h : T.Perfect) : Nat.card M ≤ T.key.support.ncard := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  rw [perfect_iff_likelihood] at h
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · simp
  obtain ⟨k₀, hk₀⟩ := T.key.support_nonempty
  have : ∀ m, ∃ k ∈ T.key.support, T.enc k m = T.enc k₀ m₀ := fun m => by
    rw [← likelihood_ne_zero, h m m₀, likelihood_ne_zero]
    exact ⟨k₀, hk₀, rfl⟩
  choose f hf hfe using this
  refine Nat.card_le_card_of_injective (fun m => (⟨f m, hf m⟩ : T.key.support)) fun m m' hm => ?_
  have hk : f m = f m' := congrArg Subtype.val hm
  exact (T.enc (f m)).injective ((hfe m).trans (by rw [hk, hfe m']))

omit [Fintype K] [Fintype M] in
/-- "Perfect systems in which the number of cryptograms, the number of messages, and the number of
keys are all equal are characterized by the properties that (1) each `M` is connected to each `E`
by exactly one line, (2) all keys are equally likely" (p. 681). The paper gives no proof. -/
theorem perfect_iff_latin_square (hME : Nat.card M = Nat.card E) (hKE : Nat.card K = Nat.card E) :
    T.Perfect ↔ (∀ m e, ∃! k, T.enc k m = e) ∧ ∀ k k', T.key k = T.key k' := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  classical
  rw [perfect_iff_likelihood]
  have hsurj : ∀ k, Function.Surjective (T.enc k) := fun k =>
    ((Nat.bijective_iff_injective_and_card _).2 ⟨(T.enc k).injective, hME⟩).2
  have single : ∀ {m e k}, (∀ k', T.enc k' m = e → k' = k) → T.enc k m = e →
      T.likelihood m e = (T.key k).toReal := by
    intro m e k h hk
    rw [likelihood_eq, show ({k' | T.enc k' m = e} : Finset K) = {k} by
      ext k'; simpa using ⟨h k', fun h => h ▸ hk⟩, sum_singleton]
  constructor
  · intro h
    have hex : ∀ m e, ∃! k, T.enc k m = e := by
      intro m
      have hs : Function.Surjective fun k => T.enc k m := fun e => by
        obtain ⟨k₀, hk₀⟩ := T.key.support_nonempty
        obtain ⟨m₀, hm₀⟩ := hsurj k₀ e
        have : T.likelihood m e ≠ 0 := by
          rw [h m m₀, likelihood_ne_zero]
          exact ⟨k₀, hk₀, hm₀⟩
        obtain ⟨k, _, hk⟩ := T.likelihood_ne_zero.1 this
        exact ⟨k, hk⟩
      have hb := (Nat.bijective_iff_surjective_and_card _).2 ⟨hs, hKE⟩
      exact fun e => hb.existsUnique e
    refine ⟨hex, fun k k' => ?_⟩
    obtain ⟨k₀, _⟩ := T.key.support_nonempty
    rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
    · have : Nat.card K = 0 := by rw [hKE, ← hME]; simp
      exact absurd this (Nat.card_pos_iff.2 ⟨⟨k₀⟩, inferInstance⟩).ne'
    · let e := T.enc k m₀
      obtain ⟨m', hm'⟩ := hsurj k' e
      have h1 := single (fun j hj => (hex m₀ e).unique hj rfl) rfl
      have h2 := single (fun j hj => (hex m' e).unique hj hm') hm'
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ← h1, ← h2]
      exact h m₀ m' e
  · rintro ⟨hex, hkey⟩ m m' e
    obtain ⟨k, hk, hu⟩ := hex m e
    obtain ⟨k', hk', hu'⟩ := hex m' e
    rw [single hu hk, single hu' hk', hkey k k']

/-- The system `T_i M_j = E_s` with `s = i + j` and equally likely keys (p. 681), on any finite
group; the example of the paper is `ZMod n`. -/
noncomputable def vernam (G : Type*) [AddGroup G] [Fintype G] : SecrecySystem G G G where
  enc k := addLeftEmbedding k
  key := uniform G

omit [Finite E] [Fintype K] [Fintype M] in
/-- The example is perfect, with as many keys as messages. -/
theorem vernam_perfect (G : Type*) [AddGroup G] [Fintype G] : (vernam G).Perfect :=
  (perfect_iff_latin_square rfl rfl).2
    ⟨fun m e => ⟨e - m, by simp [vernam], fun k hk => eq_sub_of_add_eq hk⟩, fun _ _ => rfl⟩

end

/-! ### Ideal secrecy -/

variable [Fintype M] [Fintype K] [Fintype E] [Finite M]

/-- "A strongly ideal system is one in which `H_E(K)` remains constant at `H(K)`" (p. 699). This
is the condition for one length of text. -/
def StronglyIdeal : Prop := T.keyEquivocation q = entropy (T.space q) Prod.fst

variable {T q}

omit [Fintype M] in
/-- "The a posteriori probability of each key is equal to its a priori probability" (p. 700): the
cryptograms have the same probabilities under every key. -/
theorem stronglyIdeal_iff : T.StronglyIdeal q ↔
    ∀ i ∈ T.key.support, ∀ j ∈ T.key.support, ∀ e, prob q (T.enc i) e = prob q (T.enc j) e := by
  let _ := Fintype.ofFinite M
  rw [StronglyIdeal, keyEquivocation, equivocation_eq_entropy_iff]
  simp_rw [prob_key_crypt, prob_key]
  constructor
  · intro h i hi j hj e
    rw [mul_left_cancel₀ (toReal_ne_zero.2 hi) (h i e),
      mul_left_cancel₀ (toReal_ne_zero.2 hj) (h j e)]
  · intro h k e
    by_cases hk : (T.key k).toReal = 0
    · simp [hk]
    · congr 1
      rw [← sum_prob_left (T.space q) Prod.fst T.crypt e]
      simp_rw [prob_key_crypt]
      rw [← one_mul (prob q (T.enc k) e), ← sum_toReal T.key, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : (T.key j).toReal = 0
      · simp [hj]
      · rw [h k (toReal_ne_zero.1 hk) j (toReal_ne_zero.1 hj)]

omit [Fintype M] in
/-- **Theorem 12** (p. 700). A necessary and sufficient condition that a closed system `T` be
strongly ideal is that, for any two keys, `T_i⁻¹ T_j` is a measure preserving transformation of the
message space into itself: if `m' = T_i⁻¹ T_j m`, then `m'` and `m` are equally likely. -/
theorem theorem12 (hT : ∀ k, Function.Surjective (T.enc k)) : T.StronglyIdeal q ↔
    ∀ i ∈ T.key.support, ∀ j ∈ T.key.support, ∀ m m', T.enc i m' = T.enc j m → q m' = q m := by
  let _ := Fintype.ofFinite M
  classical
  have hp : ∀ k m, prob q (T.enc k) (T.enc k m) = (q m).toReal := fun k m => by
    have := prob_comp q id (T.enc k) (T.enc k m)
    simp only [id, (T.enc k).injective.eq_iff, prob_id] at this
    refine this.trans ?_
    rw [sum_filter, sum_ite_eq' univ m, ite_eq_left (mem_univ m)]
  rw [stronglyIdeal_iff]
  constructor
  · intro h i hi j hj m m' hm
    have := h i hi j hj (T.enc j m)
    rw [hp, ← hm, hp] at this
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 this
  · intro h i hi j hj e
    obtain ⟨m, rfl⟩ := hT j e
    obtain ⟨m', hm'⟩ := hT i (T.enc j m)
    rw [hp, ← hm', hp, h i hi j hj m m' hm']

omit [Fintype M] in
/-- **Theorem 13** (p. 700). If all messages are equally likely, as they are when the letters are
equally likely and independent, any closed cipher is strongly ideal. -/
theorem theorem13 (hT : ∀ k, Function.Surjective (T.enc k)) (hq : ∀ m m', q m = q m') :
    T.StronglyIdeal q :=
  (theorem12 hT).2 fun _ _ _ _ m m' _ => hq m' m

end SecrecySystem

end Shannon1949
