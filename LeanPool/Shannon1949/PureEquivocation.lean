/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import LeanPool.Shannon1949.Pure
public import LeanPool.Shannon1949.Secrecy

/-!
# Pure ciphers and the cryptanalyst

* `theorem4` (p. 676): "any key choice leads to the same cryptanalytic problem in a pure cipher".
* `theorem11` (p. 689): the equivocation of the key of a pure cipher.
-/

@[expose] public section

open Finset Real

namespace Shannon1949.SecrecySystem

variable {M K E : Type*} [Fintype K] [Finite K] [Finite M] {T : SecrecySystem M K E}

omit [Fintype K] [Finite K] [Finite M] in
theorem likelihood_eq_law (m : M) (e : E) : T.likelihood m e = prob T.law (fun a => a m) e := by
  rw [law, prob_map]
  rfl

omit [Fintype K] [Finite M] in
theorem likelihood_eq_zero {m m' : M} (hm : m' ∉ T.messageClass m) {e : E}
    (he : e ∈ T.cryptogramClass m) : T.likelihood m' e = 0 := by
  let _ := Fintype.ofFinite K
  classical
  rw [likelihood_eq_law, prob, PMF.map_apply, ENNReal.toReal_eq_zero_iff]
  refine Or.inl (tsum_eq_zero_iff.2 fun a => ?_)
  rw [ite_eq_right_iff]
  rintro rfl
  by_contra h0
  obtain ⟨b, hb, hbe⟩ := he
  exact hm ⟨a, h0, b, hb, hbe.symm⟩

omit [Fintype K] [Finite M] in
/-- A message of a class goes to all the cryptograms of the class with the same probability. -/
theorem IsPure.likelihood_const (h : T.IsPure) {m m' : M} (hm : m' ∈ T.messageClass m) {e e' : E}
    (he : e ∈ T.cryptogramClass m) (he' : e' ∈ T.cryptogramClass m) :
    T.likelihood m' e = T.likelihood m' e' := by
  let _ := Fintype.ofFinite K
  obtain ⟨c, hc⟩ := T.trans_nonempty
  have hcl : T.cryptogramClass m = T.cryptogramClass m' := by
    rw [h.cryptogramClass_eq hc, h.cryptogramClass_eq hc, h.messageClass_eq_of_mem hm]
  rw [hcl] at he he'
  obtain ⟨b, hb, rfl⟩ := he
  obtain ⟨a, ha, rfl⟩ := he'
  obtain ⟨φ, hφ, hlaw⟩ := theorem5.1 h a ha b hb
  rw [likelihood_eq_law, likelihood_eq_law]
  conv_rhs => rw [← hlaw, prob_map]
  refine prob_congr _ fun c hc => ?_
  obtain ⟨x, hx, hφx⟩ := hφ c hc m'
  rw [hφx, a.injective.eq_iff, ← hx, b.injective.eq_iff]

omit [Fintype K] [Finite M] in
/-- The probability that a message goes to a cryptogram of its class is `1 / φ`, where `φ` is the
number of messages in the class. -/
theorem IsPure.likelihood_eq [Finite E] (h : T.IsPure) {m m' : M} (hm : m' ∈ T.messageClass m)
    {e : E} (he : e ∈ T.cryptogramClass m) :
    T.likelihood m' e = ((T.messageClass m).ncard : ℝ)⁻¹ := by
  let _ := Fintype.ofFinite K
  classical
  have := Fintype.ofFinite E
  obtain ⟨a, ha⟩ := T.trans_nonempty
  have hsum : ∑ e', T.likelihood m' e' = 1 := sum_prob T.key fun k => T.enc k m'
  have hcl : T.messageClass m' = T.messageClass m := h.messageClass_eq_of_mem hm
  have hzero : ∀ e' ∉ T.cryptogramClass m, T.likelihood m' e' = 0 := by
    intro e' he'
    rw [h.cryptogramClass_eq ha, ← hcl, ← h.cryptogramClass_eq ha] at he'
    rw [likelihood_eq_law, prob, PMF.map_apply, ENNReal.toReal_eq_zero_iff]
    refine Or.inl (tsum_eq_zero_iff.2 fun b => ?_)
    rw [ite_eq_right_iff]
    rintro rfl
    by_contra h0
    exact he' ⟨b, h0, rfl⟩
  have hcard : (T.messageClass m).ncard = #{e' | e' ∈ T.cryptogramClass m} := by
    rw [← Set.ncard_image_of_injective _ a.injective, ← h.cryptogramClass_eq ha,
      ← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  rw [← sum_subset (subset_univ ({e' | e' ∈ T.cryptogramClass m} : Finset E)) fun e' _ he' =>
    hzero e' (by simpa using he'), sum_congr rfl fun e' he' =>
    h.likelihood_const hm (mem_filter.1 he').2 he, sum_const, nsmul_eq_mul, ← hcard] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

variable [Fintype M] [Fintype E] [Finite E] (q : PMF M)

/-! ### Theorem 4 -/

omit [Fintype K] [Fintype M] [Fintype E] in
/-- `P(T_i, E) = P(T_i) P(T_i⁻¹ E)`, where the key is identified with its transformation. -/
theorem prob_trans_crypt (t : M ↪ E) (e : E) :
    prob (T.space q) (fun p => (T.enc p.1, T.crypt p)) (t, e) = (T.law t).toReal * prob q t e := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite E
  classical
  let T₀ : SecrecySystem M (M ↪ E) E := ⟨id, T.law⟩
  have hs : (T.space q).map (Prod.map T.enc id) = T₀.space q := by
    simp only [space, indep, T₀, law, PMF.map_bind, PMF.map_comp, PMF.bind_map]
    rfl
  have := T₀.prob_key_crypt q t e
  rw [← hs, prob_map] at this
  exact this

omit [Fintype K] [Fintype M] [Fintype E] [Finite E] [Finite M] in
theorem IsPure.likelihood_eq_of_trans (h : T.IsPure) {a b : M ↪ E} (ha : a ∈ T.trans)
    (hb : b ∈ T.trans) (m m' : M) : T.likelihood m' (a m) = T.likelihood m' (b m) := by
  by_cases hm : m' ∈ T.messageClass m
  · exact h.likelihood_const hm ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  · rw [likelihood_eq_zero hm ⟨a, ha, rfl⟩, likelihood_eq_zero hm ⟨b, hb, rfl⟩]

omit [Fintype K] [Fintype M] [Fintype E] in
/-- **Theorem 4** (p. 676). In a pure system the a posteriori probabilities of the messages are
independent of the key that is chosen. Those of the keys are the same in value, but undergo a
permutation with a different key choice.

Here `m` is the message that was sent, and `a` and `b` are two choices of the key. -/
theorem theorem4 (h : T.IsPure) (m : M) {a b : M ↪ E} (ha : a ∈ T.trans) (hb : b ∈ T.trans) :
    (∀ m', post (T.space q) Prod.snd T.crypt (a m) m' =
      post (T.space q) Prod.snd T.crypt (b m) m') ∧
    ∃ σ : Equiv.Perm T.trans, ∀ t : T.trans,
      post (T.space q) (fun p => T.enc p.1) T.crypt (a m) t =
        post (T.space q) (fun p => T.enc p.1) T.crypt (b m) (σ t) := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite E
  have hE : prob (T.space q) T.crypt (a m) = prob (T.space q) T.crypt (b m) := by
    rw [prob_crypt, prob_crypt]
    exact sum_congr rfl fun m' _ => by rw [h.likelihood_eq_of_trans ha hb]
  constructor
  · intro m'
    rw [post, post, prob_message_crypt, prob_message_crypt, hE, h.likelihood_eq_of_trans ha hb]
  · refine ⟨(h.groupEquiv ha).symm.trans (h.groupEquiv hb), fun t => ?_⟩
    obtain ⟨g, rfl⟩ := (h.groupEquiv ha).surjective t
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, post, post, hE, prob_trans_crypt,
      prob_trans_crypt, h.uniform _ (h.groupEquiv ha g).property _ (h.groupEquiv hb g).property]
    congr 2
    refine prob_congr _ fun x _ => ?_
    rw [h.groupEquiv_apply, h.groupEquiv_apply, a.injective.eq_iff, b.injective.eq_iff]

/-! ### Theorem 11 -/

open Classical in
/-- `P(C)`, the probability that the message is in the class `C`. -/
noncomputable def classProb (C : Set M) : ℝ := ∑ m with m ∈ C, (q m).toReal

omit [Fintype K] [Fintype E] in
/-- "The probability of each `E` in `C_i'` is the same", `P(C_i) / φ_i` (p. 689). -/
theorem IsPure.prob_crypt_eq (h : T.IsPure) {m : M} {e : E} (he : e ∈ T.cryptogramClass m) :
    prob (T.space q) T.crypt e = classProb q (T.messageClass m) / (T.messageClass m).ncard := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite E
  classical
  rw [prob_crypt, classProb, sum_div, sum_filter]
  refine sum_congr rfl fun m' _ => ?_
  split_ifs with hm
  · rw [h.likelihood_eq hm he, div_eq_mul_inv]
  · rw [likelihood_eq_zero hm he, mul_zero]

open Classical in
/-- **Theorem 11** (p. 689). For a pure cipher
`H_E(K) = H(K) + H(M) + ∑ P(C_i) log (P(C_i) / φ_i)`, where the sum is over the residue classes of
messages and `φ_i` is the number of messages in `C_i`. -/
theorem theorem11 (h : T.IsPure) : T.keyEquivocation q =
    entropy (T.space q) Prod.fst + entropy (T.space q) Prod.snd +
      ∑ C ∈ univ.image T.messageClass, classProb q C * log (classProb q C / C.ncard) := by
  have hE : entropy (T.space q) T.crypt =
      -∑ C ∈ univ.image T.messageClass, classProb q C * log (classProb q C / C.ncard) := by
    let F : Set M → ℝ := fun C => log (classProb q C / C.ncard)
    have h1 : ∑ e, prob (T.space q) T.crypt e * log (prob (T.space q) T.crypt e) =
        ∑ m, (q m).toReal * F (T.messageClass m) := by
      have : ∀ e, prob (T.space q) T.crypt e * log (prob (T.space q) T.crypt e) =
          ∑ m, (q m).toReal * T.likelihood m e * F (T.messageClass m) := by
        intro e
        conv_lhs => enter [1]; rw [prob_crypt]
        rw [sum_mul]
        refine sum_congr rfl fun m _ => ?_
        by_cases h0 : T.likelihood m e = 0
        · simp [h0]
        · obtain ⟨k, hk, hke⟩ := T.likelihood_ne_zero.1 h0
          rw [h.prob_crypt_eq q (m := m) ⟨T.enc k, mem_trans.2 ⟨k, hk, rfl⟩, hke⟩]
      simp_rw [this]
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [← sum_mul, ← mul_sum, show ∑ e, T.likelihood m e = 1 from
        sum_prob T.key fun k => T.enc k m, mul_one]
    rw [entropy, h1, ← sum_fiberwise_of_maps_to (g := T.messageClass)
      (t := univ.image T.messageClass) fun m _ => mem_image_of_mem _ (mem_univ m)]
    congr 1
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨m₀, _, rfl⟩ := mem_image.1 hC
    rw [classProb, sum_mul]
    refine sum_congr ?_ fun m hm => ?_
    · ext m
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun hm => hm ▸ ?_, fun hm => h.messageClass_eq_of_mem hm⟩
      obtain ⟨a, ha⟩ := T.trans_nonempty
      exact ⟨a, ha, a, ha, rfl⟩
    · rw [← h.messageClass_eq_of_mem (mem_filter.1 hm).2]
      rfl
  rw [equivocation_key, hE]
  ring

end Shannon1949.SecrecySystem
