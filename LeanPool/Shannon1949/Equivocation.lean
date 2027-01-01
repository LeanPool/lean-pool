/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import LeanPool.Shannon1949.Model

/-!
# Equivocation

Sections 11 and 12 of the paper. A message `M` and a key `K` are drawn independently, and `E` is
the cryptogram. `H_E(K)` and `H_E(M)` measure how uncertain the key and the message remain for
somebody who has intercepted `E` and has unlimited computing power.

* `equivocation_key`: `H_E(K) = H(M) + H(K) - H(E)`.
* `entropy_sub_equivocation_le`: in a closed system the decrease in the equivocation of the key is
  at most the redundancy of the language.
* `theorem7_key`, `theorem7_message`, `theorem7_le`: intercepting more never increases the
  equivocation, and `H_E(M) ≤ H_E(K)`.
* `theorem8`: enciphering a second time never decreases the equivocation of the message.
* `theorem9_key`, `theorem9_message`, `theorem10_key`, `theorem10_message`: weighted sums of
  systems and of languages.

Theorem 11 is in `Shannon1949.PureEquivocation`.
-/

@[expose] public section

open Finset Real

namespace Shannon1949.SecrecySystem

variable {M K E M' K' : Type*} [Fintype M] [Fintype K] [Fintype E] [Fintype M'] [Fintype K']

omit [Fintype M] [Fintype K] [Fintype E] in
/-- A key and a message, drawn independently: the key with the probabilities of the system, the
message with those of the language `q`. -/
noncomputable def space (T : SecrecySystem M K E) (q : PMF M) : PMF (K × M) := indep T.key q

/-- The cryptogram. -/
def crypt (T : SecrecySystem M K E) (p : K × M) : E := T.enc p.1 p.2

variable (T : SecrecySystem M K E) (q : PMF M)

/-- `H_E(K)`, the equivocation of the key. -/
noncomputable def keyEquivocation : ℝ := equivocation (T.space q) Prod.fst T.crypt

/-- `H_E(M)`, the equivocation of the message. -/
noncomputable def messageEquivocation : ℝ := equivocation (T.space q) Prod.snd T.crypt

omit [Fintype M] [Fintype K] [Fintype E] in
theorem map_fst_space : (T.space q).map Prod.fst = T.key := by
  simp only [space, indep, PMF.map_bind, PMF.map_comp]
  exact (congrArg _ (funext fun a => PMF.map_const _ _)).trans (PMF.bind_pure _)

omit [Fintype M] [Fintype K] [Fintype E] in
theorem map_snd_space : (T.space q).map Prod.snd = q := by
  simp only [space, indep, PMF.map_bind, PMF.map_comp]
  exact (congrArg _ (funext fun a => PMF.map_id _)).trans (PMF.bind_const _ _)

omit [Fintype M] [Fintype K] [Fintype E] in
theorem prob_key (k : K) : prob (T.space q) Prod.fst k = (T.key k).toReal := by
  rw [prob, map_fst_space]

omit [Fintype M] [Fintype K] [Fintype E] in
theorem prob_message (m : M) : prob (T.space q) Prod.snd m = (q m).toReal := by
  rw [prob, map_snd_space]

omit [Fintype M] [Fintype K] [Fintype E] in
theorem prob_key_message (k : K) (m : M) :
    prob (T.space q) (fun p => (p.1, p.2)) (k, m) = (T.key k).toReal * (q m).toReal :=
  prob_indep T.key q k m

omit [Fintype E] in
/-- The key and the message are independent: `H(K, M) = H(K) + H(M)` (p. 687). -/
theorem entropy_key_message : entropy (T.space q) (fun p => (p.1, p.2)) =
    entropy (T.space q) Prod.fst + entropy (T.space q) Prod.snd := by
  have h : equivocation (T.space q) Prod.fst Prod.snd = entropy (T.space q) Prod.fst :=
    (equivocation_eq_entropy_iff ..).2 fun k m => by
      rw [prob_key, prob_message]
      exact T.prob_key_message q k m
  rw [entropy_pair, h, add_comm]

/-- `H(K, E) = H(K, M)`: the key and the cryptogram determine the message. -/
theorem entropy_key_crypt : entropy (T.space q) (fun p => (p.1, T.crypt p)) =
    entropy (T.space q) (fun p => (p.1, p.2)) :=
  entropy_comp_of_injective (T.space q) (fun p => (p.1, p.2)) (f := fun p => (p.1, T.crypt p)) <| by
    rintro ⟨k, m⟩ ⟨k', m'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact congrArg (Prod.mk k) ((T.enc k).injective h)

/-- `H_E(K) = H(M) + H(K) - H(E)` (p. 687). -/
theorem equivocation_key : T.keyEquivocation q =
    entropy (T.space q) Prod.snd + entropy (T.space q) Prod.fst - entropy (T.space q) T.crypt := by
  have h1 := entropy_pair (T.space q) Prod.fst T.crypt
  have h2 := T.entropy_key_crypt q
  have h3 := T.entropy_key_message q
  unfold keyEquivocation
  linarith

omit [Fintype K] in
/-- `H_E(M) = H(M) + H_M(E) - H(E)` (p. 687). -/
theorem equivocation_message : T.messageEquivocation q = entropy (T.space q) Prod.snd +
    equivocation (T.space q) T.crypt Prod.snd - entropy (T.space q) T.crypt := by
  have h1 := entropy_pair (T.space q) Prod.snd T.crypt
  have h2 := entropy_pair (T.space q) T.crypt Prod.snd
  have h3 := entropy_swap (T.space q) Prod.snd T.crypt
  unfold messageEquivocation
  linarith

/-- The redundancy `D_N = log G - H(M)` of the language `q` (p. 689), where `G` is the number of
messages. -/
noncomputable def redundancy : ℝ :=
  log (Fintype.card M) - entropy (T.space q) Prod.snd

/-- `H(K) - H_E(K) ≤ D_N`, when there are as many cryptograms as messages (p. 689): "it is only the
existence of redundancy in the original messages that makes a solution possible". -/
theorem entropy_sub_equivocation_le (h : Fintype.card E = Fintype.card M) :
    entropy (T.space q) Prod.fst - T.keyEquivocation q ≤ T.redundancy q := by
  have h1 := T.equivocation_key q
  have h2 := entropy_le_log_card (T.space q) T.crypt
  rw [h] at h2
  unfold redundancy
  linarith

/-! ### Theorem 7 -/

/-- **Theorem 7**, third part (p. 686): `H_E(M) ≤ H_E(K)`. -/
theorem theorem7_le : T.messageEquivocation q ≤ T.keyEquivocation q := by
  classical
  refine equivocation_le_of_determined _ _ _ _
    (fun p : K × E => if h : ∃ m, T.enc p.1 m = p.2 then h.choose else
      (T.space q).support_nonempty.some.2) fun p => ?_
  have h : ∃ m, T.enc p.1 m = T.crypt p := ⟨p.2, rfl⟩
  rw [dite_eq_left h]
  exact ((T.enc p.1).injective h.choose_spec).symm

/-- `T'` enciphers the beginning of what `T` enciphers: `cutM` and `cutE` keep the first `N` of `S`
letters of the message and of the cryptogram, and the first `N` letters of a cryptogram depend only
on the key and the first `N` letters of the message.

The paper leaves this last condition implicit. It fails for a transposition when `N` is not a
multiple of the period, as the paper says of its example in section 15 (p. 695). -/
structure IsPrefix (T' : SecrecySystem M' K E') (T : SecrecySystem M K E) (cutM : M → M')
    (cutE : E → E') : Prop where
  key : T'.key = T.key
  enc : ∀ k m, T'.enc k (cutM m) = cutE (T.enc k m)

section Prefix

variable {E' : Type*} [Fintype E'] {T q} {T' : SecrecySystem M' K E'} {cutM : M → M'}
  {cutE : E → E'}

omit [Fintype M] [Fintype K] [Fintype E] [Fintype M'] [Fintype E'] in
theorem IsPrefix.space_eq (h : IsPrefix T' T cutM cutE) :
    T'.space (q.map cutM) = (T.space q).map (Prod.map id cutM) := by
  simp only [space, indep, h.key, PMF.map_bind, PMF.map_comp]
  rfl

omit [Fintype M] [Fintype M'] in
/-- **Theorem 7**, first part (p. 686): the equivocation of the key does not increase when more
letters are intercepted. -/
theorem theorem7_key (h : IsPrefix T' T cutM cutE) :
    T.keyEquivocation q ≤ T'.keyEquivocation (q.map cutM) := by
  rw [keyEquivocation, keyEquivocation, h.space_eq, equivocation_map]
  have : (fun p : K × M => T'.crypt (Prod.map id cutM p)) = fun p => cutE (T.crypt p) :=
    funext fun p => h.enc p.1 p.2
  rw [this]
  exact equivocation_le_comp_right (T.space q) Prod.fst T.crypt cutE

omit [Fintype M] [Fintype K] [Fintype M'] in
/-- **Theorem 7**, second part (p. 686): nor does the equivocation of the first `A` letters of the
message, or of any other function `first` of the `N` letters. -/
theorem theorem7_message {α : Type*} [Fintype α] (h : IsPrefix T' T cutM cutE) (first : M' → α) :
    equivocation (T.space q) (fun p => first (cutM p.2)) T.crypt ≤
      equivocation (T'.space (q.map cutM)) (fun p => first p.2) T'.crypt := by
  rw [h.space_eq, equivocation_map]
  have : (fun p : K × M => T'.crypt (Prod.map id cutM p)) = fun p => cutE (T.crypt p) :=
    funext fun p => h.enc p.1 p.2
  rw [this]
  exact equivocation_le_comp_right (T.space q) (fun p => first (cutM p.2)) T.crypt cutE

end Prefix

/-! ### Theorem 8 -/

section Theorem8

variable [Finite K']

omit [Fintype K] [Fintype K'] in
/-- **Theorem 8** (p. 688). The equivocation in message of a product system `S = T R` is not less
than that when only `R` is used. -/
theorem theorem8 (T : SecrecySystem M' K' E) (R : SecrecySystem M K M') :
    R.messageEquivocation q ≤ (T.comp R).messageEquivocation q := by
  let _ := Fintype.ofFinite K'
  have hspace : (T.comp R).space q =
      (indep T.key (R.space q)).map fun s : K' × K × M => ((s.1, s.2.1), s.2.2) := by
    simp only [space, comp, indep, PMF.map_bind, PMF.bind_bind, PMF.map_comp, PMF.bind_map]
    rfl
  have h1 : R.messageEquivocation q = equivocation (indep T.key (R.space q))
      (fun s => s.2.2) (fun s => (s.1, R.crypt s.2)) := by
    refine Eq.trans ?_ (equivocation_mix T.key (fun _ => R.space q) Prod.snd R.crypt).symm
    rw [← sum_mul, sum_toReal, one_mul]
    rfl
  have h2 := equivocation_comp_right (indep T.key (R.space q)) (fun s => s.2.2)
    (fun s => (s.1, R.crypt s.2)) (f := fun p : K' × M' => (p.1, T.enc p.1 p.2)) <| by
      rintro ⟨k, e⟩ ⟨k', e'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [(T.enc k).injective h]
  rw [h1, ← h2, messageEquivocation, hspace, equivocation_map]
  exact equivocation_le_comp_right (indep T.key (R.space q)) (fun s => s.2.2)
    (fun s => (s.1, T.enc s.1 (R.crypt s.2))) Prod.snd

end Theorem8

/-! ### Theorems 9 and 10 -/

section Sum

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, Fintype (L i)]

omit [Fintype M] [Fintype E] [Fintype ι] [∀ i, Fintype (L i)] in
/-- The weighted sum `p₁ R + p₂ S + ⋯` of systems (p. 670): the key says which system is used, and
which key of that system. -/
noncomputable def sum (w : PMF ι) (T : ∀ i, SecrecySystem M (L i) E) :
    SecrecySystem M (Σ i, L i) E where
  enc k := (T k.1).enc k.2
  key := w.bind fun i => (T i).key.map (Sigma.mk i)

variable (w : PMF ι) (S : ∀ i, SecrecySystem M (L i) E)

/-- `-∑ p_i log p_i`, the uncertainty about which system is used. -/
noncomputable def choiceEntropy (w : PMF ι) : ℝ := -∑ i, (w i).toReal * log (w i).toReal

omit [Fintype M] [Fintype E] [Fintype ι] [∀ i, Fintype (L i)] in
theorem sum_space : ((sum w S).space q).map (fun p => (p.1.1, p)) =
    mix w fun i => ((S i).space q).map (Prod.map (Sigma.mk i) id) := by
  simp only [space, sum, indep, mix, PMF.map_bind, PMF.bind_bind, PMF.map_comp, PMF.bind_map,
    Function.comp_apply]
  rfl

omit [Fintype M] [Fintype E] [∀ i, Fintype (L i)] in
theorem entropy_choice : entropy ((sum w S).space q) (fun p => p.1.1) = choiceEntropy w := by
  have : ((sum w S).space q).map (fun p => p.1.1) = w := by
    have := congrArg (PMF.map Prod.fst) (sum_space q w S)
    rw [PMF.map_comp] at this
    refine this.trans ?_
    simp only [mix, PMF.map_bind, PMF.map_comp]
    exact (congrArg _ (funext fun a => PMF.map_const _ _)).trans (PMF.bind_pure _)
  simp only [entropy, prob, this, choiceEntropy]

omit [Fintype M] in
theorem sum_key_known : equivocation ((sum w S).space q) Prod.fst
    (fun p => (p.1.1, (sum w S).crypt p)) = ∑ i, (w i).toReal * (S i).keyEquivocation q := by
  have h := equivocation_map ((sum w S).space q) (fun p => (p.1.1, p)) (fun s => s.2.1)
    (fun s => (s.1, (sum w S).crypt s.2))
  rw [← h, sum_space, equivocation_mix w _ Prod.fst (sum w S).crypt]
  refine sum_congr rfl fun i _ => ?_
  rw [equivocation_map]
  congr 1
  exact equivocation_comp_left ((S i).space q) Prod.fst (S i).crypt sigma_mk_injective

omit [(i : ι) → Fintype (L i)] in
theorem sum_message_known : equivocation ((sum w S).space q) Prod.snd
    (fun p => (p.1.1, (sum w S).crypt p)) = ∑ i, (w i).toReal * (S i).messageEquivocation q := by
  have h := equivocation_map ((sum w S).space q) (fun p => (p.1.1, p)) (fun s => s.2.2)
    (fun s => (s.1, (sum w S).crypt s.2))
  rw [← h, sum_space, equivocation_mix w _ Prod.snd (sum w S).crypt]
  refine sum_congr rfl fun i _ => ?_
  rw [equivocation_map]
  rfl

omit [Fintype M] in
/-- **Theorem 9** for the key (p. 688): `∑ p_i H_i ≤ H ≤ ∑ p_i H_i - ∑ p_i log p_i`. -/
theorem theorem9_key : ∑ i, (w i).toReal * (S i).keyEquivocation q ≤ (sum w S).keyEquivocation q ∧
    (sum w S).keyEquivocation q ≤ ∑ i, (w i).toReal * (S i).keyEquivocation q +
      choiceEntropy w := by
  rw [← sum_key_known, ← entropy_choice q w S]
  exact ⟨equivocation_pair_le .., equivocation_le_add ..⟩

omit [(i : ι) → Fintype (L i)] in
/-- **Theorem 9** for the message (p. 688). -/
theorem theorem9_message :
    ∑ i, (w i).toReal * (S i).messageEquivocation q ≤ (sum w S).messageEquivocation q ∧
    (sum w S).messageEquivocation q ≤ ∑ i, (w i).toReal * (S i).messageEquivocation q +
      choiceEntropy w := by
  rw [← sum_message_known, ← entropy_choice q w S]
  exact ⟨equivocation_pair_le .., equivocation_le_add ..⟩

/-- The lower limits of Theorem 9 are attained "if all the systems `R, S, ⋯, U` go to
completely different cryptogram spaces" (p. 688). -/
theorem theorem9_lower_attained (h : ∀ i j k k' m m', (S i).enc k m = (S j).enc k' m' → i = j) :
    (sum w S).keyEquivocation q = ∑ i, (w i).toReal * (S i).keyEquivocation q ∧
    (sum w S).messageEquivocation q = ∑ i, (w i).toReal * (S i).messageEquivocation q := by
  classical
  let f : E → ι × E := fun e => (if h : ∃ i k m, (S i).enc k m = e then h.choose else
    w.support_nonempty.some, e)
  have hf : (fun p => (p.1.1, (sum w S).crypt p)) = fun p => f ((sum w S).crypt p) := by
    funext p
    have hp : ∃ i k m, (S i).enc k m = (sum w S).crypt p := ⟨p.1.1, p.1.2, p.2, rfl⟩
    obtain ⟨k, m, hk⟩ := hp.choose_spec
    simp only [f, dite_eq_left hp, h _ _ _ _ _ _ hk]
  have hinj : f.Injective := fun _ _ h => (Prod.mk.inj h).2
  rw [← sum_key_known, ← sum_message_known, hf]
  exact ⟨(equivocation_comp_right _ _ _ hinj).symm, (equivocation_comp_right _ _ _ hinj).symm⟩

omit [Fintype M] in
/-- The upper limit of Theorem 9 for the key is attained "in strongly ideal systems […] where the
decomposition is into the simple transformations of the system" (p. 688): `hideal` says that the
equivocation of the key is the entropy of the key. -/
theorem theorem9_upper_attained_key (S : ι → SecrecySystem M Unit E)
    (hideal : (sum w S).keyEquivocation q = entropy ((sum w S).space q) Prod.fst) :
    (sum w S).keyEquivocation q = ∑ i, (w i).toReal * (S i).keyEquivocation q +
      choiceEntropy w := by
  refine le_antisymm (theorem9_key q w S).2 ?_
  have h0 : ∀ i, (S i).keyEquivocation q = 0 := fun i => le_antisymm
    ((equivocation_le_entropy ..).trans ((entropy_le_log_card ..).trans (by simp)))
    (equivocation_nonneg ..)
  have h1 : entropy ((sum w S).space q) (fun p => p.1.1) =
      entropy ((sum w S).space q) Prod.fst :=
    entropy_comp_of_injective _ Prod.fst (f := fun k : Σ _ : ι, Unit => k.1)
      fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl
  rw [hideal, ← h1, entropy_choice]
  simp [h0]

/-- The upper limit for the message is attained if moreover a message and its cryptogram determine
the key. -/
theorem theorem9_upper_attained_message (S : ι → SecrecySystem M Unit E)
    (hideal : (sum w S).keyEquivocation q = entropy ((sum w S).space q) Prod.fst)
    (hkey : ∀ i j m, (S i).enc () m = (S j).enc () m → i = j) :
    (sum w S).messageEquivocation q = ∑ i, (w i).toReal * (S i).messageEquivocation q +
      choiceEntropy w := by
  classical
  refine le_antisymm (theorem9_message q w S).2 ?_
  have h0 : ∀ i, (S i).messageEquivocation q = 0 := fun i => le_antisymm
    ((theorem7_le ..).trans ((equivocation_le_entropy ..).trans
      ((entropy_le_log_card ..).trans (by simp)))) (equivocation_nonneg ..)
  have h1 := theorem9_upper_attained_key q w S hideal
  have h2 : (sum w S).keyEquivocation q ≤ (sum w S).messageEquivocation q :=
    equivocation_le_of_determined _ _ _ _
      (fun p : M × E => if h : ∃ i, (S i).enc () p.1 = p.2 then ⟨h.choose, ()⟩ else
        ⟨w.support_nonempty.some, ()⟩) fun p => by
      have h : ∃ i, (S i).enc () p.2 = (sum w S).crypt p := ⟨p.1.1, rfl⟩
      rw [dite_eq_left h]
      exact Sigma.ext (hkey _ _ _ h.choose_spec).symm HEq.rfl
  have h3 : ∀ i, (S i).keyEquivocation q = 0 := fun i => le_antisymm
    ((equivocation_le_entropy ..).trans ((entropy_le_log_card ..).trans (by simp)))
    (equivocation_nonneg ..)
  simp only [h0, h3, mul_zero, sum_const_zero, zero_add] at h1 ⊢
  linarith

/-! A weighted sum of languages `p₁ L₁ + p₂ L₂ + ⋯` is the law `w.bind L`. -/

omit [Fintype M] [Fintype K] [Fintype E] [Fintype ι] in
theorem space_bind (L : ι → PMF M) :
    T.space (w.bind L) = (mix w fun i => T.space (L i)).map Prod.snd := by
  simp only [space, indep, mix, PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm]
  rfl

omit [Fintype M] [Fintype K] [Fintype E] in
theorem entropy_mix {ν : ι → PMF (K × M)} : entropy (mix w ν) Prod.fst = choiceEntropy w := by
  have : (mix w ν).map Prod.fst = w := by
    simp only [mix, PMF.map_bind, PMF.map_comp]
    exact (congrArg _ (funext fun a => PMF.map_const _ _)).trans (PMF.bind_pure _)
  simp only [entropy, prob, this, choiceEntropy]

omit [Fintype M] [Fintype K] in
theorem mix_bounds {α : Type*} [Fintype α] (L : ι → PMF M) (X : K × M → α) :
    ∑ i, (w i).toReal * equivocation (T.space (L i)) X T.crypt ≤
      equivocation (T.space (w.bind L)) X T.crypt ∧
    equivocation (T.space (w.bind L)) X T.crypt ≤
      ∑ i, (w i).toReal * equivocation (T.space (L i)) X T.crypt + choiceEntropy w := by
  rw [space_bind, equivocation_map, ← equivocation_mix, ← entropy_mix w]
  exact ⟨equivocation_pair_le .., equivocation_le_add ..⟩

omit [Fintype M] in
/-- **Theorem 10** for the key (p. 688): the bounds of Theorem 9, for a weighted sum of
languages. -/
theorem theorem10_key (L : ι → PMF M) :
    ∑ i, (w i).toReal * T.keyEquivocation (L i) ≤ T.keyEquivocation (w.bind L) ∧
    T.keyEquivocation (w.bind L) ≤ ∑ i, (w i).toReal * T.keyEquivocation (L i) +
      choiceEntropy w := T.mix_bounds w L Prod.fst

omit [Fintype K] in
/-- **Theorem 10** for the message (p. 688). -/
theorem theorem10_message (L : ι → PMF M) :
    ∑ i, (w i).toReal * T.messageEquivocation (L i) ≤ T.messageEquivocation (w.bind L) ∧
    T.messageEquivocation (w.bind L) ≤ ∑ i, (w i).toReal * T.messageEquivocation (L i) +
      choiceEntropy w := T.mix_bounds w L Prod.snd

end Sum

end Shannon1949.SecrecySystem
