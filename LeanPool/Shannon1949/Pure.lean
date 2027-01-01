/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import LeanPool.Shannon1949.Model

/-!
# Pure ciphers

Section 7 of the paper. "A cipher `T` is pure if for every `T_i, T_j, T_k` there is a `T_s` such
that `T_i T_j⁻¹ T_k = T_s` and every key is equally likely" (p. 674).

* `theorem1`: the operations `T_i⁻¹ T_j` form a group whose order is the number of keys.
* `theorem3`: the residue classes.
* `theorem4`: all keys lead to the same cryptanalytic problem.
* `theorem5`: `T` is pure if and only if `T_i T_j⁻¹ T = T`.

Theorem 2 is in `Shannon1949.Product`: it is false as the paper states it.

Following the paper, a key is identified with its transformation, so "the number of keys" is the
number of different transformations, and "equally likely" is about them too.
-/

@[expose] public section

namespace Shannon1949.SecrecySystem

open Function

variable {M K E : Type*} {T : SecrecySystem M K E}

/-- `d = a b⁻¹ c`: decipher with `b` what `c` enciphers, then encipher with `a`. In particular
`b⁻¹` is defined on every cryptogram of `c`. -/
def IsTriple (a b c d : M ↪ E) : Prop := ∀ m, ∃ m', b m' = c m ∧ d m = a m'

/-- Pure ciphers (p. 674). -/
structure IsPure (T : SecrecySystem M K E) : Prop where
  closed : ∀ a ∈ T.trans, ∀ b ∈ T.trans, ∀ c ∈ T.trans, ∃ d ∈ T.trans, IsTriple a b c d
  uniform : ∀ a ∈ T.trans, ∀ b ∈ T.trans, T.law a = T.law b

theorem IsTriple.unique {a b c d d' : M ↪ E} (h : IsTriple a b c d) (h' : IsTriple a b c d') :
    d = d' := by
  ext m
  obtain ⟨x, hx, hd⟩ := h m
  obtain ⟨x', hx', hd'⟩ := h' m
  rw [hd, hd', b.injective (hx.trans hx'.symm)]

namespace IsPure

/-- `T_i⁻¹ T_j` is a transformation of the message space into itself. -/
theorem exists_perm (h : T.IsPure) {a b : M ↪ E} (ha : a ∈ T.trans) (hb : b ∈ T.trans) :
    ∃ g : Equiv.Perm M, ∀ m, a (g m) = b m := by
  have key : ∀ {a b : M ↪ E}, a ∈ T.trans → b ∈ T.trans → ∀ m, ∃ m', a m' = b m :=
    fun ha hb m =>
      let ⟨_, _, hd⟩ := h.closed _ ha _ ha _ hb
      let ⟨m', hm', _⟩ := hd m
      ⟨m', hm'⟩
  choose f hf using key ha hb
  choose f' hf' using key hb ha
  exact ⟨⟨f, f', fun m => b.injective (by rw [hf', hf]), fun m => a.injective (by rw [hf, hf'])⟩,
    hf⟩

/-- The group of the operations `T_i⁻¹ T_j` on the message space. -/
def group (h : T.IsPure) : Subgroup (Equiv.Perm M) where
  carrier := {g | ∃ a ∈ T.trans, ∃ b ∈ T.trans, ∀ m, a (g m) = b m}
  one_mem' := let ⟨a, ha⟩ := T.trans_nonempty; ⟨a, ha, a, ha, fun _ => rfl⟩
  inv_mem' := by
    rintro g ⟨a, ha, b, hb, hg⟩
    exact ⟨b, hb, a, ha, fun m => by rw [← hg]; exact congrArg a (g.apply_symm_apply m)⟩
  mul_mem' := by
    rintro g g' ⟨a, ha, b, hb, hg⟩ ⟨c, hc, d, hd, hg'⟩
    obtain ⟨e, he, hbe⟩ := h.closed b hb c hc d hd
    refine ⟨a, ha, e, he, fun m => ?_⟩
    obtain ⟨m', hm', hem⟩ := hbe m
    rw [Equiv.Perm.mul_apply, hg, hem, c.injective (hm'.trans (hg' m).symm)]

theorem mem_group (h : T.IsPure) {g : Equiv.Perm M} :
    g ∈ h.group ↔ ∃ a ∈ T.trans, ∃ b ∈ T.trans, ∀ m, a (g m) = b m := Iff.rfl

theorem trans_mem (h : T.IsPure) {a : M ↪ E} (ha : a ∈ T.trans) {g : Equiv.Perm M}
    (hg : g ∈ h.group) : g.toEmbedding.trans a ∈ T.trans := by
  obtain ⟨b, hb, c, hc, hg⟩ := hg
  obtain ⟨d, hd, hd'⟩ := h.closed a ha b hb c hc
  convert hd
  ext m
  obtain ⟨m', hm', hdm⟩ := hd' m
  rw [hdm, ← b.injective ((hg m).trans hm'.symm)]
  rfl

/-- The keys of a pure cipher correspond to the elements of its group. -/
noncomputable def groupEquiv (h : T.IsPure) {a : M ↪ E} (ha : a ∈ T.trans) :
    h.group ≃ T.trans :=
  Equiv.ofBijective (fun g => ⟨g.val.toEmbedding.trans a, h.trans_mem ha g.property⟩)
    ⟨fun _ _ hgg => Subtype.ext <| Equiv.ext fun m =>
        a.injective (DFunLike.congr_fun (Subtype.ext_iff.1 hgg) m),
      fun ⟨b, hb⟩ =>
        let ⟨g, hg⟩ := h.exists_perm ha hb
        ⟨⟨g, a, ha, b, hb, hg⟩, Subtype.ext (Embedding.ext hg)⟩⟩

theorem groupEquiv_apply (h : T.IsPure) {a : M ↪ E} (ha : a ∈ T.trans) (g : h.group) (m : M) :
    (h.groupEquiv ha g).val m = a (g.val m) := rfl

end IsPure

/-- **Theorem 1** (p. 674). In a pure cipher the operations `T_i⁻¹ T_j`, which transform the
message space into itself, form a group whose order is the number of different keys. -/
theorem theorem1 (h : T.IsPure) :
    ∃ G : Subgroup (Equiv.Perm M),
      (∀ g, g ∈ G ↔ ∃ a ∈ T.trans, ∃ b ∈ T.trans, ∀ m, a (g m) = b m) ∧
      (∀ a ∈ T.trans, ∀ b ∈ T.trans, ∃ g ∈ G, ∀ m, a (g m) = b m) ∧
      Nat.card G = T.trans.ncard := by
  obtain ⟨a, ha⟩ := T.trans_nonempty
  refine ⟨h.group, fun g => h.mem_group, fun a ha b hb => ?_, Nat.card_congr (h.groupEquiv ha)⟩
  obtain ⟨g, hg⟩ := h.exists_perm ha hb
  exact ⟨g, ⟨a, ha, b, hb, hg⟩, hg⟩

/-! ### Residue classes -/

/-- The residue class of the message `m`: the messages that some key enciphers into a cryptogram
of `m`. -/
def messageClass (T : SecrecySystem M K E) (m : M) : Set M :=
  {m' | ∃ a ∈ T.trans, ∃ b ∈ T.trans, a m' = b m}

/-- The residue class of cryptograms that corresponds to the class of `m`: the cryptograms
of `m`. -/
def cryptogramClass (T : SecrecySystem M K E) (m : M) : Set E := {e | ∃ a ∈ T.trans, a m = e}

theorem IsPure.messageClass_eq (h : T.IsPure) (m : M) :
    T.messageClass m = MulAction.orbit h.group m := by
  ext m'
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨g, hg⟩ := h.exists_perm ha hb
    exact ⟨⟨g, a, ha, b, hb, hg⟩, a.injective ((hg m).trans hab.symm)⟩
  · rintro ⟨⟨g, a, ha, b, hb, hg⟩, rfl⟩
    exact ⟨a, ha, b, hb, hg m⟩

theorem IsPure.cryptogramClass_eq (h : T.IsPure) {a : M ↪ E} (ha : a ∈ T.trans) (m : M) :
    T.cryptogramClass m = a '' T.messageClass m := by
  ext e
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨g, hg⟩ := h.exists_perm ha hb
    exact ⟨g m, ⟨a, ha, b, hb, hg m⟩, hg m⟩
  · rintro ⟨m', ⟨b, hb, c, hc, hbc⟩, rfl⟩
    obtain ⟨d, hd, hd'⟩ := h.closed a ha b hb c hc
    obtain ⟨x, hx, hdx⟩ := hd' m
    exact ⟨d, hd, by rw [hdx, b.injective (hx.trans hbc.symm)]⟩

theorem IsPure.messageClass_eq_of_mem (h : T.IsPure) {m m' : M} (hm : m' ∈ T.messageClass m) :
    T.messageClass m' = T.messageClass m := by
  rw [h.messageClass_eq] at hm ⊢
  rw [h.messageClass_eq, MulAction.orbit_eq_iff.2 hm]

/-- **Theorem 3** (p. 675). In a pure system the messages fall into residue classes, and the
cryptograms into corresponding ones, such that:

1. The message classes are mutually exclusive and contain all messages, and so are the classes of
   the cryptograms (that some key can produce).
2. Every key enciphers the messages of a class into cryptograms of the corresponding class, and
   deciphers those cryptograms into messages of the class.
3. The number `φ` of messages in a class is the number of cryptograms in the corresponding class,
   and divides the number of keys.
4. Each message of a class is enciphered into each cryptogram of the corresponding class by
   exactly (number of keys) / `φ` keys. -/
theorem theorem3 [Finite K] (h : T.IsPure) :
    ((∀ m, m ∈ T.messageClass m) ∧
      (∀ m m', T.messageClass m = T.messageClass m' ∨
        Disjoint (T.messageClass m) (T.messageClass m')) ∧
      (∀ m m', T.messageClass m = T.messageClass m' ∧
          T.cryptogramClass m = T.cryptogramClass m' ∨
        Disjoint (T.messageClass m) (T.messageClass m') ∧
          Disjoint (T.cryptogramClass m) (T.cryptogramClass m'))) ∧
    (∀ m m', ∀ a ∈ T.trans, a m' ∈ T.cryptogramClass m ↔ m' ∈ T.messageClass m) ∧
    (∀ m, (T.messageClass m).ncard = (T.cryptogramClass m).ncard ∧
      (T.messageClass m).ncard ∣ T.trans.ncard) ∧
    ∀ m, ∀ m' ∈ T.messageClass m, ∀ e ∈ T.cryptogramClass m,
      {a ∈ T.trans | a m' = e}.ncard = T.trans.ncard / (T.messageClass m).ncard := by
  obtain ⟨a, ha⟩ := T.trans_nonempty
  have : Finite T.trans := T.trans_finite
  have : Finite h.group := Finite.of_equiv _ (h.groupEquiv ha).symm
  have hcard : Nat.card h.group = T.trans.ncard := Nat.card_congr (h.groupEquiv ha)
  have horb : ∀ m : M, (T.messageClass m).ncard * Nat.card (MulAction.stabilizer h.group m) =
      T.trans.ncard := fun m => by
    rw [h.messageClass_eq, ← hcard, ← Nat.card_coe_set_eq, ← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup h.group m)
  have hself : ∀ m, m ∈ T.messageClass m := fun m => ⟨a, ha, a, ha, rfl⟩
  have hpart : ∀ m m', T.messageClass m = T.messageClass m' ∨
      Disjoint (T.messageClass m) (T.messageClass m') := fun m m' => by
    refine or_iff_not_imp_right.2 fun hd => ?_
    obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.1 hd
    rw [← h.messageClass_eq_of_mem hx, h.messageClass_eq_of_mem hx']
  refine ⟨⟨hself, hpart, fun m m' => ?_⟩, fun m m' b hb => ?_, fun m => ⟨?_, ?_⟩,
    fun m m' hm' e he => ?_⟩
  · rw [h.cryptogramClass_eq ha, h.cryptogramClass_eq ha]
    exact (hpart m m').imp (fun e => ⟨e, by rw [e]⟩)
      fun e => ⟨e, Set.disjoint_image_iff a.injective |>.2 e⟩
  · rw [h.cryptogramClass_eq hb, b.injective.mem_set_image]
  · rw [h.cryptogramClass_eq ha, Set.ncard_image_of_injective _ a.injective]
  · exact ⟨_, (horb m).symm⟩
  · have hpos : 0 < (T.messageClass m).ncard := by
      refine Nat.pos_of_ne_zero fun h0 => T.trans_nonempty.ne_empty ?_
      have := horb m
      rw [h0, zero_mul] at this
      exact (Set.ncard_eq_zero T.trans_finite).1 this.symm
    rw [← h.messageClass_eq_of_mem hm', ← horb m', Nat.mul_div_cancel_left _
      (h.messageClass_eq_of_mem hm' ▸ hpos)]
    obtain ⟨b, hb, hbe⟩ : ∃ b ∈ T.trans, b m' = e := by
      rw [h.cryptogramClass_eq ha, ← h.messageClass_eq_of_mem hm', ← h.cryptogramClass_eq ha] at he
      exact he
    refine (Nat.card_congr ?_).symm
    refine ((h.groupEquiv hb).subtypeEquiv (p := fun g => g ∈ MulAction.stabilizer h.group m')
      (q := fun c => c.val m' = e) fun g => ?_).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ T.trans) (fun c => c m' = e))
    rw [h.groupEquiv_apply, ← hbe, b.injective.eq_iff, MulAction.mem_stabilizer_iff]
    rfl

/-! ### Theorem 5 -/

/-- **Theorem 5** (p. 678). `T` is pure if and only if `T_i T_j⁻¹ T = T` for any two
transformations `T_i`, `T_j` of `T`. The equality is between secrecy systems, so it includes the
probabilities of the keys. -/
theorem theorem5 : T.IsPure ↔ ∀ a ∈ T.trans, ∀ b ∈ T.trans,
    ∃ φ : (M ↪ E) → (M ↪ E), (∀ c ∈ T.trans, IsTriple a b c (φ c)) ∧ T.law.map φ = T.law := by
  classical
  constructor
  · intro h a ha b hb
    choose! φ hφ hφ' using h.closed a ha b hb
    choose! ψ hψ hψ' using h.closed b hb a ha
    have hinv : ∀ {a b : M ↪ E} {c d e}, IsTriple a b c d → IsTriple b a d e → e = c := by
      intro a b c d e h1 h2
      ext m
      obtain ⟨x, hx, hd⟩ := h1 m
      obtain ⟨y, hy, he⟩ := h2 m
      rw [he, a.injective (hy.trans hd), hx]
    refine ⟨φ, hφ', PMF.ext fun d => ?_⟩
    rw [PMF.map_apply]
    by_cases hd : d ∈ T.trans
    · have hd' : φ (ψ d) = d := hinv (hψ' d hd) (hφ' _ (hψ d hd))
      rw [tsum_eq_single (ψ d), ite_eq_left hd'.symm]
      · exact h.uniform _ (hψ d hd) _ hd
      · intro c hc
        rw [ite_eq_right_iff]
        rintro rfl
        by_contra h0
        have hcT : c ∈ T.trans := h0
        exact hc (hinv (hφ' c hcT) (hψ' _ (hφ c hcT))).symm
    · rw [(PMF.apply_eq_zero_iff _ _).2 hd, tsum_eq_zero_iff]
      intro c
      rw [ite_eq_right_iff]
      rintro rfl
      by_contra h0
      exact hd (hφ c h0)
  · intro h
    refine ⟨fun a ha b hb c hc => ?_, ?_⟩
    · obtain ⟨φ, hφ, hlaw⟩ := h a ha b hb
      refine ⟨φ c, ?_, hφ c hc⟩
      rw [trans, ← hlaw, PMF.support_map]
      exact ⟨c, hc, rfl⟩
    · have key : ∀ a ∈ T.trans, ∀ b ∈ T.trans, T.law b ≤ T.law a := by
        intro a ha b hb
        obtain ⟨φ, hφ, hlaw⟩ := h a ha b hb
        have hba : φ b = a := (hφ b hb).unique fun m => ⟨m, rfl, rfl⟩
        calc T.law b = if a = φ b then T.law b else 0 := by simp [hba]
          _ ≤ ∑' c, if a = φ c then T.law c else 0 :=
            le_tsum (fun c => if a = φ c then T.law c else 0) b
          _ = T.law a := by rw [← PMF.map_apply, hlaw]
      exact fun a ha b hb => le_antisymm (key b hb a ha) (key a ha b hb)

end Shannon1949.SecrecySystem
