/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.AtMostOneCNF.Defs
public import LeanPool.AtMostOneCNF.AMOKey
public import LeanPool.AtMostOneCNF.AMOStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Regular encodings and the clause-count recurrence -/

@[expose] public section

namespace KPS2603.Step

variable {n m : ℕ}

/-- Majority closure as used in Step 2 of Le's proof: the coordinatewise majority of three
satisfying assignments of a 2-CNF satisfies it. -/
theorem maj_zero_sat {φ : Formula n m} (h2 : IsTwoCNF φ) {σ1 σ2 σ3 : Fin m → Bool}
    (h1 : Satisfies (Sum.elim (fun _ => false) σ1) φ)
    (h2' : Satisfies (Sum.elim (fun _ => false) σ2) φ)
    (h3 : Satisfies (Sum.elim (fun _ => false) σ3) φ) :
    Satisfies (Sum.elim (fun _ => false) (maj3 σ1 σ2 σ3)) φ := by
  intro C hC
  obtain ⟨l1, hl1, e1⟩ := h1 C hC
  obtain ⟨l2, hl2, e2⟩ := h2' C hC
  obtain ⟨l3, hl3, e3⟩ := h3 C hC
  have ev12 : ∀ l : Lit n m, Sum.elim (fun _ => false) σ1 l.1 = l.2 →
      Sum.elim (fun _ => false) σ2 l.1 = l.2 →
      Sum.elim (fun _ => false) (maj3 σ1 σ2 σ3) l.1 = l.2 := by
    rintro ⟨v, b'⟩ ha hb
    cases v with
    | inl t => exact ha
    | inr y' => exact maj3_12 ha hb
  have ev13 : ∀ l : Lit n m, Sum.elim (fun _ => false) σ1 l.1 = l.2 →
      Sum.elim (fun _ => false) σ3 l.1 = l.2 →
      Sum.elim (fun _ => false) (maj3 σ1 σ2 σ3) l.1 = l.2 := by
    rintro ⟨v, b'⟩ ha hb
    cases v with
    | inl t => exact ha
    | inr y' => exact maj3_13 ha hb
  have ev23 : ∀ l : Lit n m, Sum.elim (fun _ => false) σ2 l.1 = l.2 →
      Sum.elim (fun _ => false) σ3 l.1 = l.2 →
      Sum.elim (fun _ => false) (maj3 σ1 σ2 σ3) l.1 = l.2 := by
    rintro ⟨v, b'⟩ ha hb
    cases v with
    | inl t => exact ha
    | inr y' => exact maj3_23 ha hb
  by_cases h12 : l1 = l2
  · rw [← h12] at e2
    exact ⟨l1, hl1, ev12 l1 e1 e2⟩
  by_cases h13 : l1 = l3
  · rw [← h13] at e3
    exact ⟨l1, hl1, ev13 l1 e1 e3⟩
  · have hCeq := mem_pair_of_card_le_two (h2 C hC) hl1 hl2 h12
    rw [hCeq] at hl3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl3
    rcases hl3 with h | h
    · exact absurd h.symm h13
    · rw [h] at e3
      exact ⟨l2, hl2, ev23 l2 e2 e3⟩

/-- The regular case combines Steps 1 and 2 of Le's proof. -/
theorem case_regular {φ : Formula n m} {S : Finset (Fin n)} (h2 : IsTwoCNF φ) (hE : Enc φ S)
    (hk : 1 ≤ S.card)
    (hpos : ∀ C ∈ φ, ∀ i : Fin n, ((Sum.inl i, true) : Lit n m) ∉ C)
    (hout : ∀ C ∈ φ, ∀ i : Fin n, i ∉ S → (nx i : Lit n m) ∉ C)
    (hneg : ∀ (y : Fin m) (b : Bool), (∃ C ∈ φ, ((Sum.inr y, b) : Lit n m) ∈ C) →
      2 ≤ (N φ y b).card)
    (hK2 : ∀ i ∈ S, (K φ i).card = 2)
    (hnopair : ∀ C ∈ φ, ∀ i j : Fin n, (nx i : Lit n m) ∈ C → (nx j : Lit n m) ∈ C → i = j) :
    ∃ w s', 1 ≤ w ∧ w * w ≤ S.card ∧ s' + 2 * w + 2 ≤ φ.card ∧ R n m (S.card - w) s' := by
  classical
  -- regular form: the two clauses of every input
  have hreg : ∀ i ∈ S, ∃ p q : Fin m × Bool,
      ({nx i, ax p} : Clause n m) ∈ φ ∧ ({nx i, ax q} : Clause n m) ∈ φ ∧
      ∀ D ∈ φ, (nx i : Lit n m) ∈ D → D = {nx i, ax p} ∨ D = {nx i, ax q} := by
    intro i hi
    obtain ⟨C1, C2, -, hKeq⟩ := Finset.card_eq_two.mp (hK2 i hi)
    have hC1K : C1 ∈ K φ i := by rw [hKeq]; simp
    have hC2K : C2 ∈ K φ i := by rw [hKeq]; simp
    obtain ⟨hC1, hnx1⟩ := Finset.mem_filter.mp hC1K
    obtain ⟨hC2, hnx2⟩ := Finset.mem_filter.mp hC2K
    have haux : ∀ D ∈ φ, (nx i : Lit n m) ∈ D → ∃ p : Fin m × Bool, D = {nx i, ax p} := by
      intro D hD hnxD
      obtain ⟨lam, hlam, hDeq⟩ := clause_of_K h2 hE hi hD hnxD
      have hlamD : lam ∈ D := by rw [hDeq]; simp
      rcases lit_cases hpos hout hD hlamD with ⟨j, hj, rfl⟩ | ⟨y, b, rfl⟩
      · exfalso
        exact hlam (by rw [hnopair D hD i j hnxD hlamD])
      · exact ⟨(y, b), hDeq⟩
    obtain ⟨p, hp⟩ := haux C1 hC1 hnx1
    obtain ⟨q, hq⟩ := haux C2 hC2 hnx2
    refine ⟨p, q, hp ▸ hC1, hq ▸ hC2, fun D hD hnxD => ?_⟩
    have hDK : D ∈ K φ i := Finset.mem_filter.mpr ⟨hD, hnxD⟩
    rw [hKeq] at hDK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hDK
    rcases hDK with h | h
    · exact Or.inl (h.trans hp)
    · exact Or.inr (h.trans hq)
  obtain ⟨i0, hi0⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p0, -, -⟩ := hreg i0 hi0
  have : Inhabited (Fin m × Bool) := ⟨p0⟩
  choose! p q hpq using hreg
  -- a satisfying assignment is one with all inputs false in which the literals of the true
  -- inputs are true
  have hflip : ∀ (τ : Fin n → Bool) (σ : Fin m → Bool), (∀ i, i ∉ S → τ i = false) →
      (Satisfies (Sum.elim τ σ) φ ↔
        (Satisfies (Sum.elim (fun _ => false) σ) φ ∧
          ∀ j ∈ S, τ j = true → σ (p j).1 = (p j).2 ∧ σ (q j).1 = (q j).2)) := by
    intro τ σ hsupp
    constructor
    · intro hsat
      refine ⟨fun C hC => ?_, fun j hj hτj => ⟨?_, ?_⟩⟩
      · obtain ⟨l, hl, hev⟩ := hsat C hC
        refine ⟨l, hl, ?_⟩
        obtain ⟨v, b'⟩ := l
        cases v with
        | inl t =>
          cases b' with
          | true => exact absurd hl (hpos C hC t)
          | false => rfl
        | inr y' => exact hev
      · obtain ⟨l, hl, hev⟩ := hsat _ (hpq j hj).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · have h5 : τ j = false := hev
          rw [hτj] at h5
          exact absurd h5 (by simp)
        · exact hev
      · obtain ⟨l, hl, hev⟩ := hsat _ (hpq j hj).2.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · have h5 : τ j = false := hev
          rw [hτj] at h5
          exact absurd h5 (by simp)
        · exact hev
    · rintro ⟨hsat0, hpq'⟩ C hC
      obtain ⟨l, hl, hev⟩ := hsat0 C hC
      obtain ⟨v, b'⟩ := l
      cases v with
      | inl t =>
        cases b' with
        | true => exact absurd hl (hpos C hC t)
        | false =>
          by_cases hτt : τ t = true
          · have htS : t ∈ S := by
              by_contra h
              rw [hsupp t h] at hτt
              exact absurd hτt (by simp)
            obtain ⟨hp, hq⟩ := hpq' t htS hτt
            rcases (hpq t htS).2.2 C hC hl with h | h
            · exact ⟨ax (p t), by rw [h]; simp, hp⟩
            · exact ⟨ax (q t), by rw [h]; simp, hq⟩
          · exact ⟨(Sum.inl t, false), hl, by simpa using hτt⟩
      | inr y' => exact ⟨_, hl, hev⟩
  have hsupp_e : ∀ j ∈ S, ∀ i, i ∉ S → (decide (i = j)) = false := by
    intro j hj i hi
    exact decide_eq_false (fun h => hi (h ▸ hj))
  have hone : ∀ j ∈ S, ∃ σ : Fin m → Bool, Satisfies (Sum.elim (fun _ => false) σ) φ ∧
      σ (p j).1 = (p j).2 ∧ σ (q j).1 = (q j).2 := by
    intro j hj
    obtain ⟨σ, hσ⟩ := hE.1 j hj
    obtain ⟨h0, hpq'⟩ := (hflip (fun i => decide (i = j)) σ (hsupp_e j hj)).mp hσ
    exact ⟨σ, h0, hpq' j hj (by simp)⟩
  have htwo : ∀ j ∈ S, ∀ l ∈ S, j ≠ l → ∀ σ : Fin m → Bool,
      Satisfies (Sum.elim (fun _ => false) σ) φ →
      ¬ (σ (p j).1 = (p j).2 ∧ σ (q j).1 = (q j).2 ∧
          σ (p l).1 = (p l).2 ∧ σ (q l).1 = (q l).2) := by
    intro j hj l hl hjl σ hσ ⟨h1, h2', h3, h4⟩
    apply hjl
    have hsupp : ∀ t, t ∉ S → (decide (t = j ∨ t = l)) = false := by
      intro t ht
      have e1 : t ≠ j := fun h => ht (h ▸ hj)
      have e2 : t ≠ l := fun h => ht (h ▸ hl)
      simp [e1, e2]
    refine hE.2 (fun t => decide (t = j ∨ t = l)) σ hsupp ?_ j l (by simp) (by simp)
    apply (hflip (fun t => decide (t = j ∨ t = l)) σ hsupp).mpr
    refine ⟨hσ, fun t ht hτt => ?_⟩
    have h5 : t = j ∨ t = l := by simpa using hτt
    rcases h5 with h5 | h5 <;> rw [h5]
    · exact ⟨h1, h2'⟩
    · exact ⟨h3, h4⟩
  -- the set of inputs forcing a literal
  obtain ⟨I, hI⟩ : ∃ I : Fin m × Bool → Finset (Fin n), ∀ b j, j ∈ I b ↔
      (j ∈ S ∧ ∀ σ : Fin m → Bool, Satisfies (Sum.elim (fun _ => false) σ) φ →
        σ (p j).1 = (p j).2 → σ (q j).1 = (q j).2 → σ b.1 = b.2) :=
    ⟨fun b => S.filter (fun j => ∀ σ : Fin m → Bool,
      Satisfies (Sum.elim (fun _ => false) σ) φ →
        σ (p j).1 = (p j).2 → σ (q j).1 = (q j).2 → σ b.1 = b.2), fun b j => Finset.mem_filter⟩
  -- a literal forced by the fewest inputs
  obtain ⟨a, haL, hamin⟩ := Finset.exists_min_image (S.image p ∪ S.image q)
    (fun b => (I b).card) ⟨p i0, Finset.mem_union_left _ (Finset.mem_image_of_mem p hi0)⟩
  have hmin : ∀ j ∈ S, (I a).card ≤ (I (p j)).card ∧ (I a).card ≤ (I (q j)).card :=
    fun j hj => ⟨hamin _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hj)),
      hamin _ (Finset.mem_union_right _ (Finset.mem_image_of_mem q hj))⟩
  have hkey : (I a).card * (I a).card ≤ S.card :=
    key_lemma {σ : Fin m → Bool | Satisfies (Sum.elim (fun _ => false) σ) φ}
      (fun σ1 h1 σ2 h2' σ3 h3 => maj_zero_sat h2 h1 h2' h3) S p q hone htwo I hI a hmin
  obtain ⟨j0, hj0, haj0⟩ : ∃ j0 ∈ S, a = p j0 ∨ a = q j0 := by
    rcases Finset.mem_union.mp haL with h | h
    · obtain ⟨j0, hj0, h'⟩ := Finset.mem_image.mp h
      exact ⟨j0, hj0, Or.inl h'.symm⟩
    · obtain ⟨j0, hj0, h'⟩ := Finset.mem_image.mp h
      exact ⟨j0, hj0, Or.inr h'.symm⟩
  have hj0I : j0 ∈ I a := by
    rw [hI]
    refine ⟨hj0, fun σ _ hp hq => ?_⟩
    rcases haj0 with h | h <;> rw [h]
    · exact hp
    · exact hq
  have hocc : ∃ C ∈ φ, ((Sum.inr a.1, a.2) : Lit n m) ∈ C := by
    rcases haj0 with h | h
    · exact ⟨_, (hpq j0 hj0).1, by rw [h]; simp⟩
    · exact ⟨_, (hpq j0 hj0).2.1, by rw [h]; simp⟩
  have hTS : I a ⊆ S := fun t ht => ((hI a t).mp ht).1
  obtain ⟨h2', hE', hcard⟩ := red_outcome h2 hE (I a) hTS a.1 a.2
    (by
      intro t ht σ hσ
      obtain ⟨htS, htf⟩ := (hI a t).mp ht
      obtain ⟨h0, hpq'⟩ := (hflip (fun i => decide (i = t)) σ (hsupp_e t htS)).mp hσ
      obtain ⟨hp, hq⟩ := hpq' t htS (by simp)
      exact htf σ h0 hp hq)
    (by
      intro j hj
      obtain ⟨hjS, hjI⟩ := Finset.mem_sdiff.mp hj
      have h5 : ¬ ∀ σ : Fin m → Bool, Satisfies (Sum.elim (fun _ => false) σ) φ →
          σ (p j).1 = (p j).2 → σ (q j).1 = (q j).2 → σ a.1 = a.2 :=
        fun h => hjI ((hI a j).mpr ⟨hjS, h⟩)
      push Not at h5
      obtain ⟨σ, hσ, hp, hq, hna⟩ := h5
      refine ⟨σ, (hflip (fun i => decide (i = j)) σ (hsupp_e j hjS)).mpr
        ⟨hσ, fun t ht hτt => ?_⟩, hna⟩
      have h6 : t = j := by simpa using hτt
      rw [h6]
      exact ⟨hp, hq⟩)
    (hneg a.1 a.2 hocc)
  have hbU : ((I a).biUnion (K φ)).card = 2 * (I a).card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun t ht => hK2 t (hTS ht))]
      simp [mul_comm]
    · intro t ht t' ht' htt'
      change Disjoint (K φ t) (K φ t')
      rw [Finset.disjoint_left]
      intro D hD hD'
      exact htt' (hnopair D (Finset.mem_filter.mp hD).1 t t' (Finset.mem_filter.mp hD).2
        (Finset.mem_filter.mp hD').2)
  refine ⟨(I a).card, (red φ (I a) a.1 a.2).card, Finset.card_pos.mpr ⟨j0, hj0I⟩, hkey, ?_,
    ⟨_, _, h2', hE', Finset.card_sdiff_of_subset hTS, rfl⟩⟩
  omega

/-- The recurrence for the numerical induction in Step 3 of Le's proof. A weak 2-CNF encoding
with `k ≥ 4` inputs and `s` clauses yields a smaller encoding of the same inputs or one of
the alternatives (A), (B), (C). The auxiliary hypotheses give the positive-input reduction
and the opposite-literal occurrence bound. -/
theorem step (n m : ℕ)
    (hL2 : ∀ (φ : Formula n m) (S : Finset (Fin n)), IsTwoCNF φ →
      (∀ j ∈ S, ∃ σ : Fin m → Bool, Satisfies (Sum.elim (fun i => decide (i = j)) σ) φ) →
      (∀ (τ : Fin n → Bool) (σ : Fin m → Bool), (∀ i, i ∉ S → τ i = false) →
        Satisfies (Sum.elim τ σ) φ → ∀ i j, τ i = true → τ j = true → i = j) →
      ∀ (τ : Fin n → Bool) (σ : Fin m → Bool), (∀ i, i ∉ S → τ i = false) →
        Satisfies (Sum.elim τ σ)
          (φ.filter (fun C => ∀ i : Fin n, ((Sum.inl i, true) : Lit n m) ∉ C)) →
        ∀ i j, τ i = true → τ j = true → i = j)
    (hL4 : ∀ (φ : Formula n m), IsTwoCNF φ → ∀ (y : Fin m) (b : Bool),
      (∃ C ∈ φ, ((Sum.inr y, b) : Lit n m) ∈ C) →
      (φ.filter (fun C => ((Sum.inr y, !b) : Lit n m) ∈ C)).card ≤ 1 →
      ∃ φ' : Formula n m, IsTwoCNF φ' ∧ φ'.card < φ.card ∧
        (∀ (τ : Fin n → Bool) (σ : Fin m → Bool), Satisfies (Sum.elim τ σ) φ →
          ∃ σ' : Fin m → Bool, Satisfies (Sum.elim τ σ') φ') ∧
        (∀ (τ : Fin n → Bool) (σ : Fin m → Bool), Satisfies (Sum.elim τ σ) φ' →
          ∃ σ' : Fin m → Bool, Satisfies (Sum.elim τ σ') φ))
    (k s : ℕ) (hk : 4 ≤ k) (hR : R n m k s) :
    (∃ s', s' < s ∧ R n m k s') ∨
    (∃ s', s' + 3 ≤ s ∧ R n m (k - 1) s') ∨
    (∃ s', s' + 5 ≤ s ∧ R n m (k - 2) s') ∨
    (∃ w s', 1 ≤ w ∧ w * w ≤ k ∧ s' + 2 * w + 2 ≤ s ∧ R n m (k - w) s') := by
  obtain ⟨φ, S, h2, hE, rfl, rfl⟩ := hR
  -- Eliminate positive input literals using `pos_two`.
  by_cases hpos : ∀ C ∈ φ, ∀ i : Fin n, ((Sum.inl i, true) : Lit n m) ∉ C
  swap
  · left
    refine ⟨(φ.filter (fun C => ∀ i : Fin n, ((Sum.inl i, true) : Lit n m) ∉ C)).card, ?_,
      ⟨_, S, ?_, ⟨?_, ?_⟩, rfl, rfl⟩⟩
    · apply Finset.card_lt_card
      rw [Finset.filter_ssubset]
      push Not at hpos
      obtain ⟨C, hC, i, hi⟩ := hpos
      exact ⟨C, hC, fun h => h i hi⟩
    · exact fun C hC => h2 C (Finset.mem_filter.mp hC).1
    · intro j hj
      obtain ⟨σ, hσ⟩ := hE.1 j hj
      exact ⟨σ, fun C hC => hσ C (Finset.mem_filter.mp hC).1⟩
    · exact hL2 φ S h2 hE.1 hE.2
  -- a negative literal of an input outside `S`
  by_cases hout : ∀ C ∈ φ, ∀ i : Fin n, i ∉ S → (nx i : Lit n m) ∉ C
  swap
  · left
    refine ⟨(φ.filter (fun C => ∀ t ∈ Sᶜ, (nx t : Lit n m) ∉ C)).card, ?_,
      ⟨_, S, ?_, ?_, rfl, rfl⟩⟩
    · apply Finset.card_lt_card
      rw [Finset.filter_ssubset]
      push Not at hout
      obtain ⟨C, hC, i, hi, hiC⟩ := hout
      exact ⟨C, hC, fun h => h i (Finset.mem_compl.mpr hi) hiC⟩
    · exact fun C hC => h2 C (Finset.mem_filter.mp hC).1
    · have h5 := enc_filter_inputs hE Sᶜ
      have hS : S \ Sᶜ = S := by
        ext t
        simp
      rwa [hS] at h5
  -- Use `few_neg_smaller` for an auxiliary literal with at most one opposite occurrence.
  by_cases hneg : ∀ (y : Fin m) (b : Bool), (∃ C ∈ φ, ((Sum.inr y, b) : Lit n m) ∈ C) →
      2 ≤ (N φ y b).card
  swap
  · left
    push Not at hneg
    obtain ⟨y, b, hocc, hlt⟩ := hneg
    obtain ⟨φ', h2', hcard, hfw, hbw⟩ :=
      hL4 φ h2 y b hocc (Nat.lt_succ_iff.mp hlt)
    refine ⟨φ'.card, hcard, ⟨φ', S, h2', ⟨?_, ?_⟩, rfl, rfl⟩⟩
    · intro j hj
      obtain ⟨σ, hσ⟩ := hE.1 j hj
      exact hfw _ σ hσ
    · intro τ σ hsupp hsat
      obtain ⟨σ', hσ'⟩ := hbw τ σ hsat
      exact hE.2 τ σ' hsupp hσ'
  -- Apply the Step 3 recurrence to each regularity case.
  by_cases hbig : ∃ i ∈ S, 3 ≤ (K φ i).card
  · obtain ⟨i, hi, h3⟩ := hbig
    exact Or.inr (Or.inl (case_big h2 hE hi h3))
  by_cases hsmall : ∃ i ∈ S, (K φ i).card ≤ 1
  · obtain ⟨i, hi, h1⟩ := hsmall
    exact Or.inr (Or.inl (case_small h2 hE (by omega) hpos hout hneg hi h1))
  have hK2 : ∀ i ∈ S, (K φ i).card = 2 := by
    intro i hi
    have h5 : ¬ 3 ≤ (K φ i).card := fun h => hbig ⟨i, hi, h⟩
    have h6 : ¬ (K φ i).card ≤ 1 := fun h => hsmall ⟨i, hi, h⟩
    omega
  by_cases hpair : ∃ C ∈ φ, ∃ i j : Fin n, i ≠ j ∧ (nx i : Lit n m) ∈ C ∧ (nx j : Lit n m) ∈ C
  · obtain ⟨C, hC, i, j, hij, hi, hj⟩ := hpair
    rcases case_pair h2 hE hk hpos hout hneg hK2 hC hij hi hj with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right
    apply case_regular h2 hE (by omega) hpos hout hneg hK2
    intro C hC i j hi hj
    by_contra hij
    exact hpair ⟨C, hC, i, j, hij, hi, hj⟩

end KPS2603.Step

end
