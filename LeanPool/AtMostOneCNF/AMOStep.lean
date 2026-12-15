/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.AtMostOneCNF.Defs
public import LeanPool.AtMostOneCNF.AMOKey
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! # Reductions of 2-CNF AtMostOne encodings -/

@[expose] public section

namespace KPS2603.Step

variable {n m : ℕ}

/-- The negative input literal `¬x_i`. -/
abbrev nx (i : Fin n) : Lit n m := (Sum.inl i, false)

/-- The auxiliary literal with variable `p.1` and polarity `p.2`. -/
abbrev ax (p : Fin m × Bool) : Lit n m := (Sum.inr p.1, p.2)

/-- Weak encoding of `AtMostOne` on the input set `S`: every input assignment with exactly one
true input, in `S`, extends to a satisfying assignment, and no satisfying assignment whose true
inputs lie in `S` has two true inputs. -/
def Enc (φ : Formula n m) (S : Finset (Fin n)) : Prop :=
  (∀ j ∈ S, ∃ σ : Fin m → Bool, Satisfies (Sum.elim (fun i => decide (i = j)) σ) φ) ∧
  (∀ (τ : Fin n → Bool) (σ : Fin m → Bool), (∀ i, i ∉ S → τ i = false) →
      Satisfies (Sum.elim τ σ) φ → ∀ i j, τ i = true → τ j = true → i = j)

theorem enc_of_encodes {φ : Formula n m} (h : EncodesAMO φ) : Enc φ Finset.univ := by
  refine ⟨fun j _ => (h _).mp ?_, fun τ σ _ hsat i j hi hj => ?_⟩
  · unfold AtMostOne
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ha hb
    rw [ha, hb]
  · have h1 := (h τ).mpr ⟨σ, hsat⟩
    unfold AtMostOne at h1
    rw [Finset.card_le_one] at h1
    exact h1 i (by simp [hi]) j (by simp [hj])

/-- The clauses containing `¬x_i`. -/
def K (φ : Formula n m) (i : Fin n) : Formula n m := φ.filter (fun C => nx i ∈ C)

/-- The clauses containing the negation of the auxiliary literal `(y, b)`. -/
def N (φ : Formula n m) (y : Fin m) (b : Bool) : Formula n m :=
  φ.filter (fun C => ((Sum.inr y, !b) : Lit n m) ∈ C)

/-- `R n m k s`: there is a 2-CNF weak encoding with `k` inputs and `s` clauses. -/
def R (n m : ℕ) (k s : ℕ) : Prop :=
  ∃ (φ : Formula n m) (S : Finset (Fin n)), IsTwoCNF φ ∧ Enc φ S ∧ S.card = k ∧ φ.card = s

theorem mem_pair_of_card_le_two {α : Type*} [DecidableEq α] {C : Finset α} (hC : C.card ≤ 2)
    {x y : α} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : C = {x, y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rw [Finset.card_pair hxy]
    exact hC

/-! ### Deleting inputs -/

theorem enc_filter_inputs {φ : Formula n m} {S : Finset (Fin n)} (hE : Enc φ S)
    (T : Finset (Fin n)) :
    Enc (φ.filter (fun C => ∀ t ∈ T, nx t ∉ C)) (S \ T) := by
  refine ⟨fun j hj => ?_, fun τ σ hsupp hsat => hE.2 τ σ ?_ ?_⟩
  · obtain ⟨σ, hσ⟩ := hE.1 j (Finset.mem_sdiff.mp hj).1
    exact ⟨σ, fun C hC => hσ C (Finset.mem_filter.mp hC).1⟩
  · intro i hi
    by_cases hiT : i ∈ T
    · exact hsupp i (fun h => (Finset.mem_sdiff.mp h).2 hiT)
    · exact hsupp i (fun h => hi (Finset.mem_sdiff.mp h).1)
  · intro C hC
    by_cases hCT : ∀ t ∈ T, nx t ∉ C
    · exact hsat C (Finset.mem_filter.mpr ⟨hC, hCT⟩)
    · push Not at hCT
      obtain ⟨t, ht, htC⟩ := hCT
      exact ⟨nx t, htC, hsupp t (fun h => (Finset.mem_sdiff.mp h).2 ht)⟩

/-! ### The deletion reduction in Step 1 -/

/-- The deletion reduction in Step 1 of Le's proof for the auxiliary literal `a = (y, b)` and a set `T` of
inputs: delete the clauses containing `¬a` or some `¬x_t`, `t ∈ T`, and erase `a` from the other
clauses. -/
def red (φ : Formula n m) (T : Finset (Fin n)) (y : Fin m) (b : Bool) : Formula n m :=
  (φ.filter (fun C => ((Sum.inr y, !b) : Lit n m) ∉ C ∧ ∀ t ∈ T, nx t ∉ C)).image
    (fun C => C.erase (Sum.inr y, b))

theorem red_twoCNF {φ : Formula n m} (h2 : IsTwoCNF φ) (T : Finset (Fin n)) (y : Fin m)
    (b : Bool) : IsTwoCNF (red φ T y b) := by
  intro C' hC'
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
  exact (Finset.card_erase_le).trans (h2 C (Finset.mem_filter.mp hC).1)

theorem enc_red {φ : Formula n m} {S : Finset (Fin n)} (hE : Enc φ S) (T : Finset (Fin n))
    (y : Fin m) (b : Bool)
    (hT2 : ∀ j ∈ S \ T, ∃ σ : Fin m → Bool,
      Satisfies (Sum.elim (fun i => decide (i = j)) σ) φ ∧ σ y ≠ b) :
    Enc (red φ T y b) (S \ T) := by
  refine ⟨fun j hj => ?_, fun τ σ hsupp hsat => ?_⟩
  · obtain ⟨σ, hσ, hy⟩ := hT2 j hj
    refine ⟨σ, fun C' hC' => ?_⟩
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨l, hl, hev⟩ := hσ C (Finset.mem_filter.mp hC).1
    refine ⟨l, Finset.mem_erase.mpr ⟨?_, hl⟩, hev⟩
    rintro rfl
    exact hy hev
  · have hsuppS : ∀ i, i ∉ S → τ i = false := by
      intro i hi
      exact hsupp i (fun h => hi (Finset.mem_sdiff.mp h).1)
    apply hE.2 τ (Function.update σ y (!b)) hsuppS
    intro C hC
    by_cases h1 : ((Sum.inr y, !b) : Lit n m) ∈ C
    · exact ⟨_, h1, by simp⟩
    by_cases h2 : ∀ t ∈ T, nx t ∉ C
    · obtain ⟨l, hl, hev⟩ :=
        hsat _ (Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, h1, h2⟩, rfl⟩)
      obtain ⟨hla, hlC⟩ := Finset.mem_erase.mp hl
      refine ⟨l, hlC, ?_⟩
      obtain ⟨v, b'⟩ := l
      cases v with
      | inl t => exact hev
      | inr y' =>
        by_cases hy : y' = y
        · subst hy
          exfalso
          cases b <;> cases b' <;> simp_all
        · change Function.update σ y (!b) y' = b'
          rw [Function.update_of_ne hy]
          exact hev
    · push Not at h2
      obtain ⟨t, ht, htC⟩ := h2
      exact ⟨nx t, htC, hsupp t (fun h => (Finset.mem_sdiff.mp h).2 ht)⟩

theorem red_card_le {φ : Formula n m} (T : Finset (Fin n)) (y : Fin m) (b : Bool)
    (E : Formula n m)
    (hE : ∀ C ∈ E, C ∈ φ ∧ (((Sum.inr y, !b) : Lit n m) ∈ C ∨ ∃ t ∈ T, nx t ∈ C)) :
    (red φ T y b).card + E.card ≤ φ.card := by
  have h1 : (red φ T y b).card ≤
      (φ.filter (fun C => ((Sum.inr y, !b) : Lit n m) ∉ C ∧ ∀ t ∈ T, nx t ∉ C)).card :=
    Finset.card_image_le
  have hdisj : Disjoint
      (φ.filter (fun C => ((Sum.inr y, !b) : Lit n m) ∉ C ∧ ∀ t ∈ T, nx t ∉ C)) E := by
    rw [Finset.disjoint_left]
    intro C hC hCE
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hC
    rcases (hE C hCE).2 with h | ⟨t, ht, h⟩
    · exact h1 h
    · exact h2 t ht h
  have hsub : φ.filter (fun C => ((Sum.inr y, !b) : Lit n m) ∉ C ∧ ∀ t ∈ T, nx t ∉ C) ∪ E ⊆
      φ := by
    intro C hC
    rcases Finset.mem_union.mp hC with h | h
    · exact (Finset.mem_filter.mp h).1
    · exact (hE C h).1
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at h3
  omega

theorem K_disjoint_N {φ : Formula n m} (h2 : IsTwoCNF φ) (t : Fin n) (y : Fin m) (b : Bool)
    (hex : ∃ σ : Fin m → Bool, Satisfies (Sum.elim (fun i => decide (i = t)) σ) φ)
    (hall : ∀ σ : Fin m → Bool,
      Satisfies (Sum.elim (fun i => decide (i = t)) σ) φ → σ y = b) :
    Disjoint (K φ t) (N φ y b) := by
  rw [Finset.disjoint_left]
  intro C hCK hCN
  obtain ⟨hC, hnx⟩ := Finset.mem_filter.mp hCK
  obtain ⟨-, hna⟩ := Finset.mem_filter.mp hCN
  obtain ⟨σ, hσ⟩ := hex
  obtain ⟨l, hl, hev⟩ := hσ C hC
  have hne : (nx t : Lit n m) ≠ (Sum.inr y, !b) := by simp [nx]
  rw [mem_pair_of_card_le_two (h2 C hC) hnx hna hne] at hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · simp at hev
  · have h3 : σ y = b := hall σ hσ
    have h4 : σ y = !b := hev
    rw [h3] at h4
    cases b <;> simp at h4

/-- Outcome of the reduction `R(a)` with `T` the set of inputs forcing `a = (y, b)`. -/
theorem red_outcome {φ : Formula n m} {S : Finset (Fin n)} (h2 : IsTwoCNF φ) (hE : Enc φ S)
    (T : Finset (Fin n)) (hTS : T ⊆ S) (y : Fin m) (b : Bool)
    (hT1 : ∀ t ∈ T, ∀ σ : Fin m → Bool,
      Satisfies (Sum.elim (fun i => decide (i = t)) σ) φ → σ y = b)
    (hT2 : ∀ j ∈ S \ T, ∃ σ : Fin m → Bool,
      Satisfies (Sum.elim (fun i => decide (i = j)) σ) φ ∧ σ y ≠ b)
    (hN : 2 ≤ (N φ y b).card) :
    IsTwoCNF (red φ T y b) ∧ Enc (red φ T y b) (S \ T) ∧
      (red φ T y b).card + (T.biUnion (K φ)).card + 2 ≤ φ.card := by
  refine ⟨red_twoCNF h2 T y b, enc_red hE T y b hT2, ?_⟩
  have hdisj : Disjoint (T.biUnion (K φ)) (N φ y b) := by
    rw [Finset.disjoint_biUnion_left]
    intro t ht
    exact K_disjoint_N h2 t y b (hE.1 t (hTS ht)) (hT1 t ht)
  have hcard := red_card_le (φ := φ) T y b (T.biUnion (K φ) ∪ N φ y b) (by
    intro C hC
    rcases Finset.mem_union.mp hC with h | h
    · obtain ⟨t, ht, hCt⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hCφ, hnx⟩ := Finset.mem_filter.mp hCt
      exact ⟨hCφ, Or.inr ⟨t, ht, hnx⟩⟩
    · obtain ⟨hCφ, hna⟩ := Finset.mem_filter.mp h
      exact ⟨hCφ, Or.inl hna⟩)
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  omega

/-! ### Basic consequences of being an encoding -/

/-- Turning on a second input violates a clause containing its negative literal. -/
theorem star {φ : Formula n m} {S : Finset (Fin n)} (hE : Enc φ S) {i l : Fin n} (hi : i ∈ S)
    (hl : l ∈ S) (hli : l ≠ i) {σ : Fin m → Bool}
    (hσ : Satisfies (Sum.elim (fun t => decide (t = l)) σ) φ) :
    ∃ C ∈ φ, nx i ∈ C ∧
      ∀ l' ∈ C, l' ≠ nx i → ¬ (Sum.elim (fun t => decide (t = l)) σ l'.1 = l'.2) := by
  by_contra hcon
  push Not at hcon
  apply hli
  apply hE.2 (fun t => decide (t = l ∨ t = i)) σ
  · intro t ht
    have h1 : t ≠ l := fun h => ht (h ▸ hl)
    have h2 : t ≠ i := fun h => ht (h ▸ hi)
    simp [h1, h2]
  · intro C hC
    have key : ∃ l' ∈ C, l' ≠ nx i ∧ Sum.elim (fun t => decide (t = l)) σ l'.1 = l'.2 := by
      by_cases hnx : nx i ∈ C
      · exact hcon C hC hnx
      · obtain ⟨l', hl', hev⟩ := hσ C hC
        exact ⟨l', hl', fun h => hnx (h ▸ hl'), hev⟩
    obtain ⟨l', hl', hne, hev⟩ := key
    refine ⟨l', hl', ?_⟩
    obtain ⟨v, b'⟩ := l'
    cases v with
    | inl t =>
      cases b' with
      | true =>
        have h1 : t = l := by simpa using hev
        simp [h1]
      | false =>
        have h1 : t ≠ l := by simpa using hev
        have h2 : t ≠ i := fun h => hne (by rw [h])
        simp [h1, h2]
    | inr y' => exact hev
  · simp
  · simp

theorem clause_of_K {φ : Formula n m} {S : Finset (Fin n)} (h2 : IsTwoCNF φ) (hE : Enc φ S)
    {i : Fin n} (hi : i ∈ S) {C : Clause n m} (hC : C ∈ φ) (hnx : nx i ∈ C) :
    ∃ lam : Lit n m, lam ≠ nx i ∧ C = {nx i, lam} := by
  obtain ⟨σ, hσ⟩ := hE.1 i hi
  obtain ⟨l, hl, hev⟩ := hσ C hC
  have hne : l ≠ nx i := by
    rintro rfl
    simp at hev
  exact ⟨l, hne, mem_pair_of_card_le_two (h2 C hC) hnx hl (Ne.symm hne)⟩

theorem forced_of_pair {φ : Formula n m} {i : Fin n} {lam : Lit n m}
    (hC : ({nx i, lam} : Clause n m) ∈ φ) {σ : Fin m → Bool}
    (hσ : Satisfies (Sum.elim (fun t => decide (t = i)) σ) φ) :
    Sum.elim (fun t => decide (t = i)) σ lam.1 = lam.2 := by
  obtain ⟨l, hl, hev⟩ := hσ _ hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · simp at hev
  · exact hev

theorem lit_cases {φ : Formula n m} {S : Finset (Fin n)}
    (hpos : ∀ C ∈ φ, ∀ i : Fin n, ((Sum.inl i, true) : Lit n m) ∉ C)
    (hout : ∀ C ∈ φ, ∀ i : Fin n, i ∉ S → (nx i : Lit n m) ∉ C)
    {C : Clause n m} (hC : C ∈ φ) {l : Lit n m} (hl : l ∈ C) :
    (∃ j ∈ S, l = nx j) ∨ (∃ (y : Fin m) (b : Bool), l = (Sum.inr y, b)) := by
  obtain ⟨v, b⟩ := l
  cases v with
  | inl t =>
    left
    cases b with
    | true => exact absurd hl (hpos C hC t)
    | false =>
      refine ⟨t, ?_, rfl⟩
      by_contra ht
      exact hout C hC t ht hl
  | inr y => exact Or.inr ⟨y, b, rfl⟩

/-! ### The nonregular cases in Step 3 -/

/-- Setting an input that appears in at least three clauses to false gives the first nonregular
case in Step 3 of Le's proof. See Kučera, Savický and Vorel (arXiv:1704.08934v3,
Proposition 4.5(b)) for the corresponding clause-count reduction. -/
theorem case_big {φ : Formula n m} {S : Finset (Fin n)} (h2 : IsTwoCNF φ) (hE : Enc φ S)
    {i : Fin n} (hi : i ∈ S) (h3 : 3 ≤ (K φ i).card) :
    ∃ s', s' + 3 ≤ φ.card ∧ R n m (S.card - 1) s' := by
  refine ⟨(φ.filter (fun C => ∀ t ∈ ({i} : Finset (Fin n)), (nx t : Lit n m) ∉ C)).card, ?_,
    ⟨_, S \ {i}, ?_, enc_filter_inputs hE {i}, ?_, rfl⟩⟩
  · have hdisj : Disjoint
        (φ.filter (fun C => ∀ t ∈ ({i} : Finset (Fin n)), (nx t : Lit n m) ∉ C)) (K φ i) := by
      rw [Finset.disjoint_left]
      intro C hC hCK
      exact (Finset.mem_filter.mp hC).2 i (Finset.mem_singleton_self i)
        (Finset.mem_filter.mp hCK).2
    have hsub : φ.filter (fun C => ∀ t ∈ ({i} : Finset (Fin n)), (nx t : Lit n m) ∉ C) ∪
        K φ i ⊆ φ :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h4
    omega
  · exact fun C hC => h2 C (Finset.mem_filter.mp hC).1
  · rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hi), Finset.card_singleton]

theorem case_small {φ : Formula n m} {S : Finset (Fin n)} (h2 : IsTwoCNF φ) (hE : Enc φ S)
    (hk : 3 ≤ S.card)
    (hpos : ∀ C ∈ φ, ∀ i : Fin n, ((Sum.inl i, true) : Lit n m) ∉ C)
    (hout : ∀ C ∈ φ, ∀ i : Fin n, i ∉ S → (nx i : Lit n m) ∉ C)
    (hneg : ∀ (y : Fin m) (b : Bool), (∃ C ∈ φ, ((Sum.inr y, b) : Lit n m) ∈ C) →
      2 ≤ (N φ y b).card)
    {i : Fin n} (hi : i ∈ S) (h1 : (K φ i).card ≤ 1) :
    ∃ s', s' + 3 ≤ φ.card ∧ R n m (S.card - 1) s' := by
  obtain ⟨l, hl, hli⟩ : ∃ l ∈ S, l ≠ i := Finset.exists_mem_ne (by omega) i
  obtain ⟨σl, hσl⟩ := hE.1 l hl
  obtain ⟨C, hC, hnx, -⟩ := star hE hi hl hli hσl
  have hCK : C ∈ K φ i := Finset.mem_filter.mpr ⟨hC, hnx⟩
  have huniq : ∀ C' ∈ φ, nx i ∈ C' → C' = C := fun C' hC' h' =>
    Finset.card_le_one.mp h1 C' (Finset.mem_filter.mpr ⟨hC', h'⟩) C hCK
  obtain ⟨lam, hlam, hCeq⟩ := clause_of_K h2 hE hi hC hnx
  have hlamC : lam ∈ C := by rw [hCeq]; simp
  rcases lit_cases hpos hout hC hlamC with ⟨j, hj, rfl⟩ | ⟨y, b, rfl⟩
  · -- the other literal is `¬x_j`: impossible
    exfalso
    have hji : j ≠ i := fun h => hlam (by rw [h])
    obtain ⟨l', hl', hl'i, hl'j⟩ : ∃ l' ∈ S, l' ≠ i ∧ l' ≠ j := by
      have hne : (S \ {i, j}).Nonempty := by
        rw [← Finset.card_pos]
        have h5 := Finset.le_card_sdiff ({i, j} : Finset (Fin n)) S
        have h6 := Finset.card_le_two (a := i) (b := j)
        omega
      obtain ⟨l', hl'⟩ := hne
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hl'
      exact ⟨l', hl'.1, hl'.2.1, hl'.2.2⟩
    obtain ⟨σ, hσ⟩ := hE.1 l' hl'
    obtain ⟨C', hC', hnx', hfalse⟩ := star hE hi hl' hl'i hσ
    rw [huniq C' hC' hnx'] at hfalse
    apply hfalse (nx j) hlamC hlam
    simp [Ne.symm hl'j]
  · -- the other literal is the auxiliary literal `(y, b)`, forced exactly by `i`
    obtain ⟨h2', hE', hcard⟩ :=
      red_outcome h2 hE {i} (Finset.singleton_subset_iff.mpr hi) y b
        (by
          intro t ht σ hσ
          rw [Finset.mem_singleton] at ht
          rw [ht] at hσ
          exact forced_of_pair (hCeq ▸ hC) hσ)
        (by
          intro j hj
          obtain ⟨hjS, hji⟩ := Finset.mem_sdiff.mp hj
          rw [Finset.mem_singleton] at hji
          obtain ⟨σ, hσ⟩ := hE.1 j hjS
          refine ⟨σ, hσ, ?_⟩
          obtain ⟨C', hC', hnx', hfalse⟩ := star hE hi hjS hji hσ
          rw [huniq C' hC' hnx'] at hfalse
          exact hfalse (Sum.inr y, b) hlamC hlam)
        (hneg y b ⟨C, hC, hlamC⟩)
    refine ⟨(red φ {i} y b).card, ?_, ⟨_, _, h2', hE', ?_, rfl⟩⟩
    · rw [Finset.singleton_biUnion] at hcard
      have h5 : 1 ≤ (K φ i).card := Finset.card_pos.mpr ⟨_, hCK⟩
      omega
    · rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hi),
        Finset.card_singleton]

theorem case_pair {φ : Formula n m} {S : Finset (Fin n)} (h2 : IsTwoCNF φ) (hE : Enc φ S)
    (hk : 4 ≤ S.card)
    (hpos : ∀ C ∈ φ, ∀ i : Fin n, ((Sum.inl i, true) : Lit n m) ∉ C)
    (hout : ∀ C ∈ φ, ∀ i : Fin n, i ∉ S → (nx i : Lit n m) ∉ C)
    (hneg : ∀ (y : Fin m) (b : Bool), (∃ C ∈ φ, ((Sum.inr y, b) : Lit n m) ∈ C) →
      2 ≤ (N φ y b).card)
    (hK2 : ∀ i ∈ S, (K φ i).card = 2)
    {C : Clause n m} (hC : C ∈ φ) {i j : Fin n} (hij : i ≠ j) (hnxi : nx i ∈ C)
    (hnxj : nx j ∈ C) :
    (∃ s', s' + 3 ≤ φ.card ∧ R n m (S.card - 1) s') ∨
      (∃ s', s' + 5 ≤ φ.card ∧ R n m (S.card - 2) s') := by
  have hi : i ∈ S := by
    by_contra h
    exact hout C hC i h hnxi
  have hj : j ∈ S := by
    by_contra h
    exact hout C hC j h hnxj
  have hnxne : (nx i : Lit n m) ≠ nx j := by simp [nx, hij]
  have hCeq : C = {nx i, nx j} := mem_pair_of_card_le_two (h2 C hC) hnxi hnxj hnxne
  have hCK : C ∈ K φ i := Finset.mem_filter.mpr ⟨hC, hnxi⟩
  obtain ⟨C', hC'K, hC'ne⟩ : ∃ C' ∈ K φ i, C' ≠ C :=
    Finset.exists_mem_ne (by rw [hK2 i hi]; norm_num) C
  have hKi : ∀ D ∈ φ, nx i ∈ D → D = C ∨ D = C' := by
    intro D hD hnxD
    have h5 := mem_pair_of_card_le_two (le_of_eq (hK2 i hi)) hCK hC'K (Ne.symm hC'ne)
    have hD' : D ∈ K φ i := Finset.mem_filter.mpr ⟨hD, hnxD⟩
    rw [h5] at hD'
    simpa using hD'
  obtain ⟨hC', hnx'⟩ := Finset.mem_filter.mp hC'K
  obtain ⟨lam, hlam, hC'eq⟩ := clause_of_K h2 hE hi hC' hnx'
  have hlamj : lam ≠ nx j := by
    rintro rfl
    exact hC'ne (hC'eq.trans hCeq.symm)
  have hlamC' : lam ∈ C' := by rw [hC'eq]; simp
  rcases lit_cases hpos hout hC' hlamC' with ⟨t, ht, rfl⟩ | ⟨y, b, rfl⟩
  · -- the other literal of `C'` is `¬x_t`: impossible
    exfalso
    have hti : t ≠ i := fun h => hlam (by rw [h])
    have htj : t ≠ j := fun h => hlamj (by rw [h])
    obtain ⟨l, hl, hli, hlj, hlt⟩ : ∃ l ∈ S, l ≠ i ∧ l ≠ j ∧ l ≠ t := by
      have hne : (S \ {i, j, t}).Nonempty := by
        rw [← Finset.card_pos]
        have h5 := Finset.le_card_sdiff ({i, j, t} : Finset (Fin n)) S
        have h6 := Finset.card_le_three (a := i) (b := j) (c := t)
        omega
      obtain ⟨l, hl⟩ := hne
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact ⟨l, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2⟩
    obtain ⟨σ, hσ⟩ := hE.1 l hl
    obtain ⟨D, hD, hnxD, hfalse⟩ := star hE hi hl hli hσ
    rcases hKi D hD hnxD with hDC | hDC
    · rw [hDC] at hfalse
      apply hfalse (nx j) hnxj (Ne.symm hnxne)
      simp [Ne.symm hlj]
    · rw [hDC] at hfalse
      apply hfalse (nx t) hlamC' hlam
      simp [Ne.symm hlt]
  · -- the other literal of `C'` is the auxiliary literal `(y, b)`
    have P1 : ∀ σ : Fin m → Bool,
        Satisfies (Sum.elim (fun t => decide (t = i)) σ) φ → σ y = b := by
      intro σ hσ
      exact forced_of_pair (hC'eq ▸ hC') hσ
    have P2 : ∀ l ∈ S, l ≠ i → l ≠ j → ∀ σ : Fin m → Bool,
        Satisfies (Sum.elim (fun t => decide (t = l)) σ) φ → σ y ≠ b := by
      intro l hl hli hlj σ hσ
      obtain ⟨D, hD, hnxD, hfalse⟩ := star hE hi hl hli hσ
      rcases hKi D hD hnxD with hDC | hDC
      · exfalso
        rw [hDC] at hfalse
        apply hfalse (nx j) hnxj (Ne.symm hnxne)
        simp [Ne.symm hlj]
      · rw [hDC] at hfalse
        exact hfalse (Sum.inr y, b) hlamC' hlam
    have hN : 2 ≤ (N φ y b).card := hneg y b ⟨C', hC', hlamC'⟩
    by_cases hjf : ∀ σ : Fin m → Bool,
        Satisfies (Sum.elim (fun t => decide (t = j)) σ) φ → σ y = b
    · right
      have hsub : ({i, j} : Finset (Fin n)) ⊆ S := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      obtain ⟨h2', hE', hcard⟩ := red_outcome h2 hE {i, j} hsub y b
        (by
          intro t ht σ hσ
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact P1 σ hσ
          · exact hjf σ hσ)
        (by
          intro l hl
          obtain ⟨hlS, hlnot⟩ := Finset.mem_sdiff.mp hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hlnot
          obtain ⟨σ, hσ⟩ := hE.1 l hlS
          exact ⟨σ, hσ, P2 l hlS hlnot.1 hlnot.2 σ hσ⟩)
        hN
      refine ⟨(red φ {i, j} y b).card, ?_, ⟨_, _, h2', hE', ?_, rfl⟩⟩
      · have h3 : 3 ≤ (({i, j} : Finset (Fin n)).biUnion (K φ)).card := by
          have hCKj : C ∈ K φ j := Finset.mem_filter.mpr ⟨hC, hnxj⟩
          obtain ⟨C2, hC2K, hC2ne⟩ : ∃ C2 ∈ K φ j, C2 ≠ C :=
            Finset.exists_mem_ne (by rw [hK2 j hj]; norm_num) C
          obtain ⟨hC2, hnx2⟩ := Finset.mem_filter.mp hC2K
          have hC2notin : C2 ∉ K φ i := by
            intro h
            rcases hKi C2 hC2 (Finset.mem_filter.mp h).2 with hC2C | hC2C
            · exact hC2ne hC2C
            · rw [hC2C, hC'eq] at hnx2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hnx2
              rcases hnx2 with h | h
              · exact hnxne h.symm
              · simp [nx] at h
          have hsub3 : insert C2 (K φ i) ⊆ ({i, j} : Finset (Fin n)).biUnion (K φ) := by
            intro D hD
            rw [Finset.mem_biUnion]
            rcases Finset.mem_insert.mp hD with rfl | h
            · exact ⟨j, by simp, hC2K⟩
            · exact ⟨i, by simp, h⟩
          have h5 := Finset.card_le_card hsub3
          rw [Finset.card_insert_of_notMem hC2notin, hK2 i hi] at h5
          exact h5
        omega
      · rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hij]
    · left
      push Not at hjf
      obtain ⟨σj, hσj, hσjy⟩ := hjf
      obtain ⟨h2', hE', hcard⟩ :=
        red_outcome h2 hE {i} (Finset.singleton_subset_iff.mpr hi) y b
          (by
            intro t ht σ hσ
            rw [Finset.mem_singleton] at ht
            rw [ht] at hσ
            exact P1 σ hσ)
          (by
            intro l hl
            obtain ⟨hlS, hlnot⟩ := Finset.mem_sdiff.mp hl
            rw [Finset.mem_singleton] at hlnot
            by_cases hlj : l = j
            · rw [hlj]
              exact ⟨σj, hσj, hσjy⟩
            · obtain ⟨σ, hσ⟩ := hE.1 l hlS
              exact ⟨σ, hσ, P2 l hlS hlnot hlj σ hσ⟩)
          hN
      refine ⟨(red φ {i} y b).card, ?_, ⟨_, _, h2', hE', ?_, rfl⟩⟩
      · rw [Finset.singleton_biUnion, hK2 i hi] at hcard
        omega
      · rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hi),
          Finset.card_singleton]

end KPS2603.Step

end
