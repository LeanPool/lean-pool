/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module
public import LeanPool.OrderedPathRamsey.Defs
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clique chains on finsets of a linear order

These are the Lean variants of the clique chains `Q_m^{t,s}` in the introduction of the
[pinned research note][note].

[note]: https://github.com/linh-math-proofs/girao-janzer-janzer-2401-02360-p41/blob/352bc8d0b287115ae28a23ad63a25e0ec53c2bef/NOTE.pdf

`Tail G t X A m S`: there are sets `A = X_1 < X_2 < ... < X_{m-1} < S` inside `X`, all `G`-cliques,
consecutive ones completely `G`-adjacent, every set except possibly the last of size `≥ t`.
A `Q` of length `m` is a tail whose first and last sets have size `≥ s` (`HasQ`).
-/

@[expose] public section

namespace GJJ2401

open Finset

variable {α : Type*} [LinearOrder α]

/-- every element of `A` is below every element of `B` -/
def Below (A B : Finset α) : Prop := ∀ a ∈ A, ∀ b ∈ B, a < b

/-- complete bipartite `G`-adjacency between `A` and `B` -/
def Cpl (G : SimpleGraph α) (A B : Finset α) : Prop := ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

/-- `A` is a `G`-clique -/
def Clq (G : SimpleGraph α) (A : Finset α) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b

omit [LinearOrder α] in
lemma Clq.mono {G : SimpleGraph α} {A B : Finset α} (h : Clq G B) (hAB : A ⊆ B) : Clq G A :=
  fun a ha b hb hab => h a (hAB ha) b (hAB hb) hab

/-- clique chain with first set `A`, length `m`, last set `S`, inside `X` -/
inductive Tail (G : SimpleGraph α) (t : ℕ) (X A : Finset α) : ℕ → Finset α → Prop
  | base {S : Finset α} : A ⊆ X → S ⊆ X → Clq G A → Clq G S → S.Nonempty → t ≤ A.card →
      Below A S → Cpl G A S → Tail G t X A 2 S
  | step {S' S : Finset α} {m : ℕ} : Tail G t X A m S' → t ≤ S'.card → S ⊆ X → Clq G S →
      S.Nonempty → Below S' S → Cpl G S' S → Tail G t X A (m + 1) S

namespace Tail

variable {G : SimpleGraph α} {t : ℕ} {X A S : Finset α} {m : ℕ}

lemma two_le (h : Tail G t X A m S) : 2 ≤ m := by
  induction h with
  | base => exact le_rfl
  | step _ _ _ _ _ _ _ ih => omega

lemma last_sub (h : Tail G t X A m S) : S ⊆ X := by
  cases h with
  | base _ h2 => exact h2
  | step _ _ h3 => exact h3

lemma last_clq (h : Tail G t X A m S) : Clq G S := by
  cases h with
  | base _ _ _ h4 => exact h4
  | step _ _ _ h4 => exact h4

lemma last_nonempty (h : Tail G t X A m S) : S.Nonempty := by
  cases h with
  | base _ _ _ _ h5 => exact h5
  | step _ _ _ _ h5 => exact h5

lemma first_sub (h : Tail G t X A m S) : A ⊆ X := by
  induction h with
  | base h1 => exact h1
  | step _ _ _ _ _ _ _ ih => exact ih

lemma first_clq (h : Tail G t X A m S) : Clq G A := by
  induction h with
  | base _ _ h3 => exact h3
  | step _ _ _ _ _ _ _ ih => exact ih

lemma mono {X' : Finset α} (hX : X ⊆ X') (h : Tail G t X A m S) : Tail G t X' A m S := by
  induction h with
  | base h1 h2 h3 h4 h5 h6 h7 h8 => exact .base (h1.trans hX) (h2.trans hX) h3 h4 h5 h6 h7 h8
  | step _ h2 h3 h4 h5 h6 h7 ih => exact .step ih h2 (h3.trans hX) h4 h5 h6 h7

lemma shrink {S₀ : Finset α} (h : Tail G t X A m S) (hS : S₀ ⊆ S) (hne : S₀.Nonempty) :
    Tail G t X A m S₀ := by
  cases h with
  | base h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact .base h1 (hS.trans h2) h3 (h4.mono hS) hne h6 (fun a ha b hb => h7 a ha b (hS hb))
      (fun a ha b hb => h8 a ha b (hS hb))
  | step h1 h2 h3 h4 h5 h6 h7 =>
    exact .step h1 h2 (hS.trans h3) (h4.mono hS) hne (fun a ha b hb => h6 a ha b (hS hb))
      (fun a ha b hb => h7 a ha b (hS hb))

/-- Glue two tails along completely adjacent subsets as in Lemma 4 of the research note. -/
lemma glue (ht : 1 ≤ t) {Y S' U U' : Finset α} {m' : ℕ} (h1 : Tail G t X A m S)
    (hU : U ⊆ S) (hUc : t ≤ U.card) (hU' : U' ⊆ Y) (hU'c : t ≤ U'.card)
    (hlt : Below U U') (hc : Cpl G U U') (h2 : Tail G t X Y m' S') :
    Tail G t X A (m + m') S' := by
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hU'ne : U'.Nonempty := Finset.card_pos.mp (by omega)
  induction h2 with
  | base g1 g2 g3 g4 g5 g6 g7 g8 =>
    have a1 : Tail G t X A m U := h1.shrink hU hUne
    have a2 : Tail G t X A (m + 1) U' :=
      .step a1 hUc (hU'.trans g1) (g3.mono hU') hU'ne hlt hc
    exact .step a2 hU'c g2 g4 g5 (fun a ha b hb => g7 a (hU' ha) b hb)
      (fun a ha b hb => g8 a (hU' ha) b hb)
  | step _ g2 g3 g4 g5 g6 g7 ih =>
    exact .step ih g2 g3 g4 g5 g6 g7

end Tail

/-- `f 0 < f 1 < ... < f (k-1)` and indices at distance `≤ t` are adjacent -/
def PPf (G : SimpleGraph α) (t : ℕ) (f : ℕ → α) (k : ℕ) : Prop :=
  ∀ i j, i < j → j < k → f i < f j ∧ (j ≤ i + t → G.Adj (f i) (f j))

lemma PPf.add_clique {G : SimpleGraph α} {t : ℕ} : ∀ (c : ℕ) (C : Finset α) (f : ℕ → α) (k : ℕ),
    C.card = c → PPf G t f k → Clq G C → (∀ i < k, ∀ v ∈ C, f i < v) →
    (∀ i < k, k ≤ i + t → ∀ v ∈ C, G.Adj (f i) v) →
    ∃ f', PPf G t f' (k + c) ∧ (∀ i < k, f' i = f i) ∧ (∀ i, k ≤ i → i < k + c → f' i ∈ C) := by
  intro c
  induction c with
  | zero =>
    intro C f k _ hf _ _ _
    exact ⟨f, hf, fun _ _ => rfl, fun i h1 h2 => by omega⟩
  | succ c ih =>
    intro C f k hC hf hclq hlt hadj
    have hne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = C.min' hne := ⟨_, rfl⟩
    have hv₀C : v₀ ∈ C := hv₀ ▸ C.min'_mem hne
    have hmin : ∀ v ∈ C, v₀ ≤ v := fun v hv => hv₀ ▸ C.min'_le v hv
    have hf1 : PPf G t (Function.update f k v₀) (k + 1) := by
      intro i j hij hj
      have hik : i ≠ k := by omega
      rw [Function.update_apply, ite_eq_right hik]
      by_cases hjk : j = k
      · rw [Function.update_apply, ite_eq_left hjk]
        exact ⟨hlt i (by omega) v₀ hv₀C, fun h => hadj i (by omega) (by omega) v₀ hv₀C⟩
      · rw [Function.update_apply, ite_eq_right hjk]
        exact hf i j hij (by omega)
    obtain ⟨f', h1, h2, h3⟩ := ih (C.erase v₀) (Function.update f k v₀) (k + 1)
      (by rw [Finset.card_erase_of_mem hv₀C, hC]; rfl) hf1 (hclq.mono (Finset.erase_subset _ _))
      (by
        intro i hi v hv
        have hvC := Finset.mem_of_mem_erase hv
        have hvne := Finset.ne_of_mem_erase hv
        by_cases hik : i = k
        · rw [Function.update_apply, ite_eq_left hik]
          exact lt_of_le_of_ne (hmin v hvC) (Ne.symm hvne)
        · rw [Function.update_apply, ite_eq_right hik]
          exact hlt i (by omega) v hvC)
      (by
        intro i hi hki v hv
        have hvC := Finset.mem_of_mem_erase hv
        have hvne := Finset.ne_of_mem_erase hv
        by_cases hik : i = k
        · rw [Function.update_apply, ite_eq_left hik]
          exact hclq v₀ hv₀C v hvC (Ne.symm hvne)
        · rw [Function.update_apply, ite_eq_right hik]
          exact hadj i (by omega) (by omega) v hvC)
    refine ⟨f', by rwa [show k + (c + 1) = k + 1 + c by omega], ?_, ?_⟩
    · intro i hi
      rw [h2 i (by omega), Function.update_apply, ite_eq_right (by omega)]
    · intro i hki hi
      by_cases hik : i = k
      · rw [h2 i (by omega), Function.update_apply, ite_eq_left hik]
        exact hv₀C
      · exact Finset.mem_of_mem_erase (h3 i (by omega) (by omega))

lemma Tail.path_inv {G : SimpleGraph α} {t : ℕ} {X A S : Finset α} {m : ℕ} (ht : 1 ≤ t)
    (h : Tail G t X A m S) :
    ∃ f k, PPf G t f k ∧ m ≤ k + 1 ∧ (∀ i < k, ∀ v ∈ S, f i < v) ∧
      (∀ i < k, k ≤ i + t → ∀ v ∈ S, G.Adj (f i) v) := by
  induction h with
  | @base S h1 h2 h3 h4 h5 h6 h7 h8 =>
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀⟩ := hAne
    obtain ⟨f, hf, _, hf3⟩ := PPf.add_clique (G := G) (t := t) A.card A (fun _ => a₀) 0 rfl
      (fun i j _ hj => by omega) h3 (fun i hi => by omega) (fun i hi => by omega)
    refine ⟨f, 0 + A.card, hf, by omega, ?_, ?_⟩
    · intro i hi v hv
      exact h7 _ (hf3 i (by omega) hi) v hv
    · intro i hi _ v hv
      exact h8 _ (hf3 i (by omega) hi) v hv
  | @step S' S m h1 h2 h3 h4 h5 h6 h7 ih =>
    obtain ⟨f, k, hf, hk, hlt, hadj⟩ := ih
    obtain ⟨f', hf', hf2, hf3⟩ := PPf.add_clique S'.card S' f k rfl hf h1.last_clq hlt hadj
    obtain ⟨b₀, hb₀⟩ := h1.last_nonempty
    refine ⟨f', k + S'.card, hf', by omega, ?_, ?_⟩
    · intro i hi v hv
      by_cases hik : i < k
      · rw [hf2 i hik]
        exact (hlt i hik b₀ hb₀).trans (h6 b₀ hb₀ v hv)
      · exact h6 _ (hf3 i (by omega) hi) v hv
    · intro i hi hki v hv
      exact h7 _ (hf3 i (by omega) hi) v hv

/-- The tail form of (Q1) in the research note. A tail of length `m ≥ n` contains an increasing
`t`-th path power on `n` vertices. -/
theorem Tail.exists_embedding {G : SimpleGraph α} {t : ℕ} {X A S : Finset α} {m : ℕ} (ht : 1 ≤ t)
    (h : Tail G t X A m S) (n : ℕ) (hn : n ≤ m) :
    ∃ g : Fin n → α, StrictMono g ∧
      ∀ i j : Fin n, i < j → j.val ≤ i.val + t → G.Adj (g i) (g j) := by
  obtain ⟨f, k, hf, hk, hlt, hadj⟩ := h.path_inv ht
  obtain ⟨f', hf', _, _⟩ := PPf.add_clique S.card S f k rfl hf h.last_clq hlt hadj
  have hS : 1 ≤ S.card := Finset.card_pos.mpr h.last_nonempty
  refine ⟨fun i => f' i.val, ?_, ?_⟩
  · intro i j hij
    exact (hf' i.val j.val hij (by have := j.isLt; omega)).1
  · intro i j hij hji
    exact (hf' i.val j.val hij (by have := j.isLt; omega)).2 hji

theorem containsOrderedCopy_of_tail {N : ℕ} {R : SimpleGraph (Fin N)} {t : ℕ}
    {X A S : Finset (Fin N)} {m : ℕ} (ht : 1 ≤ t) (h : Tail R t X A m S) (n : ℕ) (hn : n ≤ m) :
    ContainsOrderedCopy (pathPower n t) R := by
  obtain ⟨g, hg, hadj⟩ := h.exists_embedding ht n hn
  refine ⟨g, hg, ?_⟩
  intro u v huv
  obtain ⟨hne, h1, h2⟩ := huv
  rcases lt_or_gt_of_ne hne with h | h
  · exact hadj u v h h2
  · exact (hadj v u h h1).symm

/-- initial segment of a finset -/
lemma exists_lower (C : Finset α) :
    ∀ k ≤ C.card, ∃ L ⊆ C, L.card = k ∧ ∀ a ∈ L, ∀ b ∈ C, b ∉ L → a < b := by
  intro k
  induction k with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨L, hL, hLc, hlow⟩ := ih (by omega)
    have hne : (C \ L).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hL]; omega
    obtain ⟨c, hc⟩ : ∃ c, c = (C \ L).min' hne := ⟨_, rfl⟩
    have hcm : c ∈ C \ L := hc ▸ (C \ L).min'_mem hne
    have hmin : ∀ b ∈ C \ L, c ≤ b := fun b hb => hc ▸ (C \ L).min'_le b hb
    rw [Finset.mem_sdiff] at hcm
    refine ⟨insert c L, Finset.insert_subset hcm.1 hL, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hcm.2, hLc]
    · intro a ha b hb hbL
      rw [Finset.mem_insert, not_or] at hbL
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]
        exact lt_of_le_of_ne (hmin b (Finset.mem_sdiff.mpr ⟨hb, hbL.2⟩)) (Ne.symm hbL.1)
      · exact hlow a h b hb hbL.2

/-- The clique case of (Q2) in the research note. A clique of size `≥ m * s` contains a chain
of length `m`. -/
lemma Clq.exists_tail {G : SimpleGraph α} {t s : ℕ} (ht : 1 ≤ t) (hts : t ≤ s) :
    ∀ m, 2 ≤ m → ∀ C : Finset α, Clq G C → m * s ≤ C.card →
      ∃ A S, Tail G t C A m S ∧ s ≤ A.card ∧ s ≤ S.card := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro C hC hcard
    obtain ⟨L, hL, hLc, hlow⟩ := exists_lower C s (by omega)
    have hSc : (C \ L).card = C.card - s := by rw [Finset.card_sdiff_of_subset hL, hLc]
    refine ⟨L, C \ L, ?_, by omega, by omega⟩
    refine .base hL Finset.sdiff_subset (hC.mono hL) (hC.mono Finset.sdiff_subset)
      (Finset.card_pos.mp (by omega)) (by omega) ?_ ?_
    · intro a ha b hb
      rw [Finset.mem_sdiff] at hb
      exact hlow a ha b hb.1 hb.2
    · intro a ha b hb
      rw [Finset.mem_sdiff] at hb
      exact hC a (hL ha) b hb.1 (fun h => hb.2 (h ▸ ha))
  | succ m hm ih =>
    intro C hC hcard
    have h1 : (m + 1) * s = m * s + s := by ring
    obtain ⟨L, hL, hLc, hlow⟩ := exists_lower C (m * s) (by omega)
    obtain ⟨A, S', hT, hA, hS'⟩ := ih L (hC.mono hL) (by omega)
    have hSc : (C \ L).card = C.card - m * s := by rw [Finset.card_sdiff_of_subset hL, hLc]
    refine ⟨A, C \ L, ?_, hA, by omega⟩
    refine .step (hT.mono hL) (by omega) Finset.sdiff_subset (hC.mono Finset.sdiff_subset)
      (Finset.card_pos.mp (by omega)) ?_ ?_
    · intro a ha b hb
      rw [Finset.mem_sdiff] at hb
      exact hlow a (hT.last_sub ha) b hb.1 hb.2
    · intro a ha b hb
      rw [Finset.mem_sdiff] at hb
      exact hC a (hL (hT.last_sub ha)) b hb.1 (fun h => hb.2 (h ▸ hT.last_sub ha))

open scoped Classical in
/-- Pigeonholing neighbourhood traces supplies the complete bipartite graph needed in the
proof where the research note uses the counting argument of Lemma 3. -/
lemma exists_biclique (G : SimpleGraph α) (t : ℕ) (S Y : Finset α)
    (hdeg : ∀ y ∈ Y, t ≤ (S.filter (fun x => G.Adj x y)).card)
    (hY : t * 2 ^ S.card ≤ Y.card) (_ : Y.Nonempty) :
    ∃ U ⊆ S, ∃ U' ⊆ Y, t ≤ U.card ∧ t ≤ U'.card ∧ Cpl G U U' := by
  by_cases ht : t = 0
  · exact ⟨∅, Finset.empty_subset _, Y, subset_rfl, by omega, by omega, fun a ha => by simp at ha⟩
  have hmaps : ∀ y ∈ Y, S.filter (fun x => G.Adj x y) ∈ S.powerset := fun y _ =>
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hcard : S.powerset.card * t ≤ Y.card := by
    rw [Finset.card_powerset]; linarith [mul_comm t (2 ^ S.card)]
  obtain ⟨P, hP, hfib⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
    ⟨∅, Finset.empty_mem_powerset _⟩ hcard
  have hne : (Y.filter (fun y => S.filter (fun x => G.Adj x y) = P)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨y₀, hy₀⟩ := hne
  rw [Finset.mem_filter] at hy₀
  refine ⟨P, Finset.mem_powerset.mp hP, _, Finset.filter_subset _ _, ?_, hfib, ?_⟩
  · rw [← hy₀.2]; exact hdeg y₀ hy₀.1
  · intro x hx y hy
    rw [Finset.mem_filter] at hy
    rw [← hy.2, Finset.mem_filter] at hx
    exact hx.2

/-- A cover by at most `M` members leaves every family member with a small uncovered remainder.
This gives the cover bound used in property (T) of the research note. -/
lemma exists_cover (W : Finset α → Prop) (C : Finset α → Finset α) (X : Finset α)
    (hC : ∀ S, C S ⊆ X) (M q : ℕ) (hq : X.card < M * (q + 1)) :
    ∃ F : Finset (Finset α), F.card ≤ M ∧ (∀ S ∈ F, W S) ∧
      ∀ S, W S → (C S \ F.biUnion C).card ≤ q := by
  have key : ∀ j, ∃ F : Finset (Finset α), F.card ≤ j ∧ (∀ S ∈ F, W S) ∧
      ((∀ S, W S → (C S \ F.biUnion C).card ≤ q) ∨ j * (q + 1) ≤ (F.biUnion C).card) := by
    intro j
    induction j with
    | zero => exact ⟨∅, by simp, by simp, Or.inr (by simp)⟩
    | succ j ih =>
      obtain ⟨F, hF, hW, h⟩ := ih
      rcases h with h | h
      · exact ⟨F, by omega, hW, Or.inl h⟩
      · by_cases hall : ∀ S, W S → (C S \ F.biUnion C).card ≤ q
        · exact ⟨F, by omega, hW, Or.inl hall⟩
        · obtain ⟨S, hS'⟩ := not_forall.mp hall
          obtain ⟨hS, hSq⟩ := Classical.not_imp.mp hS'
          refine ⟨insert S F, ?_, ?_, Or.inr ?_⟩
          · exact (Finset.card_insert_le _ _).trans (by omega)
          · intro S' hS'
            rcases Finset.mem_insert.mp hS' with h' | h'
            · rw [h']; exact hS
            · exact hW S' h'
          · rw [Finset.biUnion_insert]
            have h3 := Finset.card_sdiff_add_card (C S) (F.biUnion C)
            have h4 : (j + 1) * (q + 1) = j * (q + 1) + (q + 1) := by ring
            omega
  obtain ⟨F, hF, hW, h⟩ := key M
  refine ⟨F, hF, hW, ?_⟩
  rcases h with h | h
  · exact h
  · exfalso
    have : (F.biUnion C).card ≤ X.card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr (fun S _ => hC S))
    omega

/-- `X` contains a `G`-chain of length `≥ m` with both end sets of size `≥ s`. -/
def HasQ (G : SimpleGraph α) (t s : ℕ) (X : Finset α) (m : ℕ) : Prop :=
  ∃ A S m', m ≤ m' ∧ Tail G t X A m' S ∧ s ≤ A.card ∧ s ≤ S.card

lemma HasQ.mono {G : SimpleGraph α} {t s : ℕ} {X X' : Finset α} {m : ℕ} (hX : X ⊆ X')
    (h : HasQ G t s X m) : HasQ G t s X' m := by
  obtain ⟨A, S, m', hm, hT, hA, hS⟩ := h
  exact ⟨A, S, m', hm, hT.mono hX, hA, hS⟩

lemma HasQ.anti {G : SimpleGraph α} {t s : ℕ} {X : Finset α} {m k : ℕ} (hk : k ≤ m)
    (h : HasQ G t s X m) : HasQ G t s X k := by
  obtain ⟨A, S, m', hm, hT, hA, hS⟩ := h
  exact ⟨A, S, m', by omega, hT, hA, hS⟩

lemma HasQ.two {G : SimpleGraph α} {t s : ℕ} {X : Finset α} {m : ℕ}
    (h : HasQ G t s X m) : HasQ G t s X 2 := by
  obtain ⟨A, S, m', hm, hT, hA, hS⟩ := h
  exact ⟨A, S, m', hT.two_le, hT, hA, hS⟩

end GJJ2401
