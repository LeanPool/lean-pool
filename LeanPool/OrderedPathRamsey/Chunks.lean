/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module
public import LeanPool.OrderedPathRamsey.Defs
public import LeanPool.OrderedPathRamsey.Chain
public import LeanPool.OrderedPathRamsey.Split
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse chunks, classical Ramsey, and the common induction
-/

@[expose] public section

namespace GJJ2401

open Finset

variable {α : Type*} [LinearOrder α]

open scoped Classical in
/-- sparse part of chunk `a` -/
noncomputable def sparse (G : SimpleGraph α) (U : Finset α) (w K H a : ℕ) : Finset α :=
  (chunk U w a).filter (fun v => v ∉ denseV G U w K H)

open scoped Classical in
lemma sparse_P (G : SimpleGraph α) (U : Finset α) (w K H : ℕ) {a₀ a : ℕ} (h1 : a₀ < a)
    (h2 : a < K) {x : α} (hx : x ∈ sparse G U w K H a₀) :
    4 * H * ((chunk U w a).filter (fun u => G.Adj x u)).card < w := by
  rw [sparse, Finset.mem_filter] at hx
  by_contra hcon
  apply hx.2
  exact Finset.mem_filter.mpr ⟨chunk_sub U w a₀ hx.1, a₀, a, h1, h2, hx.1, not_lt.mp hcon⟩

open scoped Classical in
lemma card_le_dense_sparse (G : SimpleGraph α) (U : Finset α) (w K H : ℕ) (hK : 1 ≤ K)
    (hcov : U.card ≤ K * w + K) :
    U.card ≤ (denseV G U w K H).card + ∑ a ∈ Finset.range K, (sparse G U w K H a).card + K := by
  have h1 := chunk_cover U K w hK hcov
  have h2 : (Finset.range K).biUnion (chunk U w) ⊆
      denseV G U w K H ∪ (Finset.range K).biUnion (sparse G U w K H) := by
    intro u hu
    obtain ⟨a, ha, hua⟩ := Finset.mem_biUnion.mp hu
    by_cases hd : u ∈ denseV G U w K H
    · exact Finset.mem_union_left _ hd
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hua, hd⟩⟩)
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_union_le (denseV G U w K H)
    ((Finset.range K).biUnion (sparse G U w K H))
  have h5 : ((Finset.range K).biUnion (sparse G U w K H)).card ≤
      ∑ a ∈ Finset.range K, (sparse G U w K H a).card := Finset.card_biUnion_le
  omega

open scoped Classical in
lemma exists_max_Q {G : SimpleGraph α} {t s n : ℕ} {D : Finset α} (hQ : HasQ G t s D 2)
    (hfree : ¬ HasQ G t s D n) :
    ∃ k, 2 ≤ k ∧ (∃ A S, Tail G t D A k S ∧ s ≤ A.card ∧ s ≤ S.card) ∧
      ¬ HasQ G t s D (k + 1) := by
  by_contra hcon
  have h : ∀ k, HasQ G t s D (k + 2) := by
    intro k
    induction k with
    | zero => exact hQ
    | succ k ih =>
      obtain ⟨A', S', m', hm', hT', hA', hS'⟩ := ih
      by_contra hno
      exact hcon ⟨m', hT'.two_le, ⟨A', S', hT', hA', hS'⟩, fun h => hno (h.anti (by omega))⟩
  exact hfree ((h n).anti (by omega))

open scoped Classical in
/-- Claim D of the upstream research note in linear form. -/
theorem sparse_chain (G : SimpleGraph α) (t s s₁ K w H n : ℕ) (X : Finset α)
    (Uc B : ℕ → Finset α) (α' β : ℝ)
    (ht : 1 ≤ t) (hs₁ : 2 * t ≤ s₁) (hss : s₁ ≤ s) (hsb : t * 2 ^ s₁ ≤ s) (hw : 1 ≤ w)
    (hH : 1 ≤ H) (hβ : 0 ≤ β)
    (hB : ∀ a, B a ⊆ Uc a) (hBX : ∀ a, B a ⊆ X) (hUw : ∀ a, (Uc a).card ≤ w)
    (hbel : ∀ a b, a < b → Below (Uc a) (Uc b))
    (hP : ∀ a₀ a, a₀ < a → a < K → ∀ x ∈ B a₀,
      4 * H * ((Uc a).filter (fun u => G.Adj x u)).card < w)
    (hfree : ¬ HasQ Gᶜ t s X n)
    (hb : ∀ Y ⊆ X, Y.card ≤ w → ∀ k, ¬ HasQ Gᶜ t s Y (k + 1) → (Y.card : ℝ) ≤ α' + β * k) :
    (∑ a ∈ Finset.range K, ((B a).card : ℝ)) ≤ K * (α' + w / (2 * H)) + β * n := by
  have hγ : (0 : ℝ) ≤ (w : ℝ) / (2 * H) := by positivity
  have key : ∀ j, j ≤ K → ∃ m : ℕ,
      (m = 0 ∨ ∃ A T a₀, a₀ < j ∧ Tail Gᶜ t X A m T ∧ s ≤ A.card ∧ s ≤ T.card ∧ T ⊆ B a₀) ∧
      (∑ a ∈ Finset.range j, ((B a).card : ℝ)) ≤ j * (α' + w / (2 * H)) + β * m := by
    intro j
    induction j with
    | zero => intro _; exact ⟨0, Or.inl rfl, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨m, hst, hsum⟩ := ih (by omega)
      have hD : ∃ D ⊆ B j, ((B j).card : ℝ) ≤ D.card + w / (2 * H) ∧
          (m = 0 ∨ ∃ A T a₀ T₀, a₀ < j ∧ Tail Gᶜ t X A m T ∧ s ≤ A.card ∧ s ≤ T.card ∧
            T ⊆ B a₀ ∧ T₀ ⊆ T ∧ T₀.card = s₁ ∧
            ∀ v ∈ D, t ≤ (T₀.filter (fun x => Gᶜ.Adj x v)).card) := by
        rcases hst with h0 | ⟨A, T, a₀, ha₀, hT, hA, hTc, hTB⟩
        · exact ⟨B j, subset_rfl, by linarith, Or.inl h0⟩
        · obtain ⟨T₀, hT₀, hT₀c⟩ := Finset.exists_subset_card_eq (show s₁ ≤ T.card by omega)
          refine ⟨(B j).filter (fun v => t ≤ (T₀.filter (fun x => Gᶜ.Adj x v)).card),
            Finset.filter_subset _ _, ?_,
            Or.inr ⟨A, T, a₀, T₀, ha₀, hT, hA, hTc, hTB, hT₀, hT₀c,
              fun v hv => (Finset.mem_filter.mp hv).2⟩⟩
          obtain ⟨E, hE⟩ : ∃ E, E = (B j).filter
            (fun v => ¬ t ≤ (T₀.filter (fun x => Gᶜ.Adj x v)).card) := ⟨_, rfl⟩
          have hsplit : ((B j).filter
              (fun v => t ≤ (T₀.filter (fun x => Gᶜ.Adj x v)).card)).card + E.card =
              (B j).card := by
            rw [hE]; exact Finset.card_filter_add_card_filter_not _
          have hdeg : ∀ v ∈ E, s₁ ≤ (T₀.filter (fun x => G.Adj x v)).card + (t - 1) := by
            intro v hv
            rw [hE, Finset.mem_filter] at hv
            have hvne : ∀ x ∈ T₀, x ≠ v := by
              intro x hx
              exact (hbel a₀ j ha₀ x (hB a₀ (hTB (hT₀ hx))) v (hB j hv.1)).ne
            have h1 := Finset.card_filter_add_card_filter_not (s := T₀)
              (fun x => G.Adj x v)
            have h2 : (T₀.filter (fun x => ¬ G.Adj x v)).card ≤
                (T₀.filter (fun x => Gᶜ.Adj x v)).card := by
              apply Finset.card_le_card
              intro x hx
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, (SimpleGraph.compl_adj G x v).mpr ⟨hvne x hx.1, hx.2⟩⟩
            have h3 := hv.2
            omega
          have hdc : ∑ v ∈ E, (T₀.filter (fun x => G.Adj x v)).card =
              ∑ x ∈ T₀, (E.filter (fun v => G.Adj x v)).card := by
            simp only [Finset.card_filter]
            exact Finset.sum_comm
          have hup : ∀ x ∈ T₀, 4 * H * (E.filter (fun v => G.Adj x v)).card + 1 ≤ w := by
            intro x hx
            have h1 := hP a₀ j ha₀ (by omega) x (hTB (hT₀ hx))
            have h2 : (E.filter (fun v => G.Adj x v)).card ≤
                ((Uc j).filter (fun u => G.Adj x u)).card := by
              apply Finset.card_le_card
              intro v hv
              rw [Finset.mem_filter] at hv ⊢
              rw [hE] at hv
              exact ⟨hB j (Finset.mem_filter.mp hv.1).1, hv.2⟩
            have h3 := Nat.mul_le_mul_left (4 * H) h2
            omega
          have h1 : E.card * s₁ ≤ ∑ v ∈ E, ((T₀.filter (fun x => G.Adj x v)).card + (t - 1)) := by
            rw [← smul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum hdeg
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hdc] at h1
          have h2 : ∑ x ∈ T₀, (4 * H * (E.filter (fun v => G.Adj x v)).card + 1) ≤
              ∑ _x ∈ T₀, w := Finset.sum_le_sum hup
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
            smul_eq_mul, smul_eq_mul, mul_one, hT₀c] at h2
          obtain ⟨Sg, hSg⟩ : ∃ Sg, Sg = ∑ x ∈ T₀, (E.filter (fun v => G.Adj x v)).card :=
            ⟨_, rfl⟩
          rw [← hSg] at h1 h2
          have a1 : 2 * (E.card * (t - 1)) + 2 * E.card ≤ E.card * s₁ := by
            have h : 2 * (t - 1) + 2 ≤ s₁ := by omega
            calc 2 * (E.card * (t - 1)) + 2 * E.card = E.card * (2 * (t - 1) + 2) := by ring
              _ ≤ E.card * s₁ := Nat.mul_le_mul_left _ h
          have a2 : E.card * s₁ ≤ 2 * Sg := by omega
          have a3 : 2 * H * (E.card * s₁) ≤ 4 * H * Sg := by
            calc 2 * H * (E.card * s₁) ≤ 2 * H * (2 * Sg) := Nat.mul_le_mul_left _ a2
              _ = 4 * H * Sg := by ring
          have a4 : (2 * H * E.card + 1) * s₁ ≤ w * s₁ := by
            have h : (2 * H * E.card + 1) * s₁ = 2 * H * (E.card * s₁) + s₁ := by ring
            rw [h, mul_comm w s₁]; omega
          have a5 : 2 * H * E.card + 1 ≤ w := Nat.le_of_mul_le_mul_right a4 (by omega)
          have a6 : (2 * H * E.card : ℝ) ≤ w := by exact_mod_cast (by omega : 2 * H * E.card ≤ w)
          have a7 : (E.card : ℝ) ≤ w / (2 * H) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          have a8 : ((B j).card : ℝ) = ((B j).filter
              (fun v => t ≤ (T₀.filter (fun x => Gᶜ.Adj x v)).card)).card + E.card := by
            exact_mod_cast hsplit.symm
          linarith
      obtain ⟨D, hDB, hDsz, hst'⟩ := hD
      have hDX : D ⊆ X := hDB.trans (hBX j)
      have hDw : D.card ≤ w := (Finset.card_le_card (hDB.trans (hB j))).trans (hUw j)
      have hfreeD : ¬ HasQ Gᶜ t s D n := fun h => hfree (h.mono hDX)
      by_cases hQ : HasQ Gᶜ t s D 2
      · obtain ⟨k, hk2, ⟨A', S', hT', hA', hS'⟩, hmax⟩ := exists_max_Q hQ hfreeD
        have hsz := hb D hDX hDw k hmax
        refine ⟨m + k, Or.inr ?_, ?_⟩
        · rcases hst' with h0 | ⟨A, T, a₀, T₀, ha₀, hT, hA, hTc, hTB, hT₀, hT₀c, hdeg⟩
          · refine ⟨A', S', j, by omega, ?_, hA', hS', hT'.last_sub.trans hDB⟩
            rw [h0, zero_add]; exact hT'.mono hDX
          · obtain ⟨U, hU, U', hU', hUc, hU'c, hcpl⟩ := exists_biclique Gᶜ t T₀ A'
              (fun y hy => by convert hdeg y (hT'.first_sub hy)) (by rw [hT₀c]; omega)
              (Finset.card_pos.mp (by omega))
            have hbelow : Below U U' := fun u hu u' hu' =>
              hbel a₀ j ha₀ u (hB a₀ (hTB (hT₀ (hU hu)))) u'
                (hB j (hDB (hT'.first_sub (hU' hu'))))
            exact ⟨A, S', j, by omega,
              hT.glue ht (hU.trans hT₀) hUc hU' hU'c hbelow hcpl (hT'.mono hDX), hA, hS',
              hT'.last_sub.trans hDB⟩
        · rw [Finset.sum_range_succ]; push_cast; linarith
      · have hsz := hb D hDX hDw 0 (fun h => hQ h.two)
        refine ⟨m, ?_, ?_⟩
        · rcases hst' with h0 | ⟨A, T, a₀, T₀, ha₀, hT, hA, hTc, hTB, _⟩
          · exact Or.inl h0
          · exact Or.inr ⟨A, T, a₀, by omega, hT, hA, hTc, hTB⟩
        · rw [Finset.sum_range_succ]; push_cast
          have h0 : (D.card : ℝ) ≤ α' := by simpa using hsz
          linarith
  obtain ⟨m, hst, hsum⟩ := key K le_rfl
  have hmn : m ≤ n := by
    rcases hst with h0 | ⟨A, T, a₀, _, hT, hA, hTc, _⟩
    · omega
    · by_contra hc
      exact hfree ⟨A, T, m, by omega, hT, hA, hTc⟩
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have := mul_le_mul_of_nonneg_left hmn' hβ
  linarith

open scoped Classical in
/-- A greedy clique in the complement, following `sparse_clique` in the pinned
[upstream Lean proof][sparse-clique].

[sparse-clique]: https://github.com/linh-math-proofs/girao-janzer-janzer-2401-02360-p41/blob/352bc8d0b287115ae28a23ad63a25e0ec53c2bef/Chunks.lean#L206
-/
theorem sparse_clique (G : SimpleGraph α) (K w H r : ℕ) (Uc B : ℕ → Finset α) (hw : 1 ≤ w)
    (hB : ∀ a, B a ⊆ Uc a) (hbel : ∀ a b, a < b → Below (Uc a) (Uc b))
    (hP : ∀ a₀ a, a₀ < a → a < K → ∀ x ∈ B a₀,
      4 * H * ((Uc a).filter (fun u => G.Adj x u)).card < w) :
    ∀ I : Finset ℕ, (∀ a ∈ I, a < K ∧ r * w ≤ 4 * H * (B a).card) → I.card ≤ r →
      ∃ C : Finset α, Clq Gᶜ C ∧ C.card = I.card ∧ C ⊆ I.biUnion B := by
  intro I
  induction I using Finset.induction_on_max with
  | empty => intro _ _; exact ⟨∅, fun a ha => by simp at ha, rfl, by simp⟩
  | insert a I hmax ih =>
    intro hI hIr
    have haI : a ∉ I := fun h => lt_irrefl a (hmax a h)
    rw [Finset.card_insert_of_notMem haI] at hIr
    obtain ⟨C, hC, hCc, hCI⟩ := ih (fun b hb => hI b (Finset.mem_insert_of_mem hb)) (by omega)
    obtain ⟨haK, haB⟩ := hI a (Finset.mem_insert_self a I)
    have hCx : ∀ x ∈ C, ∃ a₀, a₀ < a ∧ x ∈ B a₀ := by
      intro x hx
      obtain ⟨a₀, ha₀, hxa⟩ := Finset.mem_biUnion.mp (hCI hx)
      exact ⟨a₀, hmax a₀ ha₀, hxa⟩
    obtain ⟨bad, hbad⟩ : ∃ bad, bad = (B a).filter (fun u => ∃ x ∈ C, G.Adj x u) := ⟨_, rfl⟩
    have hbadc : 4 * H * bad.card + C.card ≤ C.card * w := by
      have h1 : bad ⊆ C.biUnion (fun x => (Uc a).filter (fun u => G.Adj x u)) := by
        intro u hu
        rw [hbad, Finset.mem_filter] at hu
        obtain ⟨x, hx, hxu⟩ := hu.2
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hB a hu.1, hxu⟩⟩
      have h2 : bad.card ≤ ∑ x ∈ C, ((Uc a).filter (fun u => G.Adj x u)).card :=
        (Finset.card_le_card h1).trans Finset.card_biUnion_le
      have h3 : ∑ x ∈ C, (4 * H * ((Uc a).filter (fun u => G.Adj x u)).card + 1) ≤
          ∑ _x ∈ C, w := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨a₀, ha₀, hxa⟩ := hCx x hx
        have h := hP a₀ a ha₀ haK x hxa
        omega
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, mul_one] at h3
      have h4 := Nat.mul_le_mul_left (4 * H) h2
      omega
    have hlt : bad.card < (B a).card := by
      have h1 : (C.card + 1) * w ≤ r * w := Nat.mul_le_mul_right _ (by omega)
      have h2 : (C.card + 1) * w = C.card * w + w := by ring
      have h3 : 4 * H * bad.card < 4 * H * (B a).card := by omega
      exact Nat.lt_of_mul_lt_mul_left h3
    obtain ⟨y, hyB, hybad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hnadj : ∀ x ∈ C, ¬ G.Adj x y := by
      intro x hx hxy
      apply hybad
      rw [hbad]
      exact Finset.mem_filter.mpr ⟨hyB, x, hx, hxy⟩
    have hlt' : ∀ x ∈ C, x < y := by
      intro x hx
      obtain ⟨a₀, ha₀, hxa⟩ := hCx x hx
      exact hbel a₀ a ha₀ x (hB a₀ hxa) y (hB a hyB)
    have hyC : y ∉ C := fun h => lt_irrefl y (hlt' y h)
    refine ⟨insert y C, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact absurd (hu.trans hv.symm) huv
      · rw [hu]
        exact (SimpleGraph.compl_adj G y v).mpr ⟨(hlt' v hv).ne', fun h => hnadj v hv h.symm⟩
      · rw [hv]
        exact (SimpleGraph.compl_adj G u y).mpr ⟨(hlt' u hu).ne, hnadj u hu⟩
      · exact hC u hu v hv huv
    · rw [Finset.card_insert_of_notMem hyC, hCc, Finset.card_insert_of_notMem haI]
    · intro u hu
      rcases Finset.mem_insert.mp hu with h | h
      · rw [h]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self a I, hyB⟩
      · obtain ⟨a₀, ha₀, hua⟩ := Finset.mem_biUnion.mp (hCI h)
        exact Finset.mem_biUnion.mpr ⟨a₀, Finset.mem_insert_of_mem ha₀, hua⟩

open scoped Classical in
theorem sparse_clique_sum (G : SimpleGraph α) (K w H r : ℕ) (X : Finset α)
    (Uc B : ℕ → Finset α) (hw : 1 ≤ w)
    (hB : ∀ a, B a ⊆ Uc a) (hBX : ∀ a, B a ⊆ X) (hUw : ∀ a, (Uc a).card ≤ w)
    (hbel : ∀ a b, a < b → Below (Uc a) (Uc b))
    (hP : ∀ a₀ a, a₀ < a → a < K → ∀ x ∈ B a₀,
      4 * H * ((Uc a).filter (fun u => G.Adj x u)).card < w)
    (hfree : ¬ ∃ C ⊆ X, Clq Gᶜ C ∧ r ≤ C.card) :
    4 * H * ∑ a ∈ Finset.range K, (B a).card ≤ 4 * H * r * w + K * (r * w) := by
  obtain ⟨I, hI⟩ : ∃ I, I = (Finset.range K).filter (fun a => r * w ≤ 4 * H * (B a).card) :=
    ⟨_, rfl⟩
  have hIr : I.card < r := by
    by_contra hcon
    obtain ⟨I', hI', hI'c⟩ := Finset.exists_subset_card_eq (not_lt.mp hcon)
    obtain ⟨C, hC, hCc, hCI⟩ := sparse_clique G K w H r Uc B hw hB hbel hP I'
      (fun a ha => by
        have h := hI' ha
        rw [hI, Finset.mem_filter] at h
        exact ⟨Finset.mem_range.mp h.1, h.2⟩) (by omega)
    exact hfree ⟨C, hCI.trans (Finset.biUnion_subset.mpr (fun a _ => hBX a)), hC, by omega⟩
  have hper : ∀ a ∈ Finset.range K,
      4 * H * (B a).card ≤ (if a ∈ I then 4 * H * w else 0) + r * w := by
    intro a ha
    by_cases haI : a ∈ I
    · rw [ite_eq_left haI]
      have h1 := (Finset.card_le_card (hB a)).trans (hUw a)
      have h2 := Nat.mul_le_mul_left (4 * H) h1
      omega
    · rw [ite_eq_right haI]
      have h1 : ¬ r * w ≤ 4 * H * (B a).card := fun h => haI (by
        rw [hI]; exact Finset.mem_filter.mpr ⟨ha, h⟩)
      omega
  calc 4 * H * ∑ a ∈ Finset.range K, (B a).card
      = ∑ a ∈ Finset.range K, 4 * H * (B a).card := Finset.mul_sum _ _ _
    _ ≤ ∑ a ∈ Finset.range K, ((if a ∈ I then 4 * H * w else 0) + r * w) :=
        Finset.sum_le_sum hper
    _ = ((Finset.range K).filter (fun a => a ∈ I)).card * (4 * H * w) + K * (r * w) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter,
          Finset.sum_const, smul_eq_mul, Finset.card_range]
    _ ≤ 4 * H * r * w + K * (r * w) := by
        have h1 : ((Finset.range K).filter (fun a => a ∈ I)).card ≤ I.card :=
          Finset.card_le_card (fun a ha => (Finset.mem_filter.mp ha).2)
        have h2 : ((Finset.range K).filter (fun a => a ∈ I)).card * (4 * H * w) ≤
            r * (4 * H * w) := Nat.mul_le_mul_right _ (by omega)
        have h3 : r * (4 * H * w) = 4 * H * r * w := by ring
        omega

open scoped Classical in
/-- classical Ramsey theorem for finsets -/
theorem ramsey_finset : ∀ a b : ℕ, ∃ R : ℕ, ∀ (β : Type) [LinearOrder β] (G : SimpleGraph β)
    (X : Finset β), R ≤ X.card →
    (∃ C ⊆ X, Clq G C ∧ a ≤ C.card) ∨ (∃ C ⊆ X, Clq Gᶜ C ∧ b ≤ C.card) := by
  intro a
  induction a with
  | zero =>
    intro b
    exact ⟨0, fun β _ G X _ =>
      Or.inl ⟨∅, Finset.empty_subset _, fun x hx => by simp at hx, le_rfl⟩⟩
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      exact ⟨0, fun β _ G X _ =>
        Or.inr ⟨∅, Finset.empty_subset _, fun x hx => by simp at hx, le_rfl⟩⟩
    | succ b ihb =>
      obtain ⟨R1, h1⟩ := iha (b + 1)
      obtain ⟨R2, h2⟩ := ihb
      refine ⟨R1 + R2 + 1, fun β _ G X hX => ?_⟩
      obtain ⟨v, hv⟩ : X.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨NG, hNG⟩ : ∃ NG, NG = (X.erase v).filter (fun u => G.Adj v u) := ⟨_, rfl⟩
      obtain ⟨NB, hNB⟩ : ∃ NB, NB = (X.erase v).filter (fun u => ¬ G.Adj v u) := ⟨_, rfl⟩
      have hsum : NG.card + NB.card = X.card - 1 := by
        rw [hNG, hNB, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hNGX : NG ⊆ X := by
        rw [hNG]; exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hNBX : NB ⊆ X := by
        rw [hNB]; exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hNGmem : ∀ u ∈ NG, u ≠ v ∧ G.Adj v u := by
        intro u hu
        rw [hNG, Finset.mem_filter, Finset.mem_erase] at hu
        exact ⟨hu.1.1, hu.2⟩
      have hNBmem : ∀ u ∈ NB, u ≠ v ∧ ¬ G.Adj v u := by
        intro u hu
        rw [hNB, Finset.mem_filter, Finset.mem_erase] at hu
        exact ⟨hu.1.1, hu.2⟩
      by_cases hc : R1 ≤ NG.card
      · rcases h1 β G NG hc with ⟨C, hC, hclq, hcard⟩ | ⟨C, hC, hclq, hcard⟩
        · left
          have hvC : v ∉ C := fun h => (hNGmem v (hC h)).1 rfl
          refine ⟨insert v C, Finset.insert_subset hv (hC.trans hNGX), ?_, by
            rw [Finset.card_insert_of_notMem hvC]; omega⟩
          intro x hx y hy hxy
          rw [Finset.mem_insert] at hx hy
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · exact absurd (hx.trans hy.symm) hxy
          · rw [hx]; exact (hNGmem y (hC hy)).2
          · rw [hy]; exact (hNGmem x (hC hx)).2.symm
          · exact hclq x hx y hy hxy
        · right; exact ⟨C, hC.trans hNGX, hclq, hcard⟩
      · have hc2 : R2 ≤ NB.card := by omega
        rcases h2 β G NB hc2 with ⟨C, hC, hclq, hcard⟩ | ⟨C, hC, hclq, hcard⟩
        · left; exact ⟨C, hC.trans hNBX, hclq, hcard⟩
        · right
          have hvC : v ∉ C := fun h => (hNBmem v (hC h)).1 rfl
          refine ⟨insert v C, Finset.insert_subset hv (hC.trans hNBX), ?_, by
            rw [Finset.card_insert_of_notMem hvC]; omega⟩
          intro x hx y hy hxy
          rw [Finset.mem_insert] at hx hy
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · exact absurd (hx.trans hy.symm) hxy
          · rw [hx]
            exact (SimpleGraph.compl_adj G v y).mpr
              ⟨(hNBmem y (hC hy)).1.symm, (hNBmem y (hC hy)).2⟩
          · rw [hy]
            exact (SimpleGraph.compl_adj G x v).mpr
              ⟨(hNBmem x (hC hx)).1, fun h => (hNBmem x (hC hx)).2 h.symm⟩
          · exact hclq x hx y hy hxy

open scoped Classical in
/-- The common induction step for the Lean variant of Proposition 2 and the upstream
`offdiag` bound in `Assemble.lean`. -/
theorem skeleton (G : SimpleGraph α) (t s s₁ M K H ℓ₁ ℓ₂ : ℕ) (X : Finset α)
    (ht : 1 ≤ t) (hH : 1 ≤ H) (hK : 1 ≤ K) (hs₁ : s₁ = 8 * t * H) (hs2 : 2 * s₁ ≤ s)
    (hsM : M * (t * 2 ^ s₁) ≤ s) (hsK : K * K * s₁ ≤ s) (hM : 16 * K * H * H ≤ M)
    (hfree : ¬ HasQ G t s X (ℓ₁ + ℓ₂))
    (z a' σ : ℝ)
    (hz : ∀ Y ⊆ X, ¬ HasQ G t s Y ℓ₁ → (Y.card : ℝ) ≤ z)
    (ha : ∀ Y ⊆ X, ¬ HasQ G t s Y ℓ₂ → (Y.card : ℝ) ≤ a')
    (hσ : ∀ (w : ℕ) (Uc B : ℕ → Finset α), 1 ≤ w → K * w ≤ X.card → (∀ a, B a ⊆ Uc a) →
        (∀ a, B a ⊆ X) → (∀ a, (Uc a).card ≤ w) → (∀ a b, a < b → Below (Uc a) (Uc b)) →
        (∀ a₀ a, a₀ < a → a < K → ∀ x ∈ B a₀,
          4 * H * ((Uc a).filter (fun u => G.Adj x u)).card < w) →
        (∑ a ∈ Finset.range K, ((B a).card : ℝ)) ≤ σ)
    (hσ0 : 0 ≤ σ) (hz0 : 0 ≤ z) :
    2 * H * (X.card : ℝ) ≤ 2 * H * (2 * z + a' + σ + K) + X.card := by
  have hKH : 1 ≤ K * H := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hM1 : 1 ≤ M := by nlinarith
  have hs₁t : t ≤ s₁ := by rw [hs₁]; nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q = X.card / M := ⟨_, rfl⟩
  have hqM : X.card < M * (q + 1) := by rw [hq]; exact Nat.lt_mul_div_succ _ (by omega)
  have hqle : M * q ≤ X.card := by rw [hq]; exact Nat.mul_div_le _ _
  obtain ⟨Z, A', U, hZ, hA', hU, hcard, hZf, hA'f, hT⟩ :=
    level_split G t s s₁ M ℓ₁ ℓ₂ q X ht hs₁t hs2 hsM hfree hqM
  have h1 := hz Z hZ hZf
  have h2 := ha A' hA' hA'f
  obtain ⟨w, hw⟩ : ∃ w, w = U.card / K := ⟨_, rfl⟩
  have hUw : U.card < K * (w + 1) := by rw [hw]; exact Nat.lt_mul_div_succ _ (by omega)
  have hKw : K * w ≤ U.card := by rw [hw]; exact Nat.mul_div_le _ _
  have hUX := Finset.card_le_card hU
  have hH0 : (0 : ℝ) ≤ 2 * H := by positivity
  have hX0 : (0 : ℝ) ≤ X.card := by positivity
  have hU2 : 2 * H * (U.card : ℝ) ≤ 2 * H * (z + σ + K) + X.card := by
    by_cases hcase : w ≤ 8 * H * q
    · have h3 : 2 * H * U.card ≤ X.card + 2 * H * K := by
        have h4 : K * (w + 1) ≤ K * (8 * H * q + 1) := Nat.mul_le_mul_left _ (by omega)
        have h5 : 16 * K * H * H * q ≤ M * q := Nat.mul_le_mul_right _ hM
        have h6 : 2 * H * (K * (8 * H * q + 1)) = 16 * K * H * H * q + 2 * H * K := by ring
        have h7 : 2 * H * U.card ≤ 2 * H * (K * (8 * H * q + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have h3' : (2 * H * U.card : ℝ) ≤ X.card + 2 * H * K := by exact_mod_cast h3
      have h8 : (0 : ℝ) ≤ 2 * H * (z + σ) := mul_nonneg hH0 (by linarith)
      linarith
    · have hw1 : 1 ≤ w := by omega
      have hcnt : 4 * H * (q * s₁ + w * t) < s₁ * w := by
        rw [hs₁]
        have h : 8 * H * q + 1 ≤ w := by omega
        have e1 : 4 * H * (q * (8 * t * H) + w * t) =
            4 * t * H * (8 * H * q) + 4 * t * H * w := by ring
        have e2 : 8 * t * H * w = 4 * t * H * w + 4 * t * H * w := by ring
        have e3 : 4 * t * H * (8 * H * q + 1) ≤ 4 * t * H * w := Nat.mul_le_mul_left _ h
        have e4 : 4 * t * H * (8 * H * q + 1) = 4 * t * H * (8 * H * q) + 4 * t * H := by ring
        have e5 : 1 ≤ 4 * t * H := by nlinarith
        omega
      have hVf := dense_free G t s s₁ ℓ₁ q K w H X U hU hw1 (by omega) hsK hT hcnt
      have hV := hz (denseV G U w K H) ((Finset.filter_subset _ _).trans hU) hVf
      have hσ' := hσ w (chunk U w) (sparse G U w K H) hw1 (hKw.trans hUX)
        (fun a => Finset.filter_subset _ _)
        (fun a => (Finset.filter_subset _ _).trans ((chunk_sub U w a).trans hU))
        (fun a => chunk_card_le U w a hw1) (fun a b hab => chunk_below U w hab)
        (fun a₀ a h1 h2 x hx => sparse_P G U w K H h1 h2 hx)
      have hc := card_le_dense_sparse G U w K H hK (by
        have h : K * (w + 1) = K * w + K := by ring
        omega)
      have hc' : (U.card : ℝ) ≤ (denseV G U w K H).card +
          ∑ a ∈ Finset.range K, ((sparse G U w K H a).card : ℝ) + K := by exact_mod_cast hc
      have h9 : (U.card : ℝ) ≤ z + σ + K := by linarith
      have h10 := mul_le_mul_of_nonneg_left h9 hH0
      linarith
  have hcard' : (X.card : ℝ) ≤ Z.card + A'.card + U.card := by exact_mod_cast hcard
  have h11 : (X.card : ℝ) ≤ z + a' + U.card := by linarith
  have h12 := mul_le_mul_of_nonneg_left h11 hH0
  linarith

end GJJ2401
