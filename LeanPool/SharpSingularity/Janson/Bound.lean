/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Janson.Overlap
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Structure of label sets and the overlap bound

* For a vertex-disjoint (non-overlapping) set `T` of bad labels, the required pairs form a
  partial matching with `|⋃ T| = a + 2(k - a)`, where `a` is the number of loop labels.
* For every `T`, `|⋃ T| + a ≤ 2|T|`.
* **Overlap bound.** With bounded degrees,
  `∑_{T ⊆ B, |T| = k} x^{|V(⋃ T)| + 1} ≤ C_k x` whenever `x · |α| ≤ 2`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {α V : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype V] [DecidableEq V] [LinearOrder V] {f : α → V}

/-! ### Matchings -/

omit [Fintype α] [LinearOrder α] in
theorem isMatching_pair {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : IsMatching ({s(a, b), s(c, d)} : Finset (Sym2 α)) := by
  refine ⟨fun e he => ?_, fun e he e' he' x hx hx' => ?_⟩
  · rw [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> rw [Sym2.mk_isDiag_iff] <;> assumption
  · rw [mem_insert, mem_singleton] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · rfl
    · exfalso
      rw [Sym2.mem_iff] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h <;> subst h <;> simp_all
    · exfalso
      rw [Sym2.mem_iff] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h <;> subst h <;> simp_all
    · rfl

omit [Fintype V] in
theorem isMatching_req {b : BadLabel α} (hb : b ∈ badLabels f) : IsMatching (req b) := by
  rcases mem_badLabels.mp hb with ⟨p, hp, rfl⟩ | ⟨⟨p, q, c⟩, ht, rfl⟩
  · rw [mem_loopLabels] at hp
    refine ⟨fun e he => ?_, fun e he e' he' _ _ _ => ?_⟩
    · rw [req_inl, mem_singleton] at he
      subst he
      rw [Sym2.mk_isDiag_iff]
      exact hp.1.ne
    · rw [req_inl, mem_singleton] at he he'
      rw [he, he']
  · have h := doubleData_of_mem ht
    cases c
    · exact isMatching_pair h.ne11 h.ne22 h.hp.ne h.ne12 h.ne21.symm h.hq.ne
    · exact isMatching_pair h.ne12 h.ne21 h.hp.ne h.ne11 h.ne22.symm h.hq.ne.symm

omit [Fintype V] [Fintype α] [LinearOrder V] [LinearOrder α] in
theorem mem_vset_of_mem {R : Finset (Sym2 α)} {e : Sym2 α} (he : e ∈ R) {x : α} (hx : x ∈ e) :
    f x ∈ vset f R :=
  image_toFinset_subset_vset he (mem_image_of_mem f (Sym2.mem_toFinset.mpr hx))

omit [Fintype V] [Fintype α] in
omit [LinearOrder V] [LinearOrder α] in
theorem disjoint_req_of_disjoint_vset {b b' : BadLabel α}
    (h : Disjoint (vset f (req b)) (vset f (req b'))) : Disjoint (req b) (req b') := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨x, hx⟩ := toFinset_nonempty e
  rw [Sym2.mem_toFinset] at hx
  exact disjoint_left.mp h (mem_vset_of_mem he hx) (mem_vset_of_mem he' hx)

omit [Fintype V] in
theorem isMatching_biUnion {T : Finset (BadLabel α)} (hT : T ⊆ badLabels f)
    (hov : ¬ Overlapping f T) : IsMatching (T.biUnion req) := by
  refine ⟨fun e he => ?_, fun e he e' he' x hx hx' => ?_⟩
  · obtain ⟨b, hb, he⟩ := mem_biUnion.mp he
    exact (isMatching_req (hT hb)).1 e he
  · obtain ⟨b, hb, he⟩ := mem_biUnion.mp he
    obtain ⟨b', hb', he'⟩ := mem_biUnion.mp he'
    by_cases hbb : b = b'
    · subst hbb
      exact (isMatching_req (hT hb)).2 e he e' he' x hx hx'
    · exfalso
      refine hov ⟨b, hb, b', hb', hbb, ?_⟩
      rw [Finset.not_disjoint_iff]
      exact ⟨f x, mem_vset_of_mem he hx, mem_vset_of_mem he' hx'⟩

/-! ### Sizes -/

omit [Fintype V] in
theorem sum_card_req_add (T : Finset (BadLabel α)) (hT : T ⊆ badLabels f) :
    ∑ b ∈ T, (req b).card + (T.filter fun b => b.isLeft).card = 2 * T.card := by
  rw [card_filter, ← sum_add_distrib, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [card_req (hT hb)]
  split_ifs <;> rfl

omit [Fintype V] in
theorem card_biUnion_req_add_le (T : Finset (BadLabel α)) (hT : T ⊆ badLabels f) :
    (T.biUnion req).card + (T.filter fun b => b.isLeft).card ≤ 2 * T.card := by
  rw [← sum_card_req_add T hT]
  exact Nat.add_le_add_right card_biUnion_le _

omit [Fintype V] in
theorem card_biUnion_req_add_of_not_overlapping (T : Finset (BadLabel α))
    (hT : T ⊆ badLabels f) (hov : ¬ Overlapping f T) :
    (T.biUnion req).card + (T.filter fun b => b.isLeft).card = 2 * T.card := by
  rw [← sum_card_req_add T hT, card_biUnion]
  intro b hb b' hb' hne
  refine disjoint_req_of_disjoint_vset (f := f) ?_
  by_contra h
  exact hov ⟨b, hb, b', hb', hne, h⟩

omit [Fintype V] in
theorem card_vset_biUnion_le (T : Finset (BadLabel α)) (hT : T ⊆ badLabels f) :
    (vset f (T.biUnion req)).card ≤ 2 * T.card := by
  rw [vset_biUnion]
  refine card_biUnion_le.trans ?_
  have := sum_card_req_add T hT
  have h2 : ∑ b ∈ T, (vset f (req b)).card = ∑ b ∈ T, (req b).card :=
    sum_congr rfl fun b hb => card_vset_req (hT hb)
  omega

/-! ### Labels inside a vertex set -/

omit [Fintype V] in
theorem card_labels_in_le (Δ : ℕ) (hΔ : ∀ v, (univ.filter fun x => f x = v).card ≤ Δ)
    (W : Finset V) :
    ((badLabels f).filter fun b => vset f (req b) ⊆ W).card ≤ 3 * (Δ * W.card) ^ 4 := by
  set S : Finset α := univ.filter fun x => f x ∈ W with hSdef
  have hS : S.card ≤ Δ * W.card := by
    have : S = W.biUnion fun v => univ.filter fun x => f x = v := by
      ext x; simp [S]
    rw [this]
    refine card_biUnion_le.trans ?_
    calc ∑ v ∈ W, (univ.filter fun x => f x = v).card ≤ ∑ _v ∈ W, Δ := sum_le_sum fun v _ => hΔ v
      _ = Δ * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hmem : ∀ x, f x ∈ W → x ∈ S := fun x hx => by simp [S, hx]
  have hsub : (badLabels f).filter (fun b => vset f (req b) ⊆ W) ⊆
      (S ×ˢ S).map Function.Embedding.inl ∪
        ((S ×ˢ S) ×ˢ (S ×ˢ S) ×ˢ (univ : Finset Bool)).map Function.Embedding.inr := by
    intro b hb
    rw [mem_filter] at hb
    obtain ⟨hb, hW⟩ := hb
    have hv := vset_req hb
    rcases mem_badLabels.mp hb with ⟨p, hp, rfl⟩ | ⟨⟨p, q, c⟩, ht, rfl⟩
    · rw [mem_loopLabels] at hp
      simp only at hv
      rw [hv, singleton_subset_iff] at hW
      refine mem_union_left _ (mem_map_of_mem _ ?_)
      exact mem_product.mpr ⟨hmem _ hW, hmem _ (hp.2 ▸ hW)⟩
    · have h := doubleData_of_mem ht
      simp only at hv
      rw [hv, insert_subset_iff, singleton_subset_iff] at hW
      refine mem_union_right _ (mem_map_of_mem _ ?_)
      simp only [mem_product, mem_univ, and_true]
      exact ⟨⟨hmem _ hW.1, hmem _ (h.fp ▸ hW.1)⟩, hmem _ hW.2, hmem _ (h.fq ▸ hW.2)⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  simp only [card_map, card_product, card_univ, Fintype.card_bool]
  set s := S.card
  have h24 : s * s ≤ s * s * (s * s) := by
    rcases Nat.eq_zero_or_pos s with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h h)
  have h4 : s * s * (s * s) ≤ (Δ * W.card) ^ 4 := by
    have := Nat.pow_le_pow_left hS 4
    calc s * s * (s * s) = s ^ 4 := by ring
      _ ≤ _ := this
  nlinarith

/-! ### The overlap bound -/

omit [Fintype V] in
/-- **Overlap bound.** `∑_{T ⊆ B, |T| = k} x^{|V(⋃T)|+1} ≤ (2k+1) 4^k K^k x`, where
`K = 3 (2kΔ)^4`, provided `x ≥ 0` and `x |α| ≤ 2`. -/
theorem sum_pow_vset_le (Δ : ℕ) (hΔ : ∀ v, (univ.filter fun x => f x = v).card ≤ Δ) (k : ℕ)
    {x : ℝ} (hx0 : 0 ≤ x) (hxN : x * Fintype.card α ≤ 2) :
    ∑ T ∈ (badLabels f).powersetCard k, x ^ ((vset f (T.biUnion req)).card + 1) ≤
      (2 * k + 1) * 4 ^ k * ((3 * (Δ * (2 * k)) ^ 4 : ℕ) : ℝ) ^ k * x := by
  set B := badLabels f
  set I : Finset V := univ.image f
  set K : ℕ := 3 * (Δ * (2 * k)) ^ 4
  have hvT : ∀ T ∈ B.powersetCard k,
      vset f (T.biUnion req) ⊆ I ∧ (vset f (T.biUnion req)).card ≤ 2 * k := by
    intro T hT
    rw [mem_powersetCard] at hT
    refine ⟨image_subset_image (subset_univ _), ?_⟩
    have := card_vset_biUnion_le T hT.1
    rw [hT.2] at this
    exact this
  have key : ∀ T ∈ B.powersetCard k, x ^ ((vset f (T.biUnion req)).card + 1) =
      ∑ w ∈ range (2 * k + 1), ∑ W ∈ I.powersetCard w,
        if vset f (T.biUnion req) = W then x ^ (w + 1) else 0 := by
    intro T hT
    obtain ⟨h1, h2⟩ := hvT T hT
    rw [sum_eq_single (vset f (T.biUnion req)).card]
    · rw [sum_ite_eq, ite_eq_left (mem_powersetCard.mpr ⟨h1, rfl⟩)]
    · intro w _ hw
      refine sum_eq_zero fun W hW => ?_
      rw [ite_eq_right]
      rintro rfl
      exact hw (mem_powersetCard.mp hW).2.symm
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  rw [sum_congr rfl key, sum_comm]
  rw [sum_congr rfl fun w _ => sum_comm]
  have hterm : ∀ w ∈ range (2 * k + 1),
      ∑ W ∈ I.powersetCard w, ∑ T ∈ B.powersetCard k,
        (if vset f (T.biUnion req) = W then x ^ (w + 1) else 0) ≤
      4 ^ k * (K : ℝ) ^ k * x := by
    intro w hw
    have hw : w ≤ 2 * k := by have := mem_range.mp hw; omega
    have hW : ∀ W ∈ I.powersetCard w, ∑ T ∈ B.powersetCard k,
        (if vset f (T.biUnion req) = W then x ^ (w + 1) else 0) ≤ (K : ℝ) ^ k * x ^ (w + 1) := by
      intro W hWm
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _)
      have hsub : (B.powersetCard k).filter (fun T => vset f (T.biUnion req) = W) ⊆
          (B.filter fun b => vset f (req b) ⊆ W).powersetCard k := by
        intro T hT
        rw [mem_filter, mem_powersetCard] at hT
        rw [mem_powersetCard]
        refine ⟨fun b hb => mem_filter.mpr ⟨hT.1.1 hb, ?_⟩, hT.1.2⟩
        rw [← hT.2, vset_biUnion]
        exact subset_biUnion_of_mem (fun b => vset f (req b)) hb
      have hc : ((B.powersetCard k).filter (fun T => vset f (T.biUnion req) = W)).card ≤
          (B.filter fun b => vset f (req b) ⊆ W).card ^ k := by
        refine (card_le_card hsub).trans ?_
        rw [card_powersetCard]
        exact Nat.choose_le_pow _ _
      have hK : (B.filter fun b => vset f (req b) ⊆ W).card ≤ K := by
        refine (card_labels_in_le Δ hΔ W).trans ?_
        have : W.card ≤ 2 * k := by rw [(mem_powersetCard.mp hWm).2]; exact hw
        have := Nat.pow_le_pow_left (Nat.mul_le_mul_left Δ this) 4
        omega
      have := hc.trans (Nat.pow_le_pow_left hK k)
      exact_mod_cast this
    refine (sum_le_sum hW).trans ?_
    rw [sum_const, card_powersetCard, nsmul_eq_mul]
    have hI : I.card ≤ Fintype.card α := card_image_le.trans (by rw [card_univ])
    have hch : ((I.card.choose w : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) ^ w := by
      exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hI w)
    have hNx : ((Fintype.card α : ℝ) * x) ^ w ≤ 4 ^ k := by
      calc ((Fintype.card α : ℝ) * x) ^ w ≤ 2 ^ w :=
            pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hx0) (by linarith) w
        _ ≤ 2 ^ (2 * k) := pow_le_pow_right₀ (by norm_num) hw
        _ = 4 ^ k := by rw [pow_mul]; norm_num
    have hK0 : (0 : ℝ) ≤ (K : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg _) _
    calc ((I.card.choose w : ℕ) : ℝ) * ((K : ℝ) ^ k * x ^ (w + 1))
        ≤ (Fintype.card α : ℝ) ^ w * ((K : ℝ) ^ k * x ^ (w + 1)) :=
          mul_le_mul_of_nonneg_right hch (mul_nonneg hK0 (pow_nonneg hx0 _))
      _ = ((Fintype.card α : ℝ) * x) ^ w * ((K : ℝ) ^ k * x) := by ring
      _ ≤ 4 ^ k * ((K : ℝ) ^ k * x) :=
          mul_le_mul_of_nonneg_right hNx (mul_nonneg hK0 hx0)
      _ = 4 ^ k * (K : ℝ) ^ k * x := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_refl _

end SharpSingularity
