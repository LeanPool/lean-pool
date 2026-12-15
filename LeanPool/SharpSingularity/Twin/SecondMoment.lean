/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Twin.Pattern
public import LeanPool.SharpSingularity.Janson.Poisson

/-!
# The second moment of the twin count

Two distinct twin patterns contained in a common pairing require at least
`|V| + (2d - 4)` stub pairs, where `V` is the set of vertices they touch. Together with a
general grouping bound (patterns grouped by their vertex set) this gives
`E[C(X, 2)] = O(n^(4 - 2d))` for the number `X` of twin patterns contained in a uniform pairing.
-/

@[expose] public section


namespace SharpSingularity

open Finset

/-! ### A general grouping bound for pattern probabilities -/

section Grouping

variable {α V : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype V] [DecidableEq V] [LinearOrder V] (f : α → V)

omit [Fintype V] [Fintype α] [LinearOrder V] [LinearOrder α] in
theorem vset_biUnion_gen {ι : Type*} (T : Finset ι) (g : ι → Finset (Sym2 α)) :
    vset f (T.biUnion g) = T.biUnion fun t => vset f (g t) := by
  ext w
  simp only [vset, matchSupport, mem_image, mem_biUnion, Sym2.mem_toFinset]
  constructor
  · rintro ⟨x, ⟨e, ⟨b, hb, he⟩, hx⟩, rfl⟩
    exact ⟨b, hb, x, ⟨e, he, hx⟩, rfl⟩
  · rintro ⟨b, hb, x, ⟨e, he, hx⟩, rfl⟩
    exact ⟨x, ⟨e, ⟨b, hb, he⟩, hx⟩, rfl⟩

omit [Fintype V] [LinearOrder V] [LinearOrder α] in
theorem card_matchSupport_le_vset (Δ : ℕ) (hΔ : ∀ v, (univ.filter fun x => f x = v).card ≤ Δ)
    (R : Finset (Sym2 α)) : (matchSupport R).card ≤ Δ * (vset f R).card := by
  have hsub : matchSupport R ⊆ (vset f R).biUnion fun v => univ.filter fun x => f x = v := by
    intro x hx
    rw [mem_biUnion]
    exact ⟨f x, by unfold vset; exact mem_image_of_mem f hx, by simp⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ v ∈ vset f R, (univ.filter fun x => f x = v).card ≤ ∑ _v ∈ vset f R, Δ :=
        sum_le_sum fun v _ => hΔ v
    _ = Δ * (vset f R).card := by rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
omit [Fintype V] in
omit [LinearOrder V] [LinearOrder α] in
/-- A single pattern: its probability is at most `(2/N)^(|V(R)| + e)` under the deficit
hypothesis. -/
theorem pattern_le_pow (Δ : ℕ) (hΔ : ∀ v, (univ.filter fun x => f x = v).card ≤ Δ)
    (R : Finset (Sym2 α)) (e m : ℕ) (hm : (vset f R).card ≤ m)
    (hdef : ∀ τ ∈ allPairings α, ContainsPairs τ R → (vset f R).card + e ≤ R.card)
    (hN : Even (Fintype.card α)) (hNm : 4 * (Δ * m) ≤ Fintype.card α)
    (hN0 : 0 < Fintype.card α) :
    (((allPairings α).filter fun τ => ContainsPairs τ R).card : ℝ) /
        pairCount (Fintype.card α) ≤
      (2 / (Fintype.card α : ℝ)) ^ ((vset f R).card + e) := by
  have hNr : (0 : ℝ) < Fintype.card α := by exact_mod_cast hN0
  have hx0 : (0 : ℝ) ≤ 2 / Fintype.card α := by positivity
  have hx1 : 2 / (Fintype.card α : ℝ) ≤ 1 := by
    have : 2 ≤ Fintype.card α := by obtain ⟨k, hk⟩ := hN; omega
    rw [div_le_one hNr]; exact_mod_cast this
  by_cases hex : ∃ τ ∈ allPairings α, ContainsPairs τ R
  · obtain ⟨τ, hτ, hc⟩ := hex
    have hd := hdef τ hτ hc
    have hF : IsFPFInv τ := by
      unfold allPairings at hτ
      exact (mem_filter.mp hτ).2
    have hR := containsPairs_empty_of_not_matching hF hc
    have h2 := card_matchSupport hR
    have h3 := card_matchSupport_le_vset f Δ hΔ R
    have h5 : Δ * (vset f R).card ≤ Δ * m := Nat.mul_le_mul_left _ hm
    have h4 : 4 * R.card ≤ Fintype.card α := by
      generalize Δ * (vset f R).card = A at h3 h5
      generalize Δ * m = B at h5 hNm
      omega
    refine (pattern_le_pairRatio R hN).trans ((pairRatio_le hN h4).trans ?_)
    exact pow_le_pow_of_le_one hx0 hx1 hd
  · simp only [not_exists, not_and] at hex
    have : (allPairings α).filter (fun τ => ContainsPairs τ R) = ∅ :=
      filter_eq_empty_iff.mpr fun τ hτ => hex τ hτ
    rw [this, card_empty, Nat.cast_zero, zero_div]
    positivity

open Classical in
omit [Fintype V] in
omit [LinearOrder V] [LinearOrder α] in
/-- **Grouping bound.** If every pattern touches at most `m` vertices, has deficit `e` whenever
it is realisable, and at most `K` patterns share a vertex set, then the expected number of
realised patterns is at most `(m + 1) K 2^m (2/N)^e`. -/
theorem sum_pattern_le {ι : Type*} (Δ : ℕ) (hΔ : ∀ v, (univ.filter fun x => f x = v).card ≤ Δ)
    (I : Finset ι) (R : ι → Finset (Sym2 α)) (m e K : ℕ)
    (hm : ∀ i ∈ I, (vset f (R i)).card ≤ m)
    (hdef : ∀ i ∈ I, ∀ τ ∈ allPairings α, ContainsPairs τ (R i) →
      (vset f (R i)).card + e ≤ (R i).card)
    (hK : ∀ W : Finset V, (I.filter fun i => vset f (R i) = W).card ≤ K)
    (hN : Even (Fintype.card α)) (hNm : 4 * (Δ * m) ≤ Fintype.card α)
    (hN0 : 0 < Fintype.card α) :
    ∑ i ∈ I, (((allPairings α).filter fun τ => ContainsPairs τ (R i)).card : ℝ) /
        pairCount (Fintype.card α) ≤
      (m + 1) * K * 2 ^ m * (2 / (Fintype.card α : ℝ)) ^ e := by
  set N := Fintype.card α with hNdef
  set x : ℝ := 2 / N with hx
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hx0 : 0 ≤ x := by positivity
  have hxN : (N : ℝ) * x = 2 := by rw [hx]; field_simp
  refine (sum_le_sum fun i hi =>
    pattern_le_pow f Δ hΔ (R i) e m (hm i hi) (hdef i hi) hN hNm hN0).trans ?_
  set I' : Finset V := univ.image f
  have hsub : ∀ i ∈ I, vset f (R i) ⊆ I' := fun i _ => by
    unfold vset; exact image_subset_image (subset_univ _)
  have key : ∀ i ∈ I, x ^ ((vset f (R i)).card + e) =
      ∑ w ∈ range (m + 1), ∑ W ∈ I'.powersetCard w,
        if vset f (R i) = W then x ^ (w + e) else 0 := by
    intro i hi
    rw [sum_eq_single (vset f (R i)).card]
    · rw [sum_ite_eq, ite_eq_left (mem_powersetCard.mpr ⟨hsub i hi, rfl⟩)]
    · intro w _ hw
      refine sum_eq_zero fun W hW => ?_
      rw [ite_eq_right]
      rintro rfl
      exact hw (mem_powersetCard.mp hW).2.symm
    · intro h
      exact absurd (mem_range.mpr (by have := hm i hi; omega)) h
  rw [sum_congr rfl key, sum_comm]
  rw [sum_congr rfl fun w _ => sum_comm]
  have hterm : ∀ w ∈ range (m + 1), ∑ W ∈ I'.powersetCard w, ∑ i ∈ I,
      (if vset f (R i) = W then x ^ (w + e) else 0) ≤ K * 2 ^ m * x ^ e := by
    intro w hw
    have hw : w ≤ m := by have := mem_range.mp hw; omega
    have hW : ∀ W ∈ I'.powersetCard w, ∑ i ∈ I,
        (if vset f (R i) = W then x ^ (w + e) else 0) ≤ (K : ℝ) * x ^ (w + e) := by
      intro W _
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK W) (pow_nonneg hx0 _)
    refine (sum_le_sum hW).trans ?_
    rw [sum_const, card_powersetCard, nsmul_eq_mul]
    have hI : I'.card ≤ N := card_image_le.trans (by rw [card_univ])
    have hch : ((I'.card.choose w : ℕ) : ℝ) ≤ (N : ℝ) ^ w := by
      exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hI w)
    have h2 : (2 : ℝ) ^ w ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hw
    have hK0 : (0 : ℝ) ≤ (K : ℝ) * x ^ e := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)
    calc ((I'.card.choose w : ℕ) : ℝ) * ((K : ℝ) * x ^ (w + e))
        ≤ (N : ℝ) ^ w * ((K : ℝ) * x ^ (w + e)) :=
          mul_le_mul_of_nonneg_right hch (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))
      _ = ((N : ℝ) * x) ^ w * ((K : ℝ) * x ^ e) := by ring
      _ = 2 ^ w * ((K : ℝ) * x ^ e) := by rw [hxN]
      _ ≤ 2 ^ m * ((K : ℝ) * x ^ e) := mul_le_mul_of_nonneg_right h2 hK0
      _ = K * 2 ^ m * x ^ e := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end Grouping

/-! ### The deficit of two twin patterns -/

namespace TwinData

variable {n d : ℕ}

theorem center_of_mem {D : TwinData n d} {x y : Stub n d} (he : s(x, y) ∈ twinReq D) :
    stubVertex x = D.u ∨ stubVertex x = D.v ∨ stubVertex y = D.u ∨ stubVertex y = D.v := by
  rcases mem_twinReq.mp he with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [pairU, Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · left; rfl
    · right; right; left; rfl
  · rw [pairV, Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · right; left; rfl
    · right; right; right; rfl

theorem card_vset_twinReq_le {D : TwinData n d} (h : D.Valid) (hd0 : 0 < d) :
    (vset stubVertex (twinReq D)).card ≤ d + 2 := by
  rw [h.vset_twinReq hd0]
  have h1 := card_insert_le D.u (insert D.v (univ.image D.ψ))
  have h2 := card_insert_le D.v (univ.image D.ψ)
  have h3 := card_image_le (s := (univ : Finset (Fin d))) (f := D.ψ)
  rw [card_univ, Fintype.card_fin] at h3
  omega

/-- **Deficit of two twin patterns** with different centre pairs. -/
theorem deficit_pair {D₁ D₂ : TwinData n d} (h₁ : D₁.Valid) (h₂ : D₂.Valid) (hd : 2 ≤ d)
    (hne : ¬ (D₁.u = D₂.u ∧ D₁.v = D₂.v)) :
    (vset stubVertex (twinReq D₁ ∪ twinReq D₂)).card + (2 * d - 4) ≤
      (twinReq D₁ ∪ twinReq D₂).card := by
  classical
  have hd0 : 0 < d := by omega
  have hc1 := card_vset_twinReq_le h₁ hd0
  have hc2 := card_vset_twinReq_le h₂ hd0
  have hR1 := h₁.card_twinReq
  have hR2 := h₂.card_twinReq
  have eV := card_union_add_card_inter (vset stubVertex (twinReq D₁))
    (vset stubVertex (twinReq D₂))
  have eR := card_union_add_card_inter (twinReq D₁) (twinReq D₂)
  rw [vset_union]
  suffices key : (twinReq D₁ ∩ twinReq D₂).card ≤
      (vset stubVertex (twinReq D₁) ∩ vset stubVertex (twinReq D₂)).card by omega
  set V₁ := vset stubVertex (twinReq D₁) with hV₁def
  set W₂ : Finset (Fin n) := univ.image D₂.ψ with hW₂
  set P₂ : Finset (Fin n) := {D₂.u, D₂.v} with hP₂
  have hV₂ : vset stubVertex (twinReq D₂) = P₂ ∪ W₂ := by
    rw [h₂.vset_twinReq hd0]
    ext x
    simp only [hP₂, hW₂, mem_insert, mem_union, mem_singleton]
    tauto
  set A := univ.filter fun i => D₂.pairU i ∈ twinReq D₁ with hA
  set B := univ.filter fun i => D₂.pairV i ∈ twinReq D₁ with hB
  have hRAB : (twinReq D₁ ∩ twinReq D₂).card ≤ A.card + B.card := by
    refine (card_le_card (s := twinReq D₁ ∩ twinReq D₂)
      (t := A.image D₂.pairU ∪ B.image D₂.pairV) ?_).trans
      ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
    intro e he
    rw [mem_inter] at he
    rcases mem_twinReq.mp he.2 with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, he.1⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, he.1⟩))
  have hAm : ∀ i ∈ A, D₂.u ∈ V₁ ∧ D₂.ψ i ∈ V₁ := by
    intro i hi
    have hi := (mem_filter.mp hi).2
    exact ⟨mem_vset_of_mem (f := stubVertex) hi
        (show toLex (D₂.u, i) ∈ D₂.pairU i from Sym2.mem_mk_left _ _),
      mem_vset_of_mem (f := stubVertex) hi
        (show toLex (D₂.ψ i, D₂.a i) ∈ D₂.pairU i from Sym2.mem_mk_right _ _)⟩
  have hBm : ∀ i ∈ B, D₂.v ∈ V₁ ∧ D₂.ψ i ∈ V₁ := by
    intro i hi
    have hi := (mem_filter.mp hi).2
    exact ⟨mem_vset_of_mem (f := stubVertex) hi
        (show toLex (D₂.v, D₂.ρ i) ∈ D₂.pairV i from Sym2.mem_mk_left _ _),
      mem_vset_of_mem (f := stubVertex) hi
        (show toLex (D₂.ψ i, D₂.b i) ∈ D₂.pairV i from Sym2.mem_mk_right _ _)⟩
  have hAB : ∀ i ∈ A ∩ B, D₂.ψ i = D₁.u ∨ D₂.ψ i = D₁.v := by
    intro i hi
    rw [mem_inter] at hi
    have hU := (mem_filter.mp hi.1).2
    have hV := (mem_filter.mp hi.2).2
    by_contra hw
    have c1 := center_of_mem (x := toLex (D₂.u, i)) (y := toLex (D₂.ψ i, D₂.a i)) hU
    have c2 := center_of_mem (x := toLex (D₂.v, D₂.ρ i)) (y := toLex (D₂.ψ i, D₂.b i)) hV
    simp only [stubVertex, ofLex_toLex] at c1 c2
    have hu2 : D₂.u = D₁.u ∨ D₂.u = D₁.v := by
      rcases c1 with h | h | h | h
      exacts [Or.inl h, Or.inr h, absurd (Or.inl h) hw, absurd (Or.inr h) hw]
    have hv2 : D₂.v = D₁.u ∨ D₂.v = D₁.v := by
      rcases c2 with h | h | h | h
      exacts [Or.inl h, Or.inr h, absurd (Or.inl h) hw, absurd (Or.inr h) hw]
    apply hne
    have l1 := h₁.1
    have l2 := h₂.1
    rcases hu2 with e1 | e1 <;> rcases hv2 with e2 | e2
    · exact absurd (e1.trans e2.symm) l2.ne
    · exact ⟨e1.symm, e2.symm⟩
    · rw [e1, e2] at l2; exact absurd l2 (lt_asymm l1)
    · exact absurd (e1.trans e2.symm) l2.ne
  have hdisj : Disjoint (V₁ ∩ P₂) (V₁ ∩ W₂) := by
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    rw [disjoint_left]
    intro x hx hx'
    simp only [hP₂, hW₂, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at hx hx'
    obtain ⟨i, rfl⟩ := hx'
    rcases hx with h | h
    · exact h₂.ψ_ne_u i h
    · exact h₂.ψ_ne_v i h
  rw [hV₂, inter_union_distrib_left, card_union_of_disjoint hdisj]
  have h1 : (A ∪ B).card ≤ (V₁ ∩ W₂).card := by
    refine card_le_card_of_injOn D₂.ψ (fun i hi => ?_) (fun _ _ _ _ e => h₂.2.1 e)
    have hi : i ∈ A ∪ B := hi
    rw [mem_union] at hi
    have hψ : D₂.ψ i ∈ V₁ := by
      rcases hi with hi | hi
      · exact (hAm i hi).2
      · exact (hBm i hi).2
    exact mem_inter.mpr ⟨hψ, mem_image_of_mem _ (mem_univ _)⟩
  have h2 : (A ∩ B).card ≤ (V₁ ∩ P₂).card := by
    by_cases hemp : A ∩ B = ∅
    · rw [hemp, card_empty]; exact Nat.zero_le _
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hemp
      have hu := (hAm i (mem_inter.mp hi).1).1
      have hv := (hBm i (mem_inter.mp hi).2).1
      have hP : V₁ ∩ P₂ = P₂ := by
        refine inter_eq_right.mpr fun x hx => ?_
        simp only [hP₂, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu
        · exact hv
      rw [hP, hP₂, card_pair h₂.u_ne_v]
      calc (A ∩ B).card ≤ ({D₁.u, D₁.v} : Finset (Fin n)).card := by
            refine card_le_card_of_injOn D₂.ψ (fun j hj => ?_) (fun _ _ _ _ e => h₂.2.1 e)
            have hj : j ∈ A ∩ B := hj
            rcases hAB j hj with h | h
            · rw [h]; exact mem_insert_self _ _
            · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
        _ ≤ 2 := card_le_two
  have h3 := card_union_add_card_inter A B
  omega

/-- Twin patterns whose vertices lie in `W`. -/
theorem card_twinData_in_le (W : Finset (Fin n)) :
    ((twinData n d).filter fun D => D.u ∈ W ∧ D.v ∈ W ∧ ∀ i, D.ψ i ∈ W).card ≤
      W.card ^ (d + 2) * d ^ (3 * d) := by
  classical
  have hsub : (twinData n d).filter (fun D => D.u ∈ W ∧ D.v ∈ W ∧ ∀ i, D.ψ i ∈ W) ⊆
      W ×ˢ W ×ˢ Fintype.piFinset (fun _ : Fin d => W) ×ˢ (univ : Finset (Fin d → Fin d)) ×ˢ
        (univ : Finset (Fin d → Fin d)) ×ˢ (univ : Finset (Fin d → Fin d)) := by
    intro D hD
    rw [mem_filter] at hD
    obtain ⟨-, hu, hv, hψ⟩ := hD
    simp only [mem_product, Fintype.mem_piFinset, mem_univ, and_true]
    exact ⟨hu, hv, hψ⟩
  refine (card_le_card hsub).trans (le_of_eq ?_)
  simp only [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun,
    Fintype.card_fin]
  ring

theorem card_vset_biUnion_twin_le (hd0 : 0 < d) (T : Finset (TwinData n d))
    (hT : T ∈ (twinData n d).powersetCard 2) :
    (vset stubVertex (T.biUnion twinReq)).card ≤ 2 * d + 4 := by
  rw [mem_powersetCard] at hT
  rw [vset_biUnion_gen]
  refine card_biUnion_le.trans ?_
  calc ∑ D ∈ T, (vset stubVertex (twinReq D)).card ≤ ∑ _D ∈ T, (d + 2) :=
        sum_le_sum fun D hD => card_vset_twinReq_le (mem_twinData.mp (hT.1 hD)) hd0
    _ = 2 * d + 4 := by rw [sum_const, hT.2, smul_eq_mul]; ring

theorem card_fiber_pair_le (hd0 : 0 < d) (W : Finset (Fin n)) :
    (((twinData n d).powersetCard 2).filter
        fun T => vset stubVertex (T.biUnion twinReq) = W).card ≤
      ((2 * d + 4) ^ (d + 2) * d ^ (3 * d)) ^ 2 := by
  classical
  by_cases hW : W.card ≤ 2 * d + 4
  · have hsub : ((twinData n d).powersetCard 2).filter
          (fun T => vset stubVertex (T.biUnion twinReq) = W) ⊆
        ((twinData n d).filter fun D => D.u ∈ W ∧ D.v ∈ W ∧ ∀ i, D.ψ i ∈ W).powersetCard 2 := by
      intro T hT
      rw [mem_filter, mem_powersetCard] at hT
      rw [mem_powersetCard]
      refine ⟨fun D hD => ?_, hT.1.2⟩
      have hv := mem_twinData.mp (hT.1.1 hD)
      have hsubW : vset stubVertex (twinReq D) ⊆ W := by
        rw [← hT.2, vset_biUnion_gen]
        exact subset_biUnion_of_mem (fun D => vset stubVertex (twinReq D)) hD
      rw [hv.vset_twinReq hd0] at hsubW
      exact mem_filter.mpr ⟨hT.1.1 hD, hsubW (mem_insert_self _ _),
        hsubW (mem_insert_of_mem (mem_insert_self _ _)),
        fun i => hsubW (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))⟩
    refine (card_le_card hsub).trans ?_
    rw [card_powersetCard]
    refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ 2)
    exact (card_twinData_in_le W).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hW _))
  · have : ((twinData n d).powersetCard 2).filter
        (fun T => vset stubVertex (T.biUnion twinReq) = W) = ∅ := by
      rw [filter_eq_empty_iff]
      intro T hT hvT
      apply hW
      rw [← hvT]
      exact card_vset_biUnion_twin_le hd0 T hT
    rw [this, card_empty]
    exact Nat.zero_le _

end TwinData

open Classical in
/-- **Second moment of the twin count.** For `d ≥ 3`,
`E[C(X, 2)] = ∑_{T ⊆ twin patterns, |T| = 2} P(⋃ T ⊆ σ) = O(n^(4 - 2d))`. -/
theorem twin_second_moment_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ n : ℕ, Even (n * d) → 8 * d + 16 ≤ n →
      (∑ T ∈ (twinData n d).powersetCard 2,
          (((allPairings (Stub n d)).filter fun τ =>
            ContainsPairs τ (T.biUnion twinReq)).card : ℝ)) /
        pairCount (n * d) ≤ C * (1 / (n : ℝ)) ^ (2 * d - 4) := by
  refine ⟨((2 * d + 4 : ℕ) + 1) * (((2 * d + 4) ^ (d + 2) * d ^ (3 * d)) ^ 2 : ℕ) *
    2 ^ (2 * d + 4) * 2 ^ (2 * d - 4), fun n hN hn => ?_⟩
  have hd0 : 0 < d := by omega
  have hcard : Fintype.card (Stub n d) = n * d := card_stub
  have hdef : ∀ T ∈ (twinData n d).powersetCard 2, ∀ τ ∈ allPairings (Stub n d),
      ContainsPairs τ (T.biUnion twinReq) →
      (vset stubVertex (T.biUnion twinReq)).card + (2 * d - 4) ≤ (T.biUnion twinReq).card := by
    intro T hT τ hτ hc
    have hsub := (mem_powersetCard.mp hT).1
    obtain ⟨D₁, D₂, hne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hT).2
    have h₁ := mem_twinData.mp (hsub (mem_insert_self _ _))
    have h₂ := mem_twinData.mp (hsub (mem_insert_of_mem (mem_singleton_self _)))
    have hF : IsFPFInv τ := by
      unfold allPairings at hτ
      exact (mem_filter.mp hτ).2
    rw [biUnion_insert, singleton_biUnion] at hc ⊢
    have hc₁ : ContainsPairs τ (twinReq D₁) := fun e he => hc e (mem_union_left _ he)
    have hc₂ : ContainsPairs τ (twinReq D₂) := fun e he => hc e (mem_union_right _ he)
    exact TwinData.deficit_pair h₁ h₂ (by omega)
      (fun ⟨hu, hv⟩ => hne (TwinData.eq_of_contains hF h₁ h₂ hc₁ hc₂ hu hv))
  have h := sum_pattern_le (stubVertex (n := n) (d := d)) d
    (fun v => (card_fiber_stubVertex v).le) ((twinData n d).powersetCard 2)
    (fun T => T.biUnion twinReq) (2 * d + 4) (2 * d - 4)
    (((2 * d + 4) ^ (d + 2) * d ^ (3 * d)) ^ 2)
    (fun T hT => TwinData.card_vset_biUnion_twin_le hd0 T hT) hdef
    (fun W => TwinData.card_fiber_pair_le hd0 W)
    (by rw [hcard]; exact hN)
    (by rw [hcard]; nlinarith [Nat.mul_le_mul_right d hn])
    (by rw [hcard]; exact Nat.mul_pos (by omega) hd0)
  rw [hcard] at h
  rw [sum_div]
  refine h.trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hle : 2 / ((n * d : ℕ) : ℝ) ≤ 2 * (1 / (n : ℝ)) := by
    rw [mul_one_div]
    refine div_le_div_of_nonneg_left (by norm_num) hn0 ?_
    have : (n : ℝ) * 1 ≤ n * d := mul_le_mul_of_nonneg_left (by exact_mod_cast hd0) hn0.le
    push_cast
    linarith
  have hpow : (2 / ((n * d : ℕ) : ℝ)) ^ (2 * d - 4) ≤ 2 ^ (2 * d - 4) * (1 / (n : ℝ)) ^ (2 * d - 4)
    := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hle _
  have hC : (0 : ℝ) ≤ ((2 * d + 4 : ℕ) + 1) * (((2 * d + 4) ^ (d + 2) * d ^ (3 * d)) ^ 2 : ℕ) *
      2 ^ (2 * d + 4) := by positivity
  calc ((2 * d + 4 : ℕ) + 1 : ℝ) * (((2 * d + 4) ^ (d + 2) * d ^ (3 * d)) ^ 2 : ℕ) *
        2 ^ (2 * d + 4) * (2 / ((n * d : ℕ) : ℝ)) ^ (2 * d - 4)
      ≤ ((2 * d + 4 : ℕ) + 1 : ℝ) * (((2 * d + 4) ^ (d + 2) * d ^ (3 * d)) ^ 2 : ℕ) *
        2 ^ (2 * d + 4) * (2 ^ (2 * d - 4) * (1 / (n : ℝ)) ^ (2 * d - 4)) :=
        mul_le_mul_of_nonneg_left hpow hC
    _ = _ := by ring

end SharpSingularity
