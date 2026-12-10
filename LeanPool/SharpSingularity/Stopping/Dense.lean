/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Twin.Pattern

/-!
# Stopping sets force dense vertex sets

Let `σ` be a pairing of `Fin n × Fin d` and `S` a stopping set of its graph. Put
`U = S ∪ N(S)`. Every exterior neighbour of `S` receives at least two stubs from `S`, so
`|N(S) \ S| ≤ e_out / 2 ≤ d|S| / 2`, while all `d|S|` stubs of `S` and the `e_out` exterior
stubs pairing into `S` have both endpoints in `U`. Hence

  `2|U| ≤ (d + 2)|S|`  and  `#{stubs x with x, σ x ∈ U} ≥ 2|U| + (d - 2)|S|`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {n d : ℕ}

/-- Stubs at `U` whose partner is also at `U`. -/
noncomputable def inStubs (σ : Equiv.Perm (Fin n × Fin d)) (U : Finset (Fin n)) :
    Finset (Fin n × Fin d) := by
  classical
  exact univ.filter fun x => x.1 ∈ U ∧ (σ x).1 ∈ U

theorem mem_inStubs {σ : Equiv.Perm (Fin n × Fin d)} {U : Finset (Fin n)} {x : Fin n × Fin d} :
    x ∈ inStubs σ U ↔ x.1 ∈ U ∧ (σ x).1 ∈ U := by
  classical
  unfold inStubs
  simp

theorem card_stubs_at (S : Finset (Fin n)) :
    (univ.filter fun x : Fin n × Fin d => x.1 ∈ S).card = d * S.card := by
  classical
  have : (univ.filter fun x : Fin n × Fin d => x.1 ∈ S) = S ×ˢ (univ : Finset (Fin d)) := by
    ext x; simp
  rw [this, card_product, card_univ, Fintype.card_fin, mul_comm]

/-- **Stopping sets force dense sets.** -/
theorem dense_of_stopping (hd : 2 ≤ d) {σ : Equiv.Perm (Fin n × Fin d)} (hp : IsPairing σ)
    {S : Finset (Fin n)} (hS : IsStopping (pairGraph σ) S) :
    ∃ U : Finset (Fin n), S ⊆ U ∧ 2 * U.card ≤ (d + 2) * S.card ∧
      2 * U.card + (d - 2) * S.card ≤ (inStubs σ U).card := by
  classical
  set Out : Finset (Fin n × Fin d) := univ.filter fun x => x.1 ∉ S ∧ (σ x).1 ∈ S
  set Nout : Finset (Fin n) := Out.image Prod.fst
  set St : Finset (Fin n × Fin d) := univ.filter fun x => x.1 ∈ S
  refine ⟨S ∪ Nout, subset_union_left, ?_⟩
  have hdisj : Disjoint S Nout := by
    rw [disjoint_left]
    intro i hi hN
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hN
    exact (mem_filter.mp hx).2.1 hi
  have hU : (S ∪ Nout).card = S.card + Nout.card := card_union_of_disjoint hdisj
  -- each exterior neighbour receives at least two stubs
  have hOut2 : 2 * Nout.card ≤ Out.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Nout)
      (fun x hx => mem_image_of_mem _ hx), mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    have hx' := (mem_filter.mp hx).2
    -- `x.1` has a neighbour in `S`, hence at least two
    have hadj : ∀ y : Fin n × Fin d, (σ y).1 ∈ S → y.1 ∉ S → (pairGraph σ).Adj y.1 (σ y).1 :=
      fun y h1 h2 => (pairGraph_adj_iff' hp _ _).mpr
        ⟨fun e => h2 (e ▸ h1), y.2, by rfl⟩
    have hne : {j | j ∈ S ∧ (pairGraph σ).Adj x.1 j}.ncard ≠ 1 := hS x.1
    have hpos : {j | j ∈ S ∧ (pairGraph σ).Adj x.1 j}.Nonempty :=
      ⟨(σ x).1, hx'.2, hadj x hx'.2 hx'.1⟩
    have h0 : {j | j ∈ S ∧ (pairGraph σ).Adj x.1 j}.ncard ≠ 0 :=
      (Set.ncard_pos (Set.toFinite _)).mpr hpos |>.ne'
    have h1 : 1 < {j | j ∈ S ∧ (pairGraph σ).Adj x.1 j}.ncard := by omega
    obtain ⟨j1, j2, ⟨hj1S, hj1⟩, ⟨hj2S, hj2⟩, hj12⟩ :=
      (Set.one_lt_ncard_iff (Set.toFinite _)).mp h1
    obtain ⟨-, k1, hk1⟩ := (pairGraph_adj_iff' hp _ _).mp hj1
    obtain ⟨-, k2, hk2⟩ := (pairGraph_adj_iff' hp _ _).mp hj2
    have hk : k1 ≠ k2 := by
      rintro rfl
      exact hj12 (hk1.symm.trans hk2)
    refine one_lt_card.mpr ⟨(x.1, k1), ?_, (x.1, k2), ?_, fun e => hk (congrArg Prod.snd e)⟩
    · simp only [Out, mem_filter, mem_univ, true_and]
      exact ⟨⟨hx'.1, by rw [hk1]; exact hj1S⟩, trivial⟩
    · simp only [Out, mem_filter, mem_univ, true_and]
      exact ⟨⟨hx'.1, by rw [hk2]; exact hj2S⟩, trivial⟩
  -- exterior stubs inject into the stubs of `S`
  have hOutd : Out.card ≤ d * S.card := by
    rw [← card_stubs_at S]
    refine card_le_card_of_injOn σ (fun x hx => ?_) (fun x _ y _ e => σ.injective e)
    simp only [Out, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact hx.2
  -- stubs with both ends in `U`
  have hIn : St.card + Out.card ≤ (inStubs σ (S ∪ Nout)).card := by
    rw [← card_union_of_disjoint]
    · refine card_le_card fun x hx => ?_
      rw [mem_inStubs]
      rcases mem_union.mp hx with hx | hx
      · have hxS : x.1 ∈ S := (mem_filter.mp hx).2
        refine ⟨mem_union_left _ hxS, ?_⟩
        by_cases h : (σ x).1 ∈ S
        · exact mem_union_left _ h
        · refine mem_union_right _ (mem_image.mpr ⟨σ x, ?_, rfl⟩)
          simp only [Out, mem_filter, mem_univ, true_and]
          exact ⟨h, by rw [(hp x).1]; exact hxS⟩
      · exact ⟨mem_union_right _ (mem_image_of_mem _ hx), mem_union_left _ (mem_filter.mp hx).2.2⟩
    · rw [disjoint_left]
      intro x h1 h2
      exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2
  have hSt : St.card = d * S.card := card_stubs_at S
  rw [hU]
  constructor
  · nlinarith
  · have : 2 * S.card + (d - 2) * S.card = d * S.card := by
      rw [← add_mul]; congr 1; omega
    omega

end SharpSingularity
