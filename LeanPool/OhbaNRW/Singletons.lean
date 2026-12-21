/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.OhbaNRW.Construct

/-!
# There are at least `θ` singletons (Noel–Reed–Wu, Proposition 4.3)

* `sum_card_nbhd`: `Σ_c |N_B(c)| = Σ_v |L(v)|` (double counting in `B`).
* `MinCex.card_nbhd_add_le`: by Lemma 1.5 every colour misses a vertex of each non-singleton
  part, so `|N_B(c)| ≤ |V(G)| - b`.
* `MinCex.card_cols_sub_le_singletons` (**Proposition 4.3**): `θ = |V(G)| - |C|` is at most the
  number of singletons. The proof uses `MinCex.card_frequent_lt` (Lemmas 2.3 and 3.1) but not
  the maximality of the lists, so it also applies to the modified lists of Lemma 4.6.
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- The singletons of `G`. -/
def singletons (p : V → ℕ) (S : Finset V) : Finset V := S.filter (IsSingleton p S)

omit [DecidableEq V] in
/-- Double counting the edges of `B`. -/
theorem sum_card_nbhd (S : Finset V) (L : V → Finset C) :
    ∑ c ∈ cols S L, #(nbhd S L c) = ∑ v ∈ S, #(L v) := by
  classical
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := cols S L)
    (r := fun v c => c ∈ L v)
  calc ∑ c ∈ cols S L, #(nbhd S L c)
        = ∑ c ∈ cols S L, #(S.bipartiteBelow (fun v c => c ∈ L v) c) := rfl
    _ = ∑ v ∈ S, #((cols S L).bipartiteAbove (fun v c => c ∈ L v) v) := h.symm
    _ = ∑ v ∈ S, #(L v) := by
        apply sum_congr rfl
        intro v hv
        congr 1
        ext x
        simp only [bipartiteAbove, mem_filter]
        exact ⟨fun h => h.2, fun hx => ⟨subset_biUnion_of_mem L hv hx, hx⟩⟩

namespace MinCex

variable {p : V → ℕ} {S : Finset V} {L : V → Finset C} {k : ℕ}

omit [DecidableEq C] in
theorem card_singletons_le (h : MinCex p S L k) : #(singletons p S) ≤ k := by
  classical
  rw [← h.parts]
  unfold numParts
  apply card_le_card_of_injOn p (fun x hx => mem_image_of_mem p (mem_filter.1 hx).1)
  intro x hx y hy hxy
  exact (mem_filter.1 (mem_coe.1 hy)).2.2 x (mem_filter.1 (mem_coe.1 hx)).1 hxy

/-- Every colour misses a vertex in each of the `b = k - #singletons` non-singleton parts. -/
theorem card_nbhd_add_le [Nonempty C] (h : MinCex p S L k) (c : C) :
    #(nbhd S L c) + (k - #(singletons p S)) ≤ #S := by
  set J := S.image p \ (singletons p S).image p with hJdef
  have hJsub : (singletons p S).image p ⊆ S.image p :=
    image_subset_image (filter_subset _ _)
  have hJ : k - #(singletons p S) ≤ #J := by
    rw [hJdef, card_sdiff_of_subset hJsub]
    have h1 : #((singletons p S).image p) ≤ #(singletons p S) := card_image_le
    have h2 := h.parts
    unfold numParts at h2
    omega
  have hx : ∀ i ∈ J, ∃ v ∈ S, p v = i ∧ c ∉ L v := by
    intro i hi
    obtain ⟨hiS, hising⟩ := mem_sdiff.1 hi
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hiS
    have hns : ¬ IsSingleton p S u := fun hs =>
      hising (mem_image_of_mem p (mem_filter.2 ⟨hu, hs⟩))
    simp only [IsSingleton, not_and, not_forall] at hns
    obtain ⟨w, hw, hpw, hwu⟩ := hns hu
    obtain ⟨v, hv, hpv, hcv⟩ := h.no_common_colour hu hw (Ne.symm hwu) hpw.symm c
    exact ⟨v, hv, hpv, hcv⟩
  obtain ⟨v₀, -⟩ := h.nonempty
  have : Nonempty V := ⟨v₀⟩
  choose! φ hφS hφp hφc using hx
  have hmaps : Set.MapsTo φ (J : Set ℕ) ((S \ nbhd S L c : Finset V) : Set V) := fun i hi =>
    mem_sdiff.2 ⟨hφS i hi, fun hn => hφc i hi (mem_nbhd.1 hn).2⟩
  have hinj : Set.InjOn φ J := fun i hi j hj hij => by rw [← hφp i hi, ← hφp j hj, hij]
  have h1 := card_le_card_of_injOn φ hmaps hinj
  rw [card_sdiff_of_subset (show nbhd S L c ⊆ S from filter_subset _ _)] at h1
  have h2 : #(nbhd S L c) ≤ #S := card_le_card (filter_subset _ _)
  omega

/-- **Proposition 4.3.** There are at least `θ = |V(G)| - |C|` singletons. -/
theorem card_cols_sub_le_singletons [Nonempty C] (h : MinCex p S L k) :
    #S - #(cols S L) ≤ #(singletons p S) := by
  by_contra hlt
  rw [not_le] at hlt
  set s := #(singletons p S) with hs
  set F' := (cols S L).filter (fun c => k + 1 ≤ #(nbhd S L c)) with hF'
  set R := (cols S L).filter (fun c => ¬ k + 1 ≤ #(nbhd S L c)) with hR
  have hX : #F' < k := h.card_frequent_lt F' (filter_subset _ _)
    (fun c hc => Or.inl (mem_filter.1 hc).2)
  have hScard := h.card_eq
  have hθ := h.card_cols_lt
  have hlow : #S * k ≤ ∑ v ∈ S, #(L v) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun v hv => h.list_card v hv)
  have hsplit : ∑ c ∈ F', #(nbhd S L c) + ∑ c ∈ R, #(nbhd S L c) = ∑ v ∈ S, #(L v) := by
    rw [hF', hR, sum_filter_add_sum_filter_not, sum_card_nbhd]
  have hF'b : ∑ c ∈ F', #(nbhd S L c) ≤ #F' * (k + 1 + s) := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro c _
    have := h.card_nbhd_add_le c
    omega
  have hRb : ∑ c ∈ R, #(nbhd S L c) ≤ #R * k := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro c hc
    have := (mem_filter.1 hc).2
    omega
  have hcs : #F' + #R = #(cols S L) := card_filter_add_card_filter_not _
  set X := #F'
  set Y := #R
  set N := #(cols S L)
  have h1 : (2 * k + 1) * k ≤ X * (k + 1 + s) + Y * k := by
    rw [← hScard]
    omega
  have h2 : (X + Y) * k = N * k := by rw [hcs]
  have h3 : X * (1 + s) < k * (1 + s) := Nat.mul_lt_mul_of_pos_right hX (by omega)
  have hNs : N + s + 1 ≤ 2 * k + 1 := by omega
  have h4 : k * (N + s + 1) ≤ k * (2 * k + 1) := Nat.mul_le_mul_left k hNs
  nlinarith [h1, h2, h3, h4]

end MinCex

end OhbaNRW
