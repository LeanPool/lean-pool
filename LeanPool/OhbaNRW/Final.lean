/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.OhbaNRW.Arith
public import LeanPool.OhbaNRW.Prop49
public import LeanPool.OhbaNRW.Lemma46

/-!
# The final counting argument (Noel–Reed–Wu, §4.1)

`MinCex.false_of_maximal`: a minimal counterexample with maximal lists does not exist.

Steps: inequality (4.2) (`arith_42`); the colour `c*` (not frequent, maximising `|N_B(c*)|`);
Corollary 4.5 gives a singleton missing `c*`; Proposition 4.9 gives the set `X`;
Proposition 4.13 (`arith_413`, in the weaker form `γ ≤ k + 1 - b - 2θ`); and the counting of
Proposition 4.12 (`arith_412`). Instead of the set `Z` of the `b - 1` colours most common in the
lists of `X`, the counting uses the set `F` of frequent colours itself (`|F| ≤ b - 1` by
Lemma 4.6, and `F ⊆ ⋃_{v ∈ X} L(v)` by Lemma 4.1): some non-frequent colour is then available
for at least `θ` vertices of `X`, hence frequent among singletons, a contradiction.
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

namespace MinCex

variable {p : V → ℕ} {S : Finset V} {L : V → Finset C} {k : ℕ}

/-- Double counting over the colours of `S` split into frequent and non-frequent ones. -/
theorem sum_split_freq (S : Finset V) (L : V → Finset C) (p : V → ℕ) (k : ℕ) :
    ∑ c ∈ freq p S L k, #(nbhd S L c) +
        ∑ c ∈ (cols S L).filter (fun c => ¬ IsFrequent p S L k c), #(nbhd S L c) =
      ∑ v ∈ S, #(L v) := by
  have := sum_filter_add_sum_filter_not (cols S L) (IsFrequent p S L k) (fun c => #(nbhd S L c))
  rw [sum_card_nbhd] at this
  exact this

omit [DecidableEq V] in
/-- Count the same incidences by vertex and by colour, excluding the colours in `F`. -/
private theorem sum_card_lists_without (X : Finset V) (L : V → Finset C) (F : Finset C) :
    ∑ v ∈ X, #(L v \ F) = ∑ d ∈ X.biUnion L \ F, #(X.filter (fun v => d ∈ L v)) := by
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X)
    (t := X.biUnion L \ F) (r := fun v d => d ∈ L v)
  calc ∑ v ∈ X, #(L v \ F)
        = ∑ v ∈ X, #((X.biUnion L \ F).bipartiteAbove (fun v d => d ∈ L v) v) := by
          apply sum_congr rfl
          intro v hv
          congr 1
          ext d
          simp only [bipartiteAbove, mem_filter, mem_sdiff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨subset_biUnion_of_mem L hv h1, h2⟩, h1⟩,
            fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    _ = ∑ d ∈ X.biUnion L \ F, #(X.bipartiteBelow (fun v d => d ∈ L v) d) := hdc
    _ = _ := rfl

/-- A minimal counterexample with maximal lists does not exist (§4). -/
theorem false_of_maximal [Nonempty C] (h : MinCex p S L k) (hmax : IsMaximalBad p S L) :
    False := by
  have hsk := h.card_singletons_le
  have hθlt := h.card_cols_lt
  have hθs := h.card_cols_sub_le_singletons
  have hScard := h.card_eq
  have hL46 := h.card_freq_add_lt hmax
  have hC48 := h.three_mul_le
  have hk2 := h.two_le_k
  obtain ⟨s, hsdef⟩ : ∃ s, s = #(singletons p S) := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f, f = #(freq p S L k) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = #(cols S L) := ⟨_, rfl⟩
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = #S - #(cols S L) := ⟨_, rfl⟩
  rw [← hsdef] at hsk hθs hL46 hC48
  rw [← hfdef] at hL46
  rw [← hθdef] at hθs
  have hθc : θ + c = 2 * k + 1 := by omega
  have hθ1 : 1 ≤ θ := by omega
  have hks : k ≤ 2 * s + 1 := by omega
  have hFrcols : freq p S L k ⊆ cols S L := filter_subset _ _
  have hfc : f ≤ c := by rw [hfdef, hcdef]; exact card_le_card hFrcols
  have hlow : (2 * k + 1) * k ≤ ∑ v ∈ S, #(L v) := by
    rw [← hScard, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun v hv => h.list_card v hv)
  have hnb : ∀ d, #(nbhd S L d) ≤ k + 1 + s := by
    intro d
    have := h.card_nbhd_add_le d
    rw [← hsdef] at this
    omega
  /- (4.2): `2θ ≤ s`. -/
  have h42 : 2 * θ ≤ s := by
    set Fg := (cols S L).filter (fun d => k + 1 ≤ #(nbhd S L d)) with hFgdef
    set Rg := (cols S L).filter (fun d => ¬ k + 1 ≤ #(nbhd S L d)) with hRgdef
    have hsplit : ∑ d ∈ Fg, #(nbhd S L d) + ∑ d ∈ Rg, #(nbhd S L d) = ∑ v ∈ S, #(L v) := by
      rw [hFgdef, hRgdef, sum_filter_add_sum_filter_not, sum_card_nbhd]
    have hFb : ∑ d ∈ Fg, #(nbhd S L d) ≤ #Fg * (k + 1 + s) := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum (fun d _ => hnb d)
    have hRb : ∑ d ∈ Rg, #(nbhd S L d) ≤ #Rg * k := by
      rw [← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro d hd
      have := (mem_filter.1 hd).2
      omega
    have hcs : #Fg + #Rg = c := by rw [hcdef]; exact card_filter_add_card_filter_not _
    have hFgf : #Fg ≤ f := by
      rw [hfdef]
      apply card_le_card
      intro d hd
      exact mem_filter.2 ⟨(mem_filter.1 hd).1, Or.inl (mem_filter.1 hd).2⟩
    have hN : (2 * k + 1) * k ≤ #Fg * (k + 1 + s) + #Rg * k := by omega
    have hNZ : ((2 * k + 1) * k : ℤ) ≤ #Fg * (k + 1 + s) + #Rg * k := by exact_mod_cast hN
    have hcsZ : ((#Fg : ℕ) : ℤ) + #Rg = c := by exact_mod_cast hcs
    have hθcZ : (θ : ℤ) + c = 2 * k + 1 := by exact_mod_cast hθc
    have hFgfZ : ((#Fg : ℕ) : ℤ) ≤ f := by exact_mod_cast hFgf
    have hsum : (k : ℤ) * θ ≤ f * (s + 1) := by
      have e1 : ((#Rg : ℕ) : ℤ) = c - #Fg := by linarith
      have e2 : (θ : ℤ) = 2 * k + 1 - c := by linarith
      rw [e1] at hNZ
      rw [e2]
      have hbound : ((#Fg : ℕ) : ℤ) * (s + 1) ≤ f * (s + 1) :=
        mul_le_mul_of_nonneg_right hFgfZ (by positivity)
      nlinarith only [hNZ, hbound]
    have := arith_42 (k := (k : ℤ)) (s := (s : ℤ)) (θ := (θ : ℤ)) (f := (f : ℤ))
      (by exact_mod_cast (show 0 < k by omega)) (by positivity)
      (by have : f + s + 1 ≤ k := by omega
          have : ((f + s + 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast this
          push_cast at this
          linarith)
      (by exact_mod_cast hks) hsum
    exact_mod_cast this
  /- The colour `c*`. -/
  obtain ⟨v₀, hv₀⟩ := h.nonempty
  have hkc : k ≤ c := by
    rw [hcdef]
    exact (h.list_card v₀ hv₀).trans (card_le_card (subset_biUnion_of_mem L hv₀))
  have hne : (cols S L \ freq p S L k).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hcon
    have := card_le_card hcon
    rw [← hcdef, ← hfdef] at this
    omega
  obtain ⟨cs, hcs, hcsmax⟩ := exists_max_image (cols S L \ freq p S L k)
    (fun d => #(nbhd S L d)) hne
  obtain ⟨hcscols, hcsfr⟩ := mem_sdiff.1 hcs
  have hcsnf : ¬ IsFrequent p S L k cs := fun hf => hcsfr (mem_filter.2 ⟨hcscols, hf⟩)
  obtain ⟨n, hndef⟩ : ∃ n, n = #(nbhd S L cs) := ⟨_, rfl⟩
  have hnk : n ≤ k := by
    by_contra hcon
    exact hcsnf (Or.inl (by omega))
  -- Corollary 4.5: a singleton misses `c*`
  obtain ⟨x, hx, hcx⟩ : ∃ x, IsSingleton p S x ∧ cs ∉ L x := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hcsnf (h.frequent_of_forall_singleton hcon)
  -- Proposition 4.9
  obtain ⟨X, hXsing, hXa, hXb⟩ := h.prop49 hmax hcscols hx hcx
  rw [← hsdef, ← hθdef] at hXa
  rw [← hndef] at hXb
  /- Proposition 4.13 (weak form): `k + 2θ ≤ n + s + 1`. -/
  have h413 : k + 2 * θ ≤ n + (s + 1) := by
    have hsplit := sum_split_freq S L p k
    have hFb : ∑ d ∈ freq p S L k, #(nbhd S L d) ≤ f * (k + 1 + s) := by
      rw [hfdef, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum (fun d _ => hnb d)
    have hRb : ∑ d ∈ (cols S L).filter (fun d => ¬ IsFrequent p S L k d), #(nbhd S L d) ≤
        #((cols S L).filter (fun d => ¬ IsFrequent p S L k d)) * n := by
      rw [← smul_eq_mul, ← sum_const, hndef]
      apply sum_le_sum
      intro d hd
      obtain ⟨hdc, hdnf⟩ := mem_filter.1 hd
      exact hcsmax d (mem_sdiff.2 ⟨hdc, fun hdf => hdnf (mem_filter.1 hdf).2⟩)
    have hcs' : f + #((cols S L).filter (fun d => ¬ IsFrequent p S L k d)) = c := by
      rw [hfdef, hcdef]
      exact card_filter_add_card_filter_not _
    obtain ⟨r, hrdef⟩ : ∃ r, r = #((cols S L).filter (fun d => ¬ IsFrequent p S L k d)) :=
      ⟨_, rfl⟩
    rw [← hrdef] at hRb hcs'
    have hN : (2 * k + 1) * k ≤ f * (k + 1 + s) + r * n := by omega
    have hNZ : ((2 * k + 1) * k : ℤ) ≤ f * (k + 1 + s) + r * n := by exact_mod_cast hN
    have hrZ : (r : ℤ) = 2 * k + 1 - θ - f := by
      have : ((f + r : ℕ) : ℤ) = ((c : ℕ) : ℤ) := by exact_mod_cast hcs'
      have h2 : ((θ + c : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := by exact_mod_cast hθc
      push_cast at this h2
      linarith
    rw [hrZ] at hNZ
    have := arith_413 (k := (k : ℤ)) (a := ((s + 1 : ℕ) : ℤ)) (θ := (θ : ℤ)) (f := (f : ℤ))
      (n := (n : ℤ)) (by exact_mod_cast hθ1)
      (by push_cast; exact_mod_cast (by omega : 2 * θ + 1 ≤ s + 1))
      (by push_cast; have : (k : ℤ) ≤ 2 * s + 1 := by exact_mod_cast hks
          linarith) (by positivity)
      (by have : f + (s + 1) ≤ k := by omega
          have : ((f + (s + 1) : ℕ) : ℤ) ≤ k := by exact_mod_cast this
          push_cast at this ⊢
          linarith)
      (by push_cast; linarith)
    exact_mod_cast this
  /- The counting of Proposition 4.12. -/
  have hXS : X ⊆ S := fun y hy => (mem_filter.1 (hXsing hy)).1
  set NX := X.biUnion L with hNXdef
  have hNXcols : NX ⊆ cols S L := biUnion_subset_biUnion_of_subset_left L hXS
  obtain ⟨y₀, hy₀⟩ : X.Nonempty := card_pos.1 (by omega)
  have hFrNX : freq p S L k ⊆ NX := by
    intro d hd
    exact mem_biUnion.2 ⟨y₀, hy₀, h.frequent_mem_singleton hmax (hFrcols hd)
      (mem_filter.1 hd).2 (mem_filter.1 (hXsing hy₀)).2⟩
  -- every non-frequent colour is available for fewer than `θ` vertices of `X`
  have hcnt : ∀ d ∈ NX \ freq p S L k, #(X.filter (fun v => d ∈ L v)) + 1 ≤ θ := by
    intro d hd
    obtain ⟨hdNX, hdfr⟩ := mem_sdiff.1 hd
    by_contra hcon
    apply hdfr
    refine mem_filter.2 ⟨hNXcols hdNX, Or.inr ?_⟩
    rw [← hθdef]
    refine le_trans (by omega) (card_le_card (s := X.filter (fun v => d ∈ L v)) ?_)
    intro v hv
    obtain ⟨hvX, hdv⟩ := mem_filter.1 hv
    obtain ⟨hvS, hvs⟩ := mem_filter.1 (hXsing hvX)
    exact mem_filter.2 ⟨hvS, hvs, hdv⟩
  have hdc := sum_card_lists_without X L (freq p S L k)
  have hA : #X * k ≤ ∑ v ∈ X, #(L v \ freq p S L k) + #X * f := by
    have : ∑ _v ∈ X, k ≤ ∑ v ∈ X, (#(L v \ freq p S L k) + f) := by
      apply sum_le_sum
      intro v hv
      have := h.list_card v (hXS hv)
      have := card_le_card_sdiff_add_card (s := L v) (t := freq p S L k)
      rw [← hfdef] at this
      omega
    rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul] at this
    exact this
  have hB : ∑ d ∈ NX \ freq p S L k, #(X.filter (fun v => d ∈ L v)) +
      #(NX \ freq p S L k) ≤ #(NX \ freq p S L k) * θ := by
    rw [card_eq_sum_ones (NX \ freq p S L k), ← sum_add_distrib, sum_mul, one_mul]
    exact sum_le_sum hcnt
  have hC : #(NX \ freq p S L k) + f = #NX := by
    rw [hfdef]
    exact card_sdiff_add_card_eq_card hFrNX
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ v ∈ X, #(L v \ freq p S L k) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = #(NX \ freq p S L k) := ⟨_, rfl⟩
  rw [← hQ] at hA
  rw [← hQ] at hdc
  rw [← hdc, ← hD] at hB
  rw [← hD] at hC
  have hAZ : ((#X * k : ℕ) : ℤ) ≤ ((Q + #X * f : ℕ) : ℤ) := by exact_mod_cast hA
  have hBZ : ((Q + D : ℕ) : ℤ) ≤ ((D * θ : ℕ) : ℤ) := by exact_mod_cast hB
  push_cast at hAZ hBZ
  apply arith_412 (a := ((s + 1 : ℕ) : ℤ)) (θ := (θ : ℤ)) (K := (k : ℤ) - f) (N := (D : ℤ))
    (x := (#X : ℤ)) (by exact_mod_cast hθ1)
  · push_cast
    exact_mod_cast (by omega : 2 * θ + 1 ≤ s + 1)
  · have : f + (s + 1) ≤ k := by omega
    have : ((f + (s + 1) : ℕ) : ℤ) ≤ k := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  · have : ((s + 1 : ℕ) : ℤ) ≤ ((#X + θ : ℕ) : ℤ) := by exact_mod_cast hXa
    push_cast at this ⊢
    linarith
  · have e1 : ((D + f : ℕ) : ℤ) = ((#NX : ℕ) : ℤ) := by exact_mod_cast hC
    have e2 : ((#NX + n : ℕ) : ℤ) ≤ ((2 * k : ℕ) : ℤ) := by exact_mod_cast hXb
    have e3 : ((k + 2 * θ : ℕ) : ℤ) ≤ ((n + (s + 1) : ℕ) : ℤ) := by exact_mod_cast h413
    push_cast at e1 e2 e3 ⊢
    linarith
  · nlinarith only [hAZ, hBZ]

end MinCex

end OhbaNRW
