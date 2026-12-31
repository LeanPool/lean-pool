/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Classes
public import LeanPool.RareDistances.Anchors
public import LeanPool.RareDistances.DeepAuxGeom
public import LeanPool.RareDistances.DeepAuxSep

/-!
Lemma 4.4 (Deep vertices), auxiliary file 4: the proof.

Suppose that more than `ε n` vertices `p` of the core for the top-`j` length `d` lie
outside `B_2` and have at least `37` neighbours in the core.

* `exists_copies`: by Lemma 2.1 (`classes35`) and the pigeonhole principle, `≫ n` of them
  carry a congruent copy `z ↦ a_p z + b_p` of one configuration `G`, with `p = g_p (G.1 0)`,
  with neighbours
  `x_p = g_p (G.2 0)` and `y_p = g_p (G.2 1)` of `p` in the core, and with the directions
  `a_p` in one arc of angular size `0.01`.
* `exists_separated_copies`: by Lemma 4.1(b), few pairs `p, p'` have `|p' - x_p|` or
  `|p' - y_p|` among the top-`j` lengths, so `≫ n` of the `p` are pairwise unrelated, and
  for these Lemma 4.3 gives `|x_p - x_p'| ≥ 0.4 ℓ`, `ℓ = |G.2 0 - G.2 1|`.
* `chain_of_separated`: the `x_p` lie in `B_j`, so `≫ n` of them form a chain, whose
  sub-chains of length at most `ℓ` have at most three points, while each `x_p` is at
  distance `ℓ` from the site `y_p`.
* `deep_vertices`: this contradicts Lemma 3.2.
-/

@[expose] public section

open Finset

namespace RareDistances.DeepAux

/-- The points `p ∈ P` carry congruent copies `z ↦ a p * z + b p` of the configuration
`G`, with `p` at `G.1 0` and two neighbours of `p` in the core at `G.2 0 ≠ G.2 1`, whose
rotation parts pairwise differ by an angle at most `0.01`. -/
structure Copies (A : Finset ℂ) (d : ℝ) (G : (Fin 3 → ℂ) × (Fin 5 → ℂ)) (P : Finset ℂ)
    (a b : ℂ → ℂ) : Prop where
  subset : P ⊆ core A d
  ne : G.2 0 ≠ G.2 1
  norm : ∀ p ∈ P, ‖a p‖ = 1
  base : ∀ p ∈ P, p = a p * G.1 0 + b p
  memx : ∀ p ∈ P, a p * G.2 0 + b p ∈ core A d
  distx : ∀ p ∈ P, dist p (a p * G.2 0 + b p) = d
  memy : ∀ p ∈ P, a p * G.2 1 + b p ∈ core A d
  disty : ∀ p ∈ P, dist p (a p * G.2 1 + b p) = d
  angle : ∀ p ∈ P, ∀ p' ∈ P, ∃ θ : ℝ, |θ| ≤ 0.01 ∧ a p' = Complex.exp (θ * Complex.I) * a p

open scoped Classical in
theorem Copies.mono {A : Finset ℂ} {d : ℝ} {G : (Fin 3 → ℂ) × (Fin 5 → ℂ)} {P Q : Finset ℂ}
    {a b : ℂ → ℂ} (h : Copies A d G P a b) (hQ : Q ⊆ P) : Copies A d G Q a b :=
  ⟨hQ.trans h.subset, h.ne, fun p hp => h.norm p (hQ hp), fun p hp => h.base p (hQ hp),
    fun p hp => h.memx p (hQ hp), fun p hp => h.distx p (hQ hp), fun p hp => h.memy p (hQ hp),
    fun p hp => h.disty p (hQ hp), fun p hp p' hp' => h.angle p (hQ hp) p' (hQ hp')⟩

/-! ### Congruent copies -/

open scoped Classical in
/-- Here `C` is the constant of `classes35`, whose conclusion is the hypothesis `hC`. -/
theorem exists_copies {C : ℕ}
    (hC : ∀ Λ : Finset ℝ, ∃ R : Finset ((Fin 3 → ℂ) × (Fin 5 → ℂ)), #R ≤ C * #Λ ^ 15 ∧
      ∀ (p : Fin 3 → ℂ) (q : Fin 5 → ℂ), Function.Injective p →
        (∀ i₁ i₂ i₃ : Fin 5, i₁ < i₂ → i₂ < i₃ → cross (q i₂ - q i₁) (q i₃ - q i₁) ≠ 0) →
        (∀ i k, dist (p i) (q k) ∈ Λ) →
        ∃ G ∈ R, ∃ a b : ℂ, ‖a‖ = 1 ∧ (∀ i, p i = a * G.1 i + b) ∧
          (∀ k, q k = a * G.2 k + b))
    {A : Finset ℂ} {j : ℕ} {d : ℝ} (hd : d ∈ topSet A j)
    {D : Finset ℂ} (hD : ∀ p ∈ D, p ∈ core A d ∧ p ∉ outer A 2 ∧ 36 < coreDeg A d p)
    (hne : D.Nonempty) :
    ∃ (G : (Fin 3 → ℂ) × (Fin 5 → ℂ)) (P : Finset ℂ) (a b : ℂ → ℂ), P ⊆ D ∧
      #D ≤ 630 * (C * j ^ 15) * #P ∧ Copies A d G P a b := by
  obtain ⟨R, hRcard, hR⟩ := hC (topSet A j)
  have hRj : #R ≤ C * j ^ 15 := by
    refine hRcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 15))
    rw [card_topSet]
    exact min_le_left _ _
  have hex := fun p (hp : p ∈ D) => exists_copy hd hR (hD p hp).1 (hD p hp).2.1 (hD p hp).2.2
  obtain ⟨p₀, hp₀⟩ := hne
  choose! G hG a b ha hGne hbase hmx hdx hmy hdy using hex
  obtain ⟨y, -, hcard⟩ := exists_large_fiber D (R ×ˢ range 630)
    (fun p => (G p, bucket (a p)))
    (fun p hp => mem_product.2 ⟨hG p hp, mem_range.2 (bucket_lt _)⟩) ⟨p₀, hp₀⟩
  have hG' : ∀ p ∈ D.filter (fun p => (G p, bucket (a p)) = y),
      p ∈ D ∧ G p = y.1 ∧ bucket (a p) = y.2 := by
    intro p hp
    obtain ⟨hpD, hpy⟩ := mem_filter.1 hp
    exact ⟨hpD, congrArg Prod.fst hpy, congrArg Prod.snd hpy⟩
  have hPne : (D.filter fun p => (G p, bucket (a p)) = y).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h0
    rw [h0, card_empty, mul_zero] at hcard
    exact (card_pos.2 ⟨p₀, hp₀⟩).ne' (Nat.le_zero.1 hcard)
  obtain ⟨p₁, hp₁⟩ := hPne
  refine ⟨y.1, D.filter (fun p => (G p, bucket (a p)) = y), a, b, filter_subset _ _, ?_, ?_⟩
  · rw [card_product, card_range] at hcard
    calc #D ≤ #R * 630 * _ := hcard
      _ ≤ (C * j ^ 15) * 630 * _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hRj)
      _ = _ := by ring
  · refine ⟨fun p hp => (hD p (hG' p hp).1).1, ?_, fun p hp => ha p (hG' p hp).1, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · obtain ⟨hpD, hGp, -⟩ := hG' p₁ hp₁
      rw [← hGp]
      exact hGne p₁ hpD
    · intro p hp
      obtain ⟨hpD, hGp, -⟩ := hG' p hp
      rw [← hGp]
      exact hbase p hpD
    · intro p hp
      obtain ⟨hpD, hGp, -⟩ := hG' p hp
      rw [← hGp]
      exact hmx p hpD
    · intro p hp
      obtain ⟨hpD, hGp, -⟩ := hG' p hp
      rw [← hGp]
      exact hdx p hpD
    · intro p hp
      obtain ⟨hpD, hGp, -⟩ := hG' p hp
      rw [← hGp]
      exact hmy p hpD
    · intro p hp
      obtain ⟨hpD, hGp, -⟩ := hG' p hp
      rw [← hGp]
      exact hdy p hpD
    · intro p hp p' hp'
      obtain ⟨hpD, -, hb⟩ := hG' p hp
      obtain ⟨hpD', -, hb'⟩ := hG' p' hp'
      exact exists_angle_of_bucket_eq (ha p hpD) (ha p' hpD') (hb.trans hb'.symm)

/-! ### Separated copies -/

open scoped Classical in
/-- If each `p ∈ P` has a neighbour `z p` in the core, few pairs `(p, q)` have `|q - z p|`
among the top-`j` lengths: such a pair of sites `(z p, q)` arises from fewer than `8 j`
points `p`. -/
theorem card_bad_pairs {A : Finset ℂ} {j : ℕ} {d : ℝ} (hd : d ∈ topSet A j) {P : Finset ℂ}
    (hP : P ⊆ core A d) {z : ℂ → ℂ} (hz : ∀ p ∈ P, z p ∈ core A d ∧ dist p (z p) = d) :
    #((P ×ˢ P).filter fun t => dist t.2 (z t.1) ∈ topSet A j) ≤
      8 * j * (j * (2 * ((4 * j + 1) * #A))) := by
  set S := (P ×ˢ P).filter fun t => dist t.2 (z t.1) ∈ topSet A j with hS
  have h1 : #S ≤ 8 * j * #(S.image fun t : ℂ × ℂ => (z t.1, t.2)) := by
    refine card_le_mul_card_image S (8 * j) fun u hu => ?_
    obtain ⟨t₀, ht₀, rfl⟩ := mem_image.1 hu
    have ht₀P := (mem_product.1 (mem_filter.1 ht₀).1).1
    have hcore : z t₀.1 ∈ core A d := (hz _ ht₀P).1
    have hdeg : #((core A d).filter fun w => dist (z t₀.1) w = d) ≤ 8 * j :=
      (coreDeg_lt A hd hcore).le
    refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) hdeg
    · intro t ht
      obtain ⟨htS, hft⟩ := mem_filter.1 (mem_coe.1 ht)
      have htP := (mem_product.1 (mem_filter.1 htS).1).1
      have e : z t.1 = z t₀.1 := congrArg Prod.fst hft
      refine mem_coe.2 (mem_filter.2 ⟨hP htP, ?_⟩)
      rw [← e, dist_comm]
      exact (hz _ htP).2
    · intro t ht t' ht' htt'
      have h2 : t.2 = t'.2 := (congrArg Prod.snd (mem_filter.1 (mem_coe.1 ht)).2).trans
        (congrArg Prod.snd (mem_filter.1 (mem_coe.1 ht')).2).symm
      exact Prod.ext htt' h2
  have h2 : (S.image fun t : ℂ × ℂ => (z t.1, t.2)) ⊆
      (topSet A j).biUnion fun δ => pairsAt A δ := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hu
    obtain ⟨htPP, htd⟩ := mem_filter.1 ht
    obtain ⟨ht1, ht2⟩ := mem_product.1 htPP
    refine mem_biUnion.2 ⟨_, htd, mem_pairsAt.2
      ⟨core_subset A d (hz _ ht1).1, core_subset A d (hP ht2), ?_, dist_comm _ _⟩⟩
    intro e
    have h0 := pos_of_mem_distSet (topSet_subset A j htd)
    have e' : z t.1 = t.2 := e
    rw [e', dist_self] at h0
    exact lt_irrefl _ h0
  have h3 : #((topSet A j).biUnion fun δ => pairsAt A δ) ≤
      #(topSet A j) * (2 * ((4 * j + 1) * #A)) :=
    card_biUnion_le_card_mul _ _ _ fun δ hδ => card_pairsAt_le A hδ
  have h4 : #(topSet A j) ≤ j := by
    rw [card_topSet]
    exact min_le_left _ _
  calc #S ≤ 8 * j * #(S.image fun t : ℂ × ℂ => (z t.1, t.2)) := h1
    _ ≤ 8 * j * (j * (2 * ((4 * j + 1) * #A))) :=
        Nat.mul_le_mul_left _ ((card_le_card h2).trans (h3.trans (Nat.mul_le_mul_right _ h4)))

open scoped Classical in
/-- If each `p ∈ P` has two neighbours `x p`, `y p` in the core, then `≫ #P - O(#A)` of
the `p` are pairwise such that `|q - x p|` and `|q - y p|` are less than `d`. -/
theorem exists_separated {A : Finset ℂ} {j : ℕ} {d : ℝ} (hd : d ∈ topSet A j)
    {P : Finset ℂ} (hP : P ⊆ core A d) {x y : ℂ → ℂ}
    (hx : ∀ p ∈ P, x p ∈ core A d ∧ dist p (x p) = d)
    (hy : ∀ p ∈ P, y p ∈ core A d ∧ dist p (y p) = d) (Δ : ℕ) :
    ∃ I ⊆ P, (∀ p ∈ I, ∀ q ∈ I, p ≠ q → dist q (x p) < d ∧ dist q (y p) < d) ∧
      (Δ + 1) * #P ≤ (Δ + 1) ^ 2 * #I + 64 * j ^ 2 * (4 * j + 1) * #A := by
  obtain ⟨I, hIP, hind, hcard⟩ := exists_indep_of_card_pairs P
    (fun p q => dist q (x p) ∈ topSet A j ∨ dist q (y p) ∈ topSet A j) Δ
  refine ⟨I, hIP, fun p hp q hq hpq => ?_, ?_⟩
  · have := hind p hp q hq hpq
    rw [not_or] at this
    have hqA := core_subset A d (hP (hIP hq))
    exact ⟨dist_lt_of_notMem_topSet hd hqA (core_subset A d (hx p (hIP hp)).1) this.1,
      dist_lt_of_notMem_topSet hd hqA (core_subset A d (hy p (hIP hp)).1) this.2⟩
  · have hsub : ((P ×ˢ P).filter fun t =>
          dist t.2 (x t.1) ∈ topSet A j ∨ dist t.2 (y t.1) ∈ topSet A j) ⊆
        ((P ×ˢ P).filter fun t => dist t.2 (x t.1) ∈ topSet A j) ∪
          ((P ×ˢ P).filter fun t => dist t.2 (y t.1) ∈ topSet A j) := by
      intro t ht
      obtain ⟨h1, h2 | h2⟩ := mem_filter.1 ht
      · exact mem_union_left _ (mem_filter.2 ⟨h1, h2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h1, h2⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_bad_pairs hd hP hx
    have h3 := card_bad_pairs hd hP hy
    have h4 : #((P ×ˢ P).filter fun t =>
        dist t.2 (x t.1) ∈ topSet A j ∨ dist t.2 (y t.1) ∈ topSet A j) ≤
        2 * (8 * j * (j * (2 * ((4 * j + 1) * #A)))) := by omega
    calc (Δ + 1) * #P ≤ (Δ + 1) ^ 2 * #I + 2 * _ := hcard
      _ ≤ (Δ + 1) ^ 2 * #I + 2 * (2 * (8 * j * (j * (2 * ((4 * j + 1) * #A))))) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 h4) _
      _ = _ := by ring

open scoped Classical in
theorem exists_separated_copies {A : Finset ℂ} {j : ℕ} {d : ℝ} (hd : d ∈ topSet A j)
    {G : (Fin 3 → ℂ) × (Fin 5 → ℂ)} {P : Finset ℂ} {a b : ℂ → ℂ} (hc : Copies A d G P a b) (Δ : ℕ) :
    ∃ I ⊆ P, (Δ + 1) * #P ≤ (Δ + 1) ^ 2 * #I + 64 * j ^ 2 * (4 * j + 1) * #A ∧
      ∀ p ∈ I, ∀ p' ∈ I, p ≠ p' → 0.4 * dist (G.2 0) (G.2 1) ≤
        dist (a p' * G.2 0 + b p') (a p * G.2 0 + b p) := by
  obtain ⟨I, hIP, hind, hcard⟩ := exists_separated hd hc.subset
    (x := fun p => a p * G.2 0 + b p) (y := fun p => a p * G.2 1 + b p)
    (fun p hp => ⟨hc.memx p hp, hc.distx p hp⟩) (fun p hp => ⟨hc.memy p hp, hc.disty p hp⟩) Δ
  refine ⟨I, hIP, hcard, fun p hp p' hp' hpp' => ?_⟩
  obtain ⟨θ, hθ, haa'⟩ := hc.angle p (hIP hp) p' (hIP hp')
  have e := hc.base p (hIP hp)
  have e' := hc.base p' (hIP hp')
  have h1 := hind p hp p' hp' hpp'
  have h2 := hind p' hp' p hp (Ne.symm hpp')
  have hx := hc.distx p (hIP hp)
  have hy := hc.disty p (hIP hp)
  refine sep_apply (P := G.1 0) (d := d) (hc.norm p (hIP hp)) hθ haa' ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← e, ← e']
    exact hpp'
  · rw [← e]
    exact hx
  · rw [← e]
    exact hy
  · rw [← e']
    exact h1.1
  · rw [← e]
    exact h2.1
  · rw [← e']
    exact h1.2
  · rw [← e]
    exact h2.2

/-! ### The chain -/

open scoped Classical in
theorem chain_of_separated {A : Finset ℂ} {j : ℕ} {d : ℝ} (hd : d ∈ topSet A j)
    {G : (Fin 3 → ℂ) × (Fin 5 → ℂ)} {I : Finset ℂ} {a b : ℂ → ℂ} (hc : Copies A d G I a b)
    (hsep : ∀ p ∈ I, ∀ p' ∈ I, p ≠ p' → 0.4 * dist (G.2 0) (G.2 1) ≤
      dist (a p' * G.2 0 + b p') (a p * G.2 0 + b p)) :
    ∃ (m : ℕ) (xs : ℕ → ℂ) (s : ℝ), 0 < s ∧ IsChain m xs ∧ (∀ i < m, xs i ∈ A) ∧
      (∀ i < m, ∃ y ∈ A, dist (xs i) y = s) ∧
      (∀ i k, i ≤ k → k < m → chainLength xs i k ≤ s → k - i + 1 ≤ 3) ∧
      #I ≤ 6 * j * m + 2 * j := by
  have hℓ : 0 < dist (G.2 0) (G.2 1) := dist_pos.2 hc.ne
  have hinj : Set.InjOn (fun p => a p * G.2 0 + b p) (I : Set ℂ) := by
    intro p hp p' hp' hpp'
    by_contra hne
    have := hsep p hp p' hp' hne
    have e : a p * G.2 0 + b p = a p' * G.2 0 + b p' := hpp'
    rw [e, dist_self] at this
    linarith
  have hS : (I.image fun p => a p * G.2 0 + b p) ⊆ outer A j := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
    refine mem_outer_of_rank_lt (core_subset A d (hc.memx p hp))
      (core_subset A d (hc.subset hp)) ?_
    rw [dist_comm, hc.distx p hp]
    exact (mem_topSet.1 hd).2
  obtain ⟨m, xs, hchain, hxsS, hcard⟩ := exists_chain_subset_outer A j _ hS
  rw [card_image_of_injOn hinj] at hcard
  have hxs : ∀ i < m, ∃ p ∈ I, a p * G.2 0 + b p = xs i := fun i hi =>
    mem_image.1 (hxsS i hi)
  refine ⟨m, xs, dist (G.2 0) (G.2 1), hℓ, hchain, ?_, ?_, ?_, hcard⟩
  · intro i hi
    obtain ⟨p, hp, hpx⟩ := hxs i hi
    rw [← hpx]
    exact core_subset A d (hc.memx p hp)
  · intro i hi
    obtain ⟨p, hp, hpx⟩ := hxs i hi
    refine ⟨a p * G.2 1 + b p, core_subset A d (hc.memy p hp), ?_⟩
    rw [← hpx, dist_eq_norm, dist_eq_norm]
    have : a p * G.2 0 + b p - (a p * G.2 1 + b p) = a p * (G.2 0 - G.2 1) := by ring
    rw [this, norm_mul, hc.norm p hp, one_mul]
  · refine chain_card_le hℓ fun i hi => ?_
    obtain ⟨p, hp, hpx⟩ := hxs i (by omega)
    obtain ⟨p', hp', hpx'⟩ := hxs (i + 1) hi
    have hne : p' ≠ p := by
      intro e
      have h1 : xs (i + 1) = xs i := by rw [← hpx, ← hpx', e]
      have := hchain.injOn (Set.mem_Iio.2 hi) (Set.mem_Iio.2 (by omega : i < m)) h1
      omega
    have := hsep p' hp' p hp hne
    rw [← hpx, ← hpx']
    exact this

/-! ### Conclusion -/

open scoped Classical in
private theorem final_arith {ε n D P1 P2 m M E Δ1 j : ℝ} (hM : 0 < M)
    (hΔ : 0 < Δ1) (hj : 0 < j) (hn : 0 ≤ n)
    (h1 : ε * n < D) (h2 : D ≤ M * P1) (h3 : Δ1 * P1 ≤ Δ1 ^ 2 * P2 + E * n)
    (h4 : P2 ≤ 6 * j * m + 2 * j) (h5 : 2 * M * E ≤ Δ1 * ε) (h6 : 8 * j * M * Δ1 ≤ ε * n) :
    ε / (24 * M * Δ1 * j) * n ≤ m := by
  have a1 : Δ1 * (ε * n) < Δ1 * (M * P1) := mul_lt_mul_of_pos_left (h1.trans_le h2) hΔ
  have a2 : M * (Δ1 * P1) ≤ M * (Δ1 ^ 2 * P2 + E * n) := mul_le_mul_of_nonneg_left h3 hM.le
  have a3 : 2 * M * E * n ≤ Δ1 * ε * n := mul_le_mul_of_nonneg_right h5 hn
  have a4 : Δ1 * (ε * n / 2 - M * Δ1 * P2) < 0 := by nlinarith
  have a5 : ε * n / 2 < M * Δ1 * P2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonneg hΔ.le (sub_nonneg.2 hcon)
    linarith
  have a6 : M * Δ1 * P2 ≤ M * Δ1 * (6 * j * m + 2 * j) :=
    mul_le_mul_of_nonneg_left h4 (mul_pos hM hΔ).le
  have a7 : ε * n < 24 * M * Δ1 * j * m := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

open scoped Classical in
/-- **Lemma 4.4.** Fix `K`, `j` and `ε > 0`. If `A` is large and has at most `K` rare
distances then, for each top-`j` length `d`, at most `ε · #A` vertices of the 2-core of
the distance-`d` graph lie outside `B_2` and have degree more than `36` in the core. -/
theorem deep_vertices (K j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K → ∀ d ∈ topSet A j,
      (#((core A d).filter fun v => v ∉ outer A 2 ∧ 36 < coreDeg A d v) : ℝ) ≤ ε * #A := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨0, fun A _ _ d hd => absurd (mem_topSet.1 hd).2 (Nat.not_lt_zero _)⟩
  obtain ⟨C, hC⟩ := classes35
  set M : ℕ := 630 * ((C + 1) * j ^ 15) with hM
  set E : ℕ := 64 * j ^ 2 * (4 * j + 1) with hE
  set Δ : ℕ := ⌈2 * (M : ℝ) * E / ε⌉₊ with hΔ
  have hM0 : (0 : ℝ) < M := by
    rw [hM]
    positivity
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hc0 : 0 < ε / (24 * M * ((Δ : ℝ) + 1) * j) := by positivity
  obtain ⟨n₁, hn₁⟩ := sparse_anchors K hc0 3
  refine ⟨max n₁ ⌈8 * (j : ℝ) * M * ((Δ : ℝ) + 1) / ε⌉₊, fun A hA hK d hd => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have hDne : ((core A d).filter fun v => v ∉ outer A 2 ∧ 36 < coreDeg A d v).Nonempty := by
    refine card_pos.1 ?_
    have : (0 : ℝ) < #((core A d).filter fun v => v ∉ outer A 2 ∧ 36 < coreDeg A d v) :=
      lt_of_le_of_lt (by positivity) hcon
    exact_mod_cast this
  obtain ⟨G, P, a, b, -, hcardP, hcop⟩ := exists_copies hC hd
    (fun p hp => ⟨(mem_filter.1 hp).1, (mem_filter.1 hp).2⟩) hDne
  have hcardP' : #((core A d).filter fun v => v ∉ outer A 2 ∧ 36 < coreDeg A d v) ≤
      M * #P :=
    hcardP.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ C))))
  obtain ⟨I, hIP, hcardI, hsep⟩ := exists_separated_copies hd hcop Δ
  obtain ⟨m, xs, s, hs, hchain, hxsA, hanch, hsub, hcardm⟩ :=
    chain_of_separated hd (hcop.mono hIP) hsep
  refine hn₁ A (le_trans (le_max_left _ _) hA) hK m xs s hs hchain hxsA ?_ hanch hsub
  have h2 : ((#((core A d).filter fun v => v ∉ outer A 2 ∧ 36 < coreDeg A d v) : ℕ) : ℝ) ≤
      (M : ℝ) * #P := by exact_mod_cast hcardP'
  have h3 : ((Δ : ℝ) + 1) * #P ≤ ((Δ : ℝ) + 1) ^ 2 * #I + (E : ℝ) * #A := by
    exact_mod_cast hcardI
  have h4 : (#I : ℝ) ≤ 6 * j * m + 2 * j := by exact_mod_cast hcardm
  have h5 : 2 * (M : ℝ) * E ≤ ((Δ : ℝ) + 1) * ε := by
    have := Nat.le_ceil (2 * (M : ℝ) * E / ε)
    rw [div_le_iff₀ hε] at this
    nlinarith
  have h6 : 8 * (j : ℝ) * M * ((Δ : ℝ) + 1) ≤ ε * #A := by
    have h7 := Nat.le_ceil (8 * (j : ℝ) * M * ((Δ : ℝ) + 1) / ε)
    have h8 : (⌈8 * (j : ℝ) * M * ((Δ : ℝ) + 1) / ε⌉₊ : ℝ) ≤ #A := by
      exact_mod_cast le_trans (le_max_right _ _) hA
    have h9 := h7.trans h8
    rw [div_le_iff₀ hε] at h9
    linarith
  exact final_arith hM0 (by positivity) hj0 (by positivity) hcon h2 h3 h4 h5 h6

end RareDistances.DeepAux
