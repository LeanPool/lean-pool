/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Anchors

/-!
Lemma 4.2 (Surplus), first part: `#(A \ B_j) ≥ (α - ε) n` for large `n`, where
`α = 1 / (6 (K + 1)² + 6)`.

Let `δ` be the smallest rich distance; at most `K + 1` distances are `≤ δ`, so a set of
sites of diameter `≤ δ` has at most `N₀ = 2 (K + 1)² + 2` points, and every site is at
distance `δ` from at most `6 N₀` sites (six arcs of angle `π/3`). The sites of `B_j` at
distance `δ` from some site contain a long chain whose sub-chains of length `≤ δ` have at
most `N₀` points; by Lemma 3.2 there are few of them. So almost all of the more than `n`
pairs at distance `δ` lie within `A \ B_j`.
-/

@[expose] public section

open Finset

namespace RareDistances.SurplusAux

open scoped Real

open ChainCover (d6re d6im d6_unit d6_cover sqrt3_sq sqrt3_pos)

open scoped Classical in
/-- `N₀ = 2 (K + 1)² + 2`. -/
def N0 (K : ℕ) : ℕ := 2 * (K + 1) ^ 2 + 2

open scoped Classical in
/-- A set of sites of diameter at most `δ` has at most `N₀` points, if at most `K + 1`
distances of `A` are `≤ δ`. -/
theorem card_le_N0 {A Q : Finset ℂ} {K : ℕ} {δ : ℝ} (hQ : Q ⊆ A)
    (hdiam : ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ δ)
    (hsmall : #((distSet A).filter fun d => d ≤ δ) ≤ K + 1) : #Q ≤ N0 K := by
  have hsub : distSet Q ⊆ (distSet A).filter fun d => d ≤ δ := by
    intro d hd
    obtain ⟨x, hx, y, hy, hne, rfl⟩ := mem_distSet.1 hd
    exact mem_filter.2 ⟨mem_distSet.2 ⟨x, hQ hx, y, hQ hy, hne, rfl⟩, hdiam x hx y hy⟩
  have h1 : #(distSet Q) ≤ K + 1 := (card_le_card hsub).trans hsmall
  have h2 := card_le_two_mul_card_distSet_sq Q
  have h3 : #(distSet Q) ^ 2 ≤ (K + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  unfold N0
  omega

open scoped Classical in
/-- The smallest rich distance: at most `K + 1` distances are at most as large. -/
theorem exists_small_rich {A : Finset ℂ} {K : ℕ} (hK : rareCount A ≤ K)
    (hD : K + 1 ≤ #(distSet A)) :
    ∃ δ, δ ∈ distSet A ∧ IsRich A δ ∧ #((distSet A).filter fun d => d ≤ δ) ≤ K + 1 := by
  have hsplit : #(rareSet A) + #((distSet A).filter fun d => ¬ #(pairsAt A d) ≤ 2 * #A) =
      #(distSet A) := card_filter_add_card_filter_not _
  have hne : ((distSet A).filter fun d => ¬ #(pairsAt A d) ≤ 2 * #A).Nonempty := by
    apply card_pos.1
    unfold rareCount at hK
    omega
  set δ := ((distSet A).filter fun d => ¬ #(pairsAt A d) ≤ 2 * #A).min' hne with hδ
  have hδmem := min'_mem _ hne
  rw [← hδ] at hδmem
  obtain ⟨hδD, hδrich⟩ := mem_filter.1 hδmem
  refine ⟨δ, hδD, not_le.1 hδrich, ?_⟩
  have hlt : ((distSet A).filter fun d => d < δ) ⊆ rareSet A := by
    intro d hd
    obtain ⟨hdD, hdlt⟩ := mem_filter.1 hd
    refine mem_filter.2 ⟨hdD, ?_⟩
    by_contra hnot
    have : δ ≤ d := min'_le _ d (mem_filter.2 ⟨hdD, hnot⟩)
    linarith
  have hle : ((distSet A).filter fun d => d ≤ δ) ⊆
      insert δ ((distSet A).filter fun d => d < δ) := by
    intro d hd
    obtain ⟨hdD, hdle⟩ := mem_filter.1 hd
    rcases eq_or_lt_of_le hdle with h | h
    · exact mem_insert.2 (Or.inl h)
    · exact mem_insert.2 (Or.inr (mem_filter.2 ⟨hdD, h⟩))
  have h1 := card_le_card hle
  have h2 := card_insert_le δ ((distSet A).filter fun d => d < δ)
  have h3 := card_le_card hlt
  unfold rareCount at hK
  omega

open scoped Classical in
/-- Two vectors of length `δ` within `π/6` of the same direction are at distance `≤ δ`. -/
theorem close_of_sector {m1 m2 u1 u2 v1 v2 δ : ℝ} (hm : m1 ^ 2 + m2 ^ 2 = 1) (hδ : 0 ≤ δ)
    (hU : u1 ^ 2 + u2 ^ 2 = δ ^ 2) (hV : v1 ^ 2 + v2 ^ 2 = δ ^ 2)
    (hcu : √3 / 2 * δ ≤ m1 * u1 + m2 * u2) (hcv : √3 / 2 * δ ≤ m1 * v1 + m2 * v2) :
    (u1 - v1) ^ 2 + (u2 - v2) ^ 2 ≤ δ ^ 2 := by
  have h3 := sqrt3_sq
  have h3p := sqrt3_pos
  have hκ : (0 : ℝ) ≤ √3 / 2 * δ := by positivity
  have hκ2 : (√3 / 2 * δ) ^ 2 = 3 / 4 * δ ^ 2 := by rw [mul_pow, div_pow, h3]; ring
  -- components along `μ` and `τ`
  have eU : (m1 * u1 + m2 * u2) ^ 2 + (-m2 * u1 + m1 * u2) ^ 2 = δ ^ 2 := by
    have : (m1 * u1 + m2 * u2) ^ 2 + (-m2 * u1 + m1 * u2) ^ 2 =
        (m1 ^ 2 + m2 ^ 2) * (u1 ^ 2 + u2 ^ 2) := by ring
    rw [this, hm, hU, one_mul]
  have eV : (m1 * v1 + m2 * v2) ^ 2 + (-m2 * v1 + m1 * v2) ^ 2 = δ ^ 2 := by
    have : (m1 * v1 + m2 * v2) ^ 2 + (-m2 * v1 + m1 * v2) ^ 2 =
        (m1 ^ 2 + m2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by ring
    rw [this, hm, hV, one_mul]
  have eUV : u1 * v1 + u2 * v2 = (m1 * u1 + m2 * u2) * (m1 * v1 + m2 * v2) +
      (-m2 * u1 + m1 * u2) * (-m2 * v1 + m1 * v2) := by
    have : (m1 * u1 + m2 * u2) * (m1 * v1 + m2 * v2) +
        (-m2 * u1 + m1 * u2) * (-m2 * v1 + m1 * v2) = (m1 ^ 2 + m2 ^ 2) * (u1 * v1 + u2 * v2) := by
      ring
    rw [this, hm, one_mul]
  have c1 : (√3 / 2 * δ) ^ 2 ≤ (m1 * u1 + m2 * u2) ^ 2 := pow_le_pow_left₀ hκ hcu 2
  have c2 : (√3 / 2 * δ) ^ 2 ≤ (m1 * v1 + m2 * v2) ^ 2 := pow_le_pow_left₀ hκ hcv 2
  have cc : (√3 / 2 * δ) * (√3 / 2 * δ) ≤ (m1 * u1 + m2 * u2) * (m1 * v1 + m2 * v2) :=
    mul_le_mul hcu hcv hκ (hκ.trans hcu)
  have ss := sq_nonneg ((-m2 * u1 + m1 * u2) + (-m2 * v1 + m1 * v2))
  have hκ2' : (√3 / 2 * δ) * (√3 / 2 * δ) = 3 / 4 * δ ^ 2 := by rw [← sq, hκ2]
  have e : (u1 - v1) ^ 2 + (u2 - v2) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) + (v1 ^ 2 + v2 ^ 2) - 2 * (u1 * v1 + u2 * v2) := by ring
  rw [e, hU, hV, eUV]
  nlinarith

open scoped Classical in
/-- Every site is at distance `δ` from at most `6 N₀` sites. -/
theorem deg_le {A : Finset ℂ} {K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hsmall : #((distSet A).filter fun d => d ≤ δ) ≤ K + 1) (p : ℂ) :
    deg A δ p ≤ 6 * N0 K := by
  unfold deg
  have hcover : (A.filter fun q => dist p q = δ) ⊆ (range 6).biUnion fun k =>
      A.filter fun q => dist p q = δ ∧
        √3 / 2 * δ ≤ d6re k * (q.re - p.re) + d6im k * (q.im - p.im) := by
    intro q hq
    obtain ⟨hqA, hqd⟩ := mem_filter.1 hq
    have hsq : (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2 = δ ^ 2 := by
      rw [← dist_sq_eq, dist_comm, hqd]
    have hunit : ((q.re - p.re) / δ) ^ 2 + ((q.im - p.im) / δ) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hsq]
      exact div_self (pow_pos hδ 2).ne'
    obtain ⟨k, hk, hck⟩ := d6_cover _ _ hunit
    refine mem_biUnion.2 ⟨k, mem_range.2 hk, mem_filter.2 ⟨hqA, hqd, ?_⟩⟩
    have := mul_le_mul_of_nonneg_right hck hδ.le
    have e : (d6re k * ((q.re - p.re) / δ) + d6im k * ((q.im - p.im) / δ)) * δ =
        d6re k * (q.re - p.re) + d6im k * (q.im - p.im) := by
      field_simp
    rw [e] at this
    exact this
  have hclass : ∀ k ∈ range 6, #(A.filter fun q => dist p q = δ ∧
      √3 / 2 * δ ≤ d6re k * (q.re - p.re) + d6im k * (q.im - p.im)) ≤ N0 K := by
    intro k _
    refine card_le_N0 (filter_subset _ _) ?_ hsmall
    intro x hx y hy
    obtain ⟨-, hxd, hxc⟩ := mem_filter.1 hx
    obtain ⟨-, hyd, hyc⟩ := mem_filter.1 hy
    have hxs : (x.re - p.re) ^ 2 + (x.im - p.im) ^ 2 = δ ^ 2 := by
      rw [← dist_sq_eq, dist_comm, hxd]
    have hys : (y.re - p.re) ^ 2 + (y.im - p.im) ^ 2 = δ ^ 2 := by
      rw [← dist_sq_eq, dist_comm, hyd]
    have hclose := close_of_sector (d6_unit k) hδ.le hxs hys hxc hyc
    have hd : dist x y ^ 2 ≤ δ ^ 2 := by
      rw [dist_sq_eq]
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero hδ.le hd
  calc #(A.filter fun q => dist p q = δ)
      ≤ #((range 6).biUnion fun k => A.filter fun q => dist p q = δ ∧
          √3 / 2 * δ ≤ d6re k * (q.re - p.re) + d6im k * (q.im - p.im)) := card_le_card hcover
    _ ≤ ∑ k ∈ range 6, #(A.filter fun q => dist p q = δ ∧
          √3 / 2 * δ ≤ d6re k * (q.re - p.re) + d6im k * (q.im - p.im)) := card_biUnion_le
    _ ≤ #(range 6) • N0 K := sum_le_card_nsmul _ _ _ hclass
    _ = 6 * N0 K := by simp

open scoped Classical in
/-- A chain of sites whose sub-chains of length `≤ δ` have diameter `≤ δ` has such
sub-chains of at most `N₀` points. -/
theorem subchain_card {A : Finset ℂ} {K m : ℕ} {x : ℕ → ℂ} {δ : ℝ} (hch : IsChain m x)
    (hxA : ∀ i < m, x i ∈ A) (hsmall : #((distSet A).filter fun d => d ≤ δ) ≤ K + 1)
    {i k : ℕ} (hik : i ≤ k) (hk : k < m) (hlen : chainLength x i k ≤ δ) :
    k - i + 1 ≤ N0 K := by
  have hinj : Set.InjOn x (↑(Finset.Icc i k) : Set ℕ) := by
    intro a ha b hb hab
    exact hch.injOn (Set.mem_Iio.2 (lt_of_le_of_lt (mem_Icc.1 (mem_coe.1 ha)).2 hk))
      (Set.mem_Iio.2 (lt_of_le_of_lt (mem_Icc.1 (mem_coe.1 hb)).2 hk)) hab
  have hcard : #((Finset.Icc i k).image x) = k - i + 1 := by
    rw [card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hsubA : (Finset.Icc i k).image x ⊆ A := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
    exact hxA a (lt_of_le_of_lt (mem_Icc.1 ha).2 hk)
  have hpair : ∀ a b : ℕ, i ≤ a → a ≤ b → b ≤ k → dist (x a) (x b) ≤ δ := by
    intro a b hia hab hbk
    exact (dist_le_chainLength x hab).trans ((chainLength_mono x hia hab hbk).trans hlen)
  have hdiam : ∀ p ∈ (Finset.Icc i k).image x, ∀ q ∈ (Finset.Icc i k).image x, dist p q ≤ δ := by
    intro p hp q hq
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hq
    obtain ⟨ha1, ha2⟩ := mem_Icc.1 ha
    obtain ⟨hb1, hb2⟩ := mem_Icc.1 hb
    rcases le_total a b with h | h
    · exact hpair a b ha1 h hb2
    · rw [dist_comm]
      exact hpair b a hb1 h ha2
  have := card_le_N0 hsubA hdiam hsmall
  omega

open scoped Classical in
/-- **Lemma 4.2, first part**, with the constant written out. -/
theorem surplus_rest (K j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      (1 / (6 * ((K : ℝ) + 1) ^ 2 + 6) - ε) * #A ≤ #(rest A j) := by
  have hα1 : 1 / (6 * ((K : ℝ) + 1) ^ 2 + 6) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg ((K : ℝ) + 1)]
  by_cases hj : j = 0
  · subst hj
    refine ⟨0, fun A _ _ => ?_⟩
    rw [rest_zero]
    have hn : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
    have h1 : (1 / (6 * ((K : ℝ) + 1) ^ 2 + 6) - ε) * #A ≤ 1 * #A :=
      mul_le_mul_of_nonneg_right (by linarith) hn
    linarith
  have hjpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  obtain ⟨n₁, hn₁⟩ := sparse_anchors K (c := ε / (24 * j)) (by positivity) (N0 K)
  refine ⟨max (max n₁ (2 * (K + 1) ^ 2 + 3)) ⌈8 * j / ε⌉₊, fun A hA hK => ?_⟩
  have hA1 : n₁ ≤ #A := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hA2 : 2 * (K + 1) ^ 2 + 3 ≤ #A := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  have hA3 : 8 * j / ε ≤ (#A : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hA)
  -- the smallest rich distance
  have hD : K + 1 ≤ #(distSet A) := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 := card_le_two_mul_card_distSet_sq A
    have h2 : #(distSet A) ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : 2 * (K + 1) ^ 2 + 3 = 2 * K ^ 2 + 4 * K + 5 := by ring
    omega
  obtain ⟨δ, hδD, hrich, hsmall⟩ := exists_small_rich hK hD
  have hδ : 0 < δ := pos_of_mem_distSet hδD
  -- the marked sites of `B_j` and a long chain among them
  set Mk := (outer A j).filter fun p => ∃ q ∈ A, dist p q = δ with hMk
  obtain ⟨m, x, hch, hxM, hMcard⟩ :=
    ChainSelect.exists_chain_subset_outer A j Mk (filter_subset _ _)
  have hxA : ∀ i < m, x i ∈ A := fun i hi => outer_subset A j (mem_filter.1 (hxM i hi)).1
  have hm : (m : ℝ) < ε / (24 * j) * #A := by
    by_contra hcon
    rw [not_lt] at hcon
    exact hn₁ A hA1 hK m x δ hδ hch hxA hcon (fun i hi => (mem_filter.1 (hxM i hi)).2)
      (fun i k hik hk hlen => subchain_card hch hxA hsmall hik hk hlen)
  -- count the pairs at distance `δ`
  have hd0 : δ ≠ 0 := hδ.ne'
  have hsplit : #(pairsAt A δ) ≤ #(pairsAt (rest A j) δ) +
      #((pairsAt A δ).filter fun e => e.1 ∈ Mk) + #((pairsAt A δ).filter fun e => e.2 ∈ Mk) := by
    have hsub : pairsAt A δ ⊆ pairsAt (rest A j) δ ∪
        ((pairsAt A δ).filter fun e => e.1 ∈ Mk) ∪ ((pairsAt A δ).filter fun e => e.2 ∈ Mk) := by
      intro e he
      obtain ⟨h1, h2, hne, hdist⟩ := mem_pairsAt.1 he
      by_cases hr1 : e.1 ∈ rest A j
      · by_cases hr2 : e.2 ∈ rest A j
        · exact mem_union_left _ (mem_union_left _ (mem_pairsAt.2 ⟨hr1, hr2, hne, hdist⟩))
        · refine mem_union_right _ (mem_filter.2 ⟨he,
            mem_filter.2 ⟨mem_outer.2 ⟨h2, hr2⟩, e.1, h1, ?_⟩⟩)
          rw [dist_comm]
          exact hdist
      · exact mem_union_left _ (mem_union_right _
          (mem_filter.2 ⟨he, mem_filter.2 ⟨mem_outer.2 ⟨h1, hr1⟩, e.2, h2, hdist⟩⟩))
    exact (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hswap : #((pairsAt A δ).filter fun e => e.2 ∈ Mk) ≤
      #((pairsAt A δ).filter fun e => e.1 ∈ Mk) := by
    refine card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
    intro e he
    have he' := mem_filter.1 (mem_coe.1 he)
    have he'' := mem_pairsAt.1 he'.1
    refine mem_coe.2 (mem_filter.2 ⟨mem_pairsAt.2 ⟨he''.2.1, he''.1, he''.2.2.1.symm, ?_⟩, he'.2⟩)
    rw [Prod.fst_swap, Prod.snd_swap, dist_comm]
    exact he''.2.2.2
  have hfirst : #((pairsAt A δ).filter fun e => e.1 ∈ Mk) ≤ #Mk * (6 * N0 K) := by
    rw [card_pairsAt_filter_fst hd0 fun v => v ∈ Mk]
    calc ∑ v ∈ A.filter (fun v => v ∈ Mk), deg A δ v
        ≤ #(A.filter fun v => v ∈ Mk) • (6 * N0 K) :=
          sum_le_card_nsmul _ _ _ fun v _ => deg_le hδ hsmall v
      _ ≤ #Mk * (6 * N0 K) := by
          rw [smul_eq_mul]
          refine Nat.mul_le_mul_right _ (card_le_card fun v hv => (mem_filter.1 hv).2)
  have hrest : #(pairsAt (rest A j) δ) ≤ #(rest A j) * (6 * N0 K) := by
    rw [card_pairsAt_eq_sum hd0, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v _ =>
      (deg_mono (rest_subset A j) δ v).trans (deg_le hδ hsmall v)
  have hrich' : 2 * #A < #(pairsAt A δ) := hrich
  -- arithmetic
  have hnat : 2 * #A < #(rest A j) * (6 * N0 K) + 2 * ((6 * j * m + 2 * j) * (6 * N0 K)) := by
    have h5 : #Mk * (6 * N0 K) ≤ (6 * j * m + 2 * j) * (6 * N0 K) :=
      Nat.mul_le_mul_right _ hMcard
    omega
  have hreal : 2 * (#A : ℝ) < (#(rest A j) : ℝ) * (6 * (N0 K : ℝ)) +
      2 * ((6 * (j : ℝ) * m + 2 * j) * (6 * (N0 K : ℝ))) := by
    exact_mod_cast hnat
  have hN : (N0 K : ℝ) = 2 * ((K : ℝ) + 1) ^ 2 + 2 := by
    unfold N0
    push_cast
    ring
  have hNpos : (0 : ℝ) < N0 K := by rw [hN]; positivity
  have hnpos : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  -- `6 j m + 2 j ≤ ε n / 2`
  have h6 : 6 * (j : ℝ) * m ≤ ε / 4 * #A := by
    have := mul_le_mul_of_nonneg_left hm.le (by positivity : (0 : ℝ) ≤ 6 * j)
    have e : 6 * (j : ℝ) * (ε / (24 * j) * #A) = ε / 4 * #A := by
      field_simp
      ring
    linarith
  have h7 : 2 * (j : ℝ) ≤ ε / 4 * #A := by
    rw [div_le_iff₀ hε] at hA3
    linarith
  have h8 : (6 * (j : ℝ) * m + 2 * j) * (6 * (N0 K : ℝ)) ≤ ε / 2 * #A * (6 * (N0 K : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h9 : (#A : ℝ) ≤ 3 * (N0 K : ℝ) * #(rest A j) + 3 * (N0 K : ℝ) * ε * #A := by linarith
  have hα : 1 / (6 * ((K : ℝ) + 1) ^ 2 + 6) * (3 * (N0 K : ℝ)) = 1 := by
    rw [hN]
    field_simp
    ring
  have hαpos : (0 : ℝ) < 1 / (6 * ((K : ℝ) + 1) ^ 2 + 6) := by positivity
  have h10 : 0 ≤ 1 / (6 * ((K : ℝ) + 1) ^ 2 + 6) *
      (3 * (N0 K : ℝ) * #(rest A j) + 3 * (N0 K : ℝ) * ε * #A - #A) :=
    mul_nonneg hαpos.le (by linarith)
  have h11 : 1 / (6 * ((K : ℝ) + 1) ^ 2 + 6) * (3 * (N0 K : ℝ)) * ((#(rest A j) : ℝ) + ε * #A) =
      (#(rest A j) : ℝ) + ε * #A := by rw [hα, one_mul]
  linarith

end RareDistances.SurplusAux
