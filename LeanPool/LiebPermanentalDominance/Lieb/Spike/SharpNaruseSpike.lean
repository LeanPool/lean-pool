/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.SpikeBound
public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.DerangementAndSpike
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Sharp Naruse spike bound

For `n ≥ 10^10`, a diagram `ν` with `0.999 n ≤ |ν| = N ≤ n`, `ν₁ ≤ C_* √n` (`C_* = 4.076`) and
`ν'₁ ≤ √n`, and `1 ≤ r ≤ ν₁`, this file proves `f^{ν/(r)} / f^ν ≤ 4.91^r / r!`, and from it the
rank-`k` spike bound `Re I_p(1 + Q) ≤ exp(4.91 tr Q)` for bounded-box `p ⊢ n` and PSD `Q` with
`rank(Q) p₁ ≤ n / 1000`.

## Main results

* `Lieb.sum_stripCoeff_eq_skewSYTCount_row`: `∑_α c^ν_{α,(r)} f^α / f^ν = f^{ν/(r)} / f^ν`.
* `Lieb.skewSYTCount_row_div_le_0423`: the single-row bound `f^{ν/(r)} / f^ν ≤ 4.91^r / r!`.
* `Lieb.normImmanant_one_add_spike_le_0423`: `Re I_p(1 + Q) ≤ exp(4.91 tr Q)`.

## Method

1. *Naruse* (`Lieb.sum_excitedDiagrams_mul_sytCount`): `f^{ν/(r)} / f^ν` is
   `(N^{\underline r})⁻¹ ∑_E ∏_{u ∈ E} h_ν(u)` over the excited diagrams `E` of the row `(r)`,
   which are `{(d_j, j + d_j) : j < r}` with `d` weakly increasing (`Lieb.exists_row_excitation`).
2. *Separation* (`Lieb.hookLength_le_sep`): the area bounds `(i + 1) ν_i ≤ n` and
   `(j + 1) ν'_j ≤ n` give `h_ν(i, j + i) ≤ g_j y_i`, with `g_j = S₀ - B(j + 1)` and
   `y_i = (ν_i + √n - 2 i) / S₀`, `S₀ = (C_* + 1) √n`. Since an excited diagram is determined by
   its row multiplicities (`Lieb.eq_of_card_filter_fst_eq`), for every `0 < c < 1`
   `∑_E ∏ h ≤ (∏_j g_j) c^{-r} ∏_{i < δ(ν)} (1 - c y_i)⁻¹` (`Lieb.sum_excited_row_le`).
3. *Regime 1* (`r ≤ √n / 10`, `Lieb.regime1_bound`): `c = r / (r + p₁(y))` with
   `p₁(y) ≤ (n + (√n + 1)²/4) / S₀`, from `∑_i ν_i ≤ n`.
4. *Regime 2* (`√n / 10 < r ≤ C_* √n`): `r! ∏ g_j = n^r ∏_{t ≤ r} ψ(t/√n)` with the concave
   `ψ(u) = C_* u + min(u, 1) - u²`. Tangent lines of `log ψ` at cell midpoints and chords of
   `-log(1 - c A(v)/(C_* + 1))` bound both logarithmic sums by `√n` times a rational
   Riemann-type sum plus an `O(1)` error (`Lieb.sum_cells_le`, with an Abel summation for the
   floor effects). Five rational certificates `Lieb.cert_1`–`Lieb.cert_5`, one per range of
   `r / √n` and checked by the kernel, close the bound (`Lieb.regime2_of_cert`).
5. *Spike bound*: the backward induction of `Lieb.spikeSum_re_le` with the new one-step bound
   (`Lieb.spikeSum_re_le_0423`).
-/

public section

namespace Lieb

open Finset Equiv

/-! ### Strip coefficients as skew dimensions -/

section StripSkew

/-- The total strip coefficient `∑_α c^ν_{α,(N-m)} f^α / f^ν` is the skew ratio
`f^{ν/(N-m)} / f^ν`. -/
theorem sum_stripCoeff_eq_skewSYTCount {N m : ℕ} (hm : m ≤ N) (ν : Nat.Partition N) :
    ∑ α : Nat.Partition m, stripCoeff ν α =
      (skewSYTCount (YoungDiagram.ofPartition ν)
          (YoungDiagram.ofPartition (Nat.Partition.indiscrete (N - m))) : ℂ) /
        (sytCount (YoungDiagram.ofPartition ν) : ℂ) := by
  rw [sum_stripCoeff hm, ← res_k_mult_eq_skewSYTCount (Nat.sub_le N m) ν
    (Nat.Partition.indiscrete (N - m))]
  simp_rw [spechtChar_indiscrete, mul_one, spechtChar_one_eq_sytCount]
  rw [← Finset.sum_div, mul_div_assoc]

/-- **Single-row strip-coefficient sum**: for `r ≤ N`, the total strip coefficient for strips
of length
`r` is `f^{ν/(r)} / f^ν`. -/
theorem sum_stripCoeff_eq_skewSYTCount_row {N r : ℕ} (hr : r ≤ N) (ν : Nat.Partition N) :
    ∑ α : Nat.Partition (N - r), stripCoeff ν α =
      (skewSYTCount (YoungDiagram.ofPartition ν)
          (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)) : ℂ) /
        (sytCount (YoungDiagram.ofPartition ν) : ℂ) := by
  have h := sum_stripCoeff_eq_skewSYTCount (Nat.sub_le N r) ν
  rwa [Nat.sub_sub_self hr] at h

end StripSkew

/-! ### Area bounds for Young diagrams -/

section Area

theorem succ_mul_rowLen_le_card (ν : YoungDiagram) (i : ℕ) : (i + 1) * ν.rowLen i ≤ ν.card := by
  have hsub : range (i + 1) ×ˢ range (ν.rowLen i) ⊆ ν.cells := by
    rintro ⟨a, b⟩ h
    rw [mem_product, mem_range, mem_range] at h
    rw [YoungDiagram.mem_cells]
    exact ν.up_left_mem (Nat.lt_succ_iff.1 h.1) le_rfl (YoungDiagram.mem_iff_lt_rowLen.2 h.2)
  have := card_le_card hsub
  rwa [card_product, card_range, card_range] at this

theorem succ_mul_colLen_le_card (ν : YoungDiagram) (j : ℕ) : (j + 1) * ν.colLen j ≤ ν.card := by
  have hsub : range (ν.colLen j) ×ˢ range (j + 1) ⊆ ν.cells := by
    rintro ⟨a, b⟩ h
    rw [mem_product, mem_range, mem_range] at h
    rw [YoungDiagram.mem_cells]
    exact ν.up_left_mem le_rfl (Nat.lt_succ_iff.1 h.2) (YoungDiagram.mem_iff_lt_colLen.2 h.1)
  have := card_le_card hsub
  rwa [card_product, card_range, card_range, mul_comm] at this

theorem sum_rowLen_le_card (ν : YoungDiagram) (k : ℕ) :
    ∑ i ∈ range k, ν.rowLen i ≤ ν.card := by
  have h := sum_card_fiberwise_eq_card_filter ν.cells (range k) Prod.fst
  have e : ∀ i ∈ range k, #{c ∈ ν.cells | c.1 = i} = ν.rowLen i := fun i _ => by
    rw [YoungDiagram.rowLen_eq_card]
    rfl
  rw [sum_congr rfl e] at h
  rw [h]
  exact card_le_card (filter_subset _ _)

end Area

/-! ### The one-row diagram and its excited diagrams -/

section RowExcited

/-- The cells of the one-row diagram `(r)`. -/
theorem mem_ofPartition_indiscrete {r : ℕ} {c : ℕ × ℕ} :
    c ∈ YoungDiagram.ofPartition (Nat.Partition.indiscrete r) ↔ c.1 = 0 ∧ c.2 < r := by
  have h1 := colLen_indiscrete_le r
  have h2 := le_rowLen_indiscrete r
  have h3 := succ_mul_rowLen_le_card (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)) 0
  set μ := YoungDiagram.ofPartition (Nat.Partition.indiscrete r)
  rw [YoungDiagram.card_ofPartition, zero_add, one_mul] at h3
  have hrow : μ.rowLen 0 = r := le_antisymm h3 h2
  obtain ⟨i, j⟩ := c
  constructor
  · intro h
    have hi : (i, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le _) h
    rw [YoungDiagram.mem_iff_lt_colLen] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [YoungDiagram.mem_iff_lt_rowLen, hrow] at h
    exact ⟨rfl, h⟩
  · rintro ⟨hi, hj⟩
    simp only at hi hj
    subst hi
    rw [YoungDiagram.mem_iff_lt_rowLen, hrow]
    exact hj

theorem card_ofPartition_indiscrete (r : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)).card = r :=
  YoungDiagram.card_ofPartition _

/-- Every excited diagram of the row `(r)` inside `ν` is `{(d_j, j + d_j) : j < r}` for a weakly
increasing `d`. -/
theorem exists_row_excitation {ν : YoungDiagram} {r : ℕ} {E : Finset (ℕ × ℕ)}
    (hE : E ∈ excitedDiagrams ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r))) :
    ∃ d : ℕ → ℕ, (∀ j j', j ≤ j' → j' < r → d j ≤ d j') ∧
      E = (range r).image (fun j => (d j, j + d j)) ∧ ∀ j < r, (d j, j + d j) ∈ ν := by
  obtain ⟨D, hD, hDE, hsub⟩ := mem_excitedDiagrams_iff.1 hE
  refine ⟨fun j => D (0, j), ?_, ?_, ?_⟩
  · intro j j' hjj' hj'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjj'
    exact hD.row' 0 j k (mem_ofPartition_indiscrete.2 ⟨rfl, hj'⟩)
  · rw [← hDE]
    ext u
    simp only [mem_image, mem_range, YoungDiagram.mem_cells, mem_ofPartition_indiscrete,
      shiftDiag]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      simp only at ha hb
      subst ha
      exact ⟨b, hb, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(0, j), ⟨rfl, hj⟩, by simp⟩
  · intro j hj
    have hmem : shiftDiag D (0, j) ∈ E := by
      rw [← hDE]
      exact mem_image_of_mem _ ((YoungDiagram.mem_cells _).2
        (mem_ofPartition_indiscrete.2 ⟨rfl, hj⟩))
    have := hsub hmem
    rw [YoungDiagram.mem_cells] at this
    simpa [shiftDiag, Nat.add_comm] using this

/-- A downward closed subset of `range r` is an initial segment. -/
theorem lt_card_filter_iff {r : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ j j', j ≤ j' → j' < r → P j' → P j) {j : ℕ} (hj : j < r) :
    P j ↔ j < #((range r).filter P) := by
  constructor
  · intro h
    have hsub : range (j + 1) ⊆ (range r).filter P := by
      intro k hk
      rw [mem_range] at hk
      rw [mem_filter, mem_range]
      exact ⟨by omega, hP k j (by omega) hj h⟩
    have := card_le_card hsub
    rw [card_range] at this
    omega
  · intro h
    by_contra hn
    have hsub : (range r).filter P ⊆ range j := by
      intro k hk
      rw [mem_filter, mem_range] at hk
      rw [mem_range]
      by_contra hk'
      exact hn (hP j k (by omega) hk.1 hk.2)
    have := card_le_card hsub
    rw [card_range] at this
    omega

theorem card_filter_fst_lt {r : ℕ} {E : Finset (ℕ × ℕ)} {d : ℕ → ℕ}
    (hE : E = (range r).image (fun j => (d j, j + d j))) (i : ℕ) :
    #(E.filter fun u => u.1 < i) = #((range r).filter fun j => d j < i) := by
  rw [hE, filter_image]
  refine card_image_of_injOn fun a _ b _ hab => ?_
  simp only [Prod.mk.injEq] at hab
  omega

/-- The row-multiplicities determine an excited diagram of a row. -/
theorem eq_of_card_filter_fst_eq {ν : YoungDiagram} {r : ℕ} {E E' : Finset (ℕ × ℕ)}
    (hE : E ∈ excitedDiagrams ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)))
    (hE' : E' ∈ excitedDiagrams ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)))
    (h : ∀ i, #(E.filter fun u => u.1 = i) = #(E'.filter fun u => u.1 = i)) : E = E' := by
  obtain ⟨d, hd, rfl, -⟩ := exists_row_excitation hE
  obtain ⟨d', hd', hE'eq, -⟩ := exists_row_excitation hE'
  have hlt : ∀ i, #(((range r).image (fun j => (d j, j + d j))).filter fun u => u.1 < i) =
      #(E'.filter fun u => u.1 < i) := by
    intro i
    have h1 := sum_card_fiberwise_eq_card_filter ((range r).image (fun j => (d j, j + d j)))
      (range i) Prod.fst
    have h2 := sum_card_fiberwise_eq_card_filter E' (range i) Prod.fst
    simp only [mem_range] at h1 h2
    rw [← h1, ← h2]
    exact sum_congr rfl fun k _ => h k
  have hdd : ∀ j < r, d j = d' j := by
    intro j hj
    have key : ∀ i, d j < i ↔ d' j < i := by
      intro i
      rw [lt_card_filter_iff (P := fun j => d j < i) (fun a b hab hb hP =>
        (hd a b hab hb).trans_lt hP) hj,
        lt_card_filter_iff (P := fun j => d' j < i)
          (fun a b hab hb hP => (hd' a b hab hb).trans_lt hP) hj,
        ← card_filter_fst_lt rfl, ← card_filter_fst_lt hE'eq, hlt i]
    have a := (key (d j + 1)).1 (Nat.lt_succ_self _)
    have b := (key (d' j + 1)).2 (Nat.lt_succ_self _)
    omega
  rw [hE'eq]
  refine image_congr fun j hj => ?_
  rw [hdd j (mem_range.1 hj)]

end RowExcited

/-! ### The separated bound on the Naruse sum of a row -/

section Master

/-- **Separated Naruse bound for a row.** If every hook `h_ν(i, j + i)` along an excited diagram of
`(r)` is at most `g_j y_i` with `g, y ≥ 0`, then for every `c > 0` with `c y_i < 1`,
`∑_E ∏_{u ∈ E} h_ν(u) ≤ (∏_{j < r} g_j) c^{-r} ∏_{i < δ(ν)} (1 - c y_i)⁻¹`. -/
theorem sum_excited_row_le {ν : YoungDiagram} {r : ℕ} (g y : ℕ → ℝ) (hg : ∀ j < r, 0 ≤ g j)
    (hy : ∀ i < durfeeRank ν, 0 ≤ y i)
    (hH : ∀ i j, j < r → (i, j + i) ∈ ν → (hookLength ν (i, j + i) : ℝ) ≤ g j * y i)
    {c : ℝ} (hc : 0 < c) (hcy : ∀ i < durfeeRank ν, c * y i < 1) :
    ∑ E ∈ excitedDiagrams ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)),
        ∏ u ∈ E, (hookLength ν u : ℝ) ≤
      (∏ j ∈ range r, g j) *
        (c⁻¹ ^ r * ∏ i ∈ range (durfeeRank ν), (1 - c * y i)⁻¹) := by
  classical
  set δ := durfeeRank ν with hδ
  set X := excitedDiagrams ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)) with hX
  set G := ∏ j ∈ range r, g j with hG
  have hG0 : 0 ≤ G := prod_nonneg fun j hj => hg j (mem_range.1 hj)
  have hfst : ∀ E ∈ X, ∀ u ∈ E, u.1 < δ := by
    intro E hE u hu
    obtain ⟨d, -, hEq, hmem⟩ := exists_row_excitation hE
    rw [hEq, mem_image] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    exact lt_durfeeRank_of_mem (ν.up_left_mem le_rfl (by omega) (hmem j (mem_range.1 hj)))
  have hcard : ∀ E ∈ X, #E = r := fun E hE => by
    rw [card_of_mem_excitedDiagrams hE, card_ofPartition_indiscrete]
  let v : Finset (ℕ × ℕ) → Fin δ → ℕ := fun E i => #(E.filter fun u => u.1 = (i : ℕ))
  have hsumv : ∀ E ∈ X, ∑ i : Fin δ, v E i = r := by
    intro E hE
    rw [Fin.sum_univ_eq_sum_range (fun i => #(E.filter fun u => u.1 = i)),
      sum_card_fiberwise_eq_card_filter, filter_true_of_mem fun u hu => mem_range.2
        (hfst E hE u hu),
      hcard E hE]
  have hvle : ∀ E ∈ X, ∀ i, v E i ≤ r := fun E hE i =>
    (card_le_card (filter_subset _ _)).trans (hcard E hE).le
  -- step 1: the bound for one excited diagram
  have hstep : ∀ E ∈ X, ∏ u ∈ E, (hookLength ν u : ℝ) ≤
      G * (c⁻¹ ^ r * ∏ i : Fin δ, (c * y i) ^ v E i) := by
    intro E hE
    obtain ⟨d, -, hEq, hmem⟩ := exists_row_excitation hE
    have hinj : Set.InjOn (fun j => (d j, j + d j)) (range r : Set ℕ) := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      omega
    have h1 : ∏ u ∈ E, (hookLength ν u : ℝ) ≤ ∏ u ∈ E, (g (u.2 - u.1) * y u.1) := by
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun u hu => ?_
      rw [hEq, mem_image] at hu
      obtain ⟨j, hj, rfl⟩ := hu
      simp only [Nat.add_sub_cancel]
      exact hH (d j) j (mem_range.1 hj) (hmem j (mem_range.1 hj))
    have h2 : ∏ u ∈ E, g (u.2 - u.1) = G := by
      rw [hEq, prod_image hinj]
      exact prod_congr rfl fun j _ => by simp
    have h3 : ∏ u ∈ E, y u.1 = ∏ i : Fin δ, y i ^ v E i := by
      rw [← prod_fiberwise_of_maps_to' (t := range δ) (g := Prod.fst)
        (fun u hu => mem_range.2 (hfst E hE u hu)) y]
      rw [← Fin.prod_univ_eq_prod_range (fun i => ∏ u ∈ E with u.1 = i, y i)]
      exact prod_congr rfl fun i _ => prod_const _
    have h4 : ∏ i : Fin δ, (c * y i) ^ v E i = c ^ r * ∏ i : Fin δ, y i ^ v E i := by
      simp_rw [mul_pow]
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, hsumv E hE]
    calc ∏ u ∈ E, (hookLength ν u : ℝ) ≤ ∏ u ∈ E, (g (u.2 - u.1) * y u.1) := h1
      _ = G * ∏ i : Fin δ, y i ^ v E i := by rw [prod_mul_distrib, h2, h3]
      _ = G * (c⁻¹ ^ r * ∏ i : Fin δ, (c * y i) ^ v E i) := by
          rw [h4, ← mul_assoc (c⁻¹ ^ r), ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  -- step 2: injectivity of the multiplicity vector
  have hvinj : Set.InjOn v (X : Set (Finset (ℕ × ℕ))) := by
    intro E hE E' hE' h
    refine eq_of_card_filter_fst_eq hE hE' fun i => ?_
    by_cases hi : i < δ
    · exact congrFun h ⟨i, hi⟩
    · have h0 : ∀ F ∈ X, #(F.filter fun u => u.1 = i) = 0 := fun F hF => by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro u hu hui
        exact hi (hui ▸ hfst F hF u hu)
      rw [h0 E hE, h0 E' hE']
  have hcy0 : ∀ i : Fin δ, 0 ≤ c * y i := fun i => mul_nonneg hc.le (hy i i.isLt)
  calc ∑ E ∈ X, ∏ u ∈ E, (hookLength ν u : ℝ)
      ≤ ∑ E ∈ X, G * (c⁻¹ ^ r * ∏ i : Fin δ, (c * y i) ^ v E i) := sum_le_sum hstep
    _ = G * c⁻¹ ^ r * ∑ w ∈ X.image v, ∏ i : Fin δ, (c * y i) ^ w i := by
        rw [sum_image hvinj, mul_sum]
        exact sum_congr rfl fun E _ => by ring
    _ ≤ G * c⁻¹ ^ r * ∑ w ∈ Fintype.piFinset (fun _ : Fin δ => range (r + 1)),
          ∏ i : Fin δ, (c * y i) ^ w i := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
          fun w _ _ => prod_nonneg fun i _ => pow_nonneg (hcy0 i) _) (by positivity)
        intro w hw
        obtain ⟨E, hE, rfl⟩ := mem_image.1 hw
        simp only [Fintype.mem_piFinset, mem_range]
        exact fun i => Nat.lt_succ_of_le (hvle E hE i)
    _ = G * c⁻¹ ^ r * ∏ i : Fin δ, ∑ k ∈ range (r + 1), (c * y i) ^ k := by
        rw [prod_univ_sum]
    _ ≤ G * c⁻¹ ^ r * ∏ i : Fin δ, (1 - c * y i)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => sum_nonneg fun k _ =>
          pow_nonneg (hcy0 i) _) fun i _ => ?_) (by positivity)
        have h1 : 0 < 1 - c * y i := sub_pos.2 (hcy i i.isLt)
        rw [← one_div, le_div_iff₀ h1, geom_sum_mul_neg]
        linarith [pow_nonneg (hcy0 i) (r + 1)]
    _ = G * (c⁻¹ ^ r * ∏ i ∈ range δ, (1 - c * y i)⁻¹) := by
        rw [Fin.prod_univ_eq_prod_range (fun i => (1 - c * y i)⁻¹), mul_assoc]

end Master

/-! ### The separated hook bound for a bounded-box diagram -/

section Separation

/-- The content weight `g_j = S₀ - B(j + 1) = C_* s + min(s, n / (j + 1)) - (j + 1)`. -/
noncomputable def gSep (n : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  1019 / 250 * s + min s ((n : ℝ) / ((j : ℝ) + 1)) - ((j : ℝ) + 1)

/-- The row weight `y_i = (ν_i + s - 2 i) / ((C_* + 1) s)`. -/
noncomputable def ySep (ν : YoungDiagram) (s : ℝ) (i : ℕ) : ℝ :=
  ((ν.rowLen i : ℝ) + s - 2 * i) / (1269 / 250 * s)

/-- The scaled row profile `A(v) = min(C_*, 1/v) + 1 - 2v`. -/
noncomputable def ascR (v : ℝ) : ℝ :=
  if v * (1019 / 250) ≤ 1 then 1269 / 250 - 2 * v else 1 / v + 1 - 2 * v

theorem hookLength_le_sep {ν : YoungDiagram} {n : ℕ} {s : ℝ} (hs : 0 < s) (hcard : ν.card ≤ n)
    (hrow : (ν.rowLen 0 : ℝ) ≤ 1019 / 250 * s) (hcol : (ν.colLen 0 : ℝ) ≤ s) (i j : ℕ)
    (h : (i, j + i) ∈ ν) :
    (hookLength ν (i, j + i) : ℝ) ≤ gSep n s j * ySep ν s i := by
  have ha := YoungDiagram.mem_iff_lt_rowLen.1 h
  have hb := YoungDiagram.mem_iff_lt_colLen.1 h
  have hN : hookLength ν (i, j + i) + j + 2 * i + 1 = ν.rowLen i + ν.colLen (j + i) := by
    unfold hookLength
    simp only
    omega
  have e : (hookLength ν (i, j + i) : ℝ) + j + 2 * i + 1 = ν.rowLen i + ν.colLen (j + i) := by
    exact_mod_cast hN
  have hb1 : (ν.colLen (j + i) : ℝ) ≤ s :=
    (Nat.cast_le.2 (ν.colLen_anti 0 _ (Nat.zero_le _))).trans hcol
  have hb2 : (ν.colLen (j + i) : ℝ) ≤ (n : ℝ) / ((j : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := succ_mul_colLen_le_card ν (j + i)
    have h2 : (j + 1) * ν.colLen (j + i) ≤ n :=
      (Nat.mul_le_mul_right _ (by omega)).trans (h1.trans hcard)
    have h3 : ((j + 1) * ν.colLen (j + i) : ℕ) ≤ (n : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hm : (ν.colLen (j + i) : ℝ) ≤ min s ((n : ℝ) / ((j : ℝ) + 1)) := le_min hb1 hb2
  have ha1 : (ν.rowLen i : ℝ) ≤ 1019 / 250 * s :=
    (Nat.cast_le.2 (ν.rowLen_anti 0 i (Nat.zero_le _))).trans hrow
  have hms : min s ((n : ℝ) / ((j : ℝ) + 1)) ≤ s := min_le_left _ _
  unfold gSep ySep
  set m := min s ((n : ℝ) / ((j : ℝ) + 1))
  set A := (ν.rowLen i : ℝ) + s - 2 * i
  set B := (j : ℝ) + 1 + s - m
  have hS : 0 < 1269 / 250 * s := by positivity
  have hHAB : (hookLength ν (i, j + i) : ℝ) ≤ A - B := by
    simp only [A, B]
    linarith
  have hB : 0 ≤ B := by
    simp only [B]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hSA : A ≤ 1269 / 250 * s := by
    simp only [A]
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hg : 1019 / 250 * s + m - ((j : ℝ) + 1) = 1269 / 250 * s - B := by
    simp only [B]
    ring
  rw [hg, mul_div_assoc', le_div_iff₀ hS]
  nlinarith [mul_nonneg hB (sub_nonneg.2 hSA), mul_le_mul_of_nonneg_right hHAB hS.le]

theorem gSep_nonneg {n : ℕ} {s : ℝ} (hs : 0 ≤ s) {j : ℕ} (hj : (j : ℝ) + 1 ≤ 1019 / 250 * s) :
    0 ≤ gSep n s j := by
  unfold gSep
  have : 0 ≤ min s ((n : ℝ) / ((j : ℝ) + 1)) := le_min hs (by positivity)
  linarith

theorem gSep_le {n : ℕ} {s : ℝ} (j : ℕ) : gSep n s j ≤ 1269 / 250 * s := by
  unfold gSep
  have : min s ((n : ℝ) / ((j : ℝ) + 1)) ≤ s := min_le_left _ _
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

theorem ySep_nonneg {ν : YoungDiagram} {s : ℝ} (hs : 0 < s) (hδ : (durfeeRank ν : ℝ) ≤ s)
    {i : ℕ} (hi : i < durfeeRank ν) : 0 ≤ ySep ν s i := by
  unfold ySep
  have h1 : i < ν.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 (mem_of_lt_durfeeRank hi)
  have h2 : (i : ℝ) + 1 ≤ ν.rowLen i := by exact_mod_cast h1
  have h3 : (i : ℝ) + 1 ≤ durfeeRank ν := by exact_mod_cast hi
  refine div_nonneg ?_ (by positivity)
  linarith

theorem ySep_le_one {ν : YoungDiagram} {s : ℝ} (hs : 0 < s)
    (hrow : (ν.rowLen 0 : ℝ) ≤ 1019 / 250 * s) (i : ℕ) : ySep ν s i ≤ 1 := by
  unfold ySep
  rw [div_le_one (by positivity)]
  have ha1 : (ν.rowLen i : ℝ) ≤ 1019 / 250 * s :=
    (Nat.cast_le.2 (ν.rowLen_anti 0 i (Nat.zero_le _))).trans hrow
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith

theorem ySep_le_ascR {ν : YoungDiagram} {n : ℕ} {s : ℝ} (hs : 0 < s) (hn : (n : ℝ) = s ^ 2)
    (hcard : ν.card ≤ n) (hrow : (ν.rowLen 0 : ℝ) ≤ 1019 / 250 * s) {i : ℕ} (hi : 1 ≤ i) :
    ySep ν s i ≤ ascR ((i : ℝ) / s) / (1269 / 250) := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have ha1 : (ν.rowLen i : ℝ) ≤ 1019 / 250 * s :=
    (Nat.cast_le.2 (ν.rowLen_anti 0 i (Nat.zero_le _))).trans hrow
  have ha2 : (ν.rowLen i : ℝ) * i ≤ s ^ 2 := by
    have h1 := succ_mul_rowLen_le_card ν i
    have h2 : ((i + 1) * ν.rowLen i : ℕ) ≤ (n : ℝ) := by exact_mod_cast h1.trans hcard
    push_cast at h2
    nlinarith [Nat.cast_nonneg (α := ℝ) (ν.rowLen i)]
  have key : ((ν.rowLen i : ℝ) + s - 2 * i) / s ≤ ascR ((i : ℝ) / s) := by
    rw [div_le_iff₀ hs]
    unfold ascR
    split_ifs with h
    · field_simp
      linarith
    · have e : (1 / ((i : ℝ) / s) + 1 - 2 * ((i : ℝ) / s)) * s = s ^ 2 / i + s - 2 * i := by
        field_simp
      rw [e]
      have : (ν.rowLen i : ℝ) ≤ s ^ 2 / i := by
        rw [le_div_iff₀ (by linarith)]
        exact ha2
      linarith
  unfold ySep
  rw [show (1269 / 250 * s) = s * (1269 / 250) by ring, ← div_div]
  exact div_le_div_of_nonneg_right key (by norm_num)

theorem durfeeRank_le_of_sq {ν : YoungDiagram} {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hn : (n : ℝ) = s ^ 2) (hcard : ν.card ≤ n) : (durfeeRank ν : ℝ) ≤ s := by
  have h1 := durfeeRank_sq_le ν
  have h2 : ((durfeeRank ν ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1.trans hcard
  push_cast at h2
  nlinarith [Nat.cast_nonneg (α := ℝ) (durfeeRank ν)]

/-- **Key reduction**: for `0 < c < 1`,
`f^{ν/(r)} / f^ν ≤ (N^{\underline r})⁻¹ (∏_{j<r} g_j) c^{-r} ∏_{i<δ(ν)} (1 - c y_i)⁻¹`. -/
theorem skew_div_le_sep {ν : YoungDiagram} {n r : ℕ} {s : ℝ} (hs : 0 < s)
    (hn : (n : ℝ) = s ^ 2) (hcard : ν.card ≤ n) (hrow : (ν.rowLen 0 : ℝ) ≤ 1019 / 250 * s)
    (hcol : (ν.colLen 0 : ℝ) ≤ s) (hr : r ≤ ν.rowLen 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (skewSYTCount ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)) : ℝ) /
        (sytCount ν : ℝ) ≤
      ((ν.card.descFactorial r : ℕ) : ℝ)⁻¹ * ((∏ j ∈ range r, gSep n s j) *
        (c⁻¹ ^ r * ∏ i ∈ range (durfeeRank ν), (1 - c * ySep ν s i)⁻¹)) := by
  have hμ : YoungDiagram.ofPartition (Nat.Partition.indiscrete r) ≤ ν := by
    intro u hu
    rw [mem_ofPartition_indiscrete] at hu
    obtain ⟨a, b⟩ := u
    simp only at hu
    obtain ⟨rfl, hb⟩ := hu
    exact YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
  have hkey := sum_excitedDiagrams_mul_sytCount ν
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete r))
  rw [card_ofPartition_indiscrete] at hkey
  have hf : (sytCount ν : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (sytCount_pos ν).ne'
  have hD : ((ν.card.descFactorial r : ℕ) : ℝ) ≠ 0 := by
    refine Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 ?_).ne'
    have := succ_mul_rowLen_le_card ν 0
    omega
  have heq : (skewSYTCount ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)) : ℝ) /
      (sytCount ν : ℝ) = ((ν.card.descFactorial r : ℕ) : ℝ)⁻¹ *
        ∑ E ∈ excitedDiagrams ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)),
          ∏ u ∈ E, (hookLength ν u : ℝ) := by
    field_simp
    linarith [hkey]
  rw [heq]
  have hδ := durfeeRank_le_of_sq hs.le hn hcard
  refine mul_le_mul_of_nonneg_left (sum_excited_row_le _ _ (fun j hj => gSep_nonneg hs.le ?_)
    (fun i hi => ySep_nonneg hs hδ hi)
    (fun i j _ h => hookLength_le_sep hs hcard hrow hcol i j h) hc0 fun i _ => ?_)
    (inv_nonneg.2 (Nat.cast_nonneg _))
  · have : (j + 1 : ℕ) ≤ ν.rowLen 0 := by omega
    have : ((j + 1 : ℕ) : ℝ) ≤ ν.rowLen 0 := by exact_mod_cast this
    push_cast at this
    linarith
  · calc c * ySep ν s i ≤ c * 1 := mul_le_mul_of_nonneg_left (ySep_le_one hs hrow i) hc0.le
      _ < 1 := by linarith

theorem descFactorial_ge {N n r : ℕ} {s : ℝ} (hs : 10 ^ 5 ≤ s) (hn : (n : ℝ) = s ^ 2)
    (hN : (999 : ℝ) / 1000 * n ≤ N) (hr : (r : ℝ) ≤ 1019 / 250 * s) :
    (9989 / 10000 * (n : ℝ)) ^ r ≤ (N.descFactorial r : ℝ) := by
  have h1 := Nat.pow_sub_le_descFactorial N r
  have hrN : r ≤ N + 1 := by
    have : (r : ℝ) ≤ N + 1 := by nlinarith
    exact_mod_cast this
  have h2 : (((N + 1 - r) ^ r : ℕ) : ℝ) ≤ (N.descFactorial r : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_pow, Nat.cast_sub hrN] at h2
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ r) h2
  push_cast
  nlinarith

end Separation

/-! ### Regime 1: short strips -/

section Regime1

theorem inv_one_sub_le_exp {z c : ℝ} (hz : 0 ≤ z) (hzc : z ≤ c) (hc : c < 1) :
    (1 - z)⁻¹ ≤ Real.exp (z / (1 - c)) := by
  have h1 : 0 < 1 - c := by linarith
  have h2 : 0 < 1 - z := by linarith
  have h3 : z / (1 - z) ≤ z / (1 - c) := div_le_div_of_nonneg_left hz h1 (by linarith)
  have h4 : (1 - z)⁻¹ = 1 + z / (1 - z) := by field_simp; ring
  rw [h4]
  linarith [Real.add_one_le_exp (z / (1 - c))]

/-- **Regime 1** (`r ≤ √n / 10`): with `c = r / (r + p₁(y))`, the separated bound is at most
`4.91^r / r!`. -/
theorem regime1_bound {s : ℝ} (hs : 10 ^ 5 ≤ s) {n : ℕ} (hn : (n : ℝ) = s ^ 2) {r : ℕ}
    (hr0 : 1 ≤ r) (hr : (r : ℝ) ≤ s / 10) {δ : ℕ} (y : ℕ → ℝ) (hy0 : ∀ i < δ, 0 ≤ y i)
    (hy1 : ∀ i < δ, y i ≤ 1) (hp0 : 0 < ∑ i ∈ range δ, y i)
    (hp : 1269 / 250 * s * ∑ i ∈ range δ, y i ≤ n + (s + 1) ^ 2 / 4) (G : ℝ) (hG0 : 0 ≤ G)
    (hG : G ≤ (1269 / 250 * s) ^ r) (D : ℝ) (hD : (9989 / 10000 * (n : ℝ)) ^ r ≤ D) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (r.factorial : ℝ) *
      (D⁻¹ * (G * (c⁻¹ ^ r * ∏ i ∈ range δ, (1 - c * y i)⁻¹))) ≤ (491 / 100) ^ r := by
  set p := ∑ i ∈ range δ, y i with hpdef
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrp : 0 < (r : ℝ) + p := by linarith
  set c := (r : ℝ) / (r + p) with hcdef
  have hc0 : 0 < c := div_pos (by linarith) hrp
  have hc1 : c < 1 := by rw [hcdef, div_lt_one hrp]; linarith
  refine ⟨c, hc0, hc1, ?_⟩
  have hs0 : 0 < s := by linarith
  have hn0 : 0 < (n : ℝ) := by rw [hn]; positivity
  have hProd : ∏ i ∈ range δ, (1 - c * y i)⁻¹ ≤ Real.exp 1 ^ r := by
    calc ∏ i ∈ range δ, (1 - c * y i)⁻¹ ≤ ∏ i ∈ range δ, Real.exp (c * y i / (1 - c)) := by
          refine prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
          · have := hy1 i (mem_range.1 hi)
            have : c * y i ≤ c * 1 := mul_le_mul_of_nonneg_left this hc0.le
            exact inv_nonneg.2 (by linarith)
          · refine inv_one_sub_le_exp (mul_nonneg hc0.le (hy0 i (mem_range.1 hi))) ?_ hc1
            simpa using mul_le_mul_of_nonneg_left (hy1 i (mem_range.1 hi)) hc0.le
      _ = Real.exp (c * p / (1 - c)) := by
          rw [← Real.exp_sum, hpdef, mul_sum, sum_div]
      _ = Real.exp 1 ^ r := by
          rw [← Real.exp_natCast_mul, mul_one]
          congr 1
          have hp0' : p ≠ 0 := hp0.ne'
          have e : (r : ℝ) + p - r = p := by ring
          rw [hcdef]
          field_simp
          rw [e, div_self hp0']
  have hfac : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hA : 0 < (9989 / 10000 * (n : ℝ)) ^ r := by positivity
  have hcinv : c⁻¹ = ((r : ℝ) + p) / r := by rw [hcdef, inv_div]
  have hProd0 : 0 ≤ ∏ i ∈ range δ, (1 - c * y i)⁻¹ := prod_nonneg fun i hi => by
    have := hy1 i (mem_range.1 hi)
    have : c * y i ≤ c * 1 := mul_le_mul_of_nonneg_left this hc0.le
    exact inv_nonneg.2 (by linarith)
  calc (r.factorial : ℝ) * (D⁻¹ * (G * (c⁻¹ ^ r * ∏ i ∈ range δ, (1 - c * y i)⁻¹)))
      ≤ (r : ℝ) ^ r * (((9989 / 10000 * (n : ℝ)) ^ r)⁻¹ *
          ((1269 / 250 * s) ^ r * (c⁻¹ ^ r * Real.exp 1 ^ r))) := by
        have hD0 : 0 < D := lt_of_lt_of_le hA hD
        have h1 : D⁻¹ ≤ ((9989 / 10000 * (n : ℝ)) ^ r)⁻¹ := inv_anti₀ hA hD
        have h2 : G * (c⁻¹ ^ r * ∏ i ∈ range δ, (1 - c * y i)⁻¹) ≤
            (1269 / 250 * s) ^ r * (c⁻¹ ^ r * Real.exp 1 ^ r) :=
          mul_le_mul hG (mul_le_mul_of_nonneg_left hProd (by positivity))
            (mul_nonneg (by positivity) hProd0) (by positivity)
        have h3 := mul_le_mul h1 h2 (mul_nonneg hG0 (mul_nonneg (by positivity) hProd0))
          (inv_nonneg.2 hA.le)
        exact mul_le_mul hfac h3 (mul_nonneg (inv_nonneg.2 hD0.le)
          (mul_nonneg hG0 (mul_nonneg (by positivity) hProd0))) (by positivity)
    _ = (1269 / 250 * s * ((r : ℝ) + p) * Real.exp 1 / (9989 / 10000 * (n : ℝ))) ^ r := by
        have hr0' : (r : ℝ) ≠ 0 := by positivity
        rw [hcinv, ← inv_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
        congr 1
        field_simp
    _ ≤ (491 / 100) ^ r := by
        refine pow_le_pow_left₀ (by positivity) ?_ r
        rw [div_le_iff₀ (by positivity)]
        have he := Real.exp_one_lt_d9
        have he0 : 0 < Real.exp 1 := Real.exp_pos 1
        have hZ : 1269 / 250 * s * ((r : ℝ) + p) ≤ 1269 / 250 * s * (s / 10) + n + (s +
          1) ^ 2 / 4 := by
          have : 1269 / 250 * s * (r : ℝ) ≤ 1269 / 250 * s * (s / 10) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
          linarith
        have hZ0 : 0 ≤ 1269 / 250 * s * ((r : ℝ) + p) := by positivity
        calc 1269 / 250 * s * ((r : ℝ) + p) * Real.exp 1
            ≤ (1269 / 250 * s * (s / 10) + n + (s + 1) ^ 2 / 4) * 2.7182818286 := by
              apply mul_le_mul hZ he.le he0.le (by positivity)
          _ ≤ 491 / 100 * (9989 / 10000 * (n : ℝ)) := by
              rw [hn]
              nlinarith

end Regime1

/-! ### Sums over integer points of a grid -/

section CellSums

theorem two_mul_sum_Ioc_sub (a b : ℕ) (hab : a ≤ b) (M : ℝ) :
    2 * ∑ t ∈ Ioc a b, ((t : ℝ) - M) = ((b : ℝ) - a) * (a + b + 1 - 2 * M) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top hab, mul_add, ih]
    push_cast
    ring

theorem abs_sum_cell_le {s p q : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hpq : p ≤ q) :
    |∑ t ∈ Ioc ⌊p * s⌋₊ ⌊q * s⌋₊, ((t : ℝ) / s - (p + q) / 2)| ≤
      ((⌊q * s⌋₊ : ℝ) - ⌊p * s⌋₊) / (2 * s) := by
  set a := ⌊p * s⌋₊ with ha
  set b := ⌊q * s⌋₊ with hb
  have hab : a ≤ b := Nat.floor_mono (mul_le_mul_of_nonneg_right hpq hs.le)
  have hps : 0 ≤ p * s := mul_nonneg hp hs.le
  have hqs : 0 ≤ q * s := mul_nonneg (hp.trans hpq) hs.le
  have ha1 : (a : ℝ) ≤ p * s := Nat.floor_le hps
  have ha2 : p * s < a + 1 := Nat.lt_floor_add_one _
  have hb1 : (b : ℝ) ≤ q * s := Nat.floor_le hqs
  have hb2 : q * s < b + 1 := Nat.lt_floor_add_one _
  have e : ∑ t ∈ Ioc a b, ((t : ℝ) / s - (p + q) / 2) =
      (∑ t ∈ Ioc a b, ((t : ℝ) - (p + q) * s / 2)) / s := by
    rw [sum_div]
    refine sum_congr rfl fun t _ => ?_
    field_simp
  have h2 := two_mul_sum_Ioc_sub a b hab ((p + q) * s / 2)
  have hX : |(a : ℝ) + b + 1 - 2 * ((p + q) * s / 2)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hba : (0 : ℝ) ≤ (b : ℝ) - a := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hS : |∑ t ∈ Ioc a b, ((t : ℝ) - (p + q) * s / 2)| ≤ ((b : ℝ) - a) / 2 := by
    have h3 : 2 * |∑ t ∈ Ioc a b, ((t : ℝ) - (p + q) * s / 2)| =
        ((b : ℝ) - a) * |(a : ℝ) + b + 1 - 2 * ((p + q) * s / 2)| := by
      rw [← abs_of_nonneg hba, ← abs_mul, ← h2, abs_mul, abs_two]
    nlinarith [abs_nonneg ((a : ℝ) + b + 1 - 2 * ((p + q) * s / 2))]
  rw [e, abs_div, abs_of_pos hs]
  calc |∑ t ∈ Ioc a b, ((t : ℝ) - (p + q) * s / 2)| / s ≤ (((b : ℝ) - a) / 2) / s :=
        div_le_div_of_nonneg_right hS hs.le
    _ = ((b : ℝ) - a) / (2 * s) := by rw [div_div]

theorem sum_cell_le {s p q : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hpq : p ≤ q) (f : ℕ → ℝ)
    (α κ : ℝ)
    (hf : ∀ t ∈ Ioc ⌊p * s⌋₊ ⌊q * s⌋₊, f t ≤ α + κ * ((t : ℝ) / s - (p + q) / 2)) :
    ∑ t ∈ Ioc ⌊p * s⌋₊ ⌊q * s⌋₊, f t ≤
      ((⌊q * s⌋₊ : ℝ) - ⌊p * s⌋₊) * α + |κ| * (((⌊q * s⌋₊ : ℝ) - ⌊p * s⌋₊) / (2 * s)) := by
  have hab : ⌊p * s⌋₊ ≤ ⌊q * s⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right hpq hs.le)
  calc ∑ t ∈ Ioc ⌊p * s⌋₊ ⌊q * s⌋₊, f t
      ≤ ∑ t ∈ Ioc ⌊p * s⌋₊ ⌊q * s⌋₊, (α + κ * ((t : ℝ) / s - (p + q) / 2)) := sum_le_sum hf
    _ = ((⌊q * s⌋₊ : ℝ) - ⌊p * s⌋₊) * α +
          κ * ∑ t ∈ Ioc ⌊p * s⌋₊ ⌊q * s⌋₊, ((t : ℝ) / s - (p + q) / 2) := by
        rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hab, mul_sum]
    _ ≤ ((⌊q * s⌋₊ : ℝ) - ⌊p * s⌋₊) * α + |κ| * (((⌊q * s⌋₊ : ℝ) - ⌊p * s⌋₊) / (2 * s)) := by
        refine add_le_add_right ((le_abs_self _).trans ?_) _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sum_cell_le hs hp hpq) (abs_nonneg _)

theorem sum_Ioc_eq_sum_cells (F : ℕ → ℕ) (hF0 : F 0 = 0) (hF : Monotone F) (f : ℕ → ℝ)
    (K : ℕ) : ∑ t ∈ Ioc 0 (F K), f t = ∑ k ∈ range K, ∑ t ∈ Ioc (F k) (F (k + 1)), f t := by
  induction K with
  | zero => simp [hF0]
  | succ K ih =>
    rw [sum_range_succ, ← ih, sum_Ioc_consecutive _ (Nat.zero_le _) (hF K.le_succ)]

theorem abel_identity (e α : ℕ → ℝ) (he0 : e 0 = 0) (K : ℕ) :
    ∑ k ∈ range (K + 1), (e (k + 1) - e k) * α k =
      e (K + 1) * α K - ∑ k ∈ range K, e (k + 1) * (α (k + 1) - α k) := by
  induction K with
  | zero => simp [he0]
  | succ K ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring

theorem abel_le (e α : ℕ → ℝ) (he0 : e 0 = 0) (he : ∀ k, |e k| ≤ 1) (K : ℕ) :
    ∑ k ∈ range (K + 1), (e (k + 1) - e k) * α k ≤
      |α K| + ∑ k ∈ range K, |α (k + 1) - α k| := by
  rw [abel_identity e α he0 K]
  have h1 : e (K + 1) * α K ≤ |α K| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (he _))
  have h2 : -∑ k ∈ range K, e (k + 1) * (α (k + 1) - α k) ≤
      ∑ k ∈ range K, |α (k + 1) - α k| := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun k _ => (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (he _)
  linarith

/-- **Cell-sum bound.** If on each cell `(u_k s, u_{k+1} s]` of a grid the summand lies below an
affine function `α_k + κ_k (t/s - m_k)` of `t/s`, centered at the midpoint `m_k`, then the sum is at
most `s ∑_k (u_{k+1} - u_k) α_k` plus an error independent of `s` up to `O(1/s)` terms. -/
theorem sum_cells_le {s : ℝ} (hs : 0 < s) (u : ℕ → ℝ) (hu0 : u 0 = 0) (hu : Monotone u)
    (K : ℕ) (f : ℕ → ℝ) (α κ Kb : ℕ → ℝ) (hκ : ∀ k ∈ range (K + 1), |κ k| ≤ Kb k)
    (hf : ∀ k ∈ range (K + 1), ∀ t ∈ Ioc ⌊u k * s⌋₊ ⌊u (k + 1) * s⌋₊,
      f t ≤ α k + κ k * ((t : ℝ) / s - (u k + u (k + 1)) / 2)) :
    ∑ t ∈ Ioc 0 ⌊u (K + 1) * s⌋₊, f t ≤
      s * ∑ k ∈ range (K + 1), (u (k + 1) - u k) * α k +
        (|α K| + ∑ k ∈ range K, |α (k + 1) - α k| +
          ∑ k ∈ range (K + 1), Kb k * ((u (k + 1) - u k) + 1 / s) / 2) := by
  have hu0' : ∀ k, 0 ≤ u k := fun k => hu0 ▸ hu (Nat.zero_le k)
  set F : ℕ → ℕ := fun k => ⌊u k * s⌋₊ with hFdef
  have hF0 : F 0 = 0 := by simp [F, hu0]
  have hFm : Monotone F := fun a b hab =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right (hu hab) hs.le)
  have hF1 : ∀ k, (F k : ℝ) ≤ u k * s := fun k => Nat.floor_le (mul_nonneg (hu0' k) hs.le)
  have hF2 : ∀ k, u k * s < F k + 1 := fun k => Nat.lt_floor_add_one _
  have hsum := sum_Ioc_eq_sum_cells F hF0 hFm f (K + 1)
  simp only [F] at hsum
  rw [hsum]
  have hcell : ∀ k ∈ range (K + 1), ∑ t ∈ Ioc ⌊u k * s⌋₊ ⌊u (k + 1) * s⌋₊, f t ≤
      ((F (k + 1) : ℝ) - F k) * α k + Kb k * ((u (k + 1) - u k) + 1 / s) / 2 := by
    intro k hk
    have h := sum_cell_le hs (hu0' k) (hu k.le_succ) f (α k) (κ k) (hf k hk)
    refine h.trans (add_le_add_right ?_ _)
    have hd : ((F (k + 1) : ℝ) - F k) ≤ (u (k + 1) - u k) * s + 1 := by
      have := hF1 (k + 1)
      have := hF2 k
      linarith
    have hd0 : 0 ≤ ((F (k + 1) : ℝ) - F k) := by
      have : (F k : ℝ) ≤ F (k + 1) := by exact_mod_cast hFm k.le_succ
      linarith
    have hK0 : 0 ≤ Kb k := (abs_nonneg _).trans (hκ k hk)
    calc |κ k| * (((F (k + 1) : ℝ) - F k) / (2 * s))
        ≤ Kb k * (((u (k + 1) - u k) * s + 1) / (2 * s)) :=
          mul_le_mul (hκ k hk) (div_le_div_of_nonneg_right hd (by positivity))
            (by positivity) hK0
      _ = Kb k * ((u (k + 1) - u k) + 1 / s) / 2 := by
          field_simp
  refine (sum_le_sum hcell).trans ?_
  rw [sum_add_distrib]
  set e : ℕ → ℝ := fun k => (F k : ℝ) - u k * s with hedef
  have hsplit : ∑ k ∈ range (K + 1), ((F (k + 1) : ℝ) - F k) * α k =
      s * ∑ k ∈ range (K + 1), (u (k + 1) - u k) * α k +
        ∑ k ∈ range (K + 1), (e (k + 1) - e k) * α k := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [e]
    ring
  have he0 : e 0 = 0 := by simp [e, hF0, hu0]
  have he : ∀ k, |e k| ≤ 1 := fun k => by
    simp only [e]
    rw [abs_le]
    constructor <;> linarith [hF1 k, hF2 k]
  have := abel_le e α he0 he K
  linarith

end CellSums

/-! ### The scaled profiles `ψ` and `A` -/

section Profiles

/-- `ψ(u) = u (C_* + min(1, 1/u) - u) = C_* u + min(u, 1) - u²`, so that
`(j + 1) g_j = n ψ((j + 1)/√n)`. -/
noncomputable def psiR (u : ℝ) : ℝ := 1019 / 250 * u + min u 1 - u ^ 2

/-- A supergradient of the concave function `ψ`. -/
noncomputable def dpsiR (m : ℝ) : ℝ := if m < 1 then 1269 / 250 - 2 * m else 1019 / 250 - 2 * m

/-- The maximum of `ψ` on `[p, q]`. -/
noncomputable def psiMaxR (p q : ℝ) : ℝ :=
  if q ≤ 1019 / 500 then psiR q else if 1019 / 500 ≤ p then psiR p else psiR (1019 / 500)

/-- `z_c(v) = 1 - c A(v) / (C_* + 1)`. -/
noncomputable def zR (c v : ℝ) : ℝ := 1 - c * ascR v / (1269 / 250)

theorem psiR_tangent (u m : ℝ) : psiR u ≤ psiR m + dpsiR m * (u - m) := by
  unfold psiR dpsiR
  rcases le_or_gt u 1 with hu | hu <;> rcases lt_or_ge m 1 with hm | hm
  · rw [ite_eq_left hm, min_eq_left hu, min_eq_left hm.le]
    nlinarith [sq_nonneg (u - m)]
  · rw [ite_eq_right (not_lt.2 hm), min_eq_left hu, min_eq_right hm]
    nlinarith [sq_nonneg (u - m)]
  · rw [ite_eq_left hm, min_eq_right hu.le, min_eq_left hm.le]
    nlinarith [sq_nonneg (u - m)]
  · rw [ite_eq_right (not_lt.2 hm), min_eq_right hu.le, min_eq_right hm]
    nlinarith [sq_nonneg (u - m)]

theorem psiR_pos {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1019 / 250) : 0 < psiR u := by
  unfold psiR
  have : 0 < min u 1 := lt_min hu one_pos
  nlinarith

theorem psiR_le_psiMaxR {p q u : ℝ} (hpu : p ≤ u) (huq : u ≤ q) : psiR u ≤ psiMaxR p q := by
  have hmid : ∀ v, psiR v ≤ psiR (1019 / 500) := fun v => by
    have h := psiR_tangent v (1019 / 500)
    have hd : dpsiR (1019 / 500) = 0 := by unfold dpsiR; norm_num
    rw [hd, zero_mul, add_zero] at h
    exact h
  unfold psiMaxR
  split_ifs with h1 h2
  · have h := psiR_tangent u q
    have hd : 0 ≤ dpsiR q := by unfold dpsiR; split_ifs <;> linarith
    nlinarith
  · have h := psiR_tangent u p
    have hd : dpsiR p ≤ 0 := by
      unfold dpsiR
      rw [ite_eq_right (by linarith)]
      linarith
    nlinarith
  · exact hmid u

theorem ascR_le_top {v : ℝ} (hv : 0 ≤ v) : ascR v ≤ 1269 / 250 := by
  unfold ascR
  split_ifs with h
  · linarith
  · have hv' : 0 < v := by
      by_contra h'
      exact h (by nlinarith)
    have : 1 / v < 1019 / 250 := by
      rw [div_lt_iff₀ hv']
      linarith
    linarith

theorem ascR_le_linear (v : ℝ) : ascR v ≤ 1269 / 250 - 2 * v := by
  unfold ascR
  split_ifs with h
  · exact le_rfl
  · have hv' : 0 < v := by
      by_contra h'
      exact h (by nlinarith)
    have : 1 / v < 1019 / 250 := by
      rw [div_lt_iff₀ hv']
      linarith
    linarith

theorem ascR_nonneg {v : ℝ} (hv1 : v ≤ 1) : 0 ≤ ascR v := by
  unfold ascR
  split_ifs with h
  · linarith
  · have hv' : 0 < v := by
      by_contra h'
      exact h (by nlinarith)
    have : 1 ≤ 1 / v := by rw [le_div_iff₀ hv']; linarith
    linarith

theorem ascR_anti {p v : ℝ} (hp : 0 ≤ p) (hpv : p ≤ v) : ascR v ≤ ascR p := by
  have hv : 0 ≤ v := hp.trans hpv
  by_cases h : p * (1019 / 250) ≤ 1
  · have e : ascR p = 1269 / 250 - 2 * p := by unfold ascR; rw [ite_eq_left h]
    rw [e]
    linarith [ascR_le_linear v]
  · have hp' : 0 < p := by
      by_contra h'
      exact h (by nlinarith)
    have hv2 : ¬ v * (1019 / 250) ≤ 1 := fun h' => h (by nlinarith)
    unfold ascR
    rw [ite_eq_right h, ite_eq_right hv2]
    have : 1 / v ≤ 1 / p := one_div_le_one_div_of_le hp' hpv
    linarith

/-- On a cell inside one branch, `A` lies below its chord. -/
theorem ascR_chord {p q v : ℝ} (hpq : p < q) (hpv : p ≤ v) (hvq : v ≤ q)
    (hbr : q * (1019 / 250) ≤ 1 ∨ 1 < p * (1019 / 250)) :
    ascR v ≤ ((q - v) * ascR p + (v - p) * ascR q) / (q - p) := by
  have hqp : 0 < q - p := by linarith
  rw [le_div_iff₀ hqp]
  rcases hbr with h | h
  · have hp1 : p * (1019 / 250) ≤ 1 := by nlinarith
    have hv1 : v * (1019 / 250) ≤ 1 := by nlinarith
    unfold ascR
    rw [ite_eq_left h, ite_eq_left hp1, ite_eq_left hv1]
    ring_nf
    linarith
  · have hp' : 0 < p := by nlinarith
    have hv' : 0 < v := by linarith
    have hq' : 0 < q := by linarith
    have hv2 : ¬ v * (1019 / 250) ≤ 1 := fun h' => by nlinarith
    have hq2 : ¬ q * (1019 / 250) ≤ 1 := fun h' => by nlinarith
    have hp2 : ¬ p * (1019 / 250) ≤ 1 := fun h' => by linarith
    unfold ascR
    rw [ite_eq_right hp2, ite_eq_right hq2, ite_eq_right hv2]
    have key : (q - v) * (1 / p) + (v - p) * (1 / q) - (q - p) * (1 / v) =
        (q - p) * ((v - p) * (q - v) / (p * q * v)) := by
      field_simp
      ring
    have hnn : 0 ≤ (q - p) * ((v - p) * (q - v) / (p * q * v)) := by
      apply mul_nonneg hqp.le
      apply div_nonneg (mul_nonneg (by linarith) (by linarith))
      positivity
    nlinarith

theorem zR_pos {c v : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hv : 0 ≤ v) : 0 < zR c v := by
  unfold zR
  have h1 := ascR_le_top hv
  have h2 : c * ascR v / (1269 / 250) ≤ c := by
    rw [div_le_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left h1 hc0
  linarith

theorem zR_le_one {c v : ℝ} (hc0 : 0 ≤ c) (hv1 : v ≤ 1) : zR c v ≤ 1 := by
  unfold zR
  have := mul_nonneg hc0 (ascR_nonneg hv1)
  have : 0 ≤ c * ascR v / (1269 / 250) := by positivity
  linarith

/-- The chord bound for `φ_c(v) = -log z_c(v)` on a cell inside one branch. -/
theorem neg_log_zR_chord {c p q v : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hp : 0 ≤ p) (hpq : p < q)
    (hpv : p ≤ v) (hvq : v ≤ q) (hbr : q * (1019 / 250) ≤ 1 ∨ 1 < p * (1019 / 250)) :
    -Real.log (zR c v) ≤ (-Real.log (zR c p) + -Real.log (zR c q)) / 2 +
      ((-Real.log (zR c q) - -Real.log (zR c p)) / (q - p)) * (v - (p + q) / 2) := by
  have hqp : 0 < q - p := by linarith
  set a := (q - v) / (q - p)
  set b := (v - p) / (q - p)
  have ha : 0 ≤ a := div_nonneg (by linarith) hqp.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hqp.le
  have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
  have hzp := zR_pos hc0 hc1 hp
  have hzq := zR_pos hc0 hc1 (hp.trans hpq.le)
  have hzv : a * zR c p + b * zR c q ≤ zR c v := by
    have hch := ascR_chord hpq hpv hvq hbr
    have e : a * zR c p + b * zR c q =
        1 - c * (((q - v) * ascR p + (v - p) * ascR q) / (q - p)) / (1269 / 250) := by
      simp only [a, b, zR]
      field_simp
      ring
    rw [e]
    unfold zR
    have : c * ascR v ≤ c * (((q - v) * ascR p + (v - p) * ascR q) / (q - p)) :=
      mul_le_mul_of_nonneg_left hch hc0
    have h5 : c * ascR v / (1269 / 250) ≤
        c * (((q - v) * ascR p + (v - p) * ascR q) / (q - p)) / (1269 / 250) :=
      div_le_div_of_nonneg_right this (by norm_num)
    linarith
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 hzp) (Set.mem_Ioi.2 hzq)
    ha hb hab
  simp only [smul_eq_mul] at hconc
  have hpos : 0 < a * zR c p + b * zR c q := by
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h, zero_mul, zero_add]
      have : b = 1 := by linarith
      rw [this, one_mul]
      exact hzq
    · positivity
  have hlog := Real.log_le_log hpos hzv
  have e2 : (-Real.log (zR c p) + -Real.log (zR c q)) / 2 +
      ((-Real.log (zR c q) - -Real.log (zR c p)) / (q - p)) * (v - (p + q) / 2) =
      -(a * Real.log (zR c p) + b * Real.log (zR c q)) := by
    simp only [a, b]
    field_simp
    ring
  rw [e2]
  linarith

end Profiles

/-! ### The rational certificate for Regime 2 -/

section Certificate

/-- `ψ` over `ℚ`. -/
def psiQ (u : ℚ) : ℚ := 1019 / 250 * u + (if u ≤ 1 then u else 1) - u * u

/-- The supergradient `ψ'` over `ℚ`. -/
def dpsiQ (m : ℚ) : ℚ := if m < 1 then 1269 / 250 - 2 * m else 1019 / 250 - 2 * m

/-- The maximum of `ψ` on `[p, q]`, over `ℚ`. -/
def psiMaxQ (p q : ℚ) : ℚ :=
  if q ≤ 1019 / 500 then psiQ q else if 1019 / 500 ≤ p then psiQ p else psiQ (1019 / 500)

/-- The profile `A` over `ℚ`. -/
def ascQ (v : ℚ) : ℚ := if v * (1019 / 250) ≤ 1 then 1269 / 250 - 2 * v else 1 / v + 1 - 2 * v

/-- `z_c(v)` over `ℚ`. -/
def zQ (c v : ℚ) : ℚ := 1 - c * ascQ v / (1269 / 250)

/-- Absolute value over `ℚ`, by cases. -/
def qabs (x : ℚ) : ℚ := if 0 ≤ x then x else -x

/-- The number of halvings bringing `x` below `2` (with fuel). -/
def halvings : ℕ → ℚ → ℕ
  | 0, _ => 0
  | f + 1, x => if 2 ≤ x then halvings f (x / 2) + 1 else 0

/-- An upper bound for `log x`: `m log 2 + (x / 2^m - 1)` with `log 2 < 0.6932`. -/
def logUB (x : ℚ) : ℚ := (halvings 64 x : ℚ) * (6932 / 10000) + (x / 2 ^ halvings 64 x - 1)

/-- An upper bound for `|log x|`. -/
def lamQ (x : ℚ) : ℚ := logUB (if 1 ≤ x then x else x⁻¹)

/-- `T = 4.91 ⋅ 0.9989`. -/
def Tq : ℚ := 491 / 100 * (9989 / 10000)

/-- The grid for the content sum: `0, 1/400, 1/200, 1/100`, then steps of `1/50`. -/
def tGrid (k : ℕ) : ℚ :=
  if k = 0 then 0 else if k = 1 then 1 / 400 else if k = 2 then 1 / 200 else
    if k = 3 then 1 / 100 else ((k : ℚ) - 3) / 50

/-- The widths of the content grid, in units of `1/400`. -/
def tW (k : ℕ) : ℕ := if k ≤ 1 then 1 else if k = 2 then 2 else if k = 3 then 4 else 8

/-- The midpoint used to evaluate the content factor on a grid cell. -/
def tMid (k : ℕ) : ℚ := (tGrid k + tGrid (k + 1)) / 2

/-- The squared normalized content factor evaluated at a grid midpoint. -/
def tQ (c : ℚ) (k : ℕ) : ℚ := (psiQ (tMid k) / (c * Tq)) ^ 2

/-- The absolute logarithmic derivative of the content factor at a grid midpoint. -/
def tK (k : ℕ) : ℚ := qabs (dpsiQ (tMid k)) / psiQ (tMid k)

/-- The grid for the row sum: steps of `1/100`. -/
def vGrid (l : ℕ) : ℚ := (l : ℚ) / 100

/-- The reciprocal product of the row factors at the endpoints of a row cell. -/
def vQ (c : ℚ) (l : ℕ) : ℚ :=
  if l = 24 then (zQ c (vGrid l) * zQ c (vGrid l))⁻¹ else (zQ c (vGrid l) * zQ c (vGrid (l + 1)))⁻¹

/-- The logarithmic variation bound on a row cell, with zero variation at the plateau index. -/
def vK (c : ℚ) (l : ℕ) : ℚ :=
  if l = 24 then 0 else lamQ (zQ c (vGrid l) / zQ c (vGrid (l + 1))) * 100

/-- The rational prefix product of the factors with their prescribed natural multiplicities. -/
def prodQ (Q : ℕ → ℚ) (W : ℕ → ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => prodQ Q W k * Q k ^ W k

/-- The rational sum of the first n terms, including the empty prefix. -/
def sumQ (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => sumQ f k + f k

/-- The logarithmic error allowance for the weighted grid product. -/
def errQ (Q Kb : ℕ → ℚ) (W : ℕ → ℕ) (K : ℕ) : ℚ :=
  lamQ (Q K) / 2 + sumQ (fun k => lamQ (Q (k + 1) / Q k) / 2) K +
    sumQ (fun k => Kb k * ((W k : ℚ) / 400 + 1 / 10 ^ 5) / 2) (K + 1)

/-- The squared maximum of the normalized content factor on an interval, truncated below at one. -/
def qPlus (c xlo xhi : ℚ) : ℚ :=
  if 1 ≤ psiMaxQ xlo xhi / (c * Tq) then (psiMaxQ xlo xhi / (c * Tq)) ^ 2 else 1

/-- The error bound combining the content-grid, row-grid and endpoint allowances. -/
def certE (c : ℚ) (K : ℕ) (xhi : ℚ) : ℚ :=
  errQ (tQ c) tK tW K + errQ (vQ c) (vK c) (fun _ => 4) 99 +
    logUB (qPlus c (tGrid (K + 1)) xhi) / 2 + logUB (((1 - c) ^ 2)⁻¹) / 2

/-- The rational product of the weighted content factors, row factors and remaining endpoint
contribution. -/
def certP (c : ℚ) (K : ℕ) (xhi : ℚ) (ep : ℕ) : ℚ :=
  prodQ (tQ c) tW (K + 1) * prodQ (vQ c) (fun _ => 4) 100 * qPlus c (tGrid (K + 1)) xhi ^ ep

/-- The Regime 2 certificate for the range `x ∈ [tGrid (K + 1), xhi]` with parameter `c`. -/
def cert (c : ℚ) (K : ℕ) (xhi : ℚ) (ep : ℕ) : Bool :=
  decide (0 < c) && decide (c < 1) && decide (tGrid (K + 1) ≤ 1019 / 250) &&
    decide ((ep : ℚ) = (xhi - tGrid (K + 1)) * 400) &&
    decide (certP c K xhi ep ≤ 1 - 800 * certE c K xhi / 10 ^ 5)

theorem cert_1 : cert (52 / 125) 7 (11 / 25) 136 = true := by decide +kernel

theorem cert_2 : cert (81 / 100) 24 (6 / 5) 304 = true := by decide +kernel

theorem cert_3 : cert (927 / 1000) 62 (123 / 50) 504 = true := by decide +kernel

theorem cert_4 : cert (949 / 1000) 125 (76 / 25) 232 = true := by decide +kernel

theorem cert_5 : cert (949 / 1000) 154 (102 / 25) 416 = true := by decide +kernel

end Certificate

/-! ### Soundness of the certificate -/

section Soundness

theorem psiQ_cast (u : ℚ) : ((psiQ u : ℚ) : ℝ) = psiR u := by
  unfold psiQ psiR
  by_cases h : u ≤ 1
  · rw [ite_eq_left h, min_eq_left (by exact_mod_cast h)]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_right (by exact_mod_cast (not_le.1 h).le)]
    push_cast
    ring

theorem dpsiQ_cast (m : ℚ) : ((dpsiQ m : ℚ) : ℝ) = dpsiR m := by
  unfold dpsiQ dpsiR
  by_cases h : m < 1
  · rw [ite_eq_left h, ite_eq_left (by exact_mod_cast h)]
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right (by exact_mod_cast h)]
    push_cast
    ring

theorem cast_le_const_iff (q c : ℚ) : ((q : ℝ) ≤ (c : ℝ)) ↔ q ≤ c := Rat.cast_le

theorem psiMaxQ_cast (p q : ℚ) : ((psiMaxQ p q : ℚ) : ℝ) = psiMaxR p q := by
  have e1 : ((q : ℝ) ≤ 1019 / 500) ↔ q ≤ 1019 / 500 := by
    rw [← cast_le_const_iff]
    push_cast
    rfl
  have e2 : ((1019 / 500 : ℝ) ≤ p) ↔ 1019 / 500 ≤ p := by
    rw [← cast_le_const_iff]
    push_cast
    rfl
  unfold psiMaxQ psiMaxR
  by_cases h1 : q ≤ 1019 / 500
  · rw [ite_eq_left h1, ite_eq_left (e1.2 h1), psiQ_cast]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (e1.1 h))]
    by_cases h2 : 1019 / 500 ≤ p
    · rw [ite_eq_left h2, ite_eq_left (e2.2 h2), psiQ_cast]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (e2.1 h)), psiQ_cast]
      norm_num

theorem ascQ_cast (v : ℚ) : ((ascQ v : ℚ) : ℝ) = ascR v := by
  have e1 : ((v : ℝ) * (1019 / 250) ≤ 1) ↔ v * (1019 / 250) ≤ 1 := by
    rw [← cast_le_const_iff]
    push_cast
    rfl
  unfold ascQ ascR
  by_cases h : v * (1019 / 250) ≤ 1
  · rw [ite_eq_left h, ite_eq_left (e1.2 h)]
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e1.1 h'))]
    push_cast
    ring

theorem zQ_cast (c v : ℚ) : ((zQ c v : ℚ) : ℝ) = zR c v := by
  unfold zQ zR
  push_cast
  rw [ascQ_cast]

theorem qabs_cast (x : ℚ) : ((qabs x : ℚ) : ℝ) = |(x : ℝ)| := by
  unfold qabs
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h, abs_of_nonneg (by exact_mod_cast h)]
  · rw [ite_eq_right h, abs_of_neg (by exact_mod_cast (not_le.1 h))]
    push_cast
    ring

theorem log_le_logUB (x : ℚ) (hx : 0 < x) : Real.log (x : ℝ) ≤ (logUB x : ℝ) := by
  unfold logUB
  set m := halvings 64 x
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have e : Real.log (x : ℝ) = m * Real.log 2 + Real.log ((x : ℝ) / 2 ^ m) := by
    rw [Real.log_div hx'.ne' h2m.ne', Real.log_pow]
    ring
  rw [e]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx' h2m)
  have h2 : (m : ℝ) * Real.log 2 ≤ m * (6932 / 10000) :=
    mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans (by norm_num)) (Nat.cast_nonneg _)
  push_cast
  linarith

theorem abs_log_le_lamQ (x : ℚ) (hx : 0 < x) : |Real.log (x : ℝ)| ≤ (lamQ x : ℝ) := by
  unfold lamQ
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  by_cases h : 1 ≤ x
  · rw [ite_eq_left h, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast h))]
    exact log_le_logUB x hx
  · rw [ite_eq_right h]
    have h' : (x : ℝ) < 1 := by exact_mod_cast not_le.1 h
    rw [abs_of_neg (Real.log_neg hx' h'), ← Real.log_inv]
    have := log_le_logUB x⁻¹ (inv_pos.2 hx)
    push_cast at this
    exact this

theorem lamQ_nonneg (x : ℚ) (hx : 0 < x) : 0 ≤ (lamQ x : ℝ) :=
  (abs_nonneg _).trans (abs_log_le_lamQ x hx)

theorem sumQ_cast (f : ℕ → ℚ) (n : ℕ) : ((sumQ f n : ℚ) : ℝ) = ∑ k ∈ range n, (f k : ℝ) := by
  induction n with
  | zero => simp [sumQ]
  | succ n ih => rw [sumQ, sum_range_succ, Rat.cast_add, ih]

theorem prodQ_pos (Q : ℕ → ℚ) (W : ℕ → ℕ) (n : ℕ) (hQ : ∀ k < n, 0 < Q k) :
    0 < prodQ Q W n := by
  induction n with
  | zero => simp [prodQ]
  | succ n ih =>
    rw [prodQ]
    exact mul_pos (ih fun k hk => hQ k (by omega)) (pow_pos (hQ n (by omega)) _)

theorem log_prodQ (Q : ℕ → ℚ) (W : ℕ → ℕ) (n : ℕ) (hQ : ∀ k < n, 0 < Q k) :
    Real.log ((prodQ Q W n : ℚ) : ℝ) = ∑ k ∈ range n, (W k : ℝ) * Real.log (Q k : ℝ) := by
  induction n with
  | zero => simp [prodQ]
  | succ n ih =>
    have h1 : (0 : ℝ) < (prodQ Q W n : ℚ) := by
      exact_mod_cast prodQ_pos Q W n fun k hk => hQ k (by omega)
    have h2 : (0 : ℝ) < (Q n : ℚ) := by exact_mod_cast hQ n (by omega)
    rw [prodQ, Rat.cast_mul, Rat.cast_pow, Real.log_mul h1.ne' (pow_pos h2 _).ne', Real.log_pow,
      ih fun k hk => hQ k (by omega), sum_range_succ]

/-- **Cell sums against a rational certificate.** With `α_k = log(Q_k) / 2` on a rational grid of
widths `W_k / 400`, the sum is at most `s log(∏ Q_k^{W_k}) / 800 + errQ`. -/
theorem sum_cells_le_cert {s : ℝ} (hs : 10 ^ 5 ≤ s) (u : ℕ → ℚ) (W : ℕ → ℕ) (hu0 : u 0 = 0)
    (hu : ∀ k, u (k + 1) - u k = (W k : ℚ) / 400) (K : ℕ) (f : ℕ → ℝ) (Q Kb : ℕ → ℚ)
    (hQ : ∀ k < K + 1, 0 < Q k) (κ : ℕ → ℝ) (hκ : ∀ k ∈ range (K + 1), |κ k| ≤ Kb k)
    (hf : ∀ k ∈ range (K + 1), ∀ t ∈ Ioc ⌊(u k : ℝ) * s⌋₊ ⌊(u (k + 1) : ℝ) * s⌋₊,
      f t ≤ 1 / 2 * Real.log (Q k : ℝ) + κ k * ((t : ℝ) / s - ((u k : ℝ) + u (k + 1)) / 2)) :
    ∑ t ∈ Ioc 0 ⌊(u (K + 1) : ℝ) * s⌋₊, f t ≤
        s * (Real.log ((prodQ Q W (K + 1) : ℚ) : ℝ) / 800) + errQ Q Kb W K ∧
      0 ≤ ((errQ Q Kb W K : ℚ) : ℝ) := by
  have hs0 : 0 < s := by linarith
  have hu' : ∀ k, ((u (k + 1) : ℚ) : ℝ) - u k = (W k : ℝ) / 400 := fun k => by
    have := congrArg (Rat.cast : ℚ → ℝ) (hu k)
    push_cast at this
    exact this
  have hmono : Monotone fun k => ((u k : ℚ) : ℝ) := by
    refine monotone_nat_of_le_succ fun k => ?_
    have := hu' k
    have : (0 : ℝ) ≤ (W k : ℝ) / 400 := by positivity
    linarith
  have h := sum_cells_le hs0 (fun k => ((u k : ℚ) : ℝ)) (by simp [hu0]) hmono K f
    (fun k => 1 / 2 * Real.log (Q k : ℝ)) κ (fun k => (Kb k : ℝ)) hκ hf
  have hKb : ∀ k ∈ range (K + 1), 0 ≤ (Kb k : ℝ) := fun k hk => (abs_nonneg _).trans (hκ k hk)
  have hlog : ∑ k ∈ range (K + 1), (((u (k + 1) : ℚ) : ℝ) - u k) * (1 / 2 * Real.log (Q k : ℝ)) =
      Real.log ((prodQ Q W (K + 1) : ℚ) : ℝ) / 800 := by
    rw [log_prodQ Q W (K + 1) hQ, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [hu' k]
    ring
  have hE1 : |1 / 2 * Real.log (Q K : ℝ)| ≤ (lamQ (Q K) : ℝ) / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_log_le_lamQ (Q K) (hQ K (by omega))
    linarith
  have hE2 : ∀ k ∈ range K, |1 / 2 * Real.log (Q (k + 1) : ℝ) - 1 / 2 * Real.log (Q k : ℝ)| ≤
      (lamQ (Q (k + 1) / Q k) : ℝ) / 2 := by
    intro k hk
    rw [mem_range] at hk
    have h1 := hQ (k + 1) (by omega)
    have h2 := hQ k (by omega)
    have e : 1 / 2 * Real.log (Q (k + 1) : ℝ) - 1 / 2 * Real.log (Q k : ℝ) =
        1 / 2 * Real.log ((Q (k + 1) / Q k : ℚ) : ℝ) := by
      rw [Rat.cast_div, Real.log_div (by exact_mod_cast h1.ne') (by exact_mod_cast h2.ne')]
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_log_le_lamQ (Q (k + 1) / Q k) (div_pos h1 h2)
    linarith
  have hE3 : ∀ k ∈ range (K + 1), (Kb k : ℝ) * ((((u (k + 1) : ℚ) : ℝ) - u k) + 1 / s) / 2 ≤
      ((Kb k * ((W k : ℚ) / 400 + 1 / 10 ^ 5) / 2 : ℚ) : ℝ) := by
    intro k hk
    rw [hu' k]
    push_cast
    have : 1 / s ≤ 1 / 10 ^ 5 := one_div_le_one_div_of_le (by norm_num) hs
    have := hKb k hk
    gcongr
  have herr : |1 / 2 * Real.log (Q K : ℝ)| + ∑ k ∈ range K,
      |1 / 2 * Real.log (Q (k + 1) : ℝ) - 1 / 2 * Real.log (Q k : ℝ)| +
      ∑ k ∈ range (K + 1), (Kb k : ℝ) * ((((u (k + 1) : ℚ) : ℝ) - u k) + 1 / s) / 2 ≤
      ((errQ Q Kb W K : ℚ) : ℝ) := by
    unfold errQ
    rw [Rat.cast_add, Rat.cast_add, sumQ_cast, sumQ_cast]
    refine add_le_add (add_le_add ?_ (sum_le_sum fun k hk => ?_)) (sum_le_sum hE3)
    · push_cast
      linarith [hE1]
    · push_cast
      exact hE2 k hk
  refine ⟨?_, ?_⟩
  · rw [hlog] at h
    linarith
  · refine le_trans ?_ herr
    have : ∀ k ∈ range (K + 1), 0 ≤ (Kb k : ℝ) * ((((u (k + 1) : ℚ) : ℝ) - u k) + 1 / s) / 2 :=
      fun k hk => by
        rw [hu' k]
        have := hKb k hk
        positivity
    have := sum_nonneg this
    have := sum_nonneg fun k (_ : k ∈ range K) =>
      abs_nonneg (1 / 2 * Real.log (Q (k + 1) : ℝ) - 1 / 2 * Real.log (Q k : ℝ))
    have := abs_nonneg (1 / 2 * Real.log (Q K : ℝ))
    linarith

end Soundness

/-! ### The two sides of the Regime 2 bound -/

section Sides

theorem tGrid_zero : tGrid 0 = 0 := by simp [tGrid]

theorem tGrid_succ (k : ℕ) : tGrid (k + 1) - tGrid k = (tW k : ℚ) / 400 := by
  rcases k with _ | _ | _ | _ | k <;> norm_num [tGrid, tW]
  ring

theorem tGrid_mono : Monotone tGrid := by
  refine monotone_nat_of_le_succ fun k => ?_
  have := tGrid_succ k
  have : (0 : ℚ) ≤ (tW k : ℚ) / 400 := by positivity
  linarith

theorem tGrid_succ_pos (k : ℕ) : 0 < tGrid (k + 1) := by
  have h1 := tGrid_mono (Nat.le_add_left 1 k)
  have h2 : tGrid 1 = 1 / 400 := by simp [tGrid]
  rw [h2] at h1
  linarith

theorem vGrid_zero : vGrid 0 = 0 := by simp [vGrid]

theorem vGrid_succ (l : ℕ) : vGrid (l + 1) - vGrid l = ((fun _ : ℕ => (4 : ℕ)) l : ℚ) / 400 := by
  simp only [vGrid]
  push_cast
  ring

theorem tside {c : ℚ} (hc0 : 0 < c) {K : ℕ} (hK : tGrid (K + 1) ≤ 1019 / 250) {s : ℝ}
    (hs : 10 ^ 5 ≤ s) :
    ∑ t ∈ Ioc 0 ⌊((tGrid (K + 1) : ℚ) : ℝ) * s⌋₊,
        Real.log (psiR ((t : ℝ) / s) / ((c : ℝ) * (Tq : ℝ))) ≤
      s * (Real.log ((prodQ (tQ c) tW (K + 1) : ℚ) : ℝ) / 800) + errQ (tQ c) tK tW K ∧
      0 ≤ ((errQ (tQ c) tK tW K : ℚ) : ℝ) := by
  have hs0 : 0 < s := by linarith
  have hT : (0 : ℝ) < (c : ℝ) * (Tq : ℝ) := by
    have : (0 : ℝ) < c := by exact_mod_cast hc0
    have : (0 : ℝ) < (Tq : ℝ) := by norm_num [Tq]
    positivity
  have hmid : ∀ k < K + 1, 0 < ((tMid k : ℚ) : ℝ) ∧ ((tMid k : ℚ) : ℝ) ≤ 1019 / 250 := by
    intro k hk
    have h1 := tGrid_succ_pos k
    have h2 : 0 ≤ tGrid k := by
      have := tGrid_mono (Nat.zero_le k)
      rwa [tGrid_zero] at this
    have h3 := tGrid_mono (show k + 1 ≤ K + 1 by omega)
    have h4 : tGrid k ≤ tGrid (k + 1) := tGrid_mono k.le_succ
    constructor
    · have : 0 < tMid k := by unfold tMid; linarith
      exact_mod_cast this
    · have : tMid k ≤ 1019 / 250 := by unfold tMid; linarith
      have := (cast_le_const_iff (tMid k) (1019 / 250)).2 this
      push_cast at this
      exact this
  have hpsi : ∀ k < K + 1, 0 < psiR ((tMid k : ℚ) : ℝ) := fun k hk =>
    psiR_pos (hmid k hk).1 (hmid k hk).2
  have hQ : ∀ k < K + 1, 0 < tQ c k := by
    intro k hk
    have : (0 : ℝ) < ((tQ c k : ℚ) : ℝ) := by
      unfold tQ
      push_cast
      rw [psiQ_cast]
      have := hpsi k hk
      positivity
    exact_mod_cast this
  refine sum_cells_le_cert hs tGrid tW tGrid_zero tGrid_succ K _ (tQ c) tK hQ
    (fun k => dpsiR ((tMid k : ℚ) : ℝ) / psiR ((tMid k : ℚ) : ℝ)) ?_ ?_
  · intro k hk
    have hp := hpsi k (mem_range.1 hk)
    unfold tK
    push_cast
    rw [qabs_cast, dpsiQ_cast, psiQ_cast, abs_div, abs_of_pos hp]
  · intro k hk t ht
    have hk' := mem_range.1 hk
    rw [mem_Ioc] at ht
    have hu0 : (0 : ℝ) ≤ ((tGrid k : ℚ) : ℝ) := by
      have := tGrid_mono (Nat.zero_le k)
      rw [tGrid_zero] at this
      exact_mod_cast this
    have hu1 : (0 : ℝ) ≤ ((tGrid (k + 1) : ℚ) : ℝ) := by exact_mod_cast (tGrid_succ_pos k).le
    have ht1 : ((tGrid k : ℚ) : ℝ) * s < t := (Nat.floor_lt (mul_nonneg hu0 hs0.le)).1 ht.1
    have ht2 : (t : ℝ) ≤ ((tGrid (k + 1) : ℚ) : ℝ) * s :=
      (Nat.le_floor_iff (mul_nonneg hu1 hs0.le)).1 ht.2
    set v := (t : ℝ) / s with hv
    have hv0 : 0 < v := by
      rw [hv, lt_div_iff₀ hs0]
      nlinarith
    have hvK : v ≤ 1019 / 250 := by
      have h3 : ((tGrid (k + 1) : ℚ) : ℝ) ≤ 1019 / 250 := by
        have := (cast_le_const_iff (tGrid (k + 1)) (1019 / 250)).2
          ((tGrid_mono (show k + 1 ≤ K + 1 by omega)).trans hK)
        push_cast at this
        exact this
      rw [hv, div_le_iff₀ hs0]
      nlinarith
    have hpv := psiR_pos hv0 hvK
    set m := ((tMid k : ℚ) : ℝ) with hm
    have hpm := hpsi k hk'
    have hmid' : (((tGrid k : ℚ) : ℝ) + ((tGrid (k + 1) : ℚ) : ℝ)) / 2 = m := by
      rw [hm]
      unfold tMid
      push_cast
      ring
    rw [hmid']
    have hQc : ((tQ c k : ℚ) : ℝ) = (psiR m / ((c : ℝ) * (Tq : ℝ))) ^ 2 := by
      unfold tQ
      push_cast
      rw [psiQ_cast]
    rw [hQc, Real.log_pow, Real.log_div hpv.ne' hT.ne', Real.log_div hpm.ne' hT.ne']
    have h1 : Real.log (psiR v) - Real.log (psiR m) ≤ psiR v / psiR m - 1 := by
      rw [← Real.log_div hpv.ne' hpm.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hpv hpm)
    have h2 : psiR v / psiR m - 1 ≤ dpsiR m / psiR m * (v - m) := by
      rw [div_sub_one hpm.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpm]
      linarith [psiR_tangent v m]
    push_cast
    linarith

theorem vside {c : ℚ} (hc0 : 0 < c) (hc1 : c < 1) {s : ℝ} (hs : 10 ^ 5 ≤ s) (f : ℕ → ℝ)
    (hf : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ s → f j ≤ -Real.log (zR c ((j : ℝ) / s))) :
    ∑ j ∈ Ioc 0 ⌊((vGrid (99 + 1) : ℚ) : ℝ) * s⌋₊, f j ≤
        s * (Real.log ((prodQ (vQ c) (fun _ => 4) (99 + 1) : ℚ) : ℝ) / 800) +
          errQ (vQ c) (vK c) (fun _ => 4) 99 ∧
      0 ≤ ((errQ (vQ c) (vK c) (fun _ => 4) 99 : ℚ) : ℝ) := by
  have hs0 : 0 < s := by linarith
  have hc0' : (0 : ℝ) ≤ c := by exact_mod_cast hc0.le
  have hc1' : (c : ℝ) < 1 := by exact_mod_cast hc1
  have hzpos : ∀ l : ℕ, 0 < zQ c (vGrid l) := fun l => by
    have : (0 : ℝ) < ((zQ c (vGrid l) : ℚ) : ℝ) := by
      rw [zQ_cast]
      exact zR_pos hc0' hc1' (by unfold vGrid; push_cast; positivity)
    exact_mod_cast this
  have hQ : ∀ l < 99 + 1, 0 < vQ c l := fun l _ => by
    unfold vQ
    split_ifs
    · exact inv_pos.2 (mul_pos (hzpos l) (hzpos l))
    · exact inv_pos.2 (mul_pos (hzpos l) (hzpos (l + 1)))
  set κ : ℕ → ℝ := fun l => if l = 24 then 0 else
    (-Real.log (zR c ((vGrid (l + 1) : ℚ) : ℝ)) - -Real.log (zR c ((vGrid l : ℚ) : ℝ))) /
      (((vGrid (l + 1) : ℚ) : ℝ) - ((vGrid l : ℚ) : ℝ)) with hκdef
  have hw : ∀ l, ((vGrid (l + 1) : ℚ) : ℝ) - ((vGrid l : ℚ) : ℝ) = 1 / 100 := fun l => by
    unfold vGrid
    push_cast
    ring
  refine sum_cells_le_cert hs vGrid (fun _ => 4) vGrid_zero vGrid_succ 99 f (vQ c) (vK c) hQ κ
    ?_ ?_
  · intro l hl
    by_cases h24 : l = 24
    · simp [κ, vK, h24]
    · simp only [κ, vK, ite_eq_right h24]
      rw [hw l]
      have hp := hzpos l
      have hq := hzpos (l + 1)
      have e : (-Real.log (zR c ((vGrid (l + 1) : ℚ) : ℝ)) -
          -Real.log (zR c ((vGrid l : ℚ) : ℝ))) / (1 / 100) =
          100 * Real.log ((zQ c (vGrid l) / zQ c (vGrid (l + 1)) : ℚ) : ℝ) := by
        rw [Rat.cast_div, zQ_cast, zQ_cast, Real.log_div (by rw [← zQ_cast]; exact_mod_cast hp.ne')
          (by rw [← zQ_cast]; exact_mod_cast hq.ne')]
        ring
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
      have := abs_log_le_lamQ _ (div_pos hp hq)
      push_cast at this ⊢
      linarith
  · intro l hl t ht
    have hl' := mem_range.1 hl
    rw [mem_Ioc] at ht
    have hu0 : (0 : ℝ) ≤ ((vGrid l : ℚ) : ℝ) := by unfold vGrid; push_cast; positivity
    have hu1 : (0 : ℝ) ≤ ((vGrid (l + 1) : ℚ) : ℝ) := by unfold vGrid; push_cast; positivity
    have ht1 : ((vGrid l : ℚ) : ℝ) * s < t := (Nat.floor_lt (mul_nonneg hu0 hs0.le)).1 ht.1
    have ht2 : (t : ℝ) ≤ ((vGrid (l + 1) : ℚ) : ℝ) * s :=
      (Nat.le_floor_iff (mul_nonneg hu1 hs0.le)).1 ht.2
    have hq1 : ((vGrid (l + 1) : ℚ) : ℝ) ≤ 1 := by
      unfold vGrid
      push_cast
      have : ((l : ℝ) + 1) ≤ 100 := by exact_mod_cast (show l + 1 ≤ 100 by omega)
      linarith
    have ht0 : 1 ≤ t := by
      have : (0 : ℝ) < t := lt_of_le_of_lt (mul_nonneg hu0 hs0.le) ht1
      exact_mod_cast this
    have hts : (t : ℝ) ≤ s := by nlinarith
    refine (hf t ht0 hts).trans ?_
    set v := (t : ℝ) / s with hv
    have hpv : ((vGrid l : ℚ) : ℝ) ≤ v := by
      rw [hv, le_div_iff₀ hs0]
      linarith
    have hvq : v ≤ ((vGrid (l + 1) : ℚ) : ℝ) := by
      rw [hv, div_le_iff₀ hs0]
      linarith
    have hzp := zR_pos hc0' hc1' hu0
    have hzq := zR_pos hc0' hc1' hu1
    by_cases h24 : l = 24
    · have hQv : ((vQ c l : ℚ) : ℝ) = (zR c ((vGrid l : ℚ) : ℝ) * zR c ((vGrid l : ℚ) : ℝ))⁻¹ := by
        unfold vQ
        rw [ite_eq_left h24]
        push_cast
        rw [zQ_cast]
      simp only [κ, ite_eq_left h24, zero_mul, add_zero]
      rw [hQv, Real.log_inv, Real.log_mul hzp.ne' hzp.ne']
      have hz : zR c ((vGrid l : ℚ) : ℝ) ≤ zR c v := by
        unfold zR
        have := mul_le_mul_of_nonneg_left (ascR_anti hu0 hpv) hc0'
        have : c * ascR v / (1269 / 250) ≤ c * ascR ((vGrid l : ℚ) : ℝ) / (1269 / 250) :=
          div_le_div_of_nonneg_right this (by norm_num)
        linarith
      have := Real.log_le_log hzp hz
      linarith
    · have hQv : ((vQ c l : ℚ) : ℝ) =
          (zR c ((vGrid l : ℚ) : ℝ) * zR c ((vGrid (l + 1) : ℚ) : ℝ))⁻¹ := by
        unfold vQ
        rw [ite_eq_right h24]
        push_cast
        rw [zQ_cast, zQ_cast]
      simp only [κ, ite_eq_right h24]
      rw [hQv, Real.log_inv, Real.log_mul hzp.ne' hzq.ne']
      have hbr : ((vGrid (l + 1) : ℚ) : ℝ) * (1019 / 250) ≤ 1 ∨
          1 < ((vGrid l : ℚ) : ℝ) * (1019 / 250) := by
        unfold vGrid
        push_cast
        rcases lt_or_gt_of_ne h24 with h | h
        · left
          have : (l : ℝ) + 1 ≤ 24 := by exact_mod_cast (show l + 1 ≤ 24 by omega)
          nlinarith
        · right
          have : (25 : ℝ) ≤ l := by exact_mod_cast h
          nlinarith
      have hpq : ((vGrid l : ℚ) : ℝ) < ((vGrid (l + 1) : ℚ) : ℝ) := by linarith [hw l]
      have := neg_log_zR_chord hc0' hc1' hu0 hpq hpv hvq hbr
      linarith

end Sides

/-! ### Regime 2 from a certificate -/

section Regime2

theorem sum_Ioc_zero_eq_sum_range (f : ℕ → ℝ) (m : ℕ) :
    ∑ t ∈ Ioc 0 m, f t = ∑ i ∈ range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Ioc_succ_top (Nat.zero_le m), ih, sum_range_succ]

theorem prod_Ioc_zero_eq_prod_range (f : ℕ → ℝ) (m : ℕ) :
    ∏ t ∈ Ioc 0 m, f t = ∏ i ∈ range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_Ioc_succ_top (Nat.zero_le m), ih, prod_range_succ]

theorem tQ_pos {c : ℚ} (hc0 : 0 < c) {K : ℕ} (hK : tGrid (K + 1) ≤ 1019 / 250) :
    ∀ k < K + 1, 0 < tQ c k := by
  intro k hk
  have hm : tMid k ≤ tGrid (k + 1) := by
    unfold tMid
    linarith [tGrid_mono k.le_succ]
  have hm0 : 0 < tMid k := by
    unfold tMid
    have := tGrid_succ_pos k
    have := tGrid_mono (Nat.zero_le k)
    rw [tGrid_zero] at this
    linarith
  have hpos := psiR_pos (u := ((tMid k : ℚ) : ℝ)) (by exact_mod_cast hm0) (by
    have := (cast_le_const_iff (tMid k) (1019 / 250)).2
      (hm.trans ((tGrid_mono (show k + 1 ≤ K + 1 by omega)).trans hK))
    push_cast at this
    exact this)
  rw [← psiQ_cast] at hpos
  have h1 : 0 < psiQ (tMid k) := by exact_mod_cast hpos
  have hT : (0 : ℚ) < Tq := by norm_num [Tq]
  unfold tQ
  positivity

theorem vQ_pos {c : ℚ} (hc0 : 0 < c) (hc1 : c < 1) : ∀ l : ℕ, 0 < vQ c l := by
  have hc0' : (0 : ℝ) ≤ c := by exact_mod_cast hc0.le
  have hc1' : (c : ℝ) < 1 := by exact_mod_cast hc1
  have hz : ∀ l, 0 < zQ c (vGrid l) := fun l => by
    have : (0 : ℝ) < ((zQ c (vGrid l) : ℚ) : ℝ) := by
      rw [zQ_cast]
      exact zR_pos hc0' hc1' (by unfold vGrid; push_cast; positivity)
    exact_mod_cast this
  intro l
  unfold vQ
  split_ifs
  · exact inv_pos.2 (mul_pos (hz l) (hz l))
  · exact inv_pos.2 (mul_pos (hz l) (hz (l + 1)))

theorem one_le_qPlus (c xlo xhi : ℚ) : 1 ≤ qPlus c xlo xhi := by
  unfold qPlus
  split_ifs with h
  · exact one_le_pow₀ h
  · exact le_rfl

theorem log_certP {c : ℚ} (hc0 : 0 < c) (hc1 : c < 1) {K : ℕ}
    (hK : tGrid (K + 1) ≤ 1019 / 250) (xhi : ℚ) (ep : ℕ) :
    0 < certP c K xhi ep ∧ Real.log ((certP c K xhi ep : ℚ) : ℝ) =
      Real.log ((prodQ (tQ c) tW (K + 1) : ℚ) : ℝ) +
        Real.log ((prodQ (vQ c) (fun _ => 4) 100 : ℚ) : ℝ) +
          (ep : ℝ) * Real.log ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ) := by
  have h1 : 0 < prodQ (tQ c) tW (K + 1) := prodQ_pos _ _ _ (tQ_pos hc0 hK)
  have h2 : 0 < prodQ (vQ c) (fun _ => 4) 100 := prodQ_pos _ _ _ fun l _ => vQ_pos hc0 hc1 l
  have h3 : 0 < qPlus c (tGrid (K + 1)) xhi := lt_of_lt_of_le one_pos (one_le_qPlus _ _ _)
  have h1' : (0 : ℝ) < ((prodQ (tQ c) tW (K + 1) : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : (0 : ℝ) < ((prodQ (vQ c) (fun _ => 4) 100 : ℚ) : ℝ) := by exact_mod_cast h2
  have h3' : (0 : ℝ) < ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ) := by exact_mod_cast h3
  refine ⟨?_, ?_⟩
  · unfold certP
    positivity
  · unfold certP
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_pow,
      Real.log_mul (mul_pos h1' h2').ne' (pow_pos h3' _).ne', Real.log_mul h1'.ne' h2'.ne',
      Real.log_pow]

theorem certE_cast (c : ℚ) (K : ℕ) (xhi : ℚ) :
    ((certE c K xhi : ℚ) : ℝ) = ((errQ (tQ c) tK tW K : ℚ) : ℝ) +
      ((errQ (vQ c) (vK c) (fun _ => 4) 99 : ℚ) : ℝ) +
        ((logUB (qPlus c (tGrid (K + 1)) xhi) : ℚ) : ℝ) / 2 +
          ((logUB (((1 - c) ^ 2)⁻¹) : ℚ) : ℝ) / 2 := by
  unfold certE
  rw [Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_div, Rat.cast_div, Rat.cast_ofNat]

/-- The content side of Regime 2, including the partial range `(x_lo s, r]`. -/
theorem regime2_tpart {c : ℚ} (hc0 : 0 < c) {K : ℕ} {xhi : ℚ} {ep : ℕ}
    (hK : tGrid (K + 1) ≤ 1019 / 250) (hep : (ep : ℚ) = (xhi - tGrid (K + 1)) * 400)
    {s : ℝ} (hs : 10 ^ 5 ≤ s) {r : ℕ} (hr1 : ((tGrid (K + 1) : ℚ) : ℝ) * s ≤ r)
    (hr2 : (r : ℝ) ≤ (xhi : ℝ) * s) (hr3 : (r : ℝ) ≤ 1019 / 250 * s) :
    ∑ t ∈ Ioc 0 r, Real.log (psiR ((t : ℝ) / s) / ((c : ℝ) * (Tq : ℝ))) ≤
      s * (Real.log ((prodQ (tQ c) tW (K + 1) : ℚ) : ℝ) / 800) + errQ (tQ c) tK tW K +
        s * ((ep : ℝ) * Real.log ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ) / 800) +
          1 / 2 * Real.log ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ) := by
  have hs0 : 0 < s := by linarith
  have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hT : (0 : ℝ) < (c : ℝ) * (Tq : ℝ) := by
    have : (0 : ℝ) < (Tq : ℝ) := by norm_num [Tq]
    positivity
  have hx0pos : (0 : ℝ) < ((tGrid (K + 1) : ℚ) : ℝ) := by exact_mod_cast tGrid_succ_pos K
  have hR0r : ⌊((tGrid (K + 1) : ℚ) : ℝ) * s⌋₊ ≤ r := by
    have : (⌊((tGrid (K + 1) : ℚ) : ℝ) * s⌋₊ : ℝ) ≤ r :=
      (Nat.floor_le (by positivity)).trans hr1
    exact_mod_cast this
  have hqp1 : (1 : ℝ) ≤ ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ) := by
    exact_mod_cast one_le_qPlus c (tGrid (K + 1)) xhi
  have hL0 : 0 ≤ 1 / 2 * Real.log ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ) := by
    have := Real.log_nonneg hqp1
    positivity
  have hterm2 : ∀ t ∈ Ioc ⌊((tGrid (K + 1) : ℚ) : ℝ) * s⌋₊ r,
      Real.log (psiR ((t : ℝ) / s) / ((c : ℝ) * (Tq : ℝ))) ≤
        1 / 2 * Real.log ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ) := by
    intro t ht
    rw [mem_Ioc] at ht
    have ht1 : ((tGrid (K + 1) : ℚ) : ℝ) * s < t := (Nat.floor_lt (by positivity)).1 ht.1
    have ht2 : (t : ℝ) ≤ r := by exact_mod_cast ht.2
    have hv0 : ((tGrid (K + 1) : ℚ) : ℝ) ≤ (t : ℝ) / s := by rw [le_div_iff₀ hs0]; linarith
    have hv1 : (t : ℝ) / s ≤ xhi := by rw [div_le_iff₀ hs0]; linarith
    have hv2 : (t : ℝ) / s ≤ 1019 / 250 := by rw [div_le_iff₀ hs0]; linarith
    have hpv := psiR_pos (hx0pos.trans_le hv0) hv2
    have hmax := psiR_le_psiMaxR hv0 hv1
    have ha : psiR ((t : ℝ) / s) / ((c : ℝ) * (Tq : ℝ)) ≤
        ((psiMaxQ (tGrid (K + 1)) xhi / (c * Tq) : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_mul, psiMaxQ_cast]
      exact div_le_div_of_nonneg_right hmax hT.le
    have hlog := Real.log_le_log (div_pos hpv hT) ha
    unfold qPlus
    split_ifs with h
    · rw [Rat.cast_pow, Real.log_pow]
      push_cast at hlog ⊢
      linarith
    · have h' : ((psiMaxQ (tGrid (K + 1)) xhi / (c * Tq) : ℚ) : ℝ) ≤ 1 := by
        exact_mod_cast (not_le.1 h).le
      have := Real.log_nonpos ((div_pos hpv hT).le.trans ha) h'
      rw [Rat.cast_one, Real.log_one, mul_zero]
      linarith
  have hT2 : ∑ t ∈ Ioc ⌊((tGrid (K + 1) : ℚ) : ℝ) * s⌋₊ r,
      Real.log (psiR ((t : ℝ) / s) / ((c : ℝ) * (Tq : ℝ))) ≤
      s * ((ep : ℝ) * Real.log ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ) / 800) +
        1 / 2 * Real.log ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ) := by
    refine (sum_le_sum hterm2).trans ?_
    rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hR0r]
    have hep' : (ep : ℝ) = ((xhi : ℝ) - ((tGrid (K + 1) : ℚ) : ℝ)) * 400 := by
      have := congrArg (Rat.cast : ℚ → ℝ) hep
      push_cast at this
      exact this
    have hR0 : ((tGrid (K + 1) : ℚ) : ℝ) * s < ⌊((tGrid (K + 1) : ℚ) : ℝ) * s⌋₊ + 1 :=
      Nat.lt_floor_add_one _
    have hcount : (r : ℝ) - ⌊((tGrid (K + 1) : ℚ) : ℝ) * s⌋₊ ≤
        ((xhi : ℝ) - ((tGrid (K + 1) : ℚ) : ℝ)) * s + 1 := by linarith
    calc ((r : ℝ) - ⌊((tGrid (K + 1) : ℚ) : ℝ) * s⌋₊) *
          (1 / 2 * Real.log ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ))
        ≤ (((xhi : ℝ) - ((tGrid (K + 1) : ℚ) : ℝ)) * s + 1) *
          (1 / 2 * Real.log ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcount hL0
      _ = s * ((ep : ℝ) * Real.log ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ) / 800) +
          1 / 2 * Real.log ((qPlus c (tGrid (K + 1)) xhi : ℚ) : ℝ) := by
          rw [hep']
          ring
  obtain ⟨hT1, -⟩ := tside hc0 hK hs
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) hR0r]
  linarith

/-- The row side of Regime 2. -/
theorem regime2_vpart {c : ℚ} (hc0 : 0 < c) (hc1 : c < 1) {s : ℝ} (hs : 10 ^ 5 ≤ s) {δ : ℕ}
    (hδ : (δ : ℝ) ≤ s) (hδ1 : 1 ≤ δ) (y : ℕ → ℝ) (hy0 : ∀ i < δ, 0 ≤ y i)
    (hy1 : ∀ i < δ, y i ≤ 1)
    (hyA : ∀ i < δ, 1 ≤ i → y i ≤ ascR ((i : ℝ) / s) / (1269 / 250)) :
    ∑ i ∈ range δ, -Real.log (1 - (c : ℝ) * y i) ≤
      1 / 2 * Real.log ((((1 - c) ^ 2)⁻¹ : ℚ) : ℝ) +
        (s * (Real.log ((prodQ (vQ c) (fun _ => 4) (99 + 1) : ℚ) : ℝ) / 800) +
          errQ (vQ c) (vK c) (fun _ => 4) 99) := by
  have hs0 : 0 < s := by linarith
  have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hc1' : (c : ℝ) < 1 := by exact_mod_cast hc1
  set g : ℕ → ℝ := fun i => -Real.log (1 - (c : ℝ) * y i) with hg
  have hzi : ∀ i < δ, 0 < 1 - (c : ℝ) * y i ∧ 1 - (c : ℝ) * y i ≤ 1 := fun i hi => by
    have h1 := hy1 i hi
    have h0 := hy0 i hi
    constructor
    · nlinarith
    · nlinarith
  have hg0 : ∀ i < δ, 0 ≤ g i := fun i hi => by
    simp only [hg]
    have := Real.log_nonpos (hzi i hi).1.le (hzi i hi).2
    linarith
  set f : ℕ → ℝ := fun j => if j < δ then g j else 0 with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by
    simp only [hf]
    split_ifs with h
    · exact hg0 j h
    · exact le_rfl
  have hfle : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ s → f j ≤ -Real.log (zR c ((j : ℝ) / s)) := by
    intro j hj1 hjs
    have hv0 : (0 : ℝ) ≤ (j : ℝ) / s := by positivity
    have hv1 : (j : ℝ) / s ≤ 1 := by rw [div_le_one hs0]; exact hjs
    have hz := zR_pos hc0'.le hc1' hv0
    simp only [hf]
    split_ifs with h
    · simp only [hg]
      have hA := hyA j h hj1
      have : zR c ((j : ℝ) / s) ≤ 1 - (c : ℝ) * y j := by
        unfold zR
        have := mul_le_mul_of_nonneg_left hA hc0'.le
        have e : (c : ℝ) * (ascR ((j : ℝ) / s) / (1269 / 250)) =
            (c : ℝ) * ascR ((j : ℝ) / s) / (1269 / 250) := by ring
        linarith
      have := Real.log_le_log hz this
      linarith
    · have := Real.log_nonpos hz.le (zR_le_one hc0'.le hv1)
      linarith
  obtain ⟨hV, -⟩ := vside hc0 hc1 hs f hfle
  have hv100 : ((vGrid (99 + 1) : ℚ) : ℝ) = 1 := by norm_num [vGrid]
  rw [hv100, one_mul] at hV
  have hδs : δ - 1 ≤ ⌊s⌋₊ := by
    have : δ ≤ ⌊s⌋₊ := Nat.le_floor hδ
    omega
  have hrow : ∑ i ∈ range δ, g i ≤ g 0 + ∑ j ∈ Ioc 0 ⌊s⌋₊, f j := by
    obtain ⟨d, rfl⟩ : ∃ d, δ = d + 1 := ⟨δ - 1, by omega⟩
    rw [sum_range_succ', add_comm, sum_Ioc_zero_eq_sum_range]
    refine add_le_add_right ?_ _
    calc ∑ i ∈ range d, g (i + 1) = ∑ i ∈ range d, f (i + 1) :=
          sum_congr rfl fun i hi => by
            simp only [hf]
            rw [ite_eq_left (by have := mem_range.1 hi; omega)]
      _ ≤ ∑ i ∈ range ⌊s⌋₊, f (i + 1) :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => hf0 _
  have hg0' : g 0 ≤ 1 / 2 * Real.log ((((1 - c) ^ 2)⁻¹ : ℚ) : ℝ) := by
    simp only [hg]
    have h1 : 1 - (c : ℝ) ≤ 1 - (c : ℝ) * y 0 := by
      have := hy1 0 hδ1
      nlinarith [hy0 0 hδ1]
    have := Real.log_le_log (by linarith) h1
    rw [Rat.cast_inv, Rat.cast_pow, Rat.cast_sub, Rat.cast_one, Real.log_inv, Real.log_pow]
    push_cast
    linarith
  linarith

/-- **Regime 2 from a certificate**: if `cert c K xhi ep` holds, then for every `r` with
`tGrid (K + 1) ⋅ s ≤ r ≤ min(xhi, C_*) ⋅ s`, the logarithm of
`∏_{t ≤ r} ψ(t/s)/(c T) ∏_{i < δ} (1 - c y_i)⁻¹` is nonpositive. -/
theorem regime2_of_cert {c : ℚ} {K : ℕ} {xhi : ℚ} {ep : ℕ} (hcert : cert c K xhi ep = true)
    {s : ℝ} (hs : 10 ^ 5 ≤ s) {r : ℕ} (hr1 : ((tGrid (K + 1) : ℚ) : ℝ) * s ≤ r)
    (hr2 : (r : ℝ) ≤ (xhi : ℝ) * s) (hr3 : (r : ℝ) ≤ 1019 / 250 * s) {δ : ℕ}
    (hδ : (δ : ℝ) ≤ s) (hδ1 : 1 ≤ δ) (y : ℕ → ℝ) (hy0 : ∀ i < δ, 0 ≤ y i)
    (hy1 : ∀ i < δ, y i ≤ 1)
    (hyA : ∀ i < δ, 1 ≤ i → y i ≤ ascR ((i : ℝ) / s) / (1269 / 250)) :
    ∑ t ∈ Ioc 0 r, Real.log (psiR ((t : ℝ) / s) / ((c : ℝ) * (Tq : ℝ))) +
      ∑ i ∈ range δ, -Real.log (1 - (c : ℝ) * y i) ≤ 0 := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hK⟩, hep⟩, hP⟩ := hcert
  have hs0 : 0 < s := by linarith
  have hT := regime2_tpart hc0 hK hep hs hr1 hr2 hr3
  have hV := regime2_vpart hc0 hc1 hs hδ hδ1 y hy0 hy1 hyA
  obtain ⟨-, hEt⟩ := tside hc0 hK hs
  have hc0' : (0 : ℝ) ≤ c := by exact_mod_cast hc0.le
  have hc1' : (c : ℝ) < 1 := by exact_mod_cast hc1
  obtain ⟨-, hEv⟩ := vside hc0 hc1 hs (fun _ => 0) (fun j _ hjs => by
    have hv0 : (0 : ℝ) ≤ (j : ℝ) / s := by positivity
    have hv1 : (j : ℝ) / s ≤ 1 := by rw [div_le_one hs0]; exact hjs
    have := Real.log_nonpos (zR_pos hc0' hc1' hv0).le (zR_le_one hc0' hv1)
    linarith)
  obtain ⟨hPpos, hlogP⟩ := log_certP hc0 hc1 hK xhi ep
  have hE := certE_cast c K xhi
  set qp := qPlus c (tGrid (K + 1)) xhi with hqp
  have hqp1 : (1 : ℝ) ≤ (qp : ℝ) := by exact_mod_cast one_le_qPlus c (tGrid (K + 1)) xhi
  have hq1 : 1 / 2 * Real.log (qp : ℝ) ≤ ((logUB qp : ℚ) : ℝ) / 2 := by
    have := log_le_logUB qp (lt_of_lt_of_le one_pos (one_le_qPlus _ _ _))
    linarith
  have hc2 : (0 : ℚ) < ((1 - c) ^ 2)⁻¹ := by
    have : (0 : ℚ) < 1 - c := by linarith
    positivity
  have hq2 : 1 / 2 * Real.log ((((1 - c) ^ 2)⁻¹ : ℚ) : ℝ) ≤
      ((logUB (((1 - c) ^ 2)⁻¹) : ℚ) : ℝ) / 2 := by
    have := log_le_logUB _ hc2
    linarith
  have hlog1 : 0 ≤ Real.log (qp : ℝ) := Real.log_nonneg hqp1
  have hlog2 : 0 ≤ Real.log ((((1 - c) ^ 2)⁻¹ : ℚ) : ℝ) := by
    refine Real.log_nonneg ?_
    have h1 : ((1 : ℚ) : ℝ) ≤ ((((1 - c) ^ 2)⁻¹ : ℚ) : ℝ) := by
      refine Rat.cast_le.2 ?_
      rw [one_le_inv₀ (by positivity)]
      nlinarith
    simpa using h1
  have hE0 : 0 ≤ ((certE c K xhi : ℚ) : ℝ) := by
    rw [hE]
    linarith
  have hPle : Real.log ((certP c K xhi ep : ℚ) : ℝ) ≤
      -800 * ((certE c K xhi : ℚ) : ℝ) / 10 ^ 5 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((certP c K xhi ep : ℚ) : ℝ) by
      exact_mod_cast hPpos)
    have h2 : ((certP c K xhi ep : ℚ) : ℝ) ≤ 1 - 800 * ((certE c K xhi : ℚ) : ℝ) / 10 ^ 5 := by
      have := Rat.cast_le (K := ℝ) |>.2 hP
      rw [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_mul, Rat.cast_pow] at this
      norm_num at this ⊢
      linarith
    linarith
  have hmain : s * (Real.log ((certP c K xhi ep : ℚ) : ℝ) / 800) ≤
      -((certE c K xhi : ℚ) : ℝ) * (s / 10 ^ 5) := by
    have := mul_le_mul_of_nonneg_left hPle hs0.le
    linarith
  have hfin : -((certE c K xhi : ℚ) : ℝ) * (s / 10 ^ 5) + ((certE c K xhi : ℚ) : ℝ) ≤ 0 := by
    have : 1 ≤ s / 10 ^ 5 := by rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith
  rw [hlogP] at hmain
  linarith

end Regime2

/-! ### The single-row Naruse bound -/

section MainBound

/-- Regime 2 over all of `(√n / 10, C_* √n]`, by the five certificates. -/
theorem regime2_exists {s : ℝ} (hs : 10 ^ 5 ≤ s) {r : ℕ} (hr1 : s / 10 < r)
    (hr3 : (r : ℝ) ≤ 1019 / 250 * s) {δ : ℕ} (hδ : (δ : ℝ) ≤ s) (hδ1 : 1 ≤ δ) (y : ℕ → ℝ)
    (hy0 : ∀ i < δ, 0 ≤ y i) (hy1 : ∀ i < δ, y i ≤ 1)
    (hyA : ∀ i < δ, 1 ≤ i → y i ≤ ascR ((i : ℝ) / s) / (1269 / 250)) :
    ∃ c : ℚ, 0 < c ∧ c < 1 ∧
      ∑ t ∈ Ioc 0 r, Real.log (psiR ((t : ℝ) / s) / ((c : ℝ) * (Tq : ℝ))) +
        ∑ i ∈ range δ, -Real.log (1 - (c : ℝ) * y i) ≤ 0 := by
  have hs0 : 0 < s := by linarith
  by_cases h1 : (r : ℝ) ≤ 11 / 25 * s
  · refine ⟨52 / 125, by norm_num, by norm_num,
      regime2_of_cert cert_1 hs ?_ (by push_cast; linarith) hr3 hδ hδ1 y hy0 hy1 hyA⟩
    have : tGrid (7 + 1) = 1 / 10 := by norm_num [tGrid]
    rw [this]
    push_cast
    linarith
  by_cases h2 : (r : ℝ) ≤ 6 / 5 * s
  · refine ⟨81 / 100, by norm_num, by norm_num,
      regime2_of_cert cert_2 hs ?_ (by push_cast; linarith) hr3 hδ hδ1 y hy0 hy1 hyA⟩
    have : tGrid (24 + 1) = 11 / 25 := by norm_num [tGrid]
    rw [this]
    push_cast
    linarith
  by_cases h3 : (r : ℝ) ≤ 123 / 50 * s
  · refine ⟨927 / 1000, by norm_num, by norm_num,
      regime2_of_cert cert_3 hs ?_ (by push_cast; linarith) hr3 hδ hδ1 y hy0 hy1 hyA⟩
    have : tGrid (62 + 1) = 6 / 5 := by norm_num [tGrid]
    rw [this]
    push_cast
    linarith
  by_cases h4 : (r : ℝ) ≤ 76 / 25 * s
  · refine ⟨949 / 1000, by norm_num, by norm_num,
      regime2_of_cert cert_4 hs ?_ (by push_cast; linarith) hr3 hδ hδ1 y hy0 hy1 hyA⟩
    have : tGrid (125 + 1) = 123 / 50 := by norm_num [tGrid]
    rw [this]
    push_cast
    linarith
  · refine ⟨949 / 1000, by norm_num, by norm_num,
      regime2_of_cert cert_5 hs ?_ (by push_cast; linarith) hr3 hδ hδ1 y hy0 hy1 hyA⟩
    have : tGrid (154 + 1) = 76 / 25 := by norm_num [tGrid]
    rw [this]
    push_cast
    linarith

theorem sum_range_two_mul_cast (d : ℕ) : ∑ i ∈ range d, (2 * (i : ℝ)) = d * ((d : ℝ) - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem succ_mul_gSep {n : ℕ} {s : ℝ} (hs : 0 < s) (hn : (n : ℝ) = s ^ 2) (j : ℕ) :
    ((j : ℝ) + 1) * gSep n s j = n * psiR (((j : ℝ) + 1) / s) := by
  have ha : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  unfold gSep psiR
  have h1 : ((j : ℝ) + 1) * min s ((n : ℝ) / ((j : ℝ) + 1)) = min (((j : ℝ) + 1) * s) (s ^ 2) := by
    rw [mul_min_of_nonneg _ _ ha.le, hn, mul_div_cancel₀ _ ha.ne']
  have h2 : s ^ 2 * min (((j : ℝ) + 1) / s) 1 = min (((j : ℝ) + 1) * s) (s ^ 2) := by
    rw [mul_min_of_nonneg _ _ (sq_nonneg s), mul_one]
    congr 1
    field_simp
  rw [hn]
  have e : ((j : ℝ) + 1) * (1019 / 250 * s + min s (s ^ 2 / ((j : ℝ) + 1)) - ((j : ℝ) + 1)) =
      1019 / 250 * s * ((j : ℝ) + 1) + ((j : ℝ) + 1) * min s (s ^ 2 / ((j : ℝ) + 1)) -
        ((j : ℝ) + 1) ^ 2 := by ring
  rw [e, ← hn, h1, hn]
  have e2 : s ^ 2 * (1019 / 250 * (((j : ℝ) + 1) / s) + min (((j : ℝ) + 1) / s) 1 -
      (((j : ℝ) + 1) / s) ^ 2) = 1019 / 250 * s * ((j : ℝ) + 1) +
        s ^ 2 * min (((j : ℝ) + 1) / s) 1 - ((j : ℝ) + 1) ^ 2 := by
    field_simp
  rw [e2, h2]

/-- **Sharp single-row Naruse bound (`C_spike = 4.91`)**: for `n ≥ 10^10`, every
diagram `ν` with `0.999 n ≤ |ν| = N ≤ n`, `ν₁ ≤ C_* √n` (`C_* = 4.076`) and `ν'₁ ≤ √n`, and every
`1 ≤ r ≤ ν₁`, `f^{ν/(r)} / f^ν ≤ 4.91^r / r!`. -/
theorem skewSYTCount_row_div_le_0423 {n N : ℕ} (hn : 10 ^ 10 ≤ n)
    (hN1 : (999 : ℝ) / 1000 * n ≤ N) (hN2 : N ≤ n) (ν : YoungDiagram) (hν : ν.card = N)
    (hrow : (ν.rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * Real.sqrt n)
    (hcol : (ν.colLen 0 : ℝ) ≤ Real.sqrt n) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ ν.rowLen 0) :
    (skewSYTCount ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)) : ℝ) /
        (sytCount ν : ℝ) ≤ ((491 / 100 : ℝ) ^ r) / (r.factorial : ℝ) := by
  set s := Real.sqrt n with hsdef
  have hs : (10 : ℝ) ^ 5 ≤ s := by
    rw [hsdef, Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : ((10 ^ 10 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    linarith
  have hs0 : 0 < s := by linarith
  have hn' : (n : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hcard : ν.card ≤ n := hν ▸ hN2
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr3 : (r : ℝ) ≤ 1019 / 250 * s := (Nat.cast_le.2 hr2).trans hrow
  have hD := descFactorial_ge (N := ν.card) hs hn' (by rw [hν]; exact hN1) hr3
  set D : ℝ := (ν.card.descFactorial r : ℝ) with hDdef
  have hA : 0 < (9989 / 10000 * (n : ℝ)) ^ r := by
    have : (0 : ℝ) < n := by rw [hn']; positivity
    positivity
  have hD0 : 0 < D := lt_of_lt_of_le hA hD
  set δ := durfeeRank ν with hδdef
  have hδ : (δ : ℝ) ≤ s := durfeeRank_le_of_sq hs0.le hn' hcard
  have hδ1 : 1 ≤ δ := by
    have h00 : (0, 0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    exact lt_durfeeRank_of_mem h00
  set y := ySep ν s with hydef
  have hy0 : ∀ i < δ, 0 ≤ y i := fun i hi => ySep_nonneg hs0 hδ hi
  have hy1 : ∀ i < δ, y i ≤ 1 := fun i _ => ySep_le_one hs0 hrow i
  set G := ∏ j ∈ range r, gSep n s j with hGdef
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  rw [le_div_iff₀ hfac]
  -- the key reduction, for any `0 < c < 1`
  have hkey : ∀ c : ℝ, 0 < c → c < 1 →
      (skewSYTCount ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)) : ℝ) /
          (sytCount ν : ℝ) * (r.factorial : ℝ) ≤
        (r.factorial : ℝ) * (D⁻¹ * (G * (c⁻¹ ^ r * ∏ i ∈ range δ, (1 - c * y i)⁻¹))) := by
    intro c hc0 hc1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (skew_div_le_sep hs0 hn' hcard hrow hcol hr2 hc0 hc1) hfac.le
  by_cases hreg : (r : ℝ) ≤ s / 10
  · -- Regime 1
    have hG0 : 0 ≤ G := prod_nonneg fun j hj => gSep_nonneg hs0.le (by
      have : (j + 1 : ℕ) ≤ r := mem_range.1 hj
      have : ((j + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast this
      push_cast at this
      linarith)
    have hG : G ≤ (1269 / 250 * s) ^ r := by
      calc G ≤ ∏ _j ∈ range r, (1269 / 250 * s) :=
            prod_le_prod₀ (fun j hj => gSep_nonneg hs0.le (by
              have : (j + 1 : ℕ) ≤ r := mem_range.1 hj
              have : ((j + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast this
              push_cast at this
              linarith)) fun j _ => gSep_le j
        _ = (1269 / 250 * s) ^ r := by rw [prod_const, card_range]
    have hy00 : 0 < y 0 := by
      simp only [hydef, ySep, Nat.cast_zero, mul_zero, sub_zero]
      positivity
    have hp0 : 0 < ∑ i ∈ range δ, y i :=
      lt_of_lt_of_le hy00 (single_le_sum (fun i hi => hy0 i (mem_range.1 hi))
        (mem_range.2 hδ1))
    have hp : 1269 / 250 * s * ∑ i ∈ range δ, y i ≤ n + (s + 1) ^ 2 / 4 := by
      have e : ∀ i, 1269 / 250 * s * y i = (ν.rowLen i : ℝ) + s - 2 * i := fun i => by
        simp only [hydef, ySep]
        field_simp
      rw [mul_sum, sum_congr rfl (fun i _ => e i), sum_sub_distrib, sum_add_distrib, sum_const,
        card_range, nsmul_eq_mul, sum_range_two_mul_cast]
      have h1 : ∑ i ∈ range δ, (ν.rowLen i : ℝ) ≤ n := by
        have := (sum_rowLen_le_card ν δ).trans hcard
        exact_mod_cast this
      nlinarith [sq_nonneg (s + 1 - 2 * (δ : ℝ))]
    obtain ⟨c, hc0, hc1, hb⟩ := regime1_bound hs hn' hr1 hreg y hy0 hy1 hp0 hp G hG0 hG D hD
    exact (hkey c hc0 hc1).trans hb
  · -- Regime 2
    have hyA : ∀ i < δ, 1 ≤ i → y i ≤ ascR ((i : ℝ) / s) / (1269 / 250) :=
      fun i _ hi => ySep_le_ascR hs0 hn' hcard hrow hi
    obtain ⟨c, hc0, hc1, hlog⟩ := regime2_exists hs (not_le.1 hreg) hr3 hδ hδ1 y hy0 hy1 hyA
    have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
    have hc1' : (c : ℝ) < 1 := by exact_mod_cast hc1
    refine (hkey c hc0' hc1').trans ?_
    have hT : ((Tq : ℚ) : ℝ) = 491 / 100 * (9989 / 10000) := by norm_num [Tq]
    have hcT : (0 : ℝ) < (c : ℝ) * (Tq : ℝ) := by rw [hT]; positivity
    have hzi : ∀ i ∈ range δ, 0 < 1 - (c : ℝ) * y i := fun i hi => by
      have h1 := hy1 i (mem_range.1 hi)
      have h0 := hy0 i (mem_range.1 hi)
      nlinarith
    have hpsi : ∀ t ∈ Ioc 0 r, 0 < psiR ((t : ℝ) / s) := fun t ht => by
      rw [mem_Ioc] at ht
      have ht1 : (0 : ℝ) < t := by exact_mod_cast ht.1
      have ht2 : (t : ℝ) ≤ r := by exact_mod_cast ht.2
      exact psiR_pos (by positivity) (by rw [div_le_iff₀ hs0]; linarith)
    set A := ∏ t ∈ Ioc 0 r, (psiR ((t : ℝ) / s) / ((c : ℝ) * (Tq : ℝ))) with hAdef
    set B := ∏ i ∈ range δ, (1 - (c : ℝ) * y i)⁻¹ with hBdef
    have hA0 : 0 ≤ A := prod_nonneg fun t ht => (div_pos (hpsi t ht) hcT).le
    have hB0 : 0 ≤ B := prod_nonneg fun i hi => (inv_pos.2 (hzi i hi)).le
    have hAB : A * B ≤ 1 := by
      have e1 : A = Real.exp (∑ t ∈ Ioc 0 r,
          Real.log (psiR ((t : ℝ) / s) / ((c : ℝ) * (Tq : ℝ)))) := by
        rw [Real.exp_sum]
        exact prod_congr rfl fun t ht => (Real.exp_log (div_pos (hpsi t ht) hcT)).symm
      have e2 : B = Real.exp (∑ i ∈ range δ, -Real.log (1 - (c : ℝ) * y i)) := by
        rw [Real.exp_sum]
        refine prod_congr rfl fun i hi => ?_
        rw [Real.exp_neg, Real.exp_log (hzi i hi)]
      rw [e1, e2, ← Real.exp_add]
      exact Real.exp_le_one_iff.2 hlog
    -- `r! G = n^r ∏ ψ(t/s) = n^r (c T)^r A`
    have hfacG : (r.factorial : ℝ) * G = (n : ℝ) ^ r * (((c : ℝ) * (Tq : ℝ)) ^ r * A) := by
      have h1 : (r.factorial : ℝ) * G = ∏ j ∈ range r, (((j : ℝ) + 1) * gSep n s j) := by
        rw [hGdef, prod_mul_distrib, ← Finset.prod_range_add_one_eq_factorial]
        push_cast
        rfl
      have h2 : ∏ j ∈ range r, (((j : ℝ) + 1) * gSep n s j) =
          ∏ t ∈ Ioc 0 r, ((n : ℝ) * psiR ((t : ℝ) / s)) := by
        rw [prod_Ioc_zero_eq_prod_range]
        refine prod_congr rfl fun j _ => ?_
        rw [succ_mul_gSep hs0 hn' j]
        push_cast
        rfl
      have h3 : ∏ t ∈ Ioc 0 r, ((n : ℝ) * psiR ((t : ℝ) / s)) =
          (n : ℝ) ^ r * (((c : ℝ) * (Tq : ℝ)) ^ r * A) := by
        rw [prod_mul_distrib, prod_const, Nat.card_Ioc, Nat.sub_zero, hAdef, prod_div_distrib,
          prod_const, Nat.card_Ioc, Nat.sub_zero, mul_div_cancel₀ _ (pow_pos hcT r).ne']
      rw [h1, h2, h3]
    have hcpos : (0 : ℝ) < (c : ℝ) ^ r := pow_pos hc0' r
    calc (r.factorial : ℝ) * (D⁻¹ * (G * ((c : ℝ)⁻¹ ^ r * B)))
        = D⁻¹ * ((n : ℝ) ^ r * (((c : ℝ) * (Tq : ℝ)) ^ r * A) * ((c : ℝ)⁻¹ ^ r * B)) := by
          rw [← hfacG]
          ring
      _ = D⁻¹ * ((491 / 100 * (9989 / 10000 * (n : ℝ))) ^ r * (A * B)) := by
          have hc' : (c : ℝ) ^ r * ((c : ℝ) ^ r)⁻¹ = 1 := mul_inv_cancel₀ hcpos.ne'
          congr 1
          calc (n : ℝ) ^ r * (((c : ℝ) * (Tq : ℝ)) ^ r * A) * ((c : ℝ)⁻¹ ^ r * B)
              = ((c : ℝ) ^ r * ((c : ℝ) ^ r)⁻¹) *
                  ((491 / 100 * (9989 / 10000 * (n : ℝ))) ^ r * (A * B)) := by
                rw [hT, mul_pow, mul_pow, inv_pow, mul_pow, mul_pow]
                ring
            _ = (491 / 100 * (9989 / 10000 * (n : ℝ))) ^ r * (A * B) := by rw [hc', one_mul]
      _ ≤ ((9989 / 10000 * (n : ℝ)) ^ r)⁻¹ *
          ((491 / 100 * (9989 / 10000 * (n : ℝ))) ^ r * (A * B)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hA hD) (by positivity)
      _ = (((9989 / 10000 * (n : ℝ)) ^ r)⁻¹ * (9989 / 10000 * (n : ℝ)) ^ r) *
            ((491 / 100) ^ r * (A * B)) := by
          rw [mul_pow (491 / 100 : ℝ)]
          ring
      _ = (491 / 100) ^ r * (A * B) := by rw [inv_mul_cancel₀ hA.ne', one_mul]
      _ ≤ (491 / 100) ^ r := by
          have : (0 : ℝ) ≤ (491 / 100) ^ r := by positivity
          nlinarith

end MainBound

/-! ### The spike bound with `C_spike = 4.91` -/

section Spike

theorem ofPartition_indiscrete_zero :
    YoungDiagram.ofPartition (Nat.Partition.indiscrete 0) = ⊥ := by
  ext c
  rw [YoungDiagram.cells_bot]
  simp only [YoungDiagram.mem_cells, mem_ofPartition_indiscrete, Finset.notMem_empty, iff_false]
  omega

theorem skewSYTCount_bot (ν : YoungDiagram) : skewSYTCount ν ⊥ = sytCount ν := by
  have h := sum_excitedDiagrams_mul_sytCount ν ⊥
  rw [excitedDiagrams_bot, sum_singleton, prod_empty, one_mul] at h
  have h0 : (⊥ : YoungDiagram).card = 0 := by
    rw [YoungDiagram.card, YoungDiagram.cells_bot, card_empty]
  rw [h0, Nat.descFactorial_zero, Nat.cast_one, mul_one] at h
  exact_mod_cast h.symm

/-- **One-step bound** with `C_spike = 4.91`: the total strip coefficient for strips of length
`N - m` is at most `4.91^{N-m} / (N-m)!`. -/
theorem re_sum_stripCoeff_le_0423 {n N : ℕ} (hn : 10 ^ 10 ≤ n) (hN1 : (999 : ℝ) / 1000 * n ≤ N)
    (hN2 : N ≤ n) (ν : Nat.Partition N)
    (hrow : ((YoungDiagram.ofPartition ν).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * Real.sqrt n)
    (hcol : ((YoungDiagram.ofPartition ν).colLen 0 : ℝ) ≤ Real.sqrt n) {m : ℕ} (hm : m ≤ N) :
    (∑ α : Nat.Partition m, stripCoeff ν α).re ≤
      (491 / 100 : ℝ) ^ (N - m) / ((N - m).factorial : ℝ) := by
  by_cases hr : N - m ≤ (YoungDiagram.ofPartition ν).rowLen 0
  · rw [sum_stripCoeff_eq_skewSYTCount hm ν]
    have hre : ((skewSYTCount (YoungDiagram.ofPartition ν)
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete (N - m))) : ℂ) /
          (sytCount (YoungDiagram.ofPartition ν) : ℂ)).re =
        (skewSYTCount (YoungDiagram.ofPartition ν)
          (YoungDiagram.ofPartition (Nat.Partition.indiscrete (N - m))) : ℝ) /
            (sytCount (YoungDiagram.ofPartition ν) : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rw [hre]
    rcases Nat.eq_zero_or_pos (N - m) with h0 | hpos
    · rw [h0, ofPartition_indiscrete_zero, skewSYTCount_bot, div_self (Nat.cast_ne_zero.2
        (sytCount_pos _).ne')]
      simp
    · exact skewSYTCount_row_div_le_0423 hn hN1 hN2 _ (YoungDiagram.card_ofPartition ν) hrow hcol
        hpos hr
  · have h0 : ∑ α : Nat.Partition m, stripCoeff ν α = 0 :=
      sum_eq_zero fun α _ => by
        by_contra h0
        exact hr (stripCoeff_ne_zero ν α h0).2.2.2
    rw [h0, Complex.zero_re]
    positivity

/-- **Backward induction over the colours** with the one-step bound in `paper/paper.tex`. -/
theorem spikeSum_re_le_0423 {n R : ℕ} (hn : 10 ^ 10 ≤ n)
    (hR : (R : ℝ) ≤ (1019 / 250 : ℝ) * Real.sqrt n) :
    ∀ (k N : ℕ) (ν : Nat.Partition N) (ρ : Fin k → ℝ), (∀ i, 0 ≤ ρ i) →
      (YoungDiagram.ofPartition ν).rowLen 0 ≤ R →
      ((YoungDiagram.ofPartition ν).colLen 0 : ℝ) ≤ Real.sqrt n → N ≤ n →
      (999 : ℝ) / 1000 * n + k * R ≤ N →
      (spikeSum ν (Matrix.diagonal fun i => (ρ i : ℂ))).re ≤
        Real.exp (491 / 100 * ∑ i, ρ i) := by
  intro k
  induction k with
  | zero =>
    intro N ν ρ _ _ _ _ _
    rw [spikeSum_fin_zero]
    simp
  | succ k ih =>
    intro N ν ρ hρ hRν hcol hNn hN
    set C : ℝ := 491 / 100 with hC
    set t := ρ (Fin.last k) with ht
    set E := Real.exp (C * ∑ i : Fin k, ρ (Fin.castSucc i)) with hE
    have hC0 : 0 ≤ C := by norm_num [hC]
    have ht0 : 0 ≤ t := hρ _
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hN1 : (999 : ℝ) / 1000 * n ≤ N := by
      push_cast at hN
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hrowν : ((YoungDiagram.ofPartition ν).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * Real.sqrt n :=
      (Nat.cast_le.2 hRν).trans hR
    have hterm : ∀ m ∈ Finset.range (N + 1),
        ((ρ (Fin.last k) : ℂ) ^ (N - m) * ∑ α : Nat.Partition m, stripCoeff ν α *
          spikeSum α (Matrix.diagonal ((fun i => (ρ i : ℂ)) ∘ Fin.castSucc))).re ≤
          (C * t) ^ (N - m) / ((N - m).factorial : ℝ) * E := by
      intro m hm
      have hmN : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_sum]
      simp_rw [re_stripCoeff_mul]
      have hgood : ∀ α : Nat.Partition m,
          (stripCoeff ν α).re *
            (spikeSum α (Matrix.diagonal ((fun i => (ρ i : ℂ)) ∘ Fin.castSucc))).re ≤
            (stripCoeff ν α).re * E := by
        intro α
        by_cases h0 : stripCoeff ν α = 0
        · rw [h0, Complex.zero_re, zero_mul, zero_mul]
        · obtain ⟨-, h1, h2, h3⟩ := stripCoeff_ne_zero ν α h0
          refine mul_le_mul_of_nonneg_left ?_ (stripCoeff_re_nonneg ν α)
          refine ih m α (fun i => ρ (Fin.castSucc i)) (fun i => hρ _) (h1.trans hRν)
            ((Nat.cast_le.2 h2).trans hcol) (hmN.trans hNn) ?_
          have h4 : N ≤ m + R := by omega
          have h5 : (N : ℝ) ≤ m + R := by exact_mod_cast h4
          push_cast at hN
          linarith
      calc t ^ (N - m) * ∑ α : Nat.Partition m, (stripCoeff ν α).re *
            (spikeSum α (Matrix.diagonal ((fun i => (ρ i : ℂ)) ∘ Fin.castSucc))).re
          ≤ t ^ (N - m) * ((∑ α : Nat.Partition m, stripCoeff ν α).re * E) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 _)
            rw [Complex.re_sum, Finset.sum_mul]
            exact Finset.sum_le_sum fun α _ => hgood α
        _ ≤ t ^ (N - m) * (C ^ (N - m) / ((N - m).factorial : ℝ) * E) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
              (pow_nonneg ht0 _)
            exact re_sum_stripCoeff_le_0423 hn hN1 hNn ν hrowν hcol hmN
        _ = (C * t) ^ (N - m) / ((N - m).factorial : ℝ) * E := by
            rw [mul_pow]
            ring
    rw [spikeSum_diagonal_succ (fun i => (ρ i : ℂ)) ν, Complex.re_sum]
    calc ∑ m ∈ Finset.range (N + 1), ((ρ (Fin.last k) : ℂ) ^ (N - m) *
          ∑ α : Nat.Partition m, stripCoeff ν α *
            spikeSum α (Matrix.diagonal ((fun i => (ρ i : ℂ)) ∘ Fin.castSucc))).re
        ≤ ∑ m ∈ Finset.range (N + 1), (C * t) ^ (N - m) / ((N - m).factorial : ℝ) * E :=
          Finset.sum_le_sum hterm
      _ = (∑ r ∈ Finset.range (N + 1), (C * t) ^ r / (r.factorial : ℝ)) * E := by
          rw [← Finset.sum_mul]
          congr 1
          rw [← Finset.sum_range_reflect (fun r => (C * t) ^ r / (r.factorial : ℝ)) (N + 1)]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show N + 1 - 1 - m = N - m by omega]
      _ ≤ Real.exp (C * t) * E :=
          mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by positivity) _)
            (Real.exp_pos _).le
      _ = Real.exp (C * ∑ i, ρ i) := by
          rw [hE, ← Real.exp_add, Fin.sum_univ_castSucc, ← ht]
          congr 1
          ring

open scoped ComplexOrder Matrix in
/-- **Sharp rank-`k` spike bound (`C_spike = 4.91`)**: for `n ≥ 10^10`, every `p ⊢ n` with
`p₁ ≤ C_* √n` (`C_* = 4.076`) and `p'₁ ≤ √n`, and every PSD `Q` with `rank(Q) p₁ ≤ n / 1000`,
`Re I_p(1 + Q) ≤ exp(4.91 tr Q)`. -/
theorem normImmanant_one_add_spike_le_0423 {n : ℕ} (hn : 10 ^ 10 ≤ n) (p : Nat.Partition n)
    (hp1 : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * Real.sqrt n)
    (hp2 : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ Real.sqrt n)
    (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : Q.PosSemidef)
    (hk : Q.rank * (YoungDiagram.ofPartition p).rowLen 0 ≤ n / 1000) :
    (normImmanant p (1 + Q)).re ≤ Real.exp ((491 / 100 : ℝ) * Q.trace.re) := by
  obtain ⟨W, hW⟩ := exists_rank_factor hQ
  obtain ⟨V, ρ, hρ, hVW, hV⟩ := exists_diagonal_factor W
  rw [hW, ← hVW]
  have h1 := (Complex.le_def.1 (normImmanant_one_add_le_prefixSum p V)).1
  rw [← spikeSum_eq_prefixSum, hV] at h1
  have htr : (Vᴴ * V).trace.re = ∑ i, ρ i := by
    rw [Matrix.trace_mul_comm, hV, Matrix.trace_diagonal, Complex.re_sum]
    simp
  rw [htr]
  refine h1.trans (spikeSum_re_le_0423 hn hp1 Q.rank n p ρ hρ le_rfl hp2 le_rfl ?_)
  have h2 : ((Q.rank * (YoungDiagram.ofPartition p).rowLen 0 : ℕ) : ℝ) ≤ ((n / 1000 : ℕ) : ℝ) :=
    Nat.cast_le.2 hk
  have h3 : ((n / 1000 : ℕ) : ℝ) ≤ (n : ℝ) / 1000 := Nat.cast_div_le
  push_cast at h2
  linarith

end Spike

end Lieb
