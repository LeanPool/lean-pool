/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedDeficit
public import LeanPool.FonDerFlaass.AllOrders.Nesting
public import LeanPool.FonDerFlaass.MultipleOfThree.Ferrers
public import Mathlib.Tactic.IntervalCases

/-!
# Complete classification of extremizers with complete multipartite shadow

For every order `N ≥ 7` and every oriented graph with no induced directed four-cycle `G` on `N`
vertices,
having a complete multipartite undirected shadow and attaining the exact bound
`2 |FDF(G)| = fdfExactBound2 N` holds if and only if `G` has exactly three
nonempty independent classes `A, B, C` whose ordered size offsets from `⌈N / 3⌉`
belong to the finite residue - class table `sizePatterns`, and whose out - degree
dispersion `deficit G univ ⌈N / 3⌉` equals `2` when `|C| = ⌈N / 3⌉ - 2` and `0`
otherwise (`multipartite_equality_iff`).
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type} {N : ℕ}

open scoped Classical in
private theorem qsum_one_side (G : V → V → Prop) (A B : Finset V) (r : ℤ)
    (ho : oriented G) (hc : clean G) (hd : Disjoint A B)
    (hr : 2 ≤ r) (ha : r ≤ (A.card : ℤ)) (h0 : arcs G B = 0) :
    3 * qsum G (A ∪ B) r ≥ r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * err G A B := by
  obtain ⟨e, he⟩ := globalSortedEnum A (fun a => deg G B a + fMiss G B a)
  let idx := globalIdx A e
  have hnon : 0 ≤ r := by omega
  have hR : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hnon
  have hrN : 1 ≤ r.toNat := by omega
  have haN : r.toNat ≤ A.card := by omega
  have hget (a : V) (ha : a ∈ A) : idx a = (e.symm ⟨a, ha⟩).val := by
    simp [idx, globalIdx, ha]
  have hinj : Set.InjOn idx (A : Set V) := by
    intro a aA b bA hab
    rw [hget a aA, hget b bA] at hab
    have hh := e.symm.injective (Fin.ext hab)
    exact congrArg Subtype.val hh
  have hidx (a : V) (aA : a ∈ A) : idx a < A.card := by
    rw [hget a aA]
    exact (e.symm ⟨a, aA⟩).isLt
  have hmono (a : V) (aA : a ∈ A) (b : V) (bA : b ∈ A) (h : idx a < idx b) :
      deg G B a + fMiss G B a ≤ deg G B b + fMiss G B b := by
    rw [hget a aA, hget b bA] at h
    have hh := he (show e.symm ⟨a, aA⟩ ≤ e.symm ⟨b, bA⟩ from Nat.le_of_lt h)
    simpa only [Equiv.apply_symm_apply] using hh
  have hass := ferrers_assemble G A B idx r.toNat ho hc hd h0 hrN haN hinj hidx
    (ferrers_sorted_prefix_card A e) hmono (ferrers_cut_sum_eq G A B e r.toNat haN ho)
  rwa [hR] at hass

open scoped Classical in
private theorem independent_core (G : V → V → Prop) (A B C : Finset V) (n r : ℤ)
    (ho : oriented G) (hc : clean G) (hd : Disjoint A B) (hu : Disjoint (A ∪ B) C)
    (hC : (C.card : ℤ) = n - r) (hr : 2 ≤ r) (ha : r ≤ (A.card : ℤ))
    (hA : arcs G A = 0) (hB : arcs G B = 0) (hm : miss G A B = 0) :
    r * (r - 1) * (2 * r - 1) ≤ 3 * deficit G (A ∪ B ∪ C) n := by
  have he := qsum_one_side G A B r ho hc hd hr ha hB
  rw [err, hA, hB, hm] at he
  have h := qsum_le_deficit G (A ∪ B) C n r hu hC.le
  linarith only [h, he]

open scoped Classical in
private def flatWeight (n u : ℤ) : ℤ := u * (3 * n - u)

open scoped Classical in
private theorem flat_sum (G : V → V → Prop) (S : Finset V) (ho : oriented G)
    (hf : coordFlat G S) (n t : ℤ) (hN : (S.card : ℤ) = 3 * n - t) :
    shadow3 G S n = (∑ v ∈ S, flatWeight n (coordClass G S v).card) -
      t * (3 * n - t) ^ 2 - 6 * n * (n - t) ^ 2 := by
  have he : (∑ v ∈ S, flatWeight n (coordClass G S v).card) =
      (S.card : ℤ) * ((3 * n - t) * t) + (3 * n - 2 * t) * links G S S - squares (adj G) S := by
    calc
      _ = ∑ v ∈ S, ((3 * n - t) * t + (3 * n - 2 * t) * deg (adj G) S v - (deg
        (adj G) S v) ^ 2) := by
        refine sum_congr rfl fun v _ => ?_
        rw [flatWeight, coord_class_card, hN]
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        rfl
  rw [he, shadow3, h3, coord_flat_tri G S hf, links_diag ho, hN]
  ring

open scoped Classical in
private theorem flatWeight_mono {n u v : ℤ} (hu : u ≤ v) (hv : u + v ≤ 3 * n) :
    flatWeight n u ≤ flatWeight n v := by
  unfold flatWeight
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

open scoped Classical in
private theorem flat_bounds (G : V → V → Prop) (S : Finset V) (ho : oriented G)
    (hf : coordFlat G S) (n t : ℤ) (ht : 0 ≤ t) (hN : (S.card : ℤ) = 3 * n - t)
    (A B C : Finset V) (hd : Disjoint A B) (hu : Disjoint (A ∪ B) C)
    (hs : S = A ∪ B ∪ C) (x y c : ℤ)
    (ha : (A.card : ℤ) = n - t + x) (hb : (B.card : ℤ) = n - t + y) (hc : (C.card : ℤ) = c)
    (hA : ∀ u ∈ A, coordClass G S u = A)
    (hB : ∀ u ∈ B, coordClass G S u = B)
    (hC : ∀ u ∈ C, (coordClass G S u).card ≤ C.card ∧ (coordClass G S u).card ≤ B.card) :
    shadow3 G S n ≤ 3 * (n - c - t) * x * y ∧
    shadow3 G S n ≤ 3 * (n - c - t) * x * y - c * (c - (n - t + y)) * (n + x) := by
  have hsize := hN
  rw [hs, card_union_of_disjoint hu, card_union_of_disjoint hd] at hsize
  have hc' : c = n + t - x - y := by omega
  let f (v : V) := flatWeight n (coordClass G S v).card
  have hw (T : Finset V) (hT : ∀ u ∈ T, coordClass G S u = T) :
      ∑ u ∈ T, f u = (T.card : ℤ) * flatWeight n T.card := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun u hu => by simp only [f, hT u hu]
  have hS : ∑ u ∈ S, f u = (n - t + x) * flatWeight n (n - t + x) +
      (n - t + y) * flatWeight n (n - t + y) + ∑ u ∈ C, f u := by
    rw [hs, sum_union hu, sum_union hd, hw A hA, hw B hB, ha, hb]
  have hc1 : ∑ u ∈ C, f u ≤ c * flatWeight n c := by
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro u h
    obtain ⟨h1, h2⟩ := hC u h
    apply flatWeight_mono <;> omega
  have hc2 : ∑ u ∈ C, f u ≤ c * flatWeight n (n - t + y) := by
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro u h
    obtain ⟨h1, h2⟩ := hC u h
    apply flatWeight_mono <;> omega
  rw [flat_sum G S ho hf n t hN]
  dsimp [f] at hS hc1 hc2
  rw [hS]
  rw [hc'] at hc1 hc2 ⊢
  unfold flatWeight at hc1 hc2 ⊢
  constructor
  · linarith only [hc1]
  · linarith only [hc2]

open scoped Classical in
private theorem flat_witness [Fintype V] (G : V → V → Prop) (ho : oriented G)
    (hf : coordFlat G univ) (hpos : 0 < arcs G univ) :
    ∃ A B C : Finset V, univ = A ∪ B ∪ C ∧ Disjoint A B ∧ Disjoint (A ∪ B) C ∧
      1 ≤ B.card ∧ B.card ≤ A.card ∧ arcs G A = 0 ∧ arcs G B = 0 ∧ miss G A B = 0 ∧
      (∀ u ∈ A, coordClass G univ u = A) ∧ (∀ u ∈ B, coordClass G univ u = B) ∧
      (∀ u ∈ C, (coordClass G univ u).card ≤ C.card ∧ (coordClass G univ u).card ≤ B.card) := by
  let S : Finset V := univ
  let sizeAt (v : V) := (coordClass G S v).card
  have hs : S.Nonempty := by
    by_contra h
    change 0 < arcs G S at hpos
    simp [arcs, not_nonempty_iff_eq_empty.mp h] at hpos
  obtain ⟨a, ha, ham⟩ := exists_max_image S sizeAt hs
  let A := coordClass G S a
  have hA : arcs G A = 0 := coord_class_arcs hf ha
  have hw : (S \ A).Nonempty := by
    by_contra hn
    have e := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
    have he : S = A := Subset.antisymm e (filter_subset _ _)
    change 0 < arcs G S at hpos
    rw [he, hA] at hpos
    omega
  obtain ⟨b, hb, hbm⟩ := exists_max_image _ sizeAt hw
  let B := coordClass G S b
  let C := S \ (A ∪ B)
  have hb' := (mem_sdiff.mp hb).1
  have hBw : B ⊆ S \ A := coord_class_out hf ha hb
  have hd : Disjoint A B := (sdiff_disjoint.mono_left hBw).symm
  have hsA : A ⊆ S := filter_subset _ _
  have hsB : B ⊆ S := filter_subset _ _
  have hbs : b ∈ B := mem_filter.mpr ⟨hb', (adj_symm0 ho).1 b⟩
  refine ⟨A, B, C, (union_sdiff_of_subset (union_subset hsA hsB)).symm, hd,
    sdiff_disjoint.symm, card_pos.mpr ⟨b, hbs⟩, ham b hb', hA, coord_class_arcs hf hb', ?_,
    fun _ hu => coord_class_eq hf ha hu, fun _ hu => coord_class_eq hf hb' hu, ?_⟩
  · refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    have hh : ¬¬adj G u v := by
      intro hn
      have he : v ∈ coordClass G S u := mem_filter.mpr ⟨hsB hv, hn⟩
      rw [coord_class_eq hf ha hu] at he
      exact disjoint_left.mp hd he hv
    exact ite_eq_right hh
  intro u hu
  obtain ⟨hus, hu'⟩ := mem_sdiff.mp hu
  have hua : u ∈ S \ A := mem_sdiff.mpr ⟨hus, fun h => hu' (mem_union_left B h)⟩
  have hub : u ∈ S \ B := mem_sdiff.mpr ⟨hus, fun h => hu' (mem_union_right A h)⟩
  refine ⟨card_le_card ?_, hbm u hua⟩
  intro v hv
  have va := mem_sdiff.mp (coord_class_out hf ha hua hv)
  have vb := mem_sdiff.mp (coord_class_out hf hb' hub hv)
  exact mem_sdiff.mpr ⟨va.1, fun h => (mem_union.mp h).elim va.2 vb.2⟩

open scoped Classical in
private theorem size_three (S A B C : Finset V)
    (h : S = A ∪ B ∪ C) (hd : Disjoint A B) (hu : Disjoint (A ∪ B) C) :
    S.card = A.card + B.card + C.card := by
  rw [h, card_union_of_disjoint hu, card_union_of_disjoint hd]

open scoped Classical in
private theorem fdf_zero_of_no_arcs (G : Fin N → Fin N → Prop)
    (h0 : arcs G univ = 0) : (FDF N G).card = 0 := by
  have hno : ∀ u v : Fin N, ¬G u v := by
    intro u v huv
    have hge : bit (G u v) ≤ deg G univ u :=
      single_le_sum (f := fun w => bit (G u w)) (fun _ _ => bit_nonneg _) (mem_univ v)
    rw [bit, ite_eq_left huv] at hge
    have hge' : deg G univ u ≤ arcs G univ :=
      single_le_sum (f := fun w => deg G univ w) (fun _ _ => deg_nonneg _ _ _) (mem_univ u)
    omega
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨hcard, hgood⟩ := mem_filter.mp he
  have h3 : e.card = 3 := (mem_powersetCard.mp hcard).2
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < e.card)
  obtain ⟨v, _, h | h⟩ := hgood.1 u hu
  · exact hno u v h
  · exact hno v u h

open scoped Classical in
private theorem residue_product (r t x y : ℤ) (ht : t = 1 ∨ t = 2)
    (hr : 2 ≤ r) (hxy : x + y = r + t) :
    3 * ((r - t) * x * y + t * (t - 1)) ≤ r * (r - 1) * (2 * r - 1) := by
  have hab : 4 * x * y ≤ (r + t) ^ 2 := by rw [← hxy]; nlinarith [sq_nonneg (x - y)]
  have h := mul_le_mul_of_nonneg_left hab (show 0 ≤ r - t by omega)
  rcases ht with rfl | rfl
  · by_cases he : r = 2
    · subst r
      rw [mul_assoc] at hab
      norm_num at hab ⊢
      omega
    have hr3 : 3 ≤ r := by omega
    have hp := mul_nonneg (show 0 ≤ r - 1 by omega)
      (show 0 ≤ 5 * r ^ 2 - 10 * r - 3 by nlinarith [sq_nonneg (r - 3)])
    linarith only [hp, h]
  · have hp := mul_nonneg (mul_nonneg (show 0 ≤ r by omega)
      (show 0 ≤ r - 2 by omega)) (show 0 ≤ 5 * r - 8 by omega)
    linarith only [hp, h]

open scoped Classical in
/-- Allowed part-size offsets `(a - ⌈N/3⌉, b - ⌈N/3⌉, c - ⌈N/3⌉)` for complete
multipartite extremizers, indexed by `t = 3⌈N / 3⌉ - N ∈ {0, 1, 2}`. -/
def sizePatterns (t a b c : ℤ) : Prop :=
  (t = 0 ∧ ((a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = -1) ∨ (a = 1 ∧ b = 1 ∧ c = -2))) ∨
  (t = 1 ∧ ((a = 0 ∧ b = 0 ∧ c = -1) ∨ (a = 1 ∧ b = -1 ∧ c = -1) ∨ (a = 1 ∧ b = 0 ∧ c = -2))) ∨
  (t = 2 ∧ ((a = 0 ∧ b = -1 ∧ c = -1) ∨ (a = 0 ∧ b = 0 ∧ c = -2) ∨
    (a = 1 ∧ b = -1 ∧ c = -2) ∨ (a = 2 ∧ b = -2 ∧ c = -2)))

open scoped Classical in
private theorem strict_product (r t x y : ℤ) (ht : 0 ≤ t ∧ t ≤ 2) (hr : 3 ≤ r)
    (he : x + y = r + t) : 3 * ((r - t) * x * y + t * (t - 1)) < r * (r - 1) * (2 * r - 1) := by
  have h : 4 * x * y ≤ (r + t) ^ 2 := by rw [← he]; nlinarith only [sq_nonneg (x - y)]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ r - t by omega)
  have h3 := mul_nonneg (show 0 ≤ r - 3 by omega) (sq_nonneg (r - 3))
  have h2 := sq_nonneg (r - 3)
  rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl <;>
    linarith only [hr, hh, h2, h3]

open scoped Classical in
private theorem tail_small (n t r x y c D : ℤ) (hn : 3 ≤ n) (ht : 0 ≤ t ∧ t ≤ 2)
    (he : x + y = r + t) (hc : c = n - r) (hc0 : 0 ≤ c) (hab : y ≤ x) (hb : 1 ≤ n - t + y)
    (hd : 0 ≤ D) (hr : r ≤ 2)
    (hq : 2 ≤ r → r * (r - 1) * (2 * r - 1) ≤ 3 * D)
    (h : 3 * D ≤ 3 * ((r - t) * x * y + t * (t - 1)) - c * (c - (n - t + y)) * (n + x)) :
    c ≤ n - t + y := by
  by_contra! hg
  have hpos := mul_pos (mul_pos (show 0 < c by omega) (show 0 < c - (n - t + y) by omega))
    (show 0 < n + x by omega)
  by_cases hr' : 2 ≤ r
  · have hp : 3 * ((r - t) * x * y + t * (t - 1)) ≤ r * (r - 1) * (2 * r - 1) := by
      by_cases ht' : t = 0
      · have hx : x + y = 2 := by omega
        rw [ht', show r = 2 by omega]
        nlinarith only [sq_nonneg (x - y), congrArg (fun z : ℤ => z ^ 2) hx]
      exact residue_product _ _ _ _ (by omega) hr' he
    linarith only [hpos, h, hp, hq hr']
  have hu : 0 < 3 * ((r - t) * x * y + t * (t - 1)) := by linarith only [hd, hpos, h]
  by_cases hrt : t ≤ r
  · rcases show (r = 0 ∧ t = 0) ∨ (r = 1 ∧ t = 1) ∨ (r = 1 ∧ t = 0) by omega with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num at hu
    · norm_num at hu
    · have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by omega) (show y ≤ 0 by omega)
      linarith only [hu, hp]
  let z := t - r
  have hz : 1 ≤ z := by unfold z; omega
  have hcz : c = n - t + z := by unfold z; omega
  have hxy : x + y = 2 * t - z := by unfold z; omega
  have hy : y ≤ 0 := by
    by_contra! hyy
    have hh : t = 2 ∧ r = 0 ∧ x = 1 ∧ y = 1 := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hh
    norm_num at hu
  have ht2 : t * (t - 1) ≤ 2 := by
    rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl <;> norm_num
  have h0 : 3 * t * (t - 1) < c * (z - y) * (n + x) := by
    rw [show c - (n - t + y) = z - y by omega] at hpos
    by_cases ht' : t = 2
    swap
    · rcases show t = 0 ∨ t = 1 by omega with rfl | rfl <;> linarith only [hpos]
    subst t
    norm_num
    have h1 := mul_le_mul (show 2 ≤ c by omega) (show 1 ≤ z - y by omega) (by omega) (by omega)
    by_cases hc2 : c = 2
    · have h3 := mul_le_mul h1 (show 4 ≤ n + x by omega) (by omega) (mul_nonneg (by omega)
      (by omega))
      omega
    have h3 := mul_le_mul (show 3 ≤ c by omega) (show 1 ≤ z - y by omega) (by omega) (by omega)
    have h4 := mul_le_mul h3 (show 3 ≤ n + x by omega) (by omega) (mul_nonneg (by omega) (by omega))
    omega
  rw [show c - (n - t + y) = z - y by omega, show r - t = -z by omega] at h
  by_cases hx : x ≤ 0
  · have hh := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (show - z ≤ 0 by omega) hx) hy
    linarith only [hh, h0, h, ht2, hd]
  have h1 := mul_le_mul_of_nonneg_right (show z - y ≤ c by omega) (show 0 ≤ z - y by omega)
  have h2 := mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ -y by omega)
  have h5 := mul_le_mul (show 2 ≤ c by omega) (show 1 ≤ z - y by omega) (by omega) (by omega)
  have h6 := mul_le_mul h5 (show 3 ≤ n by omega) (by omega) (mul_nonneg (by omega) (by omega))
  have h7 := mul_lt_mul_of_pos_right (show 3 * z * (-y) < c * (z - y) by
    nlinarith only [h1, h2, sq_nonneg (z + y), mul_pos (show 0 < z - y by omega)
      (show 0 < c - (z - y) by omega)]) (show 0 < x by omega)
  linarith only [h7, h6, h, ht2, hd]

open scoped Classical in
private theorem equality_pattern (n t r x y c H D : ℤ) (hn : 3 ≤ n) (ht : 0 ≤ t ∧ t ≤ 2)
    (he : x + y = r + t) (hc : c = n - r) (hc0 : 0 ≤ c) (hab : y ≤ x) (hb : 1 ≤ n - t + y)
    (hd : 0 ≤ D) (hq : 2 ≤ r → r * (r - 1) * (2 * r - 1) ≤ 3 * D)
    (h : H ≤ 3 * (r - t) * x * y) (h' : H ≤ 3 * (r - t) * x * y - c * (c - (n - t + y)) * (n + x))
    (heq : H + 3 * t * (t - 1) = 3 * D) :
    c ≤ n - t + y ∧ 1 ≤ c ∧ c ≤ n ∧ sizePatterns t (x - t) (y - t) (-r) ∧
      D = (if r = 2 then 2 else 0) ∧ H = 3 * (r - t) * x * y := by
  have hr : r ≤ 2 := by
    by_contra! hh
    have h1 := strict_product r t x y ht hh he
    linarith only [h1, h, hq (by omega), heq]
  have hbc := tail_small n t r x y c D hn ht he hc hc0 hab hb hd hr hq
    (by linarith only [h', heq])
  refine ⟨hbc, by omega, by omega, ?_⟩
  have hr0 : 0 ≤ r := by omega
  have hy : t - r ≤ y := by omega
  have hy' : y ≤ (t + r) / 2 := by omega
  clear hn hc hc0 hab hb h' hbc
  obtain rfl : x = r + t - y := by omega
  have h2 : r = 2 → 2 ≤ D := by intro hh; have h' := hq (by omega); rw [hh] at h'; omega
  clear hq
  obtain ⟨ht0, ht2⟩ := ht
  interval_cases t <;> interval_cases r <;>
    norm_num at hy hy' h h2 heq ⊢ <;>
    first | omega | (interval_cases y <;> norm_num [sizePatterns] at * <;> omega)

open scoped Classical in
private theorem tail_is_class (G : V → V → Prop) (S : Finset V)
    (ho : oriented G) (hf : coordFlat G S) (n t r x y c : ℤ)
    (hN : (S.card : ℤ) = 3 * n - t)
    (A B C : Finset V) (hd : Disjoint A B) (hu : Disjoint (A ∪ B) C)
    (hs : S = A ∪ B ∪ C) (ha : (A.card : ℤ) = n - t + x) (hb : (B.card : ℤ) = n - t + y)
    (hc : (C.card : ℤ) = c) (hr : c = n - r) (hcn : c ≤ n)
    (hA : ∀ u ∈ A, coordClass G S u = A) (hB : ∀ u ∈ B, coordClass G S u = B)
    (hC : ∀ u ∈ C, (coordClass G S u).card ≤ C.card ∧ (coordClass G S u).card ≤ B.card)
    (he : shadow3 G S n = 3 * (r - t) * x * y) : ∀ v ∈ C, coordClass G S v = C := by
  have hsize := hN
  rw [hs, card_union_of_disjoint hu, card_union_of_disjoint hd] at hsize
  have hxy : r = x + y - t := by omega
  let f (u : V) := flatWeight n (coordClass G S u).card
  have hw (T : Finset V) (hT : ∀ u ∈ T, coordClass G S u = T) :
      ∑ u ∈ T, f u = (T.card : ℤ) * flatWeight n T.card := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun u hu => by simp only [f, hT u hu]
  have hS : (∑ u ∈ S, f u) = (n - t + x) * flatWeight n (n - t + x) +
      (n - t + y) * flatWeight n (n - t + y) + ∑ u ∈ C, f u := by
    rw [hs, sum_union hu, sum_union hd, hw A hA, hw B hB, ha, hb]
  rw [flat_sum G S ho hf n t hN] at he
  change (∑ u ∈ S, f u) - _ - _ = _ at he
  rw [hS] at he
  have hz : ∑ u ∈ C, (flatWeight n c - f u) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc, hr, hxy]
    rw [hxy] at he
    unfold flatWeight at he ⊢
    linarith only [he]
  have hnn (u : V) (hu : u ∈ C) : 0 ≤ flatWeight n c - f u := by
    have h1 := (hC u hu).1
    let a := ((coordClass G S u).card : ℤ)
    have h2 := mul_nonneg (show 0 ≤ c - a by unfold a; omega)
      (show 0 ≤ 3 * n - c - a by unfold a; omega)
    change 0 ≤ flatWeight n c - flatWeight n a
    unfold flatWeight
    linarith only [h2]
  intro v hv
  have h0 := (sum_eq_zero_iff_of_nonneg hnn).mp hz v hv
  have hsub : coordClass G S v ⊆ C := by
    intro u hu'
    have h1 := (mem_filter.mp hu').1
    rw [hs] at h1
    rcases mem_union.mp h1 with hAB | h
    · have hv' : v ∈ coordClass G S u := mem_filter.mpr ⟨by rw [hs]; exact mem_union_right _ hv,
        fun ha' => (mem_filter.mp hu').2 (Or.symm ha')⟩
      apply False.elim
      apply disjoint_left.mp hu _ hv
      rcases mem_union.mp hAB with h | h
      · rw [hA u h] at hv'
        exact mem_union_left _ hv'
      · rw [hB u h] at hv'
        exact mem_union_right _ hv'
    · exact h
  apply eq_of_subset_of_card_le hsub
  by_contra! hlt
  let a := ((coordClass G S v).card : ℤ)
  have h1 := mul_pos (show 0 < c - a by unfold a; omega) (show 0 < 3 * n - c - a by unfold a; omega)
  change flatWeight n c - flatWeight n a = 0 at h0
  unfold flatWeight at h0
  linarith only [h0, h1]

open scoped Classical in
/-- Exact tripartite partition and out-degree dispersion signature for complete
multipartite extremizers. -/
def extremalParts (G : Fin N → Fin N → Prop) : Prop :=
  ∃ A B C : Finset (Fin N), univ = A ∪ B ∪ C ∧ Disjoint A B ∧
    Disjoint (A ∪ B) C ∧ 1 ≤ C.card ∧ C.card ≤ B.card ∧ B.card ≤ A.card ∧
    (∀ u ∈ A, coordClass G univ u = A) ∧ (∀ u ∈ B, coordClass G univ u = B) ∧
    (∀ u ∈ C, coordClass G univ u = C) ∧
    sizePatterns (shift N) ((A.card : ℤ) - high N) ((B.card : ℤ) - high N) ((C.card : ℤ) - high N) ∧
    deficit G univ (high N) = if high N - (C.card : ℤ) = 2 then 2 else 0

open scoped Classical in
/-- Forward rigidity: every clean extremizer of order `N ≥ 7` with a complete
multipartite shadow has exactly three nonempty classes matching `sizePatterns`,
with exact out - degree dispersion `0` or `2`. -/
theorem multipartite_rigidity (hsizeN : 7 ≤ N)
    (G : Fin N → Fin N → Prop) (ho : oriented G) (hc : clean G) (hf : coordFlat G univ)
    (he : 2 * (FDF N G).card = fdfExactBound2 N) :
    extremalParts G := by
  have hp : 0 < arcs G univ := by
    by_contra! hh
    have h0 := fdf_zero_of_no_arcs G (le_antisymm hh (arcs_nonneg _ _))
    have hpos : 0 < fdfExactBound2 N := by
      obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, N = 3 * k ∨ N = 3 * k + 1 ∨ N = 3 * k + 2 :=
        ⟨N / 3, by omega⟩
      · rw [fdfExactBound2_mul3]; exact Nat.mul_pos (by nlinarith) (by omega)
      · rw [fdfExactBound2_mul3_add1]
        exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (by omega))
      · rw [fdfExactBound2_mul3_add2]
        exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  obtain ⟨A, B, C, hU, hd, hu, hb0, hab, hA0, hB0, hm, hA, hB, hC⟩ := flat_witness G ho hf hp
  let n := high N
  let t := shift N
  let x := (A.card : ℤ) - (n - t)
  let y := (B.card : ℤ) - (n - t)
  let c := (C.card : ℤ)
  have ht : 0 ≤ t ∧ t ≤ 2 := by unfold t shift high; omega
  have hn : 3 ≤ n := by unfold n high; omega
  have hN : ((univ : Finset (Fin N)).card : ℤ) = 3 * n - t := by
    rw [card_univ, Fintype.card_fin]; unfold t shift n; ring
  have ha : (A.card : ℤ) = n - t + x := by unfold x; ring
  have hb : (B.card : ℤ) = n - t + y := by unfold y; ring
  have hsize : c = n + t - x - y := by
    rw [size_three _ _ _ _ hU hd hu] at hN
    dsimp [c]
    omega
  obtain ⟨hh, hh'⟩ := flat_bounds G univ ho hf n t (by omega) hN A B C hd hu hU
    x y c ha hb rfl hA hB hC
  have hq (hr : 2 ≤ n - c) : (n - c) * (n - c - 1) * (2 * (n - c) - 1) ≤ 3 * deficit G univ n := by
    rw [hU]
    exact independent_core G A B C n (n - c) ho hc hd hu (by dsimp [c]; ring)
      hr (by have h0 : 0 ≤ c := Int.natCast_nonneg _; omega) hA0 hB0 hm
  have hg := reduction_high G ho
  have hzero : shadow3 G univ n + 3 * t * (t - 1) = 3 * deficit G univ n := by
    unfold n t; omega
  obtain ⟨hcb, hc1, hcn, hpat, hD, hE⟩ := equality_pattern n t (n - c) x y c
    (shadow3 G univ n) (deficit G univ n) hn ht (by omega) (by omega) (Int.natCast_nonneg _)
    (by omega) (by omega) (deficit_nonneg ..) hq hh hh' hzero
  have htail := tail_is_class G univ ho hf n t (n - c) x y c hN A B C hd hu hU
    ha hb rfl (by ring) hcn hA hB hC hE
  refine ⟨A, B, C, ?_, hd, ?_, ?_, ?_, hab, hA, hB, htail, ?_, hD⟩
  · convert hU
  · convert hu
  · unfold c at hc1; omega
  · unfold c at hcb; omega
  · change sizePatterns t ((A.card : ℤ) - n) ((B.card : ℤ) - n) (c - n)
    rw [show (A.card : ℤ) - n = x - t by omega, show (B.card : ℤ) - n = y - t by omega,
      show c - n = -(n - c) by ring]
    exact hpat

open scoped Classical in
private theorem flat_identity [DecidableEq V] (S A B C : Finset V) {G : V → V → Prop}
    (hs : S = A ∪ B ∪ C) (hd : Disjoint A B) (hu : Disjoint (A ∪ B) C)
    (ho : oriented G) (n t : ℤ) (hN : (S.card : ℤ) = 3 * n - t)
    (hA : ∀ u ∈ A, coordClass G S u = A) (hB : ∀ u ∈ B, coordClass G S u = B)
    (hC : ∀ u ∈ C, coordClass G S u = C) :
    coordFlat G S ∧ shadow3 G S n =
      -3 * ((A.card : ℤ) - n + t) * ((B.card : ℤ) - n + t) * ((C.card : ℤ) - n + t) := by
  have hf : coordFlat G S := by
    intro u hU v hV h w hW
    have hv : v ∈ coordClass G S u := mem_filter.mpr ⟨hV, h⟩
    have hcl : coordClass G S u = coordClass G S v := by
      rw [hs] at hU
      rcases mem_union.mp hU with hab | hc
      · rcases mem_union.mp hab with ha | hb
        · rw [hA u ha] at hv ⊢
          rw [hA v hv]
        · rw [hB u hb] at hv ⊢
          rw [hB v hv]
      · rw [hC u hc] at hv ⊢
        rw [hC v hv]
    have hmem := congrArg (fun X => w ∈ X) hcl
    simp only [coordClass, mem_filter, hW, true_and] at hmem
    exact not_iff_not.mp (Iff.of_eq hmem)
  refine ⟨hf, ?_⟩
  let f (u : V) := flatWeight n (coordClass G S u).card
  have hw (T : Finset V) (hT : ∀ u ∈ T, coordClass G S u = T) :
      ∑ u ∈ T, f u = (T.card : ℤ) * flatWeight n T.card := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun u hu => by simp only [f, hT u hu]
  have hS : (∑ u ∈ S, f u) = (A.card : ℤ) * flatWeight n A.card +
      (B.card : ℤ) * flatWeight n B.card + (C.card : ℤ) * flatWeight n C.card := by
    rw [hs, sum_union hu, sum_union hd, hw A hA, hw B hB, hw C hC]
  rw [flat_sum G S ho hf n t hN]
  dsimp [f] at hS
  rw [hS]
  have hc : S.card = A.card + B.card + C.card := by
    rw [hs, card_union_of_disjoint hu, card_union_of_disjoint hd]
  rw [show (C.card : ℤ) = 3 * n - t - A.card - B.card by omega]
  unfold flatWeight
  ring

open scoped Classical in
private theorem pattern_value (t a b c : ℤ) (hp : sizePatterns t a b c) :
    -3 * (a + t) * (b + t) * (c + t) + 3 * t * (t - 1) = 3 * (if - c = 2 then 2 else 0) := by
  rcases hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num

open scoped Classical in
/-- Complete if-and-only-if classification of all induced directed four-cycle-free extremizers of
order `N ≥ 7` whose undirected shadow is complete multipartite. -/
theorem multipartite_equality_iff (hN : 7 ≤ N)
    (G : Fin N → Fin N → Prop) (ho : oriented G) (hc : clean G) :
    (coordFlat G univ ∧ 2 * (FDF N G).card = fdfExactBound2 N) ↔ extremalParts G := by
  constructor
  · exact fun h => multipartite_rigidity hN G ho hc h.1 h.2
  rintro ⟨A, B, C, hU, hd, hu, _, _, _, hA, hB, hC, hp, hD⟩
  obtain ⟨hf, hs⟩ := flat_identity univ A B C hU hd hu ho (high N) (shift N)
    (by rw [card_univ, Fintype.card_fin]; unfold shift; ring) hA hB hC
  refine ⟨hf, ?_⟩
  have hv := pattern_value _ _ _ _ hp
  rw [neg_sub, ← hD, ← hs] at hv
  have h := reduction_high G ho
  omega

end FonDerFlaassV2
