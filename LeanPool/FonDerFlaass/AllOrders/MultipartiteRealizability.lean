/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.MultipartiteClassification
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Realizability and exact losses for the multipartite equality patterns

`MultipartiteClassification.multipartite_equality_iff` filters complete
multipartite extremizers of order `N ≥ 7` into ten numerical size - offset rows
(`sizePatterns`). This module resolves realizability for all ten rows:

* The two rows `(1, 1, -2)` (i.e. `(h + 1, h + 1, h - 2)`, `N = 3h ≥ 9`) and
  `(2, -2, -2)` (i.e. `(h + 2, h - 2, h - 2)`, `N = 3h - 2 ≥ 7`) cannot achieve the
  required dispersion `2`: their exact clean minimum dispersions are `4` and
  `6`, incurring exact losses of `1` and `2` FDF triples respectively
  (`excluded_row_11m2_deficit`, `excluded_row_2m2m2_deficit`, and matching
  explicit witnesses `excluded_row_11m2_sharp`, `excluded_row_2m2m2_sharp`).
* The remaining eight rows (`realizableSizePatterns`) are all realized by
  explicit clean Ferrers orientations attaining `2 |FDF(G)| = fdfExactBound2 N`
  for every `N ≥ 7` (`realizableSizePatterns_realized`).
* Combining these with `multipartite_equality_iff` sharpens the complete
  multipartite classification to the exact eight realizable rows
  (`multipartite_equality_realizable_iff`).
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type} {N : ℕ}

open scoped Classical in
/-- Complete tripartite shadow partition on `Fin N`, recorded by its three
independent nonadjacency equivalence classes. -/
def TripartiteClasses (G : Fin N → Fin N → Prop) (A B C : Finset (Fin N)) : Prop :=
  univ = A ∪ B ∪ C ∧ Disjoint A B ∧ Disjoint (A ∪ B) C ∧
  (∀ u ∈ A, coordClass G univ u = A) ∧
  (∀ u ∈ B, coordClass G univ u = B) ∧
  (∀ u ∈ C, coordClass G univ u = C)

/-! ### Elementary source/sink lemmas on clean complete bipartite pairs -/

open scoped Classical in
theorem oriented_rev {G : V → V → Prop} (ho : oriented G) :
    oriented (fun u v => G v u) :=
  ⟨ho.1, fun _ _ h1 h2 => ho.2 _ _ h2 h1⟩

open scoped Classical in
theorem clean_rev {G : V → V → Prop} (hc : clean G) :
    clean (fun u v => G v u) := by
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, g1, g2, g3, g4, n1, n2, n3, n4⟩
  exact hc ⟨a, d, c, b, had, hac, hab, hcd.symm, hbd.symm, hbc.symm,
    g4, g3, g2, g1, n2, n1, n3, n4⟩

open scoped Classical in
theorem clean_bipartite_nested {G : V → V → Prop} (ho : oriented G) (hc : clean G)
    {X Y : Finset V}
    (hX : ∀ u ∈ X, ∀ v ∈ X, ¬adj G u v)
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, ¬adj G u v)
    (hXY : ∀ u ∈ X, ∀ v ∈ Y, adj G u v)
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) :
    (∀ y ∈ Y, G u y → G v y) ∨ (∀ y ∈ Y, G v y → G u y) := by
  by_contra! h
  obtain ⟨⟨y₁, hy₁, huy₁, hvy₁⟩, ⟨y₂, hy₂, hvy₂, huy₂⟩⟩ := h
  have h1 : G y₁ v := (hXY v hv y₁ hy₁).resolve_left hvy₁
  have h2 : G y₂ u := (hXY u hu y₂ hy₂).resolve_left huy₂
  have huv : u ≠ v := fun he => by subst he; exact hvy₁ huy₁
  have hy12 : y₁ ≠ y₂ := fun he => by subst he; exact huy₂ huy₁
  have huy1_ne : u ≠ y₁ := fun he => by subst he; exact ho.1 u huy₁
  have huy2_ne : u ≠ y₂ := fun he => by subst he; exact ho.1 u h2
  have hvy1_ne : v ≠ y₁ := fun he => by subst he; exact ho.1 v h1
  have hvy2_ne : v ≠ y₂ := fun he => by subst he; exact ho.1 v hvy₂
  have hnuv : ¬adj G u v := hX u hu v hv
  have hny : ¬adj G y₁ y₂ := hY y₁ hy₁ y₂ hy₂
  exact hc ⟨u, y₁, v, y₂, huy1_ne, huv, huy2_ne, hvy1_ne.symm, hy12, hvy2_ne,
    huy₁, h1, hvy₂, h2, fun h => hnuv (.inl h), fun h => hnuv (.inr h),
    fun h => hny (.inl h), fun h => hny (.inr h)⟩

open scoped Classical in
theorem clean_bipartite_exists_sink {G : V → V → Prop}
    (ho : oriented G) (hc : clean G) {X Y : Finset V}
    (hXne : X.Nonempty) (_hYne : Y.Nonempty)
    (hX : ∀ u ∈ X, ∀ v ∈ X, ¬adj G u v)
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, ¬adj G u v)
    (hXY : ∀ u ∈ X, ∀ v ∈ Y, adj G u v) :
    (∃ u ∈ X, ∀ y ∈ Y, ¬G u y) ∨ (∃ y ∈ Y, ∀ u ∈ X, ¬G y u) := by
  obtain ⟨u, hu, hmin⟩ := exists_min_image X (fun x => (Y.filter fun y => G x y).card) hXne
  by_cases h0 : ∀ y ∈ Y, ¬G u y
  · exact Or.inl ⟨u, hu, h0⟩
  · push Not at h0
    obtain ⟨y, hy, huy⟩ := h0
    refine Or.inr ⟨y, hy, fun v hv => ?_⟩
    have hvy : G v y := by
      rcases clean_bipartite_nested ho hc hX hY hXY hu hv with hsub | hsub
      · exact hsub y hy huy
      · have hfilt : (Y.filter fun z => G v z) ⊆ (Y.filter fun z => G u z) := by
          intro z hz
          obtain ⟨hzY, hzv⟩ := mem_filter.mp hz
          exact mem_filter.mpr ⟨hzY, hsub z hzY hzv⟩
        have heq := eq_of_subset_of_card_le hfilt (hmin v hv)
        have : y ∈ Y.filter fun z => G v z := by rw [heq]; exact mem_filter.mpr ⟨hy, huy⟩
        exact (mem_filter.mp this).2
    exact ho.2 v y hvy

open scoped Classical in
theorem clean_bipartite_exists_source {G : V → V → Prop}
    (ho : oriented G) (hc : clean G) {X Y : Finset V}
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hX : ∀ u ∈ X, ∀ v ∈ X, ¬adj G u v)
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, ¬adj G u v)
    (hXY : ∀ u ∈ X, ∀ v ∈ Y, adj G u v) :
    (∃ u ∈ X, ∀ y ∈ Y, G u y) ∨ (∃ y ∈ Y, ∀ u ∈ X, G y u) := by
  have hadj : ∀ a b, adj (fun p q => G q p) a b ↔ adj G a b := by
    intro a b; unfold adj; tauto
  have hsink := clean_bipartite_exists_sink (oriented_rev ho) (clean_rev hc) hXne hYne
    (fun a ha b hb h => hX a ha b hb ((hadj a b).mp h))
    (fun a ha b hb h => hY a ha b hb ((hadj a b).mp h))
    (fun a ha b hb => (hadj a b).mpr (hXY a ha b hb))
  rcases hsink with ⟨u, hu, h⟩ | ⟨y, hy, h⟩
  · exact Or.inl ⟨u, hu, fun y hy => (hXY u hu y hy).resolve_right (h y hy)⟩
  · exact Or.inr ⟨y, hy, fun u hu => (hXY u hu y hy).resolve_left (h u hu)⟩

/-! ### Basic properties of `TripartiteClasses` -/

open scoped Classical in
theorem TripartiteClasses.indepA {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C) {u v : Fin N} (hu : u ∈ A) (hv : v ∈ A) :
    ¬adj G u v := by
  have h := ht.2.2.2.1 u hu
  rw [← h] at hv
  exact (mem_filter.mp hv).2

open scoped Classical in
theorem TripartiteClasses.indepB {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C) {u v : Fin N} (hu : u ∈ B) (hv : v ∈ B) :
    ¬adj G u v := by
  have h := ht.2.2.2.2.1 u hu
  rw [← h] at hv
  exact (mem_filter.mp hv).2

open scoped Classical in
theorem TripartiteClasses.indepC {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C) {u v : Fin N} (hu : u ∈ C) (hv : v ∈ C) :
    ¬adj G u v := by
  have h := ht.2.2.2.2.2 u hu
  rw [← h] at hv
  exact (mem_filter.mp hv).2

open scoped Classical in
theorem TripartiteClasses.adjAB {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C) {u v : Fin N} (hu : u ∈ A) (hv : v ∈ B) :
    adj G u v := by
  by_contra hn
  have hvA : v ∈ coordClass G univ u := mem_filter.mpr ⟨mem_univ v, hn⟩
  rw [ht.2.2.2.1 u hu] at hvA
  exact disjoint_left.mp ht.2.1 hvA hv

open scoped Classical in
theorem TripartiteClasses.adjAC {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C) {u v : Fin N} (hu : u ∈ A) (hv : v ∈ C) :
    adj G u v := by
  by_contra hn
  have hvA : v ∈ coordClass G univ u := mem_filter.mpr ⟨mem_univ v, hn⟩
  rw [ht.2.2.2.1 u hu] at hvA
  exact disjoint_left.mp ht.2.2.1 (mem_union_left B hvA) hv

open scoped Classical in
theorem TripartiteClasses.adjBC {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C) {u v : Fin N} (hu : u ∈ B) (hv : v ∈ C) :
    adj G u v := by
  by_contra hn
  have hvB : v ∈ coordClass G univ u := mem_filter.mpr ⟨mem_univ v, hn⟩
  rw [ht.2.2.2.2.1 u hu] at hvB
  exact disjoint_left.mp ht.2.2.1 (mem_union_right A hvB) hv

open scoped Classical in
theorem TripartiteClasses.swapBC {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C) : TripartiteClasses G A C B := by
  obtain ⟨hU, hd, hu, hA, hB, hC⟩ := ht
  have hdAC : Disjoint A C := disjoint_of_subset_left subset_union_left hu
  have hdBC : Disjoint B C := disjoint_of_subset_left subset_union_right hu
  refine ⟨?_, hdAC, disjoint_union_left.mpr ⟨hd, hdBC.symm⟩, hA, hC, hB⟩
  rw [hU]
  ext v
  simp only [mem_union]
  tauto

open scoped Classical in
theorem TripartiteClasses.deg_split {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ht : TripartiteClasses G A B C) (v : Fin N) :
    deg G univ v = deg G A v + deg G B v + deg G C v := by
  unfold deg
  rw [ht.1, sum_union ht.2.2.1, sum_union ht.2.1]

open scoped Classical in
theorem deg_le_card_part (G : V → V → Prop) (S : Finset V) (v : V) :
    deg G S v ≤ (S.card : ℤ) := by
  unfold deg
  calc ∑ u ∈ S, bit (G v u) ≤ ∑ _u ∈ S, (1 : ℤ) :=
        sum_le_sum fun u _ => by unfold bit; split_ifs <;> omega
    _ = (S.card : ℤ) := by simp

open scoped Classical in
theorem deg_eq_card_of_all {G : V → V → Prop} {S : Finset V} {v : V}
    (h : ∀ u ∈ S, G v u) : deg G S v = (S.card : ℤ) := by
  unfold deg
  calc ∑ u ∈ S, bit (G v u) = ∑ _u ∈ S, (1 : ℤ) :=
        sum_congr rfl fun u hu => by unfold bit; simp [h u hu]
    _ = (S.card : ℤ) := by simp

open scoped Classical in
theorem deg_eq_zero_of_none {G : V → V → Prop} {S : Finset V} {v : V}
    (h : ∀ u ∈ S, ¬G v u) : deg G S v = 0 := by
  unfold deg
  exact sum_eq_zero fun u hu => by unfold bit; simp [h u hu]

open scoped Classical in
theorem all_of_deg_eq_card {G : V → V → Prop} {S : Finset V} {v : V}
    (h : deg G S v = (S.card : ℤ)) : ∀ u ∈ S, G v u := by
  intro u hu
  by_contra hn
  have hle : ∑ w ∈ S.erase u, bit (G v w) ≤ ((S.erase u).card : ℤ) := deg_le_card_part G
    (S.erase u) v
  have hsp : deg G S v = bit (G v u) + ∑ w ∈ S.erase u, bit (G v w) := by
    unfold deg; exact (add_sum_erase S (fun w => bit (G v w)) hu).symm
  have hbit : bit (G v u) = 0 := by unfold bit; simp [hn]
  have hcard : (S.erase u).card + 1 = S.card := card_erase_add_one hu
  omega

open scoped Classical in
theorem deg_erase_le [DecidableEq V] {G : V → V → Prop} {S : Finset V} {v u : V} (hu : u ∈ S)
  (hnu : ¬G v u) :
    deg G S v ≤ ((S.erase u).card : ℤ) := by
  have hsp : deg G S v = bit (G v u) + deg G (S.erase u) v := by
    unfold deg; exact (add_sum_erase S (fun w => bit (G v w)) hu).symm
  have hbit : bit (G v u) = 0 := by unfold bit; simp [hnu]
  have hle := deg_le_card_part G (S.erase u) v
  omega

open scoped Classical in
theorem deficit_term_nonneg (h d : ℤ) : 0 ≤ (h - d) * (h - d - 1) := by
  by_cases hd : d < h
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-! ### Exclusion of the two positive-loss rows `(1, 1, -2)` and `(2, -2, -2)` -/

open scoped Classical in
/-- Row `(1, 1, -2)`: on any clean orientation of `K_{h+1, h+1, h-2}` (`h ≥ 3`),
the out - degree dispersion at threshold `h` is at least `4` (losing at least one FDF triple). -/
theorem excluded_row_11m2_deficit {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ho : oriented G) (hc : clean G) (ht : TripartiteClasses G A B C)
    (h : ℕ) (hh : 3 ≤ h)
    (hA : A.card = h + 1) (hB : B.card = h + 1) (hC : C.card = h - 2) :
    4 ≤ deficit G univ (h : ℤ) := by
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hBne : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨p, hp⟩ : ∃ p : Fin N, deg G univ p ≤ (h : ℤ) - 2 := by
    rcases clean_bipartite_exists_sink ho hc hAne hBne
      (fun _ hu _ hv => ht.indepA hu hv) (fun _ hu _ hv => ht.indepB hu hv)
      (fun _ hu _ hv => ht.adjAB hu hv) with ⟨p, hpA, hp⟩ | ⟨p, hpB, hp⟩
    · refine ⟨p, ?_⟩
      rw [ht.deg_split p, deg_eq_zero_of_none (fun x hx => fun hg => ht.indepA hpA hx (.inl hg)),
        deg_eq_zero_of_none hp]
      have := deg_le_card_part G C p
      omega
    · refine ⟨p, ?_⟩
      rw [ht.deg_split p, deg_eq_zero_of_none hp,
        deg_eq_zero_of_none (fun x hx => fun hg => ht.indepB hpB hx (.inl hg))]
      have := deg_le_card_part G C p
      omega
  obtain ⟨q, hq⟩ : ∃ q : Fin N, (h : ℤ) + 1 ≤ deg G univ q := by
    rcases clean_bipartite_exists_source ho hc hAne hBne
      (fun _ hu _ hv => ht.indepA hu hv) (fun _ hu _ hv => ht.indepB hu hv)
      (fun _ hu _ hv => ht.adjAB hu hv) with ⟨q, hqA, hq⟩ | ⟨q, hqB, hq⟩
    · refine ⟨q, ?_⟩
      rw [ht.deg_split q, deg_eq_card_of_all hq]
      have h1 := deg_nonneg G A q
      have h2 := deg_nonneg G C q
      omega
    · refine ⟨q, ?_⟩
      rw [ht.deg_split q, deg_eq_card_of_all hq]
      have h1 := deg_nonneg G B q
      have h2 := deg_nonneg G C q
      omega
  have hpq : p ≠ q := fun he => by subst he; omega
  have hp2 : 2 ≤ ((h : ℤ) - deg G univ p) * ((h : ℤ) - deg G univ p - 1) := by nlinarith
  have hq2 : 2 ≤ ((h : ℤ) - deg G univ q) * ((h : ℤ) - deg G univ q - 1) := by nlinarith
  have hsub : ({p, q} : Finset (Fin N)) ⊆ univ := subset_univ _
  have hle := sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => deficit_term_nonneg (h : ℤ)
    (deg G univ v))
  rw [sum_pair hpq] at hle
  unfold deficit
  omega

open scoped Classical in
private theorem row4_aux {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ho : oriented G) (hc : clean G) (ht : TripartiteClasses G A B C)
    (k : ℕ) (hk : 1 ≤ k)
    (hA : A.card = k + 4) (hB : B.card = k) (hC : C.card = k)
    {p q : Fin N} (hpq : p ≠ q) (hpA : p ∈ A) (hqAC : q ∈ A ∨ q ∈ C)
    (hp_sink : ∀ b ∈ B, ¬G p b) (hq_sinkA : ∀ a ∈ A, ¬G q a) (hq_sinkC : ∀ c ∈ C, ¬G q c)
    (hp_deg : deg G univ p = (k : ℤ)) (hq_deg : deg G univ q = (k : ℤ))
    (hrest : ∀ v : Fin N, v ≠ p → v ≠ q → (k : ℤ) + 1 ≤ deg G univ v) : False := by
  have hpC : ∀ c ∈ C, G p c := by
    apply all_of_deg_eq_card
    have hsp := ht.deg_split p
    rw [deg_eq_zero_of_none (fun a ha => fun hg => ht.indepA hpA ha (.inl hg)),
      deg_eq_zero_of_none hp_sink] at hsp
    omega
  have hqB : ∀ b ∈ B, G q b := by
    apply all_of_deg_eq_card
    have hsp := ht.deg_split q
    rw [deg_eq_zero_of_none hq_sinkA, deg_eq_zero_of_none hq_sinkC] at hsp
    omega
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hCne : C.Nonempty := card_pos.mp (by omega)
  rcases hqAC with hqA | hqC
  · -- Subcase `q ∈ A`: consider `A' = (A.erase p).erase q`
    let A' := (A.erase p).erase q
    have hqAp : q ∈ A.erase p := mem_erase.mpr ⟨hpq.symm, hqA⟩
    have hA'card : A'.card = k + 2 := by
      have h1 : (A.erase p).card = k + 3 := by rw [card_erase_of_mem hpA, hA]; omega
      rw [card_erase_of_mem hqAp, h1]; omega
    have hA'ne : A'.Nonempty := card_pos.mp (by omega)
    have hA'sub : A' ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
    -- Sink `r₁` on `(A', B)` must lie in `B` and beat all of `C`
    obtain ⟨r₁, hr₁B, hr₁C⟩ : ∃ r₁ ∈ B, ∀ c ∈ C, G r₁ c := by
      rcases clean_bipartite_exists_sink ho hc hA'ne hBne
        (fun _ hu _ hv => ht.indepA (hA'sub hu) (hA'sub hv))
        (fun _ hu _ hv => ht.indepB hu hv)
        (fun _ hu _ hv => ht.adjAB (hA'sub hu) hv) with ⟨r, hr, hno⟩ | ⟨r, hr, hno⟩
      · exfalso
        have hrp : r ≠ p := fun he => by
          subst he; exact (mem_erase.mp (erase_subset _ _ hr)).1 rfl
        have hrq : r ≠ q := fun he => by subst he; exact (mem_erase.mp hr).1 rfl
        have hdg := hrest r hrp hrq
        have hsp := ht.deg_split r
        rw [deg_eq_zero_of_none (fun a ha => fun hg => ht.indepA (hA'sub hr) ha (.inl hg)),
          deg_eq_zero_of_none hno] at hsp
        have := deg_le_card_part G C r
        omega
      · refine ⟨r, hr, all_of_deg_eq_card ?_⟩
        have hrp : r ≠ p := fun he => by subst he; exact disjoint_left.mp ht.2.1 hpA hr
        have hrq : r ≠ q := fun he => by subst he; exact disjoint_left.mp ht.2.1 hqA hr
        have hdg := hrest r hrp hrq
        have hsp := ht.deg_split r
        rw [deg_eq_zero_of_none (fun b hb => fun hg => ht.indepB hr hb (.inl hg))] at hsp
        have hdegA : deg G A r ≤ 1 := by
          unfold deg
          have h1 : ∑ a ∈ A, bit (G r a) = bit (G r p) + ∑ a ∈ A.erase p, bit (G r a) :=
            (add_sum_erase A (fun a => bit (G r a)) hpA).symm
          have h2 : ∑ a ∈ A.erase p, bit (G r a) = bit (G r q) + ∑ a ∈ A', bit (G r a) :=
            (add_sum_erase (A.erase p) (fun a => bit (G r a)) hqAp).symm
          have h3 : ∑ a ∈ A', bit (G r a) = 0 := deg_eq_zero_of_none hno
          have h4 : bit (G r q) = 0 := by unfold bit; simp [ho.2 q r (hqB r hr)]
          have h5 : bit (G r p) ≤ 1 := by unfold bit; split_ifs <;> omega
          omega
        have hleC := deg_le_card_part G C r
        omega
    -- Sink `r₂` on `(A', C)` must lie in `C` and beat all of `B`
    obtain ⟨r₂, hr₂C, hr₂B⟩ : ∃ r₂ ∈ C, ∀ b ∈ B, G r₂ b := by
      rcases clean_bipartite_exists_sink ho hc hA'ne hCne
        (fun _ hu _ hv => ht.indepA (hA'sub hu) (hA'sub hv))
        (fun _ hu _ hv => ht.indepC hu hv)
        (fun _ hu _ hv => ht.adjAC (hA'sub hu) hv) with ⟨r, hr, hno⟩ | ⟨r, hr, hno⟩
      · exfalso
        have hrp : r ≠ p := fun he => by
          subst he; exact (mem_erase.mp (erase_subset _ _ hr)).1 rfl
        have hrq : r ≠ q := fun he => by subst he; exact (mem_erase.mp hr).1 rfl
        have hdg := hrest r hrp hrq
        have hsp := ht.deg_split r
        rw [deg_eq_zero_of_none (fun a ha => fun hg => ht.indepA (hA'sub hr) ha (.inl hg)),
          deg_eq_zero_of_none hno] at hsp
        have := deg_le_card_part G B r
        omega
      · refine ⟨r, hr, all_of_deg_eq_card ?_⟩
        have hrp : r ≠ p := fun he => by
          subst he; exact disjoint_left.mp ht.2.2.1 (mem_union_left B hpA) hr
        have hrq : r ≠ q := fun he => by
          subst he; exact disjoint_left.mp ht.2.2.1 (mem_union_left B hqA) hr
        have hdg := hrest r hrp hrq
        have hsp := ht.deg_split r
        rw [deg_eq_zero_of_none (fun c hc' => fun hg => ht.indepC hr hc' (.inl hg))] at hsp
        have hdegA : deg G A r ≤ 1 := by
          unfold deg
          have h1 : ∑ a ∈ A, bit (G r a) = bit (G r p) + ∑ a ∈ A.erase p, bit (G r a) :=
            (add_sum_erase A (fun a => bit (G r a)) hpA).symm
          have h2 : ∑ a ∈ A.erase p, bit (G r a) = bit (G r q) + ∑ a ∈ A', bit (G r a) :=
            (add_sum_erase (A.erase p) (fun a => bit (G r a)) hqAp).symm
          have h3 : ∑ a ∈ A', bit (G r a) = 0 := deg_eq_zero_of_none hno
          have h4 : bit (G r p) = 0 := by unfold bit; simp [ho.2 p r (hpC r hr)]
          have h5 : bit (G r q) ≤ 1 := by unfold bit; split_ifs <;> omega
          omega
        have hleB := deg_le_card_part G B r
        omega
    exact ho.2 r₁ r₂ (hr₁C r₂ hr₂C) (hr₂B r₁ hr₁B)
  · -- Subcase `q ∈ C`: consider sink on `(A.erase p, B)`
    let A' := A.erase p
    have hA'card : A'.card = k + 3 := by rw [card_erase_of_mem hpA, hA]; omega
    have hA'ne : A'.Nonempty := card_pos.mp (by omega)
    have hA'sub : A' ⊆ A := erase_subset _ _
    rcases clean_bipartite_exists_sink ho hc hA'ne hBne
      (fun _ hu _ hv => ht.indepA (hA'sub hu) (hA'sub hv))
      (fun _ hu _ hv => ht.indepB hu hv)
      (fun _ hu _ hv => ht.adjAB (hA'sub hu) hv) with ⟨r, hr, hno⟩ | ⟨r, hr, hno⟩
    · have hrp : r ≠ p := (mem_erase.mp hr).1
      have hrq : r ≠ q := fun he => by
        subst he; exact disjoint_left.mp ht.2.2.1 (mem_union_left B (hA'sub hr)) hqC
      have hdg := hrest r hrp hrq
      have hsp := ht.deg_split r
      rw [deg_eq_zero_of_none (fun a ha => fun hg => ht.indepA (hA'sub hr) ha (.inl hg)),
        deg_eq_zero_of_none hno] at hsp
      have := deg_le_card_part G C r
      omega
    · have hrp : r ≠ p := fun he => by subst he; exact disjoint_left.mp ht.2.1 hpA hr
      have hrq : r ≠ q := fun he => by
        subst he; exact disjoint_left.mp ht.2.2.1 (mem_union_right A hr) hqC
      have hdg := hrest r hrp hrq
      have hsp := ht.deg_split r
      rw [deg_eq_zero_of_none (fun b hb => fun hg => ht.indepB hr hb (.inl hg))] at hsp
      have hdegA : deg G A r ≤ 1 := by
        unfold deg
        have h1 : ∑ a ∈ A, bit (G r a) = bit (G r p) + ∑ a ∈ A', bit (G r a) :=
          (add_sum_erase A (fun a => bit (G r a)) hpA).symm
        have h2 : ∑ a ∈ A', bit (G r a) = 0 := deg_eq_zero_of_none hno
        have h3 : bit (G r p) ≤ 1 := by unfold bit; split_ifs <;> omega
        omega
      have hdegC : deg G C r ≤ (k : ℤ) - 1 := by
        have h1 := deg_erase_le hqC (ho.2 q r (hqB r hr))
        have h2 : (C.erase q).card = k - 1 := by rw [card_erase_of_mem hqC, hC]
        have h2z : ((C.erase q).card : ℤ) = (k : ℤ) - 1 := by rw [h2]; omega
        exact le_trans h1 h2z.le
      omega

open scoped Classical in
/-- Row `(2, -2, -2)`: on any clean orientation of `K_{h+2, h-2, h-2}` (`h ≥ 3`),
the out - degree dispersion at threshold `h` is at least `6` (losing at least two FDF triples). -/
theorem excluded_row_2m2m2_deficit {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ho : oriented G) (hc : clean G) (ht : TripartiteClasses G A B C)
    (h : ℕ) (hh : 3 ≤ h)
    (hA : A.card = h + 2) (hB : B.card = h - 2) (hC : C.card = h - 2) :
    6 ≤ deficit G univ (h : ℤ) := by
  let k := h - 2
  have hk : 1 ≤ k := by omega
  have hAk : A.card = k + 4 := by omega
  have hBk : B.card = k := hB
  have hCk : C.card = k := hC
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hCne : C.Nonempty := card_pos.mp (by omega)
  let s (v : Fin N) : ℤ := max 0 ((k : ℤ) + 1 - deg G univ v)
  have hs_nonneg (v : Fin N) : 0 ≤ s v := le_max_left _ _
  have hsum3 : 3 ≤ ∑ v : Fin N, s v := by
    by_contra! hlt
    -- Sink `p` on `(A, B)`
    obtain ⟨p, hpAB, hp_noA, hp_noB⟩ :
        ∃ p : Fin N, (p ∈ A ∨ p ∈ B) ∧ (∀ a ∈ A, ¬G p a) ∧ (∀ b ∈ B, ¬G p b) := by
      rcases clean_bipartite_exists_sink ho hc hAne hBne
        (fun _ hu _ hv => ht.indepA hu hv) (fun _ hu _ hv => ht.indepB hu hv)
        (fun _ hu _ hv => ht.adjAB hu hv) with ⟨p, hp, hno⟩ | ⟨p, hp, hno⟩
      · exact ⟨p, Or.inl hp, fun a ha hg => ht.indepA hp ha (.inl hg), hno⟩
      · exact ⟨p, Or.inr hp, hno, fun b hb hg => ht.indepB hp hb (.inl hg)⟩
    -- Sink `q` on `(A, C)`
    obtain ⟨q, hqAC, hq_noA, hq_noC⟩ :
        ∃ q : Fin N, (q ∈ A ∨ q ∈ C) ∧ (∀ a ∈ A, ¬G q a) ∧ (∀ c ∈ C, ¬G q c) := by
      rcases clean_bipartite_exists_sink ho hc hAne hCne
        (fun _ hu _ hv => ht.indepA hu hv) (fun _ hu _ hv => ht.indepC hu hv)
        (fun _ hu _ hv => ht.adjAC hu hv) with ⟨q, hq, hno⟩ | ⟨q, hq, hno⟩
      · exact ⟨q, Or.inl hq, fun a ha hg => ht.indepA hq ha (.inl hg), hno⟩
      · exact ⟨q, Or.inr hq, hno, fun c hc' hg => ht.indepC hq hc' (.inl hg)⟩
    have hp_le : deg G univ p ≤ (k : ℤ) := by
      rw [ht.deg_split p, deg_eq_zero_of_none hp_noA, deg_eq_zero_of_none hp_noB]
      have := deg_le_card_part G C p
      omega
    have hq_le : deg G univ q ≤ (k : ℤ) := by
      rw [ht.deg_split q, deg_eq_zero_of_none hq_noA, deg_eq_zero_of_none hq_noC]
      have := deg_le_card_part G B q
      omega
    by_cases hpq : p = q
    · -- `p = q ∈ A` has out - degree 0
      subst hpq
      have hpA : p ∈ A := by
        rcases hpAB with h1 | h1
        · exact h1
        · rcases hqAC with h2 | h2
          · exact h2
          · exact False.elim (disjoint_left.mp ht.2.2.1 (mem_union_right A h1) h2)
      have hp0 : deg G univ p = 0 := by
        rw [ht.deg_split p, deg_eq_zero_of_none hp_noA, deg_eq_zero_of_none hp_noB,
          deg_eq_zero_of_none hq_noC]
        ring
      have hsp : (k : ℤ) + 1 ≤ s p := by dsimp [s]; rw [hp0]; omega
      have hle_sum : s p ≤ ∑ v : Fin N, s v :=
        single_le_sum (fun v _ => hs_nonneg v) (mem_univ p)
      have hk1 : k = 1 := by omega
      have hsp2 : s p = 2 := by dsimp [s]; rw [hp0, hk1]; norm_num
      have hother : ∀ v : Fin N, v ≠ p → 2 ≤ deg G univ v := by
        intro v hvp
        have hsub : ({p, v} : Finset (Fin N)) ⊆ univ := subset_univ _
        have h2 := sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hs_nonneg w)
        rw [sum_pair hvp.symm] at h2
        have hsv0 : s v = 0 := by have := hs_nonneg v; omega
        dsimp [s] at hsv0
        omega
      -- Every `a ∈ A.erase p` beats both unique elements `b ∈ B`, `c ∈ C`
      obtain ⟨b, hbB⟩ := hBne
      obtain ⟨c, hcC⟩ := hCne
      have hB_eq : B = {b} := eq_singleton_iff_unique_mem.mpr ⟨hbB, fun x hx => by
        by_contra hxb
        have : 2 ≤ B.card := by
          have := card_le_card (show ({b, x} : Finset (Fin N)) ⊆ B by
            intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
              <;> assumption)
          rw [card_pair (Ne.symm hxb)] at this; exact this
        omega⟩
      have hC_eq : C = {c} := eq_singleton_iff_unique_mem.mpr ⟨hcC, fun x hx => by
        by_contra hxc
        have : 2 ≤ C.card := by
          have := card_le_card (show ({c, x} : Finset (Fin N)) ⊆ C by
            intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
              <;> assumption)
          rw [card_pair (Ne.symm hxc)] at this; exact this
        omega⟩
      have hAbe : ∀ a ∈ A.erase p, G a b ∧ G a c := by
        intro a ha
        have hap : a ≠ p := (mem_erase.mp ha).1
        have haA : a ∈ A := (mem_erase.mp ha).2
        have hdg := hother a hap
        have hsp := ht.deg_split a
        have hB1 : deg G {b} a = bit (G a b) := by simp [deg]
        have hC1 : deg G {c} a = bit (G a c) := by simp [deg]
        rw [deg_eq_zero_of_none (fun x hx => fun hg => ht.indepA haA hx (.inl hg)),
          hB_eq, hC_eq, hB1, hC1, zero_add] at hsp
        unfold bit at hsp
        constructor
        · by_contra hno
          rw [ite_eq_right hno] at hsp
          split_ifs at hsp <;> omega
        · by_contra hno
          rw [ite_eq_right hno] at hsp
          split_ifs at hsp <;> omega
      -- Sink between `b` and `c` has out-degree ≤ 1
      have hbc_adj : adj G b c := ht.adjBC hbB hcC
      have hbp : b ≠ p := fun he => by subst he; exact disjoint_left.mp ht.2.1 hpA hbB
      have hcp : c ≠ p := fun he => by
        subst he; exact disjoint_left.mp ht.2.2.1 (mem_union_left B hpA) hcC
      rcases hbc_adj with hbc | hcb
      · -- `b → c`, so `c` loses to `b` and to all `A.erase p`
        have hdg := hother c hcp
        have hsp := ht.deg_split c
        have hB0 : deg G B c = 0 := by
          rw [hB_eq]
          exact deg_eq_zero_of_none (fun x hx => (mem_singleton.mp hx) ▸ ho.2 b c hbc)
        rw [deg_eq_zero_of_none (fun x hx => fun hg => ht.indepC hcC hx (.inl hg)), hB0] at hsp
        have hdegA : deg G A c ≤ 1 := by
          unfold deg
          have h1 : ∑ a ∈ A, bit (G c a) = bit (G c p) + ∑ a ∈ A.erase p, bit (G c a) :=
            (add_sum_erase A (fun a => bit (G c a)) hpA).symm
          have h2 : ∑ a ∈ A.erase p, bit (G c a) = 0 :=
            deg_eq_zero_of_none (fun a ha => ho.2 a c (hAbe a ha).2)
          have h3 : bit (G c p) ≤ 1 := by unfold bit; split_ifs <;> omega
          omega
        omega
      · -- `c → b`, so `b` loses to `c` and to all `A.erase p`
        have hdg := hother b hbp
        have hsp := ht.deg_split b
        have hC0 : deg G C b = 0 := by
          rw [hC_eq]
          exact deg_eq_zero_of_none (fun x hx => (mem_singleton.mp hx) ▸ ho.2 c b hcb)
        rw [deg_eq_zero_of_none (fun x hx => fun hg => ht.indepB hbB hx (.inl hg)), hC0] at hsp
        have hdegA : deg G A b ≤ 1 := by
          unfold deg
          have h1 : ∑ a ∈ A, bit (G b a) = bit (G b p) + ∑ a ∈ A.erase p, bit (G b a) :=
            (add_sum_erase A (fun a => bit (G b a)) hpA).symm
          have h2 : ∑ a ∈ A.erase p, bit (G b a) = 0 :=
            deg_eq_zero_of_none (fun a ha => ho.2 a b (hAbe a ha).1)
          have h3 : bit (G b p) ≤ 1 := by unfold bit; split_ifs <;> omega
          omega
        omega
    · -- `p ≠ q`: both have degree `k`, all others have degree `≥ k + 1`
      have hsp1 : 1 ≤ s p := by dsimp [s]; omega
      have hsq1 : 1 ≤ s q := by dsimp [s]; omega
      have hpair : s p + s q ≤ ∑ v : Fin N, s v := by
        have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ ({p, q} : Finset (Fin N)))
          (fun v _ _ => hs_nonneg v)
        rwa [sum_pair hpq] at h2
      have hsp_eq : s p = 1 := by omega
      have hsq_eq : s q = 1 := by omega
      have hp_deg : deg G univ p = (k : ℤ) := by dsimp [s] at hsp_eq; omega
      have hq_deg : deg G univ q = (k : ℤ) := by dsimp [s] at hsq_eq; omega
      have hrest : ∀ v : Fin N, v ≠ p → v ≠ q → (k : ℤ) + 1 ≤ deg G univ v := by
        intro v hvp hvq
        have h3 := sum_le_sum_of_subset_of_nonneg (subset_univ ({p, q, v} : Finset (Fin N)))
          (fun w _ _ => hs_nonneg w)
        have hv_notin : v ∉ ({p, q} : Finset (Fin N)) := by simp [hvp, hvq]
        have htri : ∑ w ∈ ({p, q, v} : Finset (Fin N)), s w = s p + s q + s v := by
          rw [show ({p, q, v} : Finset (Fin N)) = insert v {p, q} by ext w; simp; tauto,
            sum_insert hv_notin, sum_pair hpq]
          ring
        rw [htri] at h3
        have hsv0 : s v = 0 := by have := hs_nonneg v; omega
        dsimp [s] at hsv0
        omega
      rcases hpAB with hpA | hpB
      · exact row4_aux ho hc ht k hk hAk hBk hCk hpq hpA hqAC hp_noB hq_noA hq_noC hp_deg hq_deg
          hrest
      · rcases hqAC with hqA | hqC
        · exact row4_aux ho hc ht.swapBC k hk hAk hCk hBk (Ne.symm hpq) hqA (Or.inr hpB)
            hq_noC hp_noA hp_noB hq_deg hp_deg (fun v hvq hvp => hrest v hvp hvq)
        · -- `p ∈ B` and `q ∈ C` impossible since `p` beats all `C` and `q` beats all `B`
          have hpC : ∀ c ∈ C, G p c := all_of_deg_eq_card (by
            have hsp := ht.deg_split p
            rw [deg_eq_zero_of_none hp_noA, deg_eq_zero_of_none hp_noB] at hsp
            omega)
          have hqB : ∀ b ∈ B, G q b := all_of_deg_eq_card (by
            have hsp := ht.deg_split q
            rw [deg_eq_zero_of_none hq_noA, deg_eq_zero_of_none hq_noC] at hsp
            omega)
          exact ho.2 p q (hpC q hqC) (hqB p hpB)
  have hterm : ∀ v : Fin N, 2 * s v ≤ ((h : ℤ) - deg G univ v) * ((h : ℤ) - deg G univ v - 1) := by
    intro v
    dsimp [s]
    have hhk : (h : ℤ) = (k : ℤ) + 2 := by omega
    rw [hhk]
    by_cases hd : deg G univ v ≤ (k : ℤ)
    · rw [max_eq_right (by omega)]
      nlinarith
    · rw [max_eq_left (by omega)]
      exact deficit_term_nonneg ((k : ℤ) + 2) (deg G univ v)
  have hle : ∑ v : Fin N, 2 * s v ≤ deficit G univ (h : ℤ) :=
    sum_le_sum fun v _ => hterm v
  rw [← mul_sum] at hle
  omega

/-! ### The exact eight realizable size-offset patterns -/

open scoped Classical in
/-- The eight realizable part-size offset patterns `(a - ⌈N/3⌉, b - ⌈N/3⌉, c - ⌈N/3⌉)`
indexed by `t = 3⌈N / 3⌉ - N ∈ {0, 1, 2}` (excluding `(1, 1, -2)` and `(2, -2, -2)`). -/
def realizableSizePatterns (t a b c : ℤ) : Prop :=
  (t = 0 ∧ ((a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = -1))) ∨
  (t = 1 ∧ ((a = 0 ∧ b = 0 ∧ c = -1) ∨ (a = 1 ∧ b = -1 ∧ c = -1) ∨ (a = 1 ∧ b = 0 ∧ c = -2))) ∨
  (t = 2 ∧ ((a = 0 ∧ b = -1 ∧ c = -1) ∨ (a = 0 ∧ b = 0 ∧ c = -2) ∨ (a = 1 ∧ b = -1 ∧ c = -2)))

open scoped Classical in
/-- Exact realizable tripartite partition and out-degree dispersion signature
for complete multipartite extremizers of order `N ≥ 7`. -/
def realizableExtremalParts (G : Fin N → Fin N → Prop) : Prop :=
  ∃ A B C : Finset (Fin N), TripartiteClasses G A B C ∧
    1 ≤ C.card ∧ C.card ≤ B.card ∧ B.card ≤ A.card ∧
    realizableSizePatterns (shift N) ((A.card : ℤ) - high N)
      ((B.card : ℤ) - high N) ((C.card : ℤ) - high N) ∧
    deficit G univ (high N) = if high N - (C.card : ℤ) = 2 then 2 else 0

open scoped Classical in
theorem realizableSizePatterns_imp_sizePatterns {t a b c : ℤ}
    (hp : realizableSizePatterns t a b c) : sizePatterns t a b c := by
  rcases hp with ⟨rfl, h | h⟩ | ⟨rfl, h | h | h⟩ | ⟨rfl, h | h | h⟩
  · exact Or.inl ⟨rfl, Or.inl h⟩
  · exact Or.inl ⟨rfl, Or.inr (Or.inl h)⟩
  · exact Or.inr (Or.inl ⟨rfl, Or.inl h⟩)
  · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl h)⟩)
  · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr h)⟩)
  · exact Or.inr (Or.inr ⟨rfl, Or.inl h⟩)
  · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl h)⟩)
  · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl h))⟩)

open scoped Classical in
/-- Upgraded complete if-and-only-if classification of all induced directed four-cycle-free
extremizers
of order `N ≥ 7` with complete multipartite shadow, excluding the two
non - realizable numerical rows `(1, 1, -2)` and `(2, -2, -2)`. -/
theorem multipartite_equality_realizable_iff (hN : 7 ≤ N)
    (G : Fin N → Fin N → Prop) (ho : oriented G) (hc : clean G) :
    (coordFlat G univ ∧ 2 * (FDF N G).card = fdfExactBound2 N) ↔
      realizableExtremalParts G := by
  rw [multipartite_equality_iff hN G ho hc]
  constructor
  · rintro ⟨A, B, C, hU, hd, hu, hC1, hCB, hBA, hA, hB, hC, hpat, hD⟩
    have ht : TripartiteClasses G A B C := ⟨hU, hd, hu, hA, hB, hC⟩
    have hh3 : 3 ≤ (N + 2) / 3 := by omega
    have hh_eq : high N = ↑((N + 2) / 3) := rfl
    refine ⟨A, B, C, ht, hC1, hCB, hBA, ?_, hD⟩
    rcases hpat with ⟨ht0, h1 | h2 | h3⟩ | ⟨ht1, h1 | h2 | h3⟩ | ⟨ht2, h1 | h2 | h3 | h4⟩
    · exact Or.inl ⟨ht0, Or.inl h1⟩
    · exact Or.inl ⟨ht0, Or.inr h2⟩
    · exfalso
      have hD4 := excluded_row_11m2_deficit ho hc ht ((N + 2) / 3) hh3
        (by omega) (by omega) (by omega)
      have : high N - (C.card : ℤ) = 2 := by omega
      rw [ite_eq_left this] at hD
      rw [← hh_eq] at hD4
      omega
    · exact Or.inr (Or.inl ⟨ht1, Or.inl h1⟩)
    · exact Or.inr (Or.inl ⟨ht1, Or.inr (Or.inl h2)⟩)
    · exact Or.inr (Or.inl ⟨ht1, Or.inr (Or.inr h3)⟩)
    · exact Or.inr (Or.inr ⟨ht2, Or.inl h1⟩)
    · exact Or.inr (Or.inr ⟨ht2, Or.inr (Or.inl h2)⟩)
    · exact Or.inr (Or.inr ⟨ht2, Or.inr (Or.inr h3)⟩)
    · exfalso
      have hD6 := excluded_row_2m2m2_deficit ho hc ht ((N + 2) / 3) hh3
        (by omega) (by omega) (by omega)
      have : high N - (C.card : ℤ) = 2 := by omega
      rw [ite_eq_left this] at hD
      rw [← hh_eq] at hD6
      omega
  · rintro ⟨A, B, C, ⟨hU, hd, hu, hA, hB, hC⟩, hC1, hCB, hBA, hpat, hD⟩
    exact ⟨A, B, C, hU, hd, hu, hC1, hCB, hBA, hA, hB, hC,
      realizableSizePatterns_imp_sizePatterns hpat, hD⟩

/-! ### General Ferrers-reversal tripartite orientation & explicit witnesses -/

open scoped Classical in
/-- General complete tripartite orientation obtained from the cyclic orientation
`A → B → C → A` by reversing initial prefixes `j < r i`, `l < s j`, `i < u l`
on the three cross boards. -/
def ferrersTri {a b c : ℕ} (r : Fin a → ℕ) (s : Fin b → ℕ) (u : Fin c → ℕ) :
    (Fin a ⊕ (Fin b ⊕ Fin c)) → (Fin a ⊕ (Fin b ⊕ Fin c)) → Prop
  | .inl i, .inr (.inl j) => r i ≤ j.val
  | .inr (.inl j), .inl i => j.val < r i
  | .inr (.inl j), .inr (.inr l) => s j ≤ l.val
  | .inr (.inr l), .inr (.inl j) => l.val < s j
  | .inr (.inr l), .inl i => u l ≤ i.val
  | .inl i, .inr (.inr l) => i.val < u l
  | _, _ => False

open scoped Classical in
/-- The numerical tag of a vertex in the disjoint sum of the three parts. -/
def triTag {a b c : ℕ} : Fin a ⊕ (Fin b ⊕ Fin c) → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

open scoped Classical in
private theorem ferrersTri_oriented {a b c : ℕ} (r : Fin a → ℕ) (s : Fin b → ℕ) (u : Fin c → ℕ) :
    oriented (ferrersTri r s u) := by
  constructor
  · rintro (i | j | l) <;> simp [ferrersTri]
  · rintro (i | j | l) (i' | j' | l') h1 h2 <;> simp [ferrersTri] at h1 h2 <;> omega

open scoped Classical in
private theorem ferrersTri_adj {a b c : ℕ} (r : Fin a → ℕ) (s : Fin b → ℕ) (u : Fin c → ℕ)
    (x y : Fin a ⊕ (Fin b ⊕ Fin c)) :
    adj (ferrersTri r s u) x y ↔ triTag x ≠ triTag y := by
  rcases x with i | j | l <;> rcases y with i' | j' | l' <;>
    simp [adj, ferrersTri, triTag] <;> omega

open scoped Classical in
private theorem ferrersTri_clean {a b c : ℕ} {r : Fin a → ℕ} {s : Fin b → ℕ} {u : Fin c → ℕ}
    (hr : Antitone r) (hs : Antitone s) (hu : Antitone u) :
    clean (ferrersTri r s u) := by
  rw [clean_iff_nested (ferrersTri_oriented r s u) (ferrersTri_adj r s u)]
  intro x y hxy k
  rcases x with i | j | l <;> rcases y with i' | j' | l' <;> simp [triTag] at hxy
  · rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl
    · exact Or.inl fun z hz h => by
        rcases z with _ | j | l
        · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
        · simp only [triTag, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hz h ⊢
        · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
    · rcases le_total i i' with hle | hle
      · exact Or.inl fun z hz h => by
          rcases z with _ | j | l
          · simp only [triTag, Fin.isValue, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one] at hz h ⊢
          · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
            exact le_trans (hr hle) h
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
      · exact Or.inr fun z hz h => by
          rcases z with _ | j | l
          · simp only [triTag, Fin.isValue, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one] at hz h ⊢
          · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
            exact le_trans (hr hle) h
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
    · rcases le_total i i' with hle | hle
      · exact Or.inr fun z hz h => by
          rcases z with _ | j | l
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
          · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
            exact lt_of_le_of_lt hle h
      · exact Or.inl fun z hz h => by
          rcases z with _ | j | l
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
          · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
            exact lt_of_le_of_lt hle h
  · rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl
    · rcases le_total j j' with hle | hle
      · exact Or.inr fun z hz h => by
          rcases z with i | _ | l
          · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
            exact lt_of_le_of_lt hle h
          · simp only [triTag, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hz h ⊢
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
      · exact Or.inl fun z hz h => by
          rcases z with i | _ | l
          · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
            exact lt_of_le_of_lt hle h
          · simp only [triTag, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hz h ⊢
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
    · exact Or.inl fun z hz h => by
        rcases z with i | _ | l
        · simp only [triTag, Fin.isValue, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one] at hz h ⊢
        · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
        · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
    · rcases le_total j j' with hle | hle
      · exact Or.inl fun z hz h => by
          rcases z with i | _ | l
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
          · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
            exact le_trans (hs hle) h
      · exact Or.inr fun z hz h => by
          rcases z with i | _ | l
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
          · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
            exact le_trans (hs hle) h
  · rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl
    · rcases le_total l l' with hle | hle
      · exact Or.inl fun z hz h => by
          rcases z with i | j | _
          · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
            exact le_trans (hu hle) h
          · simp only [triTag, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hz h ⊢
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
      · exact Or.inr fun z hz h => by
          rcases z with i | j | _
          · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
            exact le_trans (hu hle) h
          · simp only [triTag, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hz h ⊢
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
    · rcases le_total l l' with hle | hle
      · exact Or.inr fun z hz h => by
          rcases z with i | j | _
          · simp only [triTag, Fin.isValue, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one] at hz h ⊢
          · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
            exact lt_of_le_of_lt hle h
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
      · exact Or.inl fun z hz h => by
          rcases z with i | j | _
          · simp only [triTag, Fin.isValue, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one] at hz h ⊢
          · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢
            exact lt_of_le_of_lt hle h
          · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
    · exact Or.inl fun z hz h => by
        rcases z with i | j | _
        · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
        · simp only [triTag, Fin.isValue, Fin.reduceEq] at hz h ⊢
        · simp only [triTag, Fin.isValue, ferrersTri] at hz h ⊢

open scoped Classical in
private theorem sum_bit_filter {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x : α, bit (p x)) = (((univ : Finset α).filter p).card : ℤ) := by
  have h : (∑ x : α, bit (p x)) = ∑ x : α, if p x then (1 : ℤ) else 0 := by
    refine sum_congr rfl fun x _ => ?_
    unfold bit
    by_cases hp : p x <;> simp [hp]
  rw [h, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]

open scoped Classical in
private theorem sum_bit_fin_ge (m k : ℕ) (hk : k ≤ m) :
    (∑ j : Fin m, bit (k ≤ j.val)) = ((m - k : ℕ) : ℤ) := by
  rw [sum_bit_filter]
  congr 1
  have hcompl : ((univ : Finset (Fin m)).filter fun j : Fin m => j.val < k).card = k := by
    have hbij : ((univ : Finset (Fin m)).filter fun j : Fin m => j.val < k).card =
        (Finset.range k).card := by
      refine card_bij (fun j _ => j.val) (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
        (fun _ _ _ _ h => Fin.ext h) (fun x hx => ?_)
      have hxk : x < k := mem_range.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hxk hk⟩, mem_filter.mpr ⟨mem_univ _, hxk⟩, rfl⟩
    rw [hbij, card_range]
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun j : Fin m => j.val < k)
  simp only [card_univ, Fintype.card_fin, not_lt] at htot
  omega

open scoped Classical in
private theorem ferrersTri_deg_A {a b c : ℕ} {r : Fin a → ℕ} {s : Fin b → ℕ} {u : Fin c → ℕ}
    (hr : ∀ i, r i ≤ b) (i : Fin a) :
    deg (ferrersTri r s u) univ (.inl i) =
      ((b - r i : ℕ) : ℤ) + (((univ : Finset (Fin c)).filter fun l => i.val < u l).card : ℤ) := by
  unfold deg
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ x : Fin a, bit (ferrersTri r s u (.inl i) (.inl x)) = 0 := by
    simp [ferrersTri, bit]
  rw [h1, zero_add]
  simp only [ferrersTri]
  rw [sum_bit_fin_ge b (r i) (hr i), sum_bit_filter]

open scoped Classical in
private theorem ferrersTri_deg_B {a b c : ℕ} {r : Fin a → ℕ} {s : Fin b → ℕ} {u : Fin c → ℕ}
    (hs : ∀ j, s j ≤ c) (j : Fin b) :
    deg (ferrersTri r s u) univ (.inr (.inl j)) =
      (((univ : Finset (Fin a)).filter fun i => j.val < r i).card : ℤ) + ((c - s j : ℕ) : ℤ) := by
  unfold deg
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ x : Fin b, bit (ferrersTri r s u (.inr (.inl j)) (.inr (.inl x))) = 0 := by
    simp [ferrersTri, bit]
  rw [h1, zero_add]
  simp only [ferrersTri]
  rw [sum_bit_filter, sum_bit_fin_ge c (s j) (hs j)]

open scoped Classical in
private theorem ferrersTri_deg_C {a b c : ℕ} {r : Fin a → ℕ} {s : Fin b → ℕ} {u : Fin c → ℕ}
    (hu : ∀ l, u l ≤ a) (l : Fin c) :
    deg (ferrersTri r s u) univ (.inr (.inr l)) =
      ((a - u l : ℕ) : ℤ) + (((univ : Finset (Fin b)).filter fun j => l.val < s j).card : ℤ) := by
  unfold deg
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ x : Fin c, bit (ferrersTri r s u (.inr (.inr l)) (.inr (.inr x))) = 0 := by
    simp [ferrersTri, bit]
  rw [h1, add_zero]
  simp only [ferrersTri]
  rw [sum_bit_fin_ge a (u l) (hu l), sum_bit_filter]

open scoped Classical in
/-- The equivalence splitting `Fin N` at the boundaries specified by three part sizes. -/
def equivSum3 {a b c N : ℕ} (h : a + b + c = N) :
    Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c) :=
  (finCongr h.symm).trans
    ((finCongr (Nat.add_assoc a b c)).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)))

open scoped Classical in
/-- Transport a `ferrersTri` orientation to `Fin N` via an explicit equivalence. -/
def ferrersOnFin {a b c N : ℕ} (h : a + b + c = N)
    (r : Fin a → ℕ) (s : Fin b → ℕ) (u : Fin c → ℕ) (x y : Fin N) : Prop :=
  ferrersTri r s u (equivSum3 h x) (equivSum3 h y)

open scoped Classical in
theorem ferrersOnFin_props {a b c N : ℕ} (h : a + b + c = N)
    {r : Fin a → ℕ} {s : Fin b → ℕ} {u : Fin c → ℕ}
    (hr : Antitone r) (hs : Antitone s) (hu : Antitone u) :
    let G := ferrersOnFin h r s u
    let e := equivSum3 h
    let A : Finset (Fin N) := univ.filter fun x => triTag (e x) = 0
    let B : Finset (Fin N) := univ.filter fun x => triTag (e x) = 1
    let C : Finset (Fin N) := univ.filter fun x => triTag (e x) = 2
    oriented G ∧ clean G ∧ TripartiteClasses G A B C ∧
    A.card = a ∧ B.card = b ∧ C.card = c ∧
    ∀ q : ℤ, deficit G univ q =
      (∑ i : Fin a, (q - deg (ferrersTri r s u) univ (.inl i)) *
        (q - deg (ferrersTri r s u) univ (.inl i) - 1)) +
      (∑ j : Fin b, (q - deg (ferrersTri r s u) univ (.inr (.inl j))) *
        (q - deg (ferrersTri r s u) univ (.inr (.inl j)) - 1)) +
      (∑ l : Fin c, (q - deg (ferrersTri r s u) univ (.inr (.inr l))) *
        (q - deg (ferrersTri r s u) univ (.inr (.inr l)) - 1)) := by
  intro G e A B C
  have ho : oriented G :=
    ⟨fun x => (ferrersTri_oriented r s u).1 (e x),
     fun x y hxy => (ferrersTri_oriented r s u).2 _ _ hxy⟩
  have hcl : clean G := by
    rintro ⟨x1, x2, x3, x4, h12, h13, h14, h23, h24, h34, g1, g2, g3, g4, n1, n2, n3, n4⟩
    exact ferrersTri_clean hr hs hu
      ⟨e x1, e x2, e x3, e x4, e.injective.ne h12, e.injective.ne h13, e.injective.ne h14,
       e.injective.ne h23, e.injective.ne h24, e.injective.ne h34,
       g1, g2, g3, g4, n1, n2, n3, n4⟩
  have hadj : ∀ x y, adj G x y ↔ triTag (e x) ≠ triTag (e y) := fun x y =>
    ferrersTri_adj r s u (e x) (e y)
  have htri : TripartiteClasses G A B C := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext x
      simp only [A, B, C, mem_univ, mem_union, mem_filter, true_and, true_iff]
      have : triTag (e x) = 0 ∨ triTag (e x) = 1 ∨ triTag (e x) = 2 := by omega
      tauto
    · rw [disjoint_left]; intro x hxA hxB
      simp only [A, B, mem_filter] at hxA hxB; omega
    · rw [disjoint_left]; intro x hxAB hxC
      simp only [A, B, C, mem_union, mem_filter] at hxAB hxC; rcases hxAB with h1 | h1 <;> omega
    · intro x hx; ext y
      simp only [A, coordClass, mem_filter, mem_univ, true_and, hadj, not_not] at hx ⊢
      rw [hx]; exact eq_comm
    · intro x hx; ext y
      simp only [B, coordClass, mem_filter, mem_univ, true_and, hadj, not_not] at hx ⊢
      rw [hx]; exact eq_comm
    · intro x hx; ext y
      simp only [C, coordClass, mem_filter, mem_univ, true_and, hadj, not_not] at hx ⊢
      rw [hx]; exact eq_comm
  have hcardA : A.card = a := by
    have hbij : (univ : Finset (Fin a)).card = A.card := by
      refine card_bij (fun i _ => e.symm (.inl i))
        (fun i _ => mem_filter.mpr ⟨mem_univ _, by simp [triTag]⟩)
        (fun _ _ _ _ hEq => Sum.inl.inj (e.symm.injective hEq)) (fun x hx => ?_)
      have hx0 := (mem_filter.mp hx).2
      cases h : e x with
      | inl i => exact ⟨i, mem_univ _, e.injective (by simp [h])⟩
      | inr y => rw [h] at hx0; cases y <;> simp [triTag] at hx0
    simpa using hbij.symm
  have hcardB : B.card = b := by
    have hbij : (univ : Finset (Fin b)).card = B.card := by
      refine card_bij (fun j _ => e.symm (.inr (.inl j)))
        (fun j _ => mem_filter.mpr ⟨mem_univ _, by simp [triTag]⟩)
        (fun _ _ _ _ hEq => Sum.inl.inj (Sum.inr.inj (e.symm.injective hEq))) (fun x hx => ?_)
      have hx1 := (mem_filter.mp hx).2
      cases h : e x with
      | inl _ => rw [h] at hx1; simp [triTag] at hx1
      | inr y => cases y with
        | inl j => exact ⟨j, mem_univ _, e.injective (by simp [h])⟩
        | inr _ => rw [h] at hx1; simp [triTag] at hx1
    simpa using hbij.symm
  have hcardC : C.card = c := by
    have htot : A.card + B.card + C.card = N := by
      have := congrArg Finset.card htri.1
      rw [card_univ, Fintype.card_fin, card_union_of_disjoint htri.2.2.1,
        card_union_of_disjoint htri.2.1] at this
      exact this.symm
    omega
  refine ⟨ho, hcl, htri, hcardA, hcardB, hcardC, fun q => ?_⟩
  have hdeg : ∀ x : Fin N, deg G univ x = deg (ferrersTri r s u) univ (e x) := by
    intro x
    unfold deg
    exact Fintype.sum_equiv e (fun y => bit (G x y)) (fun z => bit (ferrersTri r s u (e x) z))
      (fun y => rfl)
  unfold deficit
  simp_rw [hdeg]
  rw [Fintype.sum_equiv e _
    (fun z => (q - deg (ferrersTri r s u) univ z) * (q - deg (ferrersTri r s u) univ z - 1))
    (fun _ => rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]

/-! ### Explicit sharp witnesses for all eight realizable rows and the two excluded rows -/

open scoped Classical in
/-- Realizability of all eight patterns in `realizableSizePatterns`: for every
`N ≥ 7` and every ordered triple `(a, b, c)` matching one of the eight rows,
there is an explicit clean orientation of `K_{a, b, c}` attaining `2 |FDF(G)| = B_N`. -/
theorem realizableSizePatterns_realized (hN : 7 ≤ N) (a b c : ℕ) (hsum : a + b + c = N)
    (hpat : realizableSizePatterns (shift N) ((a : ℤ) - high N)
      ((b : ℤ) - high N) ((c : ℤ) - high N)) :
    ∃ (G : Fin N → Fin N → Prop) (A B C : Finset (Fin N)),
      oriented G ∧ clean G ∧ TripartiteClasses G A B C ∧
      A.card = a ∧ B.card = b ∧ C.card = c ∧
      2 * (FDF N G).card = fdfExactBound2 N := by
  have hh3 : 3 ≤ high N := by unfold high; omega
  have h1 : 1 ≤ c ∧ c ≤ b ∧ b ≤ a := by
    rcases hpat with ⟨_, h | h⟩ | ⟨_, h | h | h⟩ | ⟨_, h | h | h⟩ <;> omega
  -- Decide between Construction I (balanced rows) and Construction II (five unbalanced rows)
  by_cases hbal :
      ((a : ℤ) - high N = 0 ∧ (b : ℤ) - high N = 0 ∧ (c : ℤ) - high N = 0) ∨
      ((a : ℤ) - high N = 0 ∧ (b : ℤ) - high N = 0 ∧ (c : ℤ) - high N = -1) ∨
      ((a : ℤ) - high N = 0 ∧ (b : ℤ) - high N = -1 ∧ (c : ℤ) - high N = -1)
  · -- Construction I: pure cyclic orientation (`r = 0, s = 0, u = 0`)
    obtain ⟨ho, hcl, htri, hca, hcb, hcc, hdef⟩ :=
      ferrersOnFin_props hsum (r := fun _ : Fin a => 0) (s := fun _ : Fin b => 0)
        (u := fun _ : Fin c => 0) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    refine ⟨_, _, _, _, ho, hcl, htri, hca, hcb, hcc, ?_⟩
    have hD0 : deficit (ferrersOnFin hsum (fun _ => 0) (fun _ => 0) (fun _ => 0)) univ
      (high N) = 0 := by
      rw [hdef]
      have hA0 : ∀ i : Fin a, deg (ferrersTri (fun _ : Fin a => 0) (fun _ : Fin b => 0)
        (fun _ : Fin c => 0)) univ (.inl i) = b := by
        intro i; rw [ferrersTri_deg_A (fun _ => by omega)]; simp
      have hB0 : ∀ j : Fin b, deg (ferrersTri (fun _ : Fin a => 0) (fun _ : Fin b => 0)
        (fun _ : Fin c => 0)) univ (.inr (.inl j)) = c := by
        intro j; rw [ferrersTri_deg_B (fun _ => by omega)]; simp
      have hC0 : ∀ l : Fin c, deg (ferrersTri (fun _ : Fin a => 0) (fun _ : Fin b => 0)
        (fun _ : Fin c => 0)) univ (.inr (.inr l)) = a := by
        intro l; rw [ferrersTri_deg_C (fun _ => by omega)]; simp
      simp_rw [hA0, hB0, hC0]
      have h0A : (high N - (b : ℤ)) * (high N - b - 1) = 0 := by
        rcases hbal with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;>
          first | (rw [show (b : ℤ) = high N by omega]; ring) |
            (rw [show (b : ℤ) = high N - 1 by omega]; ring)
      have h0B : (high N - (c : ℤ)) * (high N - c - 1) = 0 := by
        rcases hbal with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;>
          first | (rw [show (c : ℤ) = high N by omega]; ring) |
            (rw [show (c : ℤ) = high N - 1 by omega]; ring)
      have h0C : (high N - (a : ℤ)) * (high N - a - 1) = 0 := by
        rcases hbal with ⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩ <;>
          (rw [show (a : ℤ) = high N by omega]; ring)
      simp [h0A, h0B, h0C]
    have hiff := (multipartite_equality_realizable_iff hN _ ho hcl).mpr
      ⟨_, _, _, htri, by omega, by omega, by omega, by rw [hca, hcb, hcc]; exact hpat, by
        have hnc : ¬(high N - (c : ℤ) = 2) := by
          rcases hbal with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> omega
        rw [hD0, hcc, ite_eq_right hnc]⟩
    exact hiff.2
  · -- Construction II: `r = (b - 1, 0, ...)`, `s = 0`, `u = (1, ..., 1)`
    let r : Fin a → ℕ := fun i => if i.val = 0 then b - 1 else 0
    let s : Fin b → ℕ := fun _ => 0
    let u : Fin c → ℕ := fun _ => 1
    have hr_anti : Antitone r := by
      intro i j hij; dsimp [r]; split_ifs <;> omega
    have hr_le : ∀ i, r i ≤ b := fun i => by dsimp [r]; split_ifs <;> omega
    have hu_le : ∀ l, u l ≤ a := fun _ => by dsimp [u]; omega
    have hs_anti : Antitone s := fun _ _ _ => le_rfl
    have hu_anti : Antitone u := fun _ _ _ => le_rfl
    obtain ⟨ho, hcl, htri, hca, hcb, hcc, hdef⟩ :=
      ferrersOnFin_props hsum hr_anti hs_anti hu_anti
    refine ⟨_, _, _, _, ho, hcl, htri, hca, hcb, hcc, ?_⟩
    have hunbal :
        ((a : ℤ) - high N = 1 ∧ (b : ℤ) - high N = 0 ∧ (c : ℤ) - high N = -1) ∨
        ((a : ℤ) - high N = 1 ∧ (b : ℤ) - high N = -1 ∧ (c : ℤ) - high N = -1) ∨
        ((a : ℤ) - high N = 1 ∧ (b : ℤ) - high N = 0 ∧ (c : ℤ) - high N = -2) ∨
        ((a : ℤ) - high N = 0 ∧ (b : ℤ) - high N = 0 ∧ (c : ℤ) - high N = -2) ∨
        ((a : ℤ) - high N = 1 ∧ (b : ℤ) - high N = -1 ∧ (c : ℤ) - high N = -2) := by
      rcases hpat with ⟨_, h | h⟩ | ⟨_, h | h | h⟩ | ⟨_, h | h | h⟩
      · exact False.elim (hbal (Or.inl h))
      · exact Or.inl h
      · exact False.elim (hbal (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact False.elim (hbal (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have hDA : ∀ i : Fin a,
        (high N - deg (ferrersTri r s u) univ (.inl i)) *
        (high N - deg (ferrersTri r s u) univ (.inl i) - 1) = 0 := by
      intro i
      rw [ferrersTri_deg_A hr_le i]
      by_cases hi : i.val = 0
      · have hfilt : ((univ : Finset (Fin c)).filter fun l : Fin c => i.val < u l) = univ := by
          ext l; simp [u, hi]
        rw [hfilt, card_univ, Fintype.card_fin]
        have hri : b - r i = 1 := by dsimp [r]; rw [ite_eq_left hi]; omega
        rw [hri]
        rcases hunbal with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;>
          first | (rw [show (c : ℤ) = high N - 1 by omega]; push_cast; ring) |
                  (rw [show (c : ℤ) = high N - 2 by omega]; push_cast; ring)
      · have hfilt : ((univ : Finset (Fin c)).filter fun l : Fin c => i.val < u l) = ∅ := by
          ext l; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt,
            u]; omega
        rw [hfilt, card_empty]
        have hri : b - r i = b := by dsimp [r]; rw [ite_eq_right hi]; omega
        rw [hri]
        rcases hunbal with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ | ⟨_, hb, _⟩ | ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;>
          first | (rw [show (b : ℤ) = high N by omega]; push_cast; ring) |
                  (rw [show (b : ℤ) = high N - 1 by omega]; push_cast; ring)
    have hDC : ∀ l : Fin c,
        (high N - deg (ferrersTri r s u) univ (.inr (.inr l))) *
        (high N - deg (ferrersTri r s u) univ (.inr (.inr l)) - 1) = 0 := by
      intro l
      rw [ferrersTri_deg_C hu_le l]
      have hfilt : ((univ : Finset (Fin b)).filter fun j : Fin b => l.val < s j) = ∅ := by
        ext j; simp [s]
      rw [hfilt, card_empty]
      have hul : ((a - u l : ℕ) : ℤ) = (a : ℤ) - 1 := by dsimp [u]; omega
      rw [hul]
      rcases hunbal with ⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩ <;>
        first | (rw [show (a : ℤ) = high N + 1 by omega]; push_cast; ring) |
                (rw [show (a : ℤ) = high N by omega]; push_cast; ring)
    have hDB : (∑ j : Fin b,
        (high N - deg (ferrersTri r s u) univ (.inr (.inl j))) *
        (high N - deg (ferrersTri r s u) univ (.inr (.inl j)) - 1)) =
        if high N - (c : ℤ) = 2 then 2 else 0 := by
      let jlast : Fin b := ⟨b - 1, by omega⟩
      rw [← add_sum_erase _ _ (mem_univ jlast)]
      have hrest0 : ∑ j ∈ univ.erase jlast,
          (high N - deg (ferrersTri r s u) univ (.inr (.inl j))) *
          (high N - deg (ferrersTri r s u) univ (.inr (.inl j)) - 1) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        have hne : j.val < b - 1 := by
          have := (mem_erase.mp hj).1
          have : j.val ≠ b - 1 := fun he => this (Fin.ext he)
          omega
        rw [ferrersTri_deg_B (fun _ => by dsimp [s]; omega) j]
        have hfilt : ((univ : Finset (Fin a)).filter fun i : Fin a => j.val < r i) =
            {⟨0, by omega⟩} := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_singleton, r]
          constructor
          · intro hlt; split_ifs at hlt with h0
            · exact Fin.ext h0
            · omega
          · intro he; subst he; simp [hne]
        rw [hfilt, card_singleton]
        have hsj : c - s j = c := by simp [s]
        rw [hsj]
        rcases hunbal with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;>
          first | (rw [show (c : ℤ) = high N - 1 by omega]; push_cast; ring) |
                  (rw [show (c : ℤ) = high N - 2 by omega]; push_cast; ring)
      rw [hrest0, add_zero, ferrersTri_deg_B (fun _ => by dsimp [s]; omega) jlast]
      have hfilt : ((univ : Finset (Fin a)).filter fun i : Fin a => jlast.val < r i) = ∅ := by
        ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt, r, jlast]
        split_ifs <;> omega
      rw [hfilt, card_empty]
      have hsj : c - s jlast = c := by simp [s]
      rw [hsj]
      rcases hunbal with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩
      · rw [ite_eq_right (by omega), show (c : ℤ) = high N - 1 by omega]; push_cast; ring
      · rw [ite_eq_right (by omega), show (c : ℤ) = high N - 1 by omega]; push_cast; ring
      · rw [ite_eq_left (by omega), show (c : ℤ) = high N - 2 by omega]; push_cast; ring
      · rw [ite_eq_left (by omega), show (c : ℤ) = high N - 2 by omega]; push_cast; ring
      · rw [ite_eq_left (by omega), show (c : ℤ) = high N - 2 by omega]; push_cast; ring
    have hD : deficit (ferrersOnFin hsum r s u) univ (high N) =
        if high N - (c : ℤ) = 2 then 2 else 0 := by
      rw [hdef, sum_eq_zero (fun i _ => hDA i), sum_eq_zero (fun l _ => hDC l), zero_add,
        add_zero, hDB]
    have hiff := (multipartite_equality_realizable_iff hN _ ho hcl).mpr
      ⟨_, _, _, htri, by omega, by omega, by omega, by rw [hca, hcb, hcc]; exact hpat, by
        rw [hD, hcc]⟩
    exact hiff.2

open scoped Classical in
private theorem tripartite_count_identity {G : Fin N → Fin N → Prop} {A B C : Finset (Fin N)}
    (ho : oriented G) (ht : TripartiteClasses G A B C) :
    2 * ((FDF N G).card : ℤ) + deficit G univ (high N) - fdfExactBound2 N =
      shift N * (shift N - 1) -
        ((A.card : ℤ) - high N + shift N) *
        ((B.card : ℤ) - high N + shift N) *
        ((C.card : ℤ) - high N + shift N) := by
  have hsum : (A.card : ℤ) + B.card + C.card = N := by
    have := congrArg Finset.card ht.1
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint ht.2.2.1,
      card_union_of_disjoint ht.2.1] at this
    exact_mod_cast this.symm
  have hred := reduction_high G ho
  have hf : coordFlat G univ := by
    intro u _ v _ hn w _
    have hcl : coordClass G univ u = coordClass G univ v := by
      have hv : v ∈ coordClass G univ u := mem_filter.mpr ⟨mem_univ v, hn⟩
      have huU : u ∈ A ∪ B ∪ C := by rw [← ht.1]; exact mem_univ u
      rcases mem_union.mp huU with hAB | hC
      · rcases mem_union.mp hAB with hA | hB
        · rw [ht.2.2.2.1 u hA] at hv ⊢; exact (ht.2.2.2.1 v hv).symm
        · rw [ht.2.2.2.2.1 u hB] at hv ⊢; exact (ht.2.2.2.2.1 v hv).symm
      · rw [ht.2.2.2.2.2 u hC] at hv ⊢; exact (ht.2.2.2.2.2 v hv).symm
    have hm := congrArg (fun X => w ∈ X) hcl
    simp only [coordClass, mem_filter, mem_univ, true_and] at hm
    exact not_iff_not.mp (Iff.of_eq hm)
  -- Evaluate `shadow3 G univ (high N)` directly on the three classes
  have hdeg : ∀ v : Fin N,
      (v ∈ A → deg (adj G) univ v = (N : ℤ) - A.card) ∧
      (v ∈ B → deg (adj G) univ v = (N : ℤ) - B.card) ∧
      (v ∈ C → deg (adj G) univ v = (N : ℤ) - C.card) := by
    intro v
    have hc := coord_class_card G univ v
    rw [card_univ, Fintype.card_fin] at hc
    refine ⟨fun hv => by rw [ht.2.2.2.1 v hv] at hc; omega,
            fun hv => by rw [ht.2.2.2.2.1 v hv] at hc; omega,
            fun hv => by rw [ht.2.2.2.2.2 v hv] at hc; omega⟩
  have hsum_split (f : Fin N → ℤ) :
      (∑ v : Fin N, f v) = (∑ v ∈ A, f v) + (∑ v ∈ B, f v) + (∑ v ∈ C, f v) := by
    rw [← sum_union ht.2.1, ← sum_union ht.2.2.1, ← ht.1]
  have hsq : squares (adj G) univ =
      (A.card : ℤ) * ((N : ℤ) - A.card) ^ 2 + (B.card : ℤ) * ((N : ℤ) - B.card) ^ 2 +
      (C.card : ℤ) * ((N : ℤ) - C.card) ^ 2 := by
    unfold squares
    rw [hsum_split (fun v => (deg (adj G) univ v) ^ 2)]
    have hA' : ∑ v ∈ A, (deg (adj G) univ v) ^ 2 = (A.card : ℤ) * ((N : ℤ) - A.card) ^ 2 := by
      rw [sum_congr rfl (fun v hv => by rw [(hdeg v).1 hv]), sum_const, nsmul_eq_mul]
    have hB' : ∑ v ∈ B, (deg (adj G) univ v) ^ 2 = (B.card : ℤ) * ((N : ℤ) - B.card) ^ 2 := by
      rw [sum_congr rfl (fun v hv => by rw [(hdeg v).2.1 hv]), sum_const, nsmul_eq_mul]
    have hC' : ∑ v ∈ C, (deg (adj G) univ v) ^ 2 = (C.card : ℤ) * ((N : ℤ) - C.card) ^ 2 := by
      rw [sum_congr rfl (fun v hv => by rw [(hdeg v).2.2 hv]), sum_const, nsmul_eq_mul]
    rw [hA', hB', hC']
  have harcs_adj : arcs (adj G) univ =
      (A.card : ℤ) * ((N : ℤ) - A.card) + (B.card : ℤ) * ((N : ℤ) - B.card) +
      (C.card : ℤ) * ((N : ℤ) - C.card) := by
    unfold arcs
    rw [hsum_split (fun v => deg (adj G) univ v)]
    have hA' : ∑ v ∈ A, deg (adj G) univ v = (A.card : ℤ) * ((N : ℤ) - A.card) := by
      rw [sum_congr rfl (fun v hv => by rw [(hdeg v).1 hv]), sum_const, nsmul_eq_mul]
    have hB' : ∑ v ∈ B, deg (adj G) univ v = (B.card : ℤ) * ((N : ℤ) - B.card) := by
      rw [sum_congr rfl (fun v hv => by rw [(hdeg v).2.1 hv]), sum_const, nsmul_eq_mul]
    have hC' : ∑ v ∈ C, deg (adj G) univ v = (C.card : ℤ) * ((N : ℤ) - C.card) := by
      rw [sum_congr rfl (fun v hv => by rw [(hdeg v).2.2 hv]), sum_const, nsmul_eq_mul]
    rw [hA', hB', hC']
  have hl := links_diag ho (univ : Finset (Fin N))
  change arcs (adj G) univ = 2 * arcs G univ at hl
  have ht6 := coord_flat_tri G univ hf
  change tri6 (adj G) univ = 2 * squares (adj G) univ - (univ.card : ℤ) * arcs (adj G) univ at ht6
  rw [card_univ, Fintype.card_fin] at ht6
  have hsh : shadow3 G univ (high N) =
      -3 * ((A.card : ℤ) - high N + shift N) *
           ((B.card : ℤ) - high N + shift N) *
           ((C.card : ℤ) - high N + shift N) := by
    rw [shadow3, h3, ht6, card_univ, Fintype.card_fin]
    have hshift : shift N = 3 * high N - N := rfl
    have hmul : 6 * high N * arcs G univ = 3 * high N * arcs (adj G) univ := by rw [hl]; ring
    rw [show 6 * high N * arcs G univ = 3 * high N * arcs (adj G) univ from hmul, hsq,
      harcs_adj, hshift]
    rw [show (N : ℤ) = (A.card : ℤ) + B.card + C.card from hsum.symm]
    ring
  rw [hsh] at hred
  linarith only [hred]

open scoped Classical in
/-- Exact loss and sharp attainment for excluded row `(1, 1, -2)`: on `K_{h+1,h+1,h-2}`
(`h ≥ 3`, `N = 3h`), every clean orientation loses at least one FDF triple from
`fdfExactBound (3h)`, and Construction III attains `deficit = 4` (loss exactly one triple). -/
theorem excluded_row_11m2_sharp (h : ℕ) (hh : 3 ≤ h) :
    (∀ (G : Fin (3 * h) → Fin (3 * h) → Prop) (A B C : Finset (Fin (3 * h))),
      oriented G → clean G → TripartiteClasses G A B C →
      A.card = h + 1 → B.card = h + 1 → C.card = h - 2 →
      2 * (FDF (3 * h) G).card + 2 ≤ fdfExactBound2 (3 * h)) ∧
    (∃ (G : Fin (3 * h) → Fin (3 * h) → Prop) (A B C : Finset (Fin (3 * h))),
      oriented G ∧ clean G ∧ TripartiteClasses G A B C ∧
      A.card = h + 1 ∧ B.card = h + 1 ∧ C.card = h - 2 ∧
      deficit G univ (h : ℤ) = 4 ∧
      2 * (FDF (3 * h) G).card + 2 = fdfExactBound2 (3 * h)) := by
  have hh_eq : high (3 * h) = (h : ℤ) := by unfold high; omega
  have hs_eq : shift (3 * h) = 0 := by unfold shift; rw [hh_eq]; push_cast; ring
  constructor
  · intro G A B C ho hcl htri hA hB hC
    have hD := excluded_row_11m2_deficit ho hcl htri h hh hA hB hC
    have hid := tripartite_count_identity ho htri
    rw [hh_eq, hs_eq, hA, hB, hC] at hid
    have hCcast : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by omega
    rw [hCcast] at hid
    push_cast at hid
    omega
  · -- Construction III: `r = (h, h - 1, 1, ..., 1, 0)`, `s = (h - 2, 0, ...)`, `u = (2, ..., 2)`
    have hsum : (h + 1) + (h + 1) + (h - 2) = 3 * h := by omega
    let r : Fin (h + 1) → ℕ := fun i =>
      if i.val = 0 then h else if i.val = 1 then h - 1 else if i.val < h then 1 else 0
    let s : Fin (h + 1) → ℕ := fun j => if j.val = 0 then h - 2 else 0
    let u : Fin (h - 2) → ℕ := fun _ => 2
    have hr_anti : Antitone r := by intro i j hij; dsimp [r]; split_ifs <;> omega
    have hs_anti : Antitone s := by intro i j hij; dsimp [s]; split_ifs <;> omega
    have hr_le : ∀ i, r i ≤ h + 1 := fun i => by dsimp [r]; split_ifs <;> omega
    have hs_le : ∀ j, s j ≤ h - 2 := fun j => by dsimp [s]; split_ifs <;> omega
    have hu_le : ∀ l, u l ≤ h + 1 := fun _ => by dsimp [u]; omega
    have hu_anti : Antitone u := fun _ _ _ => le_rfl
    obtain ⟨ho, hcl, htri, hca, hcb, hcc, hdef⟩ :=
      ferrersOnFin_props hsum hr_anti hs_anti hu_anti
    have hD : deficit (ferrersOnFin hsum r s u) univ (h : ℤ) = 4 := by
      rw [hdef]
      -- Sum over A: only `i = h` has cost 2 (degree `h+1`), all others have degree `h-1` or `h`
      have hA_sum : (∑ i : Fin (h + 1),
          ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i)) *
          ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i) - 1)) = 2 := by
        let ilast : Fin (h + 1) := ⟨h, by omega⟩
        rw [← add_sum_erase _ _ (mem_univ ilast)]
        have hlast : deg (ferrersTri r s u) univ (.inl ilast) = (h : ℤ) + 1 := by
          rw [ferrersTri_deg_A hr_le ilast]
          have hri : h + 1 - r ilast = h + 1 := by dsimp [r, ilast]; split_ifs <;> omega
          have hfilt : ((univ : Finset (Fin (h - 2))).filter fun l => ilast.val < u l) = ∅ := by
            ext l; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt,
              u, ilast]; omega
          rw [hri, hfilt, card_empty]; push_cast; ring
        have hrest : ∑ i ∈ univ.erase ilast,
            ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i)) *
            ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i) - 1) = 0 := by
          refine sum_eq_zero fun i hi => ?_
          have hlt : i.val < h := by
            have := (mem_erase.mp hi).1
            have : i.val ≠ h := fun he => this (Fin.ext he)
            omega
          rw [ferrersTri_deg_A hr_le i]
          by_cases h0 : i.val = 0
          · have hri : h + 1 - r i = 1 := by dsimp [r]; rw [ite_eq_left h0]; omega
            have hfilt : ((univ : Finset (Fin (h - 2))).filter fun l => i.val < u l) = univ := by
              ext l; simp [u, h0]
            rw [hri, hfilt, card_univ, Fintype.card_fin]
            have : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by omega
            rw [this]; push_cast; ring
          · by_cases h1 : i.val = 1
            · have hri : h + 1 - r i = 2 := by
                dsimp [r]
                rw [ite_eq_right h0, ite_eq_left h1]
                omega
              have hfilt : ((univ : Finset (Fin (h - 2))).filter fun l => i.val < u l) = univ := by
                ext l; simp [u, h1]
              rw [hri, hfilt, card_univ, Fintype.card_fin]
              have : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by omega
              rw [this]; push_cast; ring
            · have hri : h + 1 - r i = h := by
                dsimp [r]
                rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left hlt]
                omega
              have hfilt : ((univ : Finset (Fin (h - 2))).filter fun l => i.val < u l) = ∅ := by
                ext l; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false,
                  not_lt, u]; omega
              rw [hri, hfilt, card_empty]; push_cast; ring
        rw [hlast, hrest]; ring
      -- Sum over B: only `j = h` has cost 2 (degree `h-2`), all others have degree `h-1` or `h`
      have hB_sum : (∑ j : Fin (h + 1),
          ((h : ℤ) - deg (ferrersTri r s u) univ (.inr (.inl j))) *
          ((h : ℤ) - deg (ferrersTri r s u) univ (.inr (.inl j)) - 1)) = 2 := by
        let jlast : Fin (h + 1) := ⟨h, by omega⟩
        rw [← add_sum_erase _ _ (mem_univ jlast)]
        have hlast : deg (ferrersTri r s u) univ (.inr (.inl jlast)) = (h : ℤ) - 2 := by
          rw [ferrersTri_deg_B hs_le jlast]
          have hsj : h - 2 - s jlast = h - 2 := by dsimp [s, jlast]; split_ifs <;> omega
          have hfilt : ((univ : Finset (Fin (h + 1))).filter fun i => jlast.val < r i) = ∅ := by
            ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt,
              r, jlast]
            split_ifs <;> omega
          rw [hsj, hfilt, card_empty]; omega
        have hrest : ∑ j ∈ univ.erase jlast,
            ((h : ℤ) - deg (ferrersTri r s u) univ (.inr (.inl j))) *
            ((h : ℤ) - deg (ferrersTri r s u) univ (.inr (.inl j)) - 1) = 0 := by
          refine sum_eq_zero fun j hj => ?_
          have hlt : j.val < h := by
            have := (mem_erase.mp hj).1
            have : j.val ≠ h := fun he => this (Fin.ext he)
            omega
          rw [ferrersTri_deg_B hs_le j]
          by_cases h0 : j.val = 0
          · have hsj : h - 2 - s j = 0 := by dsimp [s]; rw [ite_eq_left h0]; omega
            have hfilt : ((univ : Finset (Fin (h + 1))).filter fun i => j.val < r i) =
                univ.erase ⟨h, by omega⟩ := by
              ext i
              simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, r, h0]
              constructor
              · intro hpos he; subst he; simp at hpos; split_ifs at hpos <;> omega
              · intro hne; have hi : i.val < h := by
                  have : i.val ≠ h := fun he => hne (Fin.ext he); omega
                split_ifs <;> omega
            rw [hsj, hfilt, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
            push_cast; ring
          · by_cases hm : j.val = h - 1
            · have hsj : h - 2 - s j = h - 2 := by dsimp [s]; rw [ite_eq_right h0]; omega
              have hfilt : ((univ : Finset (Fin (h + 1))).filter fun i => j.val < r i) =
                  {⟨0, by omega⟩} := by
                ext i
                simp only [mem_filter, mem_univ, true_and, mem_singleton, r, hm]
                constructor
                · intro hpos; split_ifs at hpos with hi0
                  · exact Fin.ext hi0
                  · omega
                  · omega
                  · omega
                · intro he; subst he; simp; omega
              rw [hsj, hfilt, card_singleton]
              have : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by omega
              rw [this]; push_cast; ring
            · have hsj : h - 2 - s j = h - 2 := by dsimp [s]; rw [ite_eq_right h0]; omega
              have hfilt : ((univ : Finset (Fin (h + 1))).filter fun i => j.val < r i) =
                  {⟨0, by omega⟩, ⟨1, by omega⟩} := by
                ext i
                simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, r]
                constructor
                · intro hpos; split_ifs at hpos with hi0 hi1
                  · exact Or.inl (Fin.ext hi0)
                  · exact Or.inr (Fin.ext hi1)
                  · omega
                  · omega
                · rintro (rfl | rfl) <;> simp <;> omega
              rw [hsj, hfilt, card_pair (by intro he; have := congrArg Fin.val he; simp at this)]
              have : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by omega
              rw [this]; push_cast; ring
        rw [hlast, hrest]; ring
      -- Sum over C: every `l` has degree `h` (cost 0)
      have hC_sum : (∑ l : Fin (h - 2),
          ((h : ℤ) - deg (ferrersTri r s u) univ (.inr (.inr l))) *
          ((h : ℤ) - deg (ferrersTri r s u) univ (.inr (.inr l)) - 1)) = 0 := by
        refine sum_eq_zero fun l _ => ?_
        rw [ferrersTri_deg_C hu_le l]
        have hul : h + 1 - u l = h - 1 := by dsimp [u]; omega
        have hfilt : ((univ : Finset (Fin (h + 1))).filter fun j => l.val < s j) =
            {⟨0, by omega⟩} := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_singleton, s]
          constructor
          · intro hpos; split_ifs at hpos with hj0
            · exact Fin.ext hj0
            · omega
          · intro he; subst he; simp [l.isLt]
        rw [hul, hfilt, card_singleton]
        have : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
        rw [this]; push_cast; ring
      rw [hA_sum, hB_sum, hC_sum]; norm_num
    have hid := tripartite_count_identity ho htri
    rw [hh_eq, hs_eq, hca, hcb, hcc, hD] at hid
    have hCcast : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by omega
    rw [hCcast] at hid
    push_cast at hid
    exact ⟨_, _, _, _, ho, hcl, htri, hca, hcb, hcc, hD, by omega⟩

open scoped Classical in
/-- Exact loss and sharp attainment for excluded row `(2, -2, -2)`: on `K_{h+2,h-2,h-2}`
(`h ≥ 3`, `N = 3h - 2`), every clean orientation loses at least two FDF triples from
`fdfExactBound (3h - 2)`, and Construction IV attains `deficit = 6` (loss exactly two triples). -/
theorem excluded_row_2m2m2_sharp (h : ℕ) (hh : 3 ≤ h) :
    (∀ (G : Fin (3 * h - 2) → Fin (3 * h - 2) → Prop) (A B C : Finset (Fin (3 * h - 2))),
      oriented G → clean G → TripartiteClasses G A B C →
      A.card = h + 2 → B.card = h - 2 → C.card = h - 2 →
      2 * (FDF (3 * h - 2) G).card + 4 ≤ fdfExactBound2 (3 * h - 2)) ∧
    (∃ (G : Fin (3 * h - 2) → Fin (3 * h - 2) → Prop) (A B C : Finset (Fin (3 * h - 2))),
      oriented G ∧ clean G ∧ TripartiteClasses G A B C ∧
      A.card = h + 2 ∧ B.card = h - 2 ∧ C.card = h - 2 ∧
      deficit G univ (h : ℤ) = 6 ∧
      2 * (FDF (3 * h - 2) G).card + 4 = fdfExactBound2 (3 * h - 2)) := by
  have hh_eq : high (3 * h - 2) = (h : ℤ) := by unfold high; omega
  have hs_eq : shift (3 * h - 2) = 2 := by
    unfold shift; rw [hh_eq]; have : ((3 * h - 2 : ℕ) : ℤ) = 3 * (h : ℤ) - 2 := by omega
    rw [this]; ring
  constructor
  · intro G A B C ho hcl htri hA hB hC
    have hD := excluded_row_2m2m2_deficit ho hcl htri h hh hA hB hC
    have hid := tripartite_count_identity ho htri
    rw [hh_eq, hs_eq, hA, hB, hC] at hid
    have hCcast : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by omega
    rw [hCcast] at hid
    push_cast at hid
    omega
  · -- Construction IV: with `k = h - 2`, use `r = (k - 1, k - 1, 0, ...)`,
    -- `s = (1, ..., 1, 0)` and `u = (k + 2, 2, ..., 2)`.
    let k := h - 2
    have hk : 1 ≤ k := by omega
    have hsum : (h + 2) + (h - 2) + (h - 2) = 3 * h - 2 := by omega
    let r : Fin (h + 2) → ℕ := fun i => if i.val < 2 then k - 1 else 0
    let s : Fin (h - 2) → ℕ := fun j => if j.val < k - 1 then 1 else 0
    let u : Fin (h - 2) → ℕ := fun l => if l.val = 0 then k + 2 else 2
    have hr_anti : Antitone r := by intro i j hij; dsimp [r]; split_ifs <;> omega
    have hs_anti : Antitone s := by intro i j hij; dsimp [s]; split_ifs <;> omega
    have hu_anti : Antitone u := by intro i j hij; dsimp [u]; split_ifs <;> omega
    have hr_le : ∀ i, r i ≤ h - 2 := fun i => by dsimp [r, k]; split_ifs <;> omega
    have hs_le : ∀ j, s j ≤ h - 2 := fun j => by dsimp [s, k]; split_ifs <;> omega
    have hu_le : ∀ l, u l ≤ h + 2 := fun l => by dsimp [u, k]; split_ifs <;> omega
    obtain ⟨ho, hcl, htri, hca, hcb, hcc, hdef⟩ :=
      ferrersOnFin_props hsum hr_anti hs_anti hu_anti
    have hD : deficit (ferrersOnFin hsum r s u) univ (h : ℤ) = 6 := by
      rw [hdef]
      -- Sum over A: the last two vertices have degree `h - 2` (cost 2 each).
      -- The other vertices have degree `h - 1`.
      have hA_sum : (∑ i : Fin (h + 2),
          ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i)) *
          ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i) - 1)) = 4 := by
        let i1 : Fin (h + 2) := ⟨h, by omega⟩
        let i2 : Fin (h + 2) := ⟨h + 1, by omega⟩
        have h12 : i1 ≠ i2 := fun he => by
          have hv := congrArg Fin.val he
          dsimp [i1, i2] at hv
          omega
        have hdeg_tail (i : Fin (h + 2)) (hi : h ≤ i.val) :
            deg (ferrersTri r s u) univ (.inl i) = (h : ℤ) - 2 := by
          rw [ferrersTri_deg_A hr_le i]
          have hri : h - 2 - r i = h - 2 := by dsimp [r]; split_ifs <;> omega
          have hfilt : ((univ : Finset (Fin (h - 2))).filter fun l => i.val < u l) = ∅ := by
            ext l; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt, u, k]
            split_ifs <;> omega
          rw [hri, hfilt, card_empty]; omega
        have hsplit : (∑ i : Fin (h + 2),
            ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i)) *
            ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i) - 1)) =
            (((h : ℤ) - deg (ferrersTri r s u) univ (.inl i1)) *
             ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i1) - 1)) +
            (((h : ℤ) - deg (ferrersTri r s u) univ (.inl i2)) *
             ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i2) - 1)) +
            ∑ i ∈ (univ.erase i1).erase i2,
              ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i)) *
              ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i) - 1) := by
          rw [← add_sum_erase _ _ (mem_univ i1),
            ← add_sum_erase _ _ (mem_erase.mpr ⟨h12.symm, mem_univ i2⟩), add_assoc]
        rw [hsplit, hdeg_tail i1 (le_refl h), hdeg_tail i2 (by dsimp [i2]; omega)]
        have hrest : ∑ i ∈ (univ.erase i1).erase i2,
            ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i)) *
            ((h : ℤ) - deg (ferrersTri r s u) univ (.inl i) - 1) = 0 := by
          refine sum_eq_zero fun i hi => ?_
          have hlt : i.val < h := by
            have hne2 : i ≠ i2 := (mem_erase.mp hi).1
            have hne1 : i ≠ i1 := (mem_erase.mp (mem_erase.mp hi).2).1
            have : i.val ≠ h := fun he => hne1 (Fin.ext he)
            have : i.val ≠ h + 1 := fun he => hne2 (Fin.ext he)
            omega
          rw [ferrersTri_deg_A hr_le i]
          by_cases h2 : i.val < 2
          · have hri : h - 2 - r i = 1 := by dsimp [r, k]; rw [ite_eq_left h2]; omega
            have hfilt : ((univ : Finset (Fin (h - 2))).filter fun l => i.val < u l) = univ := by
              ext l; simp only [mem_filter, mem_univ, true_and, iff_true, u, k]; split_ifs <;> omega
            rw [hri, hfilt, card_univ, Fintype.card_fin]
            have : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by omega
            rw [this]; push_cast; ring
          · have hri : h - 2 - r i = h - 2 := by dsimp [r]; rw [ite_eq_right h2]; omega
            have hfilt : ((univ : Finset (Fin (h - 2))).filter fun l => i.val < u l) =
                {⟨0, by omega⟩} := by
              ext l
              simp only [mem_filter, mem_univ, true_and, mem_singleton, u, k]
              constructor
              · intro hpos; split_ifs at hpos with hl0
                · exact Fin.ext hl0
                · omega
              · intro he; subst he; simp; omega
            rw [hri, hfilt, card_singleton]
            have : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by omega
            rw [this]; push_cast; ring
        rw [hrest]; ring
      -- Sum over B: only `j = k - 1` has degree `h - 2` (cost 2).
      -- The other vertices have degree `h - 1`.
      have hB_sum : (∑ j : Fin (h - 2),
          ((h : ℤ) - deg (ferrersTri r s u) univ (.inr (.inl j))) *
          ((h : ℤ) - deg (ferrersTri r s u) univ (.inr (.inl j)) - 1)) = 2 := by
        let jlast : Fin (h - 2) := ⟨k - 1, by omega⟩
        rw [← add_sum_erase _ _ (mem_univ jlast)]
        have hlast : deg (ferrersTri r s u) univ (.inr (.inl jlast)) = (h : ℤ) - 2 := by
          rw [ferrersTri_deg_B hs_le jlast]
          have hsj : h - 2 - s jlast = h - 2 := by dsimp [s, jlast]; split_ifs <;> omega
          have hfilt : ((univ : Finset (Fin (h + 2))).filter fun i => jlast.val < r i) = ∅ := by
            ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt,
              r, jlast]
            split_ifs <;> omega
          rw [hsj, hfilt, card_empty]; omega
        have hrest : ∑ j ∈ univ.erase jlast,
            ((h : ℤ) - deg (ferrersTri r s u) univ (.inr (.inl j))) *
            ((h : ℤ) - deg (ferrersTri r s u) univ (.inr (.inl j)) - 1) = 0 := by
          refine sum_eq_zero fun j hj => ?_
          have hlt : j.val < k - 1 := by
            have := (mem_erase.mp hj).1
            have : j.val ≠ k - 1 := fun he => this (Fin.ext he)
            omega
          rw [ferrersTri_deg_B hs_le j]
          have hsj : h - 2 - s j = h - 3 := by dsimp [s]; rw [ite_eq_left hlt]; omega
          have hfilt : ((univ : Finset (Fin (h + 2))).filter fun i => j.val < r i) =
              {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, r]
            constructor
            · intro hpos; split_ifs at hpos with hi2
              · rcases show i.val = 0 ∨ i.val = 1 by omega with h0 | h1
                · exact Or.inl (Fin.ext h0)
                · exact Or.inr (Fin.ext h1)
              · omega
            · rintro (rfl | rfl) <;> simp <;> omega
          rw [hsj, hfilt, card_pair (by intro he; have hv := congrArg Fin.val he; simp at hv)]
          have : ((h - 3 : ℕ) : ℤ) = (h : ℤ) - 3 := by omega
          rw [this]; push_cast; ring
        rw [hlast, hrest]; ring
      -- Sum over C: `l = 0` has degree `h - 1`, `l ≥ 1` has degree `h` (all cost 0)
      have hC_sum : (∑ l : Fin (h - 2),
          ((h : ℤ) - deg (ferrersTri r s u) univ (.inr (.inr l))) *
          ((h : ℤ) - deg (ferrersTri r s u) univ (.inr (.inr l)) - 1)) = 0 := by
        refine sum_eq_zero fun l _ => ?_
        rw [ferrersTri_deg_C hu_le l]
        by_cases h0 : l.val = 0
        · have hul : h + 2 - u l = 2 := by dsimp [u, k]; rw [ite_eq_left h0]; omega
          have hfilt : ((univ : Finset (Fin (h - 2))).filter fun j => l.val < s j) =
              univ.erase ⟨k - 1, by omega⟩ := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, s, h0]
            constructor
            · intro hpos he; subst he; simp at hpos
            · intro hne; have hj : j.val < k - 1 := by
                have : j.val ≠ k - 1 := fun he => hne (Fin.ext he); omega
              rw [ite_eq_left hj]; omega
          rw [hul, hfilt, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
          have : ((h - 2 - 1 : ℕ) : ℤ) = (h : ℤ) - 3 := by omega
          rw [this]; push_cast; ring
        · have hul : h + 2 - u l = h := by dsimp [u]; rw [ite_eq_right h0]; omega
          have hfilt : ((univ : Finset (Fin (h - 2))).filter fun j => l.val < s j) = ∅ := by
            ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt, s]
            split_ifs <;> omega
          rw [hul, hfilt, card_empty]; push_cast; ring
      rw [hA_sum, hB_sum, hC_sum]; norm_num
    have hid := tripartite_count_identity ho htri
    rw [hh_eq, hs_eq, hca, hcb, hcc, hD] at hid
    have hCcast : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by omega
    rw [hCcast] at hid
    push_cast at hid
    exact ⟨_, _, _, _, ho, hcl, htri, hca, hcb, hcc, hD, by omega⟩

end FonDerFlaassV2
