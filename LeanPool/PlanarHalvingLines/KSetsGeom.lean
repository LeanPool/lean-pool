/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.KSetsSweep

/-! # Reducing planar k-set counting to a generic sweep -/

@[expose] public section

namespace Halving

open Finset

namespace KSets

theorem exists_shear (S : Finset Pt) (B : Finset ℝ) :
    ∃ (P : Fin S.card → Pt) (hPinj : Function.Injective P) (t : ℝ) (C : Sweep (Fin S.card)),
      S = univ.map ⟨P, hPinj⟩ ∧ t ∉ B ∧ (∀ r, C.x r = (P r).1 + t * (P r).2) ∧
        ∀ r, C.y r = (P r).2 := by
  classical
  let P : Fin S.card → Pt := fun r => (S.equivFin.symm r : Pt)
  have hPinj : Function.Injective P := Subtype.val_injective.comp S.equivFin.symm.injective
  have hsurj : ∀ p ∈ S, ∃ r, P r = p := fun p hp => ⟨S.equivFin ⟨p, hp⟩, by simp [P]⟩
  have hSP : S = univ.map ⟨P, hPinj⟩ := by
    ext p
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro hp; exact hsurj p hp
    · rintro ⟨r, rfl⟩; exact (S.equivFin.symm r).property
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (B ∪ (univ : Finset (Fin S.card × Fin S.card)).image
      fun ij => -((P ij.1).1 - (P ij.2).1) / ((P ij.1).2 - (P ij.2).2))
  have htB : t ∉ B := fun h => ht (mem_union_left _ h)
  have hxinj : Function.Injective fun r : Fin S.card => (P r).1 + t * (P r).2 := by
    intro a b hab
    simp only at hab
    by_contra hne
    by_cases h2 : (P a).2 = (P b).2
    · apply hne; apply hPinj
      refine Prod.ext ?_ h2
      rw [h2] at hab; linarith
    · apply ht
      refine mem_union_right _ (mem_image.mpr ⟨(a, b), mem_univ _, ?_⟩)
      have hd : (P a).2 - (P b).2 ≠ 0 := sub_ne_zero.mpr h2
      simp only
      rw [div_eq_iff hd]
      linear_combination -hab
  exact ⟨P, hPinj, t, ⟨fun r => (P r).1 + t * (P r).2, fun r => (P r).2, hxinj⟩, hSP, htB,
    fun _ => rfl, fun _ => rfl⟩

theorem orient_val {ι : Type*} (C : Sweep ι) (P : ι → Pt) (t : ℝ)
    (hx : ∀ r, C.x r = (P r).1 + t * (P r).2) (hy : ∀ r, C.y r = (P r).2)
    {i j : ι} (hij : i ≠ j) (r : ι) :
    (C.x j - C.x i) * (C.val r (sl C i j) - C.val i (sl C i j)) =
      -orient (P i) (P j) (P r) := by
  have hd : C.x j - C.x i ≠ 0 := sub_ne_zero.mpr (C.hx.ne (Ne.symm hij))
  have h1 : sl C i j * (C.x j - C.x i) = C.y j - C.y i := div_mul_cancel₀ _ hd
  simp only [Sweep.val, orient, hx, hy] at h1 ⊢
  linear_combination ((P r).1 + t * (P r).2 - ((P i).1 + t * (P i).2)) * h1

theorem noTriple_of_shear {S : Finset Pt} (hS : NoThreeCollinear S) {n : ℕ} {P : Fin n → Pt}
    (hPinj : Function.Injective P) (hPS : ∀ r, P r ∈ S) {t : ℝ} {C : Sweep (Fin n)}
    (hx : ∀ r, C.x r = (P r).1 + t * (P r).2) (hy : ∀ r, C.y r = (P r).2) : NoTriple C := by
  intro s i j r hij hir hjr e1 e2
  have hs := sl_eq_of_val_eq C hij e1
  have := orient_val C P t hx hy hij r
  rw [hs, ← e2, sub_self, mul_zero] at this
  exact hS _ (hPS i) _ (hPS j) _ (hPS r) (fun e => hij (hPinj e)) (fun e => hir (hPinj e))
    (fun e => hjr (hPinj e)) (by linarith)

theorem marked_eq_of_threshold {ι : Type*} [Fintype ι] (C : Sweep ι) {k : ℕ} {s θ : ℝ}
    {U : Finset ι} (hU : ∀ r, r ∈ U ↔ θ < C.val r s) (hk : U.card = k) :
    C.marked k s = U := by
  classical
  ext r
  rw [C.mem_marked]
  constructor
  · intro h
    by_contra hr
    rw [hU, not_lt] at hr
    apply absurd h
    rw [not_lt, ← hk]
    apply card_le_card
    intro j hj
    simp only [mem_filter, mem_univ, true_and]
    have := (hU j).mp hj
    linarith
  · intro hr
    have hrU := (hU r).mp hr
    have hsub : (univ.filter fun j => C.val r s < C.val j s) ⊆ U.erase r := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      refine mem_erase.mpr ⟨fun e => ?_, (hU j).mpr (lt_trans hrU hj)⟩
      rw [e] at hj
      exact lt_irrefl _ hj
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hr, hk] at h1
    have h0 : 0 < U.card := card_pos.mpr ⟨r, hr⟩
    omega

theorem exists_generic_near {ι : Type*} [Finite ι] (C : Sweep ι) (s0 θ : ℝ)
    (hθ : ∀ r, C.val r s0 ≠ θ) :
    ∃ s, C.Generic s ∧ ∀ r, (θ < C.val r s ↔ θ < C.val r s0) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le (fun r => |C.val r s0 - θ|)
    (fun r => abs_pos.mpr (sub_ne_zero.mpr (hθ r)))
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + ∑ r, |C.x r| := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ r, |C.x r| := sum_nonneg (fun r _ => abs_nonneg _)
  have hX0 : 0 < X := by rw [hX]; linarith
  have hxX : ∀ r, |C.x r| ≤ X := by
    intro r
    have := single_le_sum (f := fun r => |C.x r|) (fun r _ => abs_nonneg _) (mem_univ r)
    rw [hX]
    linarith
  have hρ : 0 < ε / X := div_pos hε hX0
  obtain ⟨s, hs, hsF⟩ :=
    (Set.Ioo_infinite (show s0 < s0 + ε / X by linarith)).exists_notMem_finset (tieSlopes C)
  have hgs : C.Generic s := by
    apply generic_of_forall_ne
    intro i j _ e
    apply hsF
    rw [← e]
    exact sl_mem_tieSlopes C i j
  refine ⟨s, hgs, fun r => ?_⟩
  have hs1 : s0 < s := hs.1
  have hs2 : s < s0 + ε / X := hs.2
  have hdiff : |C.val r s - C.val r s0| < ε := by
    have e : C.val r s - C.val r s0 = (s - s0) * C.x r := by simp only [Sweep.val]; ring
    rw [e, abs_mul, abs_of_pos (sub_pos.mpr hs1)]
    calc (s - s0) * |C.x r| ≤ (s - s0) * X := mul_le_mul_of_nonneg_left (hxX r) (by linarith)
      _ < ε / X * X := mul_lt_mul_of_pos_right (by linarith) hX0
      _ = ε := div_mul_cancel₀ ε hX0.ne'
  have hm := hεle r
  rcases abs_lt.mp hdiff with ⟨h1, h2⟩
  constructor
  · intro h
    by_contra h'
    rw [not_lt] at h'
    rw [abs_of_nonpos (by linarith)] at hm
    linarith
  · intro h
    by_contra h'
    rw [not_lt] at h'
    rw [abs_of_pos (by linarith)] at hm
    linarith

theorem kSets_card_le {S : Finset Pt} (hS : NoThreeCollinear S) (k : ℕ) :
    ∃ C : Sweep (Fin S.card), (kSets S k).card ≤
      (transpositionSlopes C (k - 1)).card + 1 + ((transpositionSlopes C (S.card - k - 1)).card +
          1) := by
  classical
  have hK : ∀ T : kSets S k, IsKSet S k T := fun T => (mem_filter.mp T.property).2
  choose A B D hsep using fun T => (hK T).2.2
  let slopes := (univ.filter fun T => A T ≠ 0).image fun T => B T / A T
  obtain ⟨P, hPinj, t, C, hSP, ht, hx, hy⟩ := exists_shear S slopes
  refine ⟨C, ?_⟩
  have hβ : ∀ T, B T - A T * t ≠ 0 := by
    intro T he
    by_cases ha : A T = 0
    · rw [ha, zero_mul, sub_zero] at he
      exact ((hsep T).1.resolve_left (not_not.mpr ha)) he
    apply ht
    refine mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_univ _, ha⟩, ?_⟩
    rw [div_eq_iff ha, mul_comm]
    exact sub_eq_zero.mp he
  have hPS : ∀ r, P r ∈ S := by
    intro r; rw [hSP]; exact mem_map_of_mem _ (mem_univ r)
  have hsurj : ∀ p ∈ S, ∃ r, P r = p := by
    intro p hp
    rw [hSP] at hp
    obtain ⟨r, -, hr⟩ := mem_map.mp hp
    exact ⟨r, hr⟩
  have hC : NoTriple C := noTriple_of_shear hS hPinj hPS hx hy
  obtain ⟨M1, hM1, hM1s⟩ := exists_markedSets hC k
  obtain ⟨M2, hM2, hM2s⟩ := exists_markedSets hC (S.card - k)
  have hsub : kSets S k ⊆ M1.image (fun U => U.map ⟨P, hPinj⟩) ∪
      M2.image (fun U => S \ U.map ⟨P, hPinj⟩) := by
    intro T hT
    let V : kSets S k := ⟨T, hT⟩
    obtain ⟨hTS, hTk, -⟩ := (show IsKSet S k T from hK V)
    obtain ⟨-, h1, h2⟩ := hsep V
    let a := A V
    let b := B V
    let c := D V
    let β := b - a * t
    have hβ0 : β ≠ 0 := hβ V
    have hβ : β = b - a * t := rfl
    let s0 := -a / β
    have hs0β : s0 * β = -a := div_mul_cancel₀ _ hβ0
    let θ := -c / β
    have hθβ : θ * β = -c := div_mul_cancel₀ _ hβ0
    have hval : ∀ r, a * (P r).1 + b * (P r).2 = -β * C.val r s0 := by
      intro r
      simp only [Sweep.val, hx, hy]
      linear_combination ((P r).1 + t * (P r).2) * hs0β - (P r).2 * hβ
    have hin : ∀ r, P r ∈ T → -β * C.val r s0 < c := by
      intro r hr; rw [← hval]; exact h1 _ hr
    have hout : ∀ r, P r ∉ T → c < -β * C.val r s0 := by
      intro r hr; rw [← hval]; exact h2 _ (hPS r) hr
    have hne : ∀ r, C.val r s0 ≠ θ := by
      intro r e
      by_cases hr : P r ∈ T
      · have := hin r hr; rw [e] at this; linarith
      · have := hout r hr; rw [e] at this; linarith
    obtain ⟨s, hs, hside⟩ := exists_generic_near C s0 θ hne
    rcases lt_or_gt_of_ne hβ0 with hneg | hpos
    · have hsideT : ∀ r, P r ∉ T ↔ θ < C.val r s0 := by
        intro r
        constructor
        · intro hr
          have := hout r hr
          have h' : (-β) * θ < (-β) * C.val r s0 := by linarith
          exact lt_of_mul_lt_mul_left h' (by linarith)
        · intro hr hr'
          have := hin r hr'
          have h' : (-β) * C.val r s0 < (-β) * θ := by linarith
          have := lt_of_mul_lt_mul_left h' (by linarith)
          linarith
      set U : Finset (Fin S.card) := univ.filter fun r => P r ∉ T with hUdef
      have hU : ∀ r, r ∈ U ↔ θ < C.val r s := by
        intro r
        rw [hUdef, mem_filter, hside r, ← hsideT r]
        simp
      have hmap : U.map ⟨P, hPinj⟩ = S \ T := by
        ext p
        simp only [hUdef, mem_map, mem_filter, mem_univ, true_and, mem_sdiff,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨r, hr, rfl⟩
          exact ⟨hPS r, hr⟩
        · rintro ⟨hp, hpT⟩
          obtain ⟨r, rfl⟩ := hsurj p hp
          exact ⟨r, hpT, rfl⟩
      have hUk : U.card = S.card - k := by
        rw [← hTk, ← card_sdiff_of_subset hTS, ← hmap, card_map]
      have hm : C.marked (S.card - k) s = U := marked_eq_of_threshold C hU hUk
      refine mem_union_right _ (mem_image.mpr ⟨U, ?_, ?_⟩)
      · rw [← hm]; exact hM2s s hs
      · rw [hmap, Finset.sdiff_sdiff_eq_self hTS]
    · have hsideT : ∀ r, P r ∈ T ↔ θ < C.val r s0 := by
        intro r
        constructor
        · intro hr
          have := hin r hr
          have h' : β * θ < β * C.val r s0 := by linarith
          exact lt_of_mul_lt_mul_left h' hpos.le
        · intro hr
          by_contra hr'
          have := hout r hr'
          have h' : β * C.val r s0 < β * θ := by linarith
          have := lt_of_mul_lt_mul_left h' hpos.le
          linarith
      set U : Finset (Fin S.card) := univ.filter fun r => P r ∈ T with hUdef
      have hU : ∀ r, r ∈ U ↔ θ < C.val r s := by
        intro r
        rw [hUdef, mem_filter, hside r, ← hsideT r]
        simp
      have hmap : U.map ⟨P, hPinj⟩ = T := by
        ext p
        simp only [hUdef, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨r, hr, rfl⟩
          exact hr
        · intro hp
          obtain ⟨r, rfl⟩ := hsurj p (hTS hp)
          exact ⟨r, hp, rfl⟩
      have hUk : U.card = k := by
        rw [← hTk, ← hmap, card_map]
      have hm : C.marked k s = U := marked_eq_of_threshold C hU hUk
      refine mem_union_left _ (mem_image.mpr ⟨U, ?_, hmap⟩)
      rw [← hm]; exact hM1s s hs
  calc (kSets S k).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ M1.card + M2.card := add_le_add card_image_le card_image_le
    _ ≤ _ := add_le_add hM1 hM2

end KSets

end Halving
