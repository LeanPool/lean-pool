/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedDeficit
public import LeanPool.FonDerFlaass.AllOrders.ShiftedZero

/-!
# A zero-score core with no exterior

If the deficit is less than two, the arc count forces the threshold to be at most
four. Equality in the error bound concentrates all internal arcs on one side.
The degree cap and the odd - triple count then force both excesses to be at most
the threshold. In the sole remaining case, a triangle - free neighborhood and the
other side form a complete bipartite subgraph to which the directed bound applies.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2

variable {V : Type} {G : V → V → Prop} {A B : Finset V}

open scoped Classical in
private theorem terminal_arcs (ho : oriented G) (hd : Disjoint A B)
    (t α β : ℤ) (ht : 0 < t) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hR : α + β = t + 4) (hm : miss G A B = 0) (he : arcs G A + arcs G B = α * β)
    (hD : deficit G (A ∪ B) (t + 2) < 2) : 0 < α * β ∧ t ≤ 4 := by
  have hu := deficit_tangent G (A ∪ B) (t + 2) 1
  have hl := links_missing G A B
  rw [ha, hb, hm] at hl
  rw [card_union_of_disjoint hd, Nat.cast_add, ha, hb, arcs_union ho A B hd, he] at hu
  have hN : t ^ 2 + 3 * t + 4 ≤ 2 * α * β := by
    have h : 2 * (t ^ 2 + 3 * t + 4 - 2 * α * β) < 2 := by
      nlinarith only [hu, hl, hD, hR, show t * (α + β) = t * (t + 4) by rw [hR]]
    omega
  constructor
  · nlinarith [sq_nonneg t]
  · by_contra! h
    nlinarith only [hN, show (α + β) ^ 2 = (t + 4) ^ 2 by rw [hR], sq_nonneg (α - β),
      mul_pos (show 0 < t - 4 by omega) (show 0 < t + 2 by omega)]

open scoped Classical in
private theorem terminal_phi (a b α β p : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 < β) (he : a + b = α * β)
    (h : β * p ≤ 2 * (β ^ 2 * a + a ^ 2)) :
    p ≤ 2 * (α + β) * a ∧ (0 < a → 0 < b → p < 2 * (α + β) * a) := by
  have hp : β * p + 2 * a * b ≤ β * (2 * (α + β) * a) := by
    nlinarith only [h, show a * (a + b) = a * (α * β) by rw [he]]
  constructor
  · apply le_of_mul_le_mul_left _ hβ
    linarith only [hp, mul_nonneg ha hb]
  · intro ha' hb'
    apply lt_of_mul_lt_mul_left _ hβ.le
    linarith only [hp, mul_pos ha' hb']

open scoped Classical in
private theorem terminal_side (ho : oriented G) (hd : Disjoint A B)
    (α β : ℤ) (hα : 0 < α) (hβ : 0 < β) (hm : miss G A B = 0)
    (he : arcs G A + arcs G B = α * β)
    (hA : ∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ β) (hB : ∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ α)
    (hZ : 6 * squares (jj G A B) (A ∪ B) - 4 * tri6 (jj G A B) (A ∪ B) = 6 * (α + β) * err G A B) :
    (arcs G A = 0 ∨ arcs G B = 0) ∧ tri6 (adj G) A = 0 ∧ tri6 (adj G) B = 0 := by
  have ha := arcs_nonneg G A
  have hb := arcs_nonneg G B
  obtain ⟨p, q⟩ := corePhi_sides ho hd β α hβ hα hA hB
  obtain ⟨hpa, hsa⟩ := terminal_phi _ _ _ _ _ ha hb hβ he p
  have hqs := (terminal_phi _ _ β α _ hb ha hα (by rw [add_comm, he, mul_comm α]) q).1
  have hs := coreJ_phi2_split (adj_symm0 ho) hd β α hA hB
  rw [coreJ_adj] at hs
  change _ ≤ _ + _ + (4 * (β + α) - 4) * miss G A B at hs
  rw [hm, mul_zero, add_zero] at hs
  have hn := core_tri6_nonneg (jj G A B) (A ∪ B)
  have hz : 3 * phi2 (jj G A B) (A ∪ B) - tri6 (jj G A B) (A ∪ B) =
      6 * (α + β) * (arcs G A + arcs G B) := by
    rw [err, hm, add_zero] at hZ
    unfold phi2
    linarith only [hZ]
  constructor
  · by_contra! h
    linarith only [hs, hn, hz, hqs, hsa (by omega) (by omega)]
  · have htri := coreJ_tri6_split (adj G) hd
    rw [coreJ_adj] at htri
    have h0 : tri6 (jj G A B) (A ∪ B) = 0 := by
      linarith only [hs, hn, hz, hqs, hpa]
    have := core_tri6_nonneg (adj G) A
    have := core_tri6_nonneg (adj G) B
    omega

open scoped Classical in
private theorem terminal_odd (ho : oriented G) (hd : Disjoint A B)
    (α β : ℤ) (hm : miss G A B = 0)
    (hA : ∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ β) (hB : ∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ α)
    (hZ : 6 * squares (jj G A B) (A ∪ B) - 4 * tri6 (jj G A B) (A ∪ B) = 6 * (α + β) * err G A B) :
    (α + β) * (arcs G A + arcs G B) ≤ (A.card : ℤ) * arcs G A + (B.card : ℤ) * arcs G B := by
  have hs := coreJ_squares_split (adj_symm0 ho) hd β α hA hB
  rw [coreJ_adj] at hs
  change _ ≤ _ + _ + (2 * (β + α) - 2) * miss G A B at hs
  rw [hm, mul_zero, add_zero] at hs
  have htri := coreJ_tri6_split (adj G) hd
  rw [coreJ_adj] at htri
  have odd (S : Finset V) : 0 ≤ coreOdd6 (adj G) S :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => Fdf.bit_nonneg _
  have oa := odd A
  have ob := odd B
  rw [coreOdd6_eq (adj_symm0 ho), core_adj_arcs ho] at oa ob
  rw [err, hm, add_zero] at hZ
  linarith only [hs, htri, oa, ob, hZ]

open scoped Classical in
private theorem terminal_sizes (ho : oriented G) (hd : Disjoint A B)
    (t α β : ℤ) (ht4 : t ≤ 4) (hα : 0 < α) (hβ : 0 < β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β) (hR : α + β = t + 4)
    (he : arcs G A + arcs G B = α * β) (hx : arcs G A = 0 ∨ arcs G B = 0)
    (hA : ∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ β) (hB : ∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ α)
    (ho' : (α + β) * (arcs G A + arcs G B) ≤ (A.card : ℤ) * arcs G A + (B.card : ℤ) * arcs G B) :
    t = 4 ∧ α = 4 ∧ β = 4 := by
  rw [ha, hb] at ho'
  have hpos := mul_pos hα hβ
  rcases hx with hx | hx
  · rw [hx, zero_add] at he
    rw [hx, zero_add, mul_zero, zero_add] at ho'
    have h1 : α + β ≤ t + β := le_of_mul_le_mul_right ho' (by omega)
    have hcap : ∀ u ∈ B, deg (adj G) B u ≤ α := by
      intro u hu
      have h := hB u hu
      rw [←coreJ_adj, coreJ_deg_right (adj G) hd hu] at h
      exact (le_add_of_nonneg_right (deg_nonneg _ _ _)).trans h
    have h := sum_le_sum hcap
    change arcs (adj G) B ≤ _ at h
    rw [core_adj_arcs ho, he, sum_const, nsmul_eq_mul, hb] at h
    have h2 : β ≤ t := by
      apply le_of_mul_le_mul_left _ hα
      linarith only [h]
    omega
  · rw [hx, add_zero] at he
    rw [hx, add_zero, mul_zero, add_zero] at ho'
    have h1 : α + β ≤ t + α := le_of_mul_le_mul_right ho' (by omega)
    have hcap : ∀ u ∈ A, deg (adj G) A u ≤ β := by
      intro u hu
      have h := hA u hu
      rw [←coreJ_adj, coreJ_deg_left (adj G) hd hu] at h
      exact (le_add_of_nonneg_right (deg_nonneg _ _ _)).trans h
    have h := sum_le_sum hcap
    change arcs (adj G) A ≤ _ at h
    rw [core_adj_arcs ho, he, sum_const, nsmul_eq_mul, ha] at h
    have h2 : α ≤ t := by
      apply le_of_mul_le_mul_left _ hβ
      linarith only [h]
    omega

open scoped Classical in
private theorem terminal_independent (ho : oriented G) (ha : (A.card : ℤ) = 8)
    (he : arcs G A = 16) (htri : tri6 (adj G) A = 0) :
    ∃ T ⊆ A, T.card = 4 ∧ arcs G T = 0 := by
  have hhigh : ∃ u ∈ A, 4 ≤ deg (adj G) A u := by
    by_contra! h
    have hcap : ∀ u ∈ A, deg (adj G) A u ≤ 3 := fun u hu => by have := h u hu; omega
    have hh := sum_le_sum hcap
    change arcs (adj G) A ≤ _ at hh
    rw [core_adj_arcs ho, he, sum_const, nsmul_eq_mul, ha] at hh
    omega
  obtain ⟨u, hu, hdeg⟩ := hhigh
  have hc : ((A.filter (adj G u)).card : ℤ) = deg (adj G) A u := by
    calc
      _ = ∑ _v ∈ A.filter (adj G u), (1 : ℤ) := by simp
      _ = _ := by rw [sum_filter]; rfl
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (show 4 ≤ (A.filter (adj G u)).card by omega)
  refine ⟨T, hT.trans (filter_subset _ _), hcard, ?_⟩
  unfold arcs deg
  refine sum_eq_zero fun v hv => sum_eq_zero fun w hw => ?_
  obtain ⟨hvA, huv⟩ := mem_filter.mp (hT hv)
  obtain ⟨hwA, huw⟩ := mem_filter.mp (hT hw)
  by_cases he' : G v w
  · have hvw : adj G v w := Or.inl he'
    let f (x y z : V) := Fdf.bit (adj G x y) * Fdf.bit (adj G x z) * Fdf.bit (adj G y z)
    have hn (x y z : V) : 0 ≤ f x y z :=
      mul_nonneg (mul_nonneg (bit_nonneg _) (bit_nonneg _)) (bit_nonneg _)
    have hs : f u v w ≤ tri6 (adj G) A :=
      (single_le_sum (fun z _ => hn u v z) hwA).trans
        ((single_le_sum (fun y _ => sum_nonneg fun z _ => hn u y z) hvA).trans
          (single_le_sum (fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ => hn x y z) hu))
    simp [htri, f, bit, huv, huw, hvw] at hs
  · simp [bit, he']

open scoped Classical in
private theorem terminal_directed (ho : oriented G) (hclean : clean G)
    (hd : Disjoint A B) (ha : (A.card : ℤ) = 8) (hb : (B.card : ℤ) = 8)
    (he : arcs G A = 16) (hx : arcs G B = 0) (hm : miss G A B = 0)
    (htri : tri6 (adj G) A = 0) : 2 ≤ deficit G (A ∪ B) (4 + 2) := by
  obtain ⟨T, hT, hcard, h0⟩ := terminal_independent ho ha he htri
  have hd' : Disjoint T B := hd.mono_left hT
  have hm' : miss G T B ≤ miss G A B :=
    sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sum_nonneg fun _ _ => bit_nonneg _)
  have he' : err G T B = 0 := by
    have := miss_nonneg G T B
    unfold err
    omega
  have hq := qsum_ferrers G T B 2 ho hclean hd' (by omega) (by omega) (by omega) hx
  rw [he'] at hq
  have hsub : T ∪ B ⊆ A ∪ B := union_subset_union hT (Subset.refl _)
  let C := (A ∪ B) \ (T ∪ B)
  have hc : Disjoint (T ∪ B) C := disjoint_sdiff
  have hC : (C.card : ℤ) = 4 := by
    dsimp [C]
    rw [card_sdiff_of_subset hsub, card_union_of_disjoint hd, card_union_of_disjoint hd']
    omega
  have hD := qsum_le_deficit G (T ∪ B) C (4 + 2) 2 hc (by omega)
  rw [show T ∪ B ∪ C = A ∪ B from union_sdiff_of_subset hsub] at hD
  exact (show 2 ≤ qsum G (T ∪ B) 2 by omega).trans hD

open scoped Classical in
theorem zeroCore_terminal (ho : oriented G) (hclean : clean G)
    (hd : Disjoint A B) (t α β : ℤ) (ht : 0 < t) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β) (hR : α + β = t + 4)
    (hno : ¬hasCore G (A ∪ B) t) (hz : score G A B t = 0) (hm : miss G A B = 0)
    (hZ : 6 * squares (jj G A B) (A ∪ B) - 4 * tri6 (jj G A B) (A ∪ B) = 6 * (α + β) * err G A B) :
    2 ≤ deficit G (A ∪ B) (t + 2) := by
  by_contra! hD
  have he : arcs G A + arcs G B = α * β := by
    rw [score, ha, hb, err, hm] at hz
    linarith only [hz]
  obtain ⟨hpos, ht4⟩ := terminal_arcs ho hd t α β ht ha hb hR hm he hD
  have hα' : 0 < α := by
    by_contra! h
    rw [show α = 0 by omega, zero_mul] at hpos
    omega
  have hβ' : 0 < β := by
    by_contra! h
    rw [show β = 0 by omega, mul_zero] at hpos
    omega
  obtain ⟨hA, hB⟩ := zeroCore_caps ho t α β hno subset_union_left subset_union_right
    hd hα hβ ha hb hz
  obtain ⟨hx, hta, htb⟩ := terminal_side ho hd α β hα' hβ' hm he hA hB hZ
  have hodd := terminal_odd ho hd α β hm hA hB hZ
  obtain ⟨rfl, rfl, rfl⟩ := terminal_sizes ho hd t α β ht4 hα' hβ' ha hb hR he hx hA hB hodd
  rcases hx with hx | hx
  · have hm' : miss G B A = 0 := (coreMiss_comm (adj_symm0 ho) B A).trans hm
    have h := terminal_directed ho hclean hd.symm (by omega) (by omega) (by omega) hx hm' htb
    rw [union_comm] at h
    omega
  · exact (not_lt.mpr (terminal_directed ho hclean hd (by omega) (by omega)
      (by omega) hx hm hta)) hD

end FonDerFlaassV2
