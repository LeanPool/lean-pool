/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TiltCap
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.PairPrice

/-!
# A cover of width-fourteen full strips by intervals

Each leaf records the power used in the cap, the part of the high evaluation
left after paying for two prices, and the tilt and two product bounds per price.
Two leaves have only one possible strip and use its exact high and low evaluations.
-/
public section
namespace LiebAll.Rank
open Finset

/-- The normalized positive product in the width-fourteen comparison. -/
@[expose] def high14 (S : Finset ℕ) : ℚ := evals S 24 / up 10 14

/-- The normalized reflected product in the width-fourteen comparison. -/
@[expose] def low14 (S : Finset ℕ) : ℚ := (∏ x ∈ S, (x : ℚ)) / down 14 14

/-- The property that every full width-fourteen extension is covered by a certified tilted region. -/
@[expose] def TiltCovers (lo hi : ℕ) (T : Finset ℕ) : Prop :=
  ∀ S : Finset ℕ, T ⊆ S → S \ T ⊆ Icc lo hi → S.card = 14 →
  ∃ (l h : ℕ) (U : Finset ℕ) (s : ℕ) (c t a b u d e : ℚ),
    let K := tiltCap s 3 t a b U (Icc l h)
    let M := tiltCap s 5 u d e U (Icc l h)
    U ⊆ S ∧ S \ U ⊆ Icc l h ∧
    pairFullCheck 14 608 134000 l h U c = true ∧
    0 < t ∧ 0 < a ∧ 0 < b ∧ 0 < u ∧ 0 < d ∧ 0 < e ∧ 0 < K ∧ 0 < M ∧
      low14 S - c * high14 S ≤
        ((Nat.choose 14 3 : ℚ)/K/608 + (Nat.choose 14 5 : ℚ)/M/134000) * slope s S

theorem TiltCovers.left {lo hi : ℕ} {T : Finset ℕ}
    (h₁ : TiltCovers (lo + 1) hi T) (h₂ : TiltCovers (lo + 1) hi
      (insert lo T)) : TiltCovers lo hi T := by
  intro S ht hs
  by_cases he : lo ∈ S \ T
  · apply h₂ S (insert_subset (mem_sdiff.mp he).1 ht)
    intro x hx
    simp only [mem_sdiff, mem_insert, not_or] at hx
    have := mem_Icc.mp (hs (mem_sdiff.mpr ⟨hx.1,hx.2.2⟩))
    exact mem_Icc.mpr (by omega)
  apply h₁ S ht
  intro x hx
  have := mem_Icc.mp (hs hx)
  have : x ≠ lo := fun e => he (e ▸ hx)
  exact mem_Icc.mpr (by omega)

theorem TiltCovers.right {lo hi : ℕ} {T : Finset ℕ}
    (h₁ : TiltCovers lo (hi - 1) T) (h₂ : TiltCovers lo (hi - 1)
      (insert hi T)) : TiltCovers lo hi T := by
  intro S ht hs
  by_cases he : hi ∈ S \ T
  · apply h₂ S (insert_subset (mem_sdiff.mp he).1 ht)
    intro x hx
    simp only [mem_sdiff, mem_insert, not_or] at hx
    have := mem_Icc.mp (hs (mem_sdiff.mpr ⟨hx.1,hx.2.2⟩))
    exact mem_Icc.mpr (by omega)
  apply h₁ S ht
  intro x hx
  have := mem_Icc.mp (hs hx)
  have : x ≠ hi := fun e => he (e ▸ hx)
  exact mem_Icc.mpr (by omega)

theorem TiltCovers.leaf {lo hi : ℕ} {T : Finset ℕ} (s : ℕ) (c t a b u d e : ℚ)
    (hf : pairFullCheck 14 608 134000 lo hi T c = true)
    (hc : let I := Icc lo hi
          let K := tiltCap s 3 t a b T I
          let M := tiltCap s 5 u d e T I
          let R := (Nat.choose 14 3 : ℚ) / K / 608 + (Nat.choose 14 5 : ℚ) / M / 134000
          0 < c ∧ 0 < t ∧ 0 < a ∧ 0 < b ∧ 0 < u ∧ 0 < d ∧ 0 < e ∧ 0 < K ∧ 0 < M ∧
          ((s = 1 ∧ 1 / (4 * c) ≤ R) ∨ (s = 2 ∧ 4 / (27 * c ^ 2) ≤ R) ∨
            ((T ∪ I).card = 14 ∧ low14 (T ∪ I) - c * high14 (T ∪ I) ≤ R * slope s (T ∪ I)))) :
    TiltCovers lo hi T := by
  intro S ht hi' hs
  obtain ⟨hc,ht',ha,hb,hu,hd,he,hK,hM,h⟩ := hc
  refine ⟨lo,hi,T,s,c,t,a,b,u,d,e,ht,hi',hf,ht',ha,hb,hu,hd,he,hK,hM,?_⟩
  have hp : 0 < high14 S := div_pos (prod_pos fun _ _ => by positivity) (up_pos (by decide) 14)
  have hl : 0 ≤ low14 S := by unfold low14; positivity
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨hsize,h⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right h (by unfold slope; positivity : 0 ≤ slope 1 S))
    change low14 S - c * high14 S ≤ 1/(4*c) * (low14 S ^ 2 / high14 S ^ 1)
    rw [pow_one]
    field_simp
    nlinarith only [sq_nonneg (low14 S - 2*c*high14 S)]
  · exact (quadratic_margin hl hp hc).trans
      (mul_le_mul_of_nonneg_right h (by unfold slope; positivity : 0 ≤ slope 2 S))
  have hsub : S ⊆ T ∪ Icc lo hi := fun x hx => by
    by_cases hx' : x ∈ T
    · exact mem_union_left _ hx'
    exact mem_union_right _ (hi' (mem_sdiff.mpr ⟨hx,hx'⟩))
  rw [eq_of_subset_of_card_le hsub (hsize.trans hs.symm).le]
  exact h

private theorem tilt_11_25 : TiltCovers 11 25 ∅ :=
  TiltCovers.leaf 1 (82461/100000)
    (1+1/457) (515902/1000000) (2569613/1000000)
    (1+1/348) (518666/1000000) (2993997/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_24_10 : TiltCovers 12 24 {10} :=
  TiltCovers.leaf 1 (82241/100000)
    (1+1/137) (610200/1000000) (1837358/1000000)
    (1+1/157) (569760/1000000) (2140728/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_23_10_11 : TiltCovers 12 23 {11, 10} :=
  TiltCovers.leaf 1 (80033/100000)
    1 (445455/1000000) (3030303/1000000)
    (1+1/324) (523995/1000000) (3180965/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_23_10_11_24 : TiltCovers 12 23 {24, 11, 10} :=
  TiltCovers.leaf 1 (80168/100000)
    (1+1/147) (664203/1000000) (2254882/1000000)
    (1+1/167) (598461/1000000) (2456949/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_24_10_11 : TiltCovers 12 24 {11, 10} :=
  TiltCovers.right tilt_12_23_10_11 tilt_12_23_10_11_24

private theorem tilt_11_24_10 : TiltCovers 11 24 {10} :=
  TiltCovers.left tilt_12_24_10 tilt_12_24_10_11

private theorem tilt_11_24_10_25 : TiltCovers 11 24 {25, 10} :=
  TiltCovers.leaf 1 (80298/100000)
    (1+1/147) (664203/1000000) (2254882/1000000)
    (1+1/167) (598461/1000000) (2456949/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_11_25_10 : TiltCovers 11 25 {10} :=
  TiltCovers.right tilt_11_24_10 tilt_11_24_10_25

private theorem tilt_10_25 : TiltCovers 10 25 ∅ :=
  TiltCovers.left tilt_11_25 tilt_11_25_10

private theorem tilt_10_25_26 : TiltCovers 10 25 {26} :=
  TiltCovers.leaf 1 (80423/100000)
    (1+1/147) (664203/1000000) (2254882/1000000)
    (1+1/167) (598461/1000000) (2456949/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_10_26 : TiltCovers 10 26 ∅ :=
  TiltCovers.right tilt_10_25 tilt_10_25_26

private theorem tilt_11_25_9 : TiltCovers 11 25 {9} :=
  TiltCovers.leaf 1 (79781/100000)
    (1+1/152) (625823/1000000) (2164632/1000000)
    (1+1/172) (577806/1000000) (2414875/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_24_9_10 : TiltCovers 12 24 {10, 9} :=
  TiltCovers.leaf 1 (79539/100000)
    (1+1/152) (625823/1000000) (2164632/1000000)
    (1+1/172) (577806/1000000) (2414875/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_13_23_9_10_11 : TiltCovers 13 23 {11, 10, 9} :=
  TiltCovers.leaf 1 (79307/100000)
    (1+1/152) (625823/1000000) (2164632/1000000)
    (1+1/172) (577806/1000000) (2414875/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_13_22_9_10_11_12 : TiltCovers 13 22 {12, 11, 10, 9} :=
  TiltCovers.leaf 1 (77281/100000)
    1 (432900/1000000) (3358140/1000000)
    1 (406015/1000000) (3915989/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_22_9_10_11_12_23 : TiltCovers 14 22 {23, 12, 11, 10, 9} :=
  TiltCovers.leaf 1 (79085/100000)
    (1+1/152) (656132/1000000) (2269465/1000000)
    (1+1/172) (593819/1000000) (2481800/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_21_9_10_11_12_23_13 : TiltCovers 14 21 {13, 23, 12, 11, 10, 9} :=
  TiltCovers.leaf 2 (77432/100000)
    (1+1/163) (311259/1000000) (1199558/1000000)
    (1+1/181) (256361/1000000) (1151161/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_15_21_9_10_11_12_23_13_22 : TiltCovers 15 21 {22, 13, 23, 12, 11, 10, 9} :=
  TiltCovers.leaf 1 (78871/100000)
    (1+1/152) (686690/1000000) (2375163/1000000)
    (1+1/172) (609196/1000000) (2546064/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_15_20_9_10_11_12_23_13_22_14 : TiltCovers 15 20 {14, 22, 13, 23, 12, 11, 10,
    9} :=
  TiltCovers.leaf 2 (77589/100000)
    (1+1/163) (315135/1000000) (1214494/1000000)
    (1+1/181) (266289/1000000) (1195741/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_15_20_9_10_11_12_23_13_22_14_21 : TiltCovers 15 20 {21, 14, 22, 13, 23, 12,
    11, 10, 9} :=
  TiltCovers.leaf 2 (77752/100000)
    (1+1/152) (366525/1000000) (1267756/1000000)
    (1+1/172) (281744/1000000) (1176732/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_15_21_9_10_11_12_23_13_22_14 : TiltCovers 15 21 {14, 22, 13, 23, 12, 11, 10,
    9} :=
  TiltCovers.right tilt_15_20_9_10_11_12_23_13_22_14 tilt_15_20_9_10_11_12_23_13_22_14_21

private theorem tilt_14_21_9_10_11_12_23_13_22 : TiltCovers 14 21 {22, 13, 23, 12, 11, 10, 9} :=
  TiltCovers.left tilt_15_21_9_10_11_12_23_13_22 tilt_15_21_9_10_11_12_23_13_22_14

private theorem tilt_14_22_9_10_11_12_23_13 : TiltCovers 14 22 {13, 23, 12, 11, 10, 9} :=
  TiltCovers.right tilt_14_21_9_10_11_12_23_13 tilt_14_21_9_10_11_12_23_13_22

private theorem tilt_13_22_9_10_11_12_23 : TiltCovers 13 22 {23, 12, 11, 10, 9} :=
  TiltCovers.left tilt_14_22_9_10_11_12_23 tilt_14_22_9_10_11_12_23_13

private theorem tilt_13_23_9_10_11_12 : TiltCovers 13 23 {12, 11, 10, 9} :=
  TiltCovers.right tilt_13_22_9_10_11_12 tilt_13_22_9_10_11_12_23

private theorem tilt_12_23_9_10_11 : TiltCovers 12 23 {11, 10, 9} :=
  TiltCovers.left tilt_13_23_9_10_11 tilt_13_23_9_10_11_12

private theorem tilt_13_23_9_10_11_24 : TiltCovers 13 23 {24, 11, 10, 9} :=
  TiltCovers.leaf 1 (79445/100000)
    (1+1/152) (656132/1000000) (2269465/1000000)
    (1+1/172) (593819/1000000) (2481800/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_22_9_10_11_24_12 : TiltCovers 14 22 {12, 24, 11, 10, 9} :=
  TiltCovers.leaf 1 (79224/100000)
    (1+1/152) (656132/1000000) (2269465/1000000)
    (1+1/172) (593819/1000000) (2481800/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_21_9_10_11_24_12_13 : TiltCovers 14 21 {13, 12, 24, 11, 10, 9} :=
  TiltCovers.leaf 2 (77577/100000)
    (1+1/163) (311259/1000000) (1199558/1000000)
    (1+1/181) (256361/1000000) (1151161/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_15_21_9_10_11_24_12_13_22 : TiltCovers 15 21 {22, 13, 12, 24, 11, 10, 9} :=
  TiltCovers.leaf 1 (79011/100000)
    (1+1/152) (686690/1000000) (2375163/1000000)
    (1+1/172) (609196/1000000) (2546064/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_15_21_9_10_11_24_12_13_22_14 : TiltCovers 15 21 {14, 22, 13, 12, 24, 11, 10,
    9} :=
  TiltCovers.leaf 2 (77733/100000)
    (1+1/163) (315135/1000000) (1214494/1000000)
    (1+1/172) (281744/1000000) (1176732/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_21_9_10_11_24_12_13_22 : TiltCovers 14 21 {22, 13, 12, 24, 11, 10, 9} :=
  TiltCovers.left tilt_15_21_9_10_11_24_12_13_22 tilt_15_21_9_10_11_24_12_13_22_14

private theorem tilt_14_22_9_10_11_24_12_13 : TiltCovers 14 22 {13, 12, 24, 11, 10, 9} :=
  TiltCovers.right tilt_14_21_9_10_11_24_12_13 tilt_14_21_9_10_11_24_12_13_22

private theorem tilt_13_22_9_10_11_24_12 : TiltCovers 13 22 {12, 24, 11, 10, 9} :=
  TiltCovers.left tilt_14_22_9_10_11_24_12 tilt_14_22_9_10_11_24_12_13

private theorem tilt_14_22_9_10_11_24_12_23 : TiltCovers 14 22 {23, 12, 24, 11, 10, 9} :=
  TiltCovers.leaf 1 (79368/100000)
    (1+1/152) (686690/1000000) (2375163/1000000)
    (1+1/172) (609196/1000000) (2546064/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_15_21_9_10_11_24_12_23_13 : TiltCovers 15 21 {13, 23, 12, 24, 11, 10, 9} :=
  TiltCovers.leaf 1 (79156/100000)
    (1+1/152) (686690/1000000) (2375163/1000000)
    (1+1/172) (609196/1000000) (2546064/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_15_21_9_10_11_24_12_23_13_14 : TiltCovers 15 21 {14, 13, 23, 12, 24, 11, 10,
    9} :=
  TiltCovers.leaf 2 (77883/100000)
    (1+1/163) (315135/1000000) (1214494/1000000)
    (1+1/172) (281744/1000000) (1176732/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_21_9_10_11_24_12_23_13 : TiltCovers 14 21 {13, 23, 12, 24, 11, 10, 9} :=
  TiltCovers.left tilt_15_21_9_10_11_24_12_23_13 tilt_15_21_9_10_11_24_12_23_13_14

private theorem tilt_14_21_9_10_11_24_12_23_13_22 : TiltCovers 14 21 {22, 13, 23, 12, 24, 11, 10,
    9} :=
  TiltCovers.leaf 1 (78199/100000)
    (1+1/142) (927519/1000000) (2837619/1000000)
    (1+1/181) (624153/1000000) (2805688/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_22_9_10_11_24_12_23_13 : TiltCovers 14 22 {13, 23, 12, 24, 11, 10, 9} :=
  TiltCovers.right tilt_14_21_9_10_11_24_12_23_13 tilt_14_21_9_10_11_24_12_23_13_22

private theorem tilt_13_22_9_10_11_24_12_23 : TiltCovers 13 22 {23, 12, 24, 11, 10, 9} :=
  TiltCovers.left tilt_14_22_9_10_11_24_12_23 tilt_14_22_9_10_11_24_12_23_13

private theorem tilt_13_23_9_10_11_24_12 : TiltCovers 13 23 {12, 24, 11, 10, 9} :=
  TiltCovers.right tilt_13_22_9_10_11_24_12 tilt_13_22_9_10_11_24_12_23

private theorem tilt_12_23_9_10_11_24 : TiltCovers 12 23 {24, 11, 10, 9} :=
  TiltCovers.left tilt_13_23_9_10_11_24 tilt_13_23_9_10_11_24_12

private theorem tilt_12_24_9_10_11 : TiltCovers 12 24 {11, 10, 9} :=
  TiltCovers.right tilt_12_23_9_10_11 tilt_12_23_9_10_11_24

private theorem tilt_11_24_9_10 : TiltCovers 11 24 {10, 9} :=
  TiltCovers.left tilt_12_24_9_10 tilt_12_24_9_10_11

private theorem tilt_12_24_9_10_25 : TiltCovers 12 24 {25, 10, 9} :=
  TiltCovers.leaf 1 (79808/100000)
    (1+1/152) (656132/1000000) (2269465/1000000)
    (1+1/172) (593819/1000000) (2481800/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_13_23_9_10_25_11 : TiltCovers 13 23 {11, 25, 10, 9} :=
  TiltCovers.leaf 1 (79578/100000)
    (1+1/152) (656132/1000000) (2269465/1000000)
    (1+1/172) (593819/1000000) (2481800/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_22_9_10_25_11_12 : TiltCovers 14 22 {12, 11, 25, 10, 9} :=
  TiltCovers.leaf 1 (79357/100000)
    (1+1/152) (656132/1000000) (2269465/1000000)
    (1+1/172) (593819/1000000) (2481800/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_21_9_10_25_11_12_13 : TiltCovers 14 21 {13, 12, 11, 25, 10, 9} :=
  TiltCovers.leaf 2 (77716/100000)
    (1+1/163) (311259/1000000) (1199558/1000000)
    (1+1/181) (256361/1000000) (1151161/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_21_9_10_25_11_12_13_22 : TiltCovers 14 21 {22, 13, 12, 11, 25, 10, 9} :=
  TiltCovers.leaf 2 (77872/100000)
    (1+1/163) (315135/1000000) (1214494/1000000)
    (1+1/172) (281399/1000000) (1175294/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_22_9_10_25_11_12_13 : TiltCovers 14 22 {13, 12, 11, 25, 10, 9} :=
  TiltCovers.right tilt_14_21_9_10_25_11_12_13 tilt_14_21_9_10_25_11_12_13_22

private theorem tilt_13_22_9_10_25_11_12 : TiltCovers 13 22 {12, 11, 25, 10, 9} :=
  TiltCovers.left tilt_14_22_9_10_25_11_12 tilt_14_22_9_10_25_11_12_13

private theorem tilt_14_22_9_10_25_11_12_23 : TiltCovers 14 22 {23, 12, 11, 25, 10, 9} :=
  TiltCovers.leaf 1 (79501/100000)
    (1+1/152) (686690/1000000) (2375163/1000000)
    (1+1/172) (609196/1000000) (2546064/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_22_9_10_25_11_12_23_13 : TiltCovers 14 22 {13, 23, 12, 11, 25, 10, 9} :=
  TiltCovers.leaf 2 (78021/100000)
    (1+1/163) (315135/1000000) (1214494/1000000)
    (1+1/170) (284871/1000000) (1170508/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_13_22_9_10_25_11_12_23 : TiltCovers 13 22 {23, 12, 11, 25, 10, 9} :=
  TiltCovers.left tilt_14_22_9_10_25_11_12_23 tilt_14_22_9_10_25_11_12_23_13

private theorem tilt_13_23_9_10_25_11_12 : TiltCovers 13 23 {12, 11, 25, 10, 9} :=
  TiltCovers.right tilt_13_22_9_10_25_11_12 tilt_13_22_9_10_25_11_12_23

private theorem tilt_12_23_9_10_25_11 : TiltCovers 12 23 {11, 25, 10, 9} :=
  TiltCovers.left tilt_13_23_9_10_25_11 tilt_13_23_9_10_25_11_12

private theorem tilt_12_23_9_10_25_11_24 : TiltCovers 12 23 {24, 11, 25, 10, 9} :=
  TiltCovers.leaf 1 (78164/100000)
    (1+1/163) (693296/1000000) (2671886/1000000)
    (1+1/181) (612541/1000000) (2753489/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_24_9_10_25_11 : TiltCovers 12 24 {11, 25, 10, 9} :=
  TiltCovers.right tilt_12_23_9_10_25_11 tilt_12_23_9_10_25_11_24

private theorem tilt_11_24_9_10_25 : TiltCovers 11 24 {25, 10, 9} :=
  TiltCovers.left tilt_12_24_9_10_25 tilt_12_24_9_10_25_11

private theorem tilt_11_25_9_10 : TiltCovers 11 25 {10, 9} :=
  TiltCovers.right tilt_11_24_9_10 tilt_11_24_9_10_25

private theorem tilt_10_25_9 : TiltCovers 10 25 {9} :=
  TiltCovers.left tilt_11_25_9 tilt_11_25_9_10

private theorem tilt_11_25_9_26 : TiltCovers 11 25 {26, 9} :=
  TiltCovers.leaf 1 (80173/100000)
    (1+1/152) (656132/1000000) (2269465/1000000)
    (1+1/172) (593819/1000000) (2481800/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_24_9_26_10 : TiltCovers 12 24 {10, 26, 9} :=
  TiltCovers.leaf 1 (79934/100000)
    (1+1/152) (656132/1000000) (2269465/1000000)
    (1+1/172) (593819/1000000) (2481800/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_13_23_9_26_10_11 : TiltCovers 13 23 {11, 10, 26, 9} :=
  TiltCovers.leaf 1 (79705/100000)
    (1+1/152) (656132/1000000) (2269465/1000000)
    (1+1/172) (593819/1000000) (2481800/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_22_9_26_10_11_12 : TiltCovers 14 22 {12, 11, 10, 26, 9} :=
  TiltCovers.leaf 1 (79485/100000)
    (1+1/152) (656132/1000000) (2269465/1000000)
    (1+1/172) (593819/1000000) (2481800/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_14_22_9_26_10_11_12_13 : TiltCovers 14 22 {13, 12, 11, 10, 26, 9} :=
  TiltCovers.leaf 2 (77849/100000)
    (1+1/163) (311259/1000000) (1199558/1000000)
    (1+1/172) (281399/1000000) (1175294/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_13_22_9_26_10_11_12 : TiltCovers 13 22 {12, 11, 10, 26, 9} :=
  TiltCovers.left tilt_14_22_9_26_10_11_12 tilt_14_22_9_26_10_11_12_13

private theorem tilt_13_22_9_26_10_11_12_23 : TiltCovers 13 22 {23, 12, 11, 10, 26, 9} :=
  TiltCovers.leaf 1 (78154/100000)
    (1+1/163) (693296/1000000) (2671886/1000000)
    (1+1/181) (612541/1000000) (2753489/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_13_23_9_26_10_11_12 : TiltCovers 13 23 {12, 11, 10, 26, 9} :=
  TiltCovers.right tilt_13_22_9_26_10_11_12 tilt_13_22_9_26_10_11_12_23

private theorem tilt_12_23_9_26_10_11 : TiltCovers 12 23 {11, 10, 26, 9} :=
  TiltCovers.left tilt_13_23_9_26_10_11 tilt_13_23_9_26_10_11_12

private theorem tilt_12_23_9_26_10_11_24 : TiltCovers 12 23 {24, 11, 10, 26, 9} :=
  TiltCovers.leaf 1 (78296/100000)
    (1+1/163) (693296/1000000) (2671886/1000000)
    (1+1/181) (612541/1000000) (2753489/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_24_9_26_10_11 : TiltCovers 12 24 {11, 10, 26, 9} :=
  TiltCovers.right tilt_12_23_9_26_10_11 tilt_12_23_9_26_10_11_24

private theorem tilt_11_24_9_26_10 : TiltCovers 11 24 {10, 26, 9} :=
  TiltCovers.left tilt_12_24_9_26_10 tilt_12_24_9_26_10_11

private theorem tilt_11_24_9_26_10_25 : TiltCovers 11 24 {25, 10, 26, 9} :=
  TiltCovers.leaf 1 (78433/100000)
    (1+1/163) (693296/1000000) (2671886/1000000)
    (1+1/181) (612541/1000000) (2753489/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_11_25_9_26_10 : TiltCovers 11 25 {10, 26, 9} :=
  TiltCovers.right tilt_11_24_9_26_10 tilt_11_24_9_26_10_25

private theorem tilt_10_25_9_26 : TiltCovers 10 25 {26, 9} :=
  TiltCovers.left tilt_11_25_9_26 tilt_11_25_9_26_10

private theorem tilt_10_26_9 : TiltCovers 10 26 {9} :=
  TiltCovers.right tilt_10_25_9 tilt_10_25_9_26

private theorem tilt_9_26 : TiltCovers 9 26 ∅ :=
  TiltCovers.left tilt_10_26 tilt_10_26_9

private theorem tilt_11_25_8 : TiltCovers 11 25 {8} :=
  TiltCovers.leaf 1 (79513/100000)
    (1+1/157) (620117/1000000) (2182732/1000000)
    (1+1/178) (573767/1000000) (2456425/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_24_8_10 : TiltCovers 12 24 {10, 8} :=
  TiltCovers.leaf 1 (79269/100000)
    (1+1/157) (620117/1000000) (2182732/1000000)
    (1+1/178) (573767/1000000) (2456425/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_23_8_10_11 : TiltCovers 12 23 {11, 10, 8} :=
  TiltCovers.leaf 2 (76992/100000)
    (1+1/168) (301018/1000000) (1177884/1000000)
    (1+1/178) (253819/1000000) (1084213/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_13_23_8_10_11_24 : TiltCovers 13 23 {24, 11, 10, 8} :=
  TiltCovers.leaf 1 (79174/100000)
    (1+1/157) (648662/1000000) (2283207/1000000)
    (1+1/178) (588635/1000000) (2520078/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_13_23_8_10_11_24_12 : TiltCovers 13 23 {12, 24, 11, 10, 8} :=
  TiltCovers.leaf 2 (77290/100000)
    (1+1/168) (307553/1000000) (1205256/1000000)
    (1+1/169) (283803/1000000) (1122588/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_23_8_10_11_24 : TiltCovers 12 23 {24, 11, 10, 8} :=
  TiltCovers.left tilt_13_23_8_10_11_24 tilt_13_23_8_10_11_24_12

private theorem tilt_12_24_8_10_11 : TiltCovers 12 24 {11, 10, 8} :=
  TiltCovers.right tilt_12_23_8_10_11 tilt_12_23_8_10_11_24

private theorem tilt_11_24_8_10 : TiltCovers 11 24 {10, 8} :=
  TiltCovers.left tilt_12_24_8_10 tilt_12_24_8_10_11

private theorem tilt_12_24_8_10_25 : TiltCovers 12 24 {25, 10, 8} :=
  TiltCovers.leaf 1 (79540/100000)
    (1+1/157) (648662/1000000) (2283207/1000000)
    (1+1/178) (588635/1000000) (2520078/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_24_8_10_25_11 : TiltCovers 12 24 {11, 25, 10, 8} :=
  TiltCovers.leaf 2 (77430/100000)
    (1+1/167) (303829/1000000) (1179492/1000000)
    (1+1/168) (284161/1000000) (1113584/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_11_24_8_10_25 : TiltCovers 11 24 {25, 10, 8} :=
  TiltCovers.left tilt_12_24_8_10_25 tilt_12_24_8_10_25_11

private theorem tilt_11_25_8_10 : TiltCovers 11 25 {10, 8} :=
  TiltCovers.right tilt_11_24_8_10 tilt_11_24_8_10_25

private theorem tilt_10_25_8 : TiltCovers 10 25 {8} :=
  TiltCovers.left tilt_11_25_8 tilt_11_25_8_10

private theorem tilt_10_25_8_26 : TiltCovers 10 25 {26, 8} :=
  TiltCovers.leaf 1 (77565/100000)
    (1+1/168) (659042/1000000) (2582691/1000000)
    (1+1/187) (594129/1000000) (2732207/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_10_26_8 : TiltCovers 10 26 {8} :=
  TiltCovers.right tilt_10_25_8 tilt_10_25_8_26

private theorem tilt_12_24_8_9 : TiltCovers 12 24 {9, 8} :=
  TiltCovers.leaf 1 (79010/100000)
    (1+1/157) (620117/1000000) (2182732/1000000)
    (1+1/178) (573767/1000000) (2456425/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_12_24_8_9_11 : TiltCovers 12 24 {11, 9, 8} :=
  TiltCovers.leaf 2 (76716/100000)
    (1+1/168) (301018/1000000) (1177884/1000000)
    (1+1/168) (281710/1000000) (1103979/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_11_24_8_9 : TiltCovers 11 24 {9, 8} :=
  TiltCovers.left tilt_12_24_8_9 tilt_12_24_8_9_11

private theorem tilt_11_24_8_9_25 : TiltCovers 11 24 {25, 9, 8} :=
  TiltCovers.leaf 1 (77157/100000)
    (1+1/168) (659042/1000000) (2582691/1000000)
    (1+1/187) (594129/1000000) (2732207/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_11_25_8_9 : TiltCovers 11 25 {9, 8} :=
  TiltCovers.right tilt_11_24_8_9 tilt_11_24_8_9_25

private theorem tilt_11_25_8_9_10 : TiltCovers 11 25 {10, 9, 8} :=
  TiltCovers.leaf 2 (74170/100000)
    (1+1/168) (301018/1000000) (1177884/1000000)
    (1+1/168) (281710/1000000) (1103979/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_10_25_8_9 : TiltCovers 10 25 {9, 8} :=
  TiltCovers.left tilt_11_25_8_9 tilt_11_25_8_9_10

private theorem tilt_11_25_8_9_26 : TiltCovers 11 25 {26, 9, 8} :=
  TiltCovers.leaf 1 (77293/100000)
    (1+1/168) (659042/1000000) (2582691/1000000)
    (1+1/187) (594129/1000000) (2732207/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_11_25_8_9_26_10 : TiltCovers 11 25 {10, 26, 9, 8} :=
  TiltCovers.leaf 2 (74945/100000)
    (1+1/167) (303829/1000000) (1179492/1000000)
    (1+1/168) (284161/1000000) (1113584/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_10_25_8_9_26 : TiltCovers 10 25 {26, 9, 8} :=
  TiltCovers.left tilt_11_25_8_9_26 tilt_11_25_8_9_26_10

private theorem tilt_10_26_8_9 : TiltCovers 10 26 {9, 8} :=
  TiltCovers.right tilt_10_25_8_9 tilt_10_25_8_9_26

private theorem tilt_9_26_8 : TiltCovers 9 26 {8} :=
  TiltCovers.left tilt_10_26_8 tilt_10_26_8_9

private theorem tilt_8_26 : TiltCovers 8 26 ∅ :=
  TiltCovers.left tilt_9_26 tilt_9_26_8

private theorem tilt_11_25_7 : TiltCovers 11 25 {7} :=
  TiltCovers.leaf 1 (79228/100000)
    (1+1/162) (614809/1000000) (2199856/1000000)
    (1+1/183) (570623/1000000) (2481382/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_11_25_7_10 : TiltCovers 11 25 {10, 7} :=
  TiltCovers.leaf 2 (76684/100000)
    (1+1/163) (300366/1000000) (1083760/1000000)
    (1+1/168) (279033/1000000) (1059271/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_10_25_7 : TiltCovers 10 25 {7} :=
  TiltCovers.left tilt_11_25_7 tilt_11_25_7_10

private theorem tilt_10_25_7_26 : TiltCovers 10 25 {26, 7} :=
  TiltCovers.leaf 1 (77262/100000)
    (1+1/173) (651645/1000000) (2595137/1000000)
    (1+1/192) (589701/1000000) (2758088/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_10_26_7 : TiltCovers 10 26 {7} :=
  TiltCovers.right tilt_10_25_7 tilt_10_25_7_26

private theorem tilt_10_26_7_9 : TiltCovers 10 26 {9, 7} :=
  TiltCovers.leaf 2 (73840/100000)
    (1+1/163) (300366/1000000) (1083760/1000000)
    (1+1/168) (279033/1000000) (1059271/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_9_26_7 : TiltCovers 9 26 {7} :=
  TiltCovers.left tilt_10_26_7 tilt_10_26_7_9

private theorem tilt_9_26_7_8 : TiltCovers 9 26 {8, 7} :=
  TiltCovers.leaf 2 (70669/100000)
    (1+1/163) (300366/1000000) (1083760/1000000)
    (1+1/168) (279033/1000000) (1059271/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_8_26_7 : TiltCovers 8 26 {7} :=
  TiltCovers.left tilt_9_26_7 tilt_9_26_7_8

private theorem tilt_7_26 : TiltCovers 7 26 ∅ :=
  TiltCovers.left tilt_8_26 tilt_8_26_7

private theorem tilt_10_26_6 : TiltCovers 10 26 {6} :=
  TiltCovers.leaf 1 (76357/100000)
    (1+1/178) (622553/1000000) (2518171/1000000)
    (1+1/198) (573871/1000000) (2740283/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_10_26_6_9 : TiltCovers 10 26 {9, 6} :=
  TiltCovers.leaf 2 (73489/100000)
    (1+1/168) (297977/1000000) (1093050/1000000)
    (1+1/173) (277915/1000000) (1072029/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_9_26_6 : TiltCovers 9 26 {6} :=
  TiltCovers.left tilt_10_26_6 tilt_10_26_6_9

private theorem tilt_9_26_6_8 : TiltCovers 9 26 {8, 6} :=
  TiltCovers.leaf 2 (70294/100000)
    (1+1/168) (297977/1000000) (1093050/1000000)
    (1+1/173) (277915/1000000) (1072029/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_8_26_6 : TiltCovers 8 26 {6} :=
  TiltCovers.left tilt_9_26_6 tilt_9_26_6_8

private theorem tilt_8_26_6_7 : TiltCovers 8 26 {7, 6} :=
  TiltCovers.leaf 2 (66749/100000)
    (1+1/168) (297977/1000000) (1093050/1000000)
    (1+1/173) (277915/1000000) (1072029/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_7_26_6 : TiltCovers 7 26 {6} :=
  TiltCovers.left tilt_8_26_6 tilt_8_26_6_7

private theorem tilt_6_26 : TiltCovers 6 26 ∅ :=
  TiltCovers.left tilt_7_26 tilt_7_26_6

private theorem tilt_7_26_5 : TiltCovers 7 26 {5} :=
  TiltCovers.leaf 2 (66325/100000)
    (1+1/172) (296178/1000000) (1092793/1000000)
    (1+1/172) (277826/1000000) (1025078/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_7_26_5_6 : TiltCovers 7 26 {6, 5} :=
  TiltCovers.leaf 1 (62390/100000)
    (1+1/213) (622841/1000000) (3232908/1000000)
    (1+1/213) (573652/1000000) (2982270/1000000)
    (by decide +kernel) (by decide +kernel)

private theorem tilt_6_26_5 : TiltCovers 6 26 {5} :=
  TiltCovers.left tilt_7_26_5 tilt_7_26_5_6

private theorem tilt_5_26 : TiltCovers 5 26 ∅ :=
  TiltCovers.left tilt_6_26 tilt_6_26_5

private theorem tilt_5_26_4 : TiltCovers 5 26 {4} :=
  TiltCovers.leaf 1 (57581/100000)
    (1+1/208) (626290/1000000) (3080108/1000000)
    (1+1/215) (563720/1000000) (2909828/1000000)
    (by decide +kernel) (by decide +kernel)

theorem tilt_classes : TiltCovers 4 26 ∅ :=
  TiltCovers.left tilt_5_26 tilt_5_26_4

end LiebAll.Rank
