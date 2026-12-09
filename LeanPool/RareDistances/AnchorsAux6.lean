/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.RichRotations
public import LeanPool.RareDistances.AnchorsAux5

/-!
Lemma 3.2 (Sparse anchors), part 6: the proof.

`RareDistances.AnchorsAux.sparse_anchors` has exactly the statement of
`RareDistances.sparse_anchors`. It uses Lemma 3.1 (`no_heavy_circle`) and
`rich_rotations_circle` (many rich direct isometries of a set in strictly convex position
give a heavy circle).

Constants: with `T = ⌈12 (4 B + 1) / c⌉` (the threshold for heavy bins) and
`δ = c / (36 T)`, at least `δ m / 2` direct isometries `g` have `#(g C ∩ C) ≥ δ m / 2`.
-/

@[expose] public section

open Finset

namespace RareDistances.AnchorsAux

open scoped Real

/-! ### Arithmetic -/

open scoped Classical in
/-- If there are few heavy bins, at least half of the pairs are good. -/
theorem good_num {m c Tr β Hv Dc G : ℝ} (hc : 0 < c) (hHv : 0 ≤ Hv)
    (h1 : Hv * (Tr + 1) ≤ Dc) (h2 : c * Dc ≤ m) (h3 : 12 * β ≤ c * Tr) (h4 : 8 ≤ m)
    (h5 : m * m ≤ G + (2 + β * (3 * Hv)) * m) : m ^ 2 / 2 ≤ G := by
  have a1 : 12 * β * Hv ≤ c * Tr * Hv := mul_le_mul_of_nonneg_right h3 hHv
  have a2 : c * (Hv * (Tr + 1)) ≤ c * Dc := mul_le_mul_of_nonneg_left h1 hc.le
  have a3 : 0 ≤ c * Hv := mul_nonneg hc.le hHv
  have a4 : 12 * (β * Hv) ≤ m := by nlinarith
  have a5 : (2 + β * (3 * Hv)) * m ≤ m / 2 * m :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e : m ^ 2 / 2 = m * m - m / 2 * m := by ring
  rw [e]
  linarith

open scoped Classical in
/-- The Cauchy–Schwarz count, in numbers. -/
theorem same_type_num {m c Tr Dc G I Q : ℝ} (hc : 0 < c) (hT : 1 ≤ Tr) (hm : 0 < m)
    (hQ : 0 ≤ Q) (hG : m ^ 2 / 2 ≤ G) (hI : I ≤ 9 * Tr * Dc) (h2 : c * Dc ≤ m)
    (hCS : G ^ 2 ≤ I * Q) : c / (36 * Tr) * m ^ 3 ≤ Q := by
  have hT0 : 0 < Tr := by linarith
  have a1 : (m ^ 2 / 2) ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by positivity) hG 2
  have a2 : I * Q ≤ 9 * Tr * Dc * Q := mul_le_mul_of_nonneg_right hI hQ
  have a3 : 9 * Tr * Q * (c * Dc) ≤ 9 * Tr * Q * m :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have a4 : c * (m ^ 2 / 2) ^ 2 ≤ c * (9 * Tr * Dc * Q) :=
    mul_le_mul_of_nonneg_left (a1.trans (hCS.trans a2)) hc.le
  have a5 : c * m ^ 3 * m ≤ Q * (36 * Tr) * m := by
    have e1 : c * (m ^ 2 / 2) ^ 2 = c * m ^ 3 * m / 4 := by ring
    have e2 : c * (9 * Tr * Dc * Q) = 9 * Tr * Q * (c * Dc) := by ring
    rw [e1, e2] at a4
    linarith
  have a6 : c * m ^ 3 ≤ Q * (36 * Tr) := le_of_mul_le_mul_right a5 hm
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact a6

/-! ### Rich isometries -/

open scoped Classical in
/-- The combinatorial core of Lemma 3.2: under its hypotheses, with `T ≥ 12 (4 B + 1) / c`
and `δ = c / (36 T)`, at least `δ m / 2` direct isometries `g` have `#(g C ∩ C) ≥ δ m / 2`,
where `C` is the set of points of the chain. -/
theorem rich_isometries {A : Finset ℂ} {K : ℕ} {c : ℝ} (hc : 0 < c) (B T : ℕ)
    (hT : 12 * (4 * (B : ℝ) + 1) ≤ c * T) (hT1 : 1 ≤ T) (hK : rareCount A ≤ K)
    (hA : 2 * K + 1 ≤ #A) {m : ℕ} {x : ℕ → ℂ} {s : ℝ} (hs : 0 < s) (hx : IsChain m x)
    (hxA : ∀ i < m, x i ∈ A) (hm : c * #A ≤ m) (hm8 : 8 ≤ m)
    (hy : ∀ i < m, ∃ y ∈ A, dist (x i) y = s)
    (hB : ∀ i j, i ≤ j → j < m → chainLength x i j ≤ s → j - i + 1 ≤ B) :
    ∃ S : Finset (ℂ × ℂ), (∀ g ∈ S, ‖g.1‖ = 1) ∧ c / (36 * T) / 2 * m ≤ #S ∧
      ∀ g ∈ S, c / (36 * T) / 2 * m ≤ #(hits ((range m).image x) g) := by
  choose! y hy using hy
  have hyA : ∀ i < m, y i ∈ A := fun i hi => (hy i hi).1
  have hys : ∀ i < m, dist (x i) (y i) = s := fun i hi => (hy i hi).2
  have hne : A.Nonempty := card_pos.1 (by omega)
  have hD := two_mul_card_distSet_lt hne
  have hD' : #(distSet A) ≤ #A := by omega
  have hDm : c * #(distSet A) ≤ m :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hD') hc.le) hm
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm8
  -- many good pairs
  have hheavy : (#(heavy (distSet A) s T) : ℝ) * (T + 1) ≤ #(distSet A) := by
    exact_mod_cast card_heavy_mul_le (distSet A) s T
  have hgood : (m : ℝ) * m ≤ #(good (distSet A) s T m x y) +
      (2 + (4 * (B : ℝ) + 1) * (3 * #(heavy (distSet A) s T))) * m := by
    exact_mod_cast card_good_ge (y := y) (T := T) (distSet A) hs hx hB
  have hG := good_num hc (Nat.cast_nonneg _) hheavy hDm hT hmR hgood
  -- few types, hence many pairs of good pairs of the same type
  have htyp : (#((good (distSet A) s T m x y).image (typ x y)) : ℝ) ≤
      9 * T * #(distSet A) := by
    exact_mod_cast card_image_typ_le T hs hx.injOn hxA hyA hys
  have hCS : (#(good (distSet A) s T m x y) : ℝ) ^ 2 ≤
      #((good (distSet A) s T m x y).image (typ x y)) *
        #((good (distSet A) s T m x y ×ˢ good (distSet A) s T m x y).filter
          fun q => typ x y q.1 = typ x y q.2) := by
    exact_mod_cast sq_card_le_card_image_mul (good (distSet A) s T m x y) (typ x y)
  have hQ := same_type_num hc hTR (by linarith) (Nat.cast_nonneg _) hG htyp hDm hCS
  -- these are counted by the intersections `g C ∩ C`
  have hsum : (#((good (distSet A) s T m x y ×ˢ good (distSet A) s T m x y).filter
      fun q => typ x y q.1 = typ x y q.2) : ℝ) ≤
      ∑ p ∈ range m ×ˢ range m, (#(hits ((range m).image x) (isoAt x y p)) : ℝ) := by
    exact_mod_cast card_same_type_le T (distSet A) hs hx.injOn hys
  exact exists_rich hs hx.injOn hys (by positivity) (by omega) (hQ.trans hsum)

/-! ### Lemma 3.2 -/

open scoped Classical in
/-- Lemma 3.2, deduced from the conclusion of Lemma 3.1 (no heavy circle) for the given
`K`, taken as a hypothesis. -/
theorem sparse_anchors_of_no_heavy_circle (K : ℕ)
    (hcircle : ∀ c' : ℝ, 0 < c' → ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      ∀ (z : ℂ) (ρ : ℝ), (#(A.filter fun p => dist p z = ρ) : ℝ) < c' * #A)
    {c : ℝ} (hc : 0 < c) (B : ℕ) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      ∀ (m : ℕ) (x : ℕ → ℂ) (s : ℝ), 0 < s → IsChain m x → (∀ i < m, x i ∈ A) →
        c * #A ≤ m → (∀ i < m, ∃ y ∈ A, dist (x i) y = s) →
        (∀ i j, i ≤ j → j < m → chainLength x i j ≤ s → j - i + 1 ≤ B) → False := by
  -- the threshold for heavy bins
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = ⌈12 * (4 * (B : ℝ) + 1) / c⌉₊ := ⟨_, rfl⟩
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hT : 12 * (4 * (B : ℝ) + 1) ≤ c * T := by
    have h1 := Nat.le_ceil (12 * (4 * (B : ℝ) + 1) / c)
    rw [← hTdef, div_le_iff₀ hc] at h1
    linarith
  have hT1 : 1 ≤ T := by
    by_contra hcon
    have h0 : T = 0 := by omega
    rw [h0, Nat.cast_zero, mul_zero] at hT
    linarith
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = c / (36 * T) / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    positivity
  -- the constants of `rich_rotations_circle` and of Lemma 3.1
  obtain ⟨c₃, hc₃, hMP⟩ := rich_rotations_circle hδ hδ
  obtain ⟨n₁, hn₁⟩ := hcircle (c₃ * c) (mul_pos hc₃ hc)
  refine ⟨max n₁ (max (2 * K + 1) (max (⌈8 / c⌉₊ + 1) (⌈3 / (c₃ * c)⌉₊ + 1))), ?_⟩
  intro A hA hK m x s hs hx hxA hm hy hB
  have hA1 : n₁ ≤ #A := le_trans (le_max_left _ _) hA
  have hA2 : 2 * K + 1 ≤ #A :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
  have hA3 : ⌈8 / c⌉₊ + 1 ≤ #A :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hA
  have hA4 : ⌈3 / (c₃ * c)⌉₊ + 1 ≤ #A :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hA
  have hA3' : 8 / c < (#A : ℝ) := by
    have h1 := Nat.le_ceil (8 / c)
    have h2 : ((⌈8 / c⌉₊ : ℕ) : ℝ) + 1 ≤ #A := by exact_mod_cast hA3
    linarith
  have hA4' : 3 / (c₃ * c) < (#A : ℝ) := by
    have h1 := Nat.le_ceil (3 / (c₃ * c))
    have h2 : ((⌈3 / (c₃ * c)⌉₊ : ℕ) : ℝ) + 1 ≤ #A := by exact_mod_cast hA4
    linarith
  have hm8R : (8 : ℝ) < m := by
    rw [div_lt_iff₀ hc] at hA3'
    linarith
  have hm8 : 8 ≤ m := by
    have : (8 : ℕ) < m := by exact_mod_cast hm8R
    omega
  have hm3 : 3 < c₃ * m := by
    rw [div_lt_iff₀ (mul_pos hc₃ hc)] at hA4'
    have := mul_le_mul_of_nonneg_left hm hc₃.le
    linarith
  -- many rich isometries
  obtain ⟨S, hS1, hS2, hS3⟩ := rich_isometries hc B T hT hT1 hK hA2 hs hx hxA hm hm8 hy hB
  rw [← hδdef] at hS2 hS3
  obtain ⟨C, hCdef⟩ : ∃ C : Finset ℂ, C = (range m).image x := ⟨_, rfl⟩
  rw [← hCdef] at hS3
  have hCcard : #C = m := by
    rw [hCdef, card_image_of_injOn, card_range]
    rw [coe_range]
    exact hx.injOn
  have hCconv : StrictConvexPosition (C : Set ℂ) := by
    rw [hCdef, coe_image, coe_range]
    exact hx.convex
  have hCA : C ⊆ A := by
    rw [hCdef]
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    exact hxA i (mem_range.1 hi)
  -- many rich isometries of a set in strictly convex position: a heavy circle,
  -- which is impossible by Lemma 3.1
  obtain ⟨z, ρ, hcirc⟩ := hMP C S (fun v hv => card_pairs_le_two hCconv hv) hS1
    (by rw [hCcard]; exact hS2) (fun g hg => by rw [hCcard]; exact hS3 g hg)
  have h1 := hn₁ A hA1 hK z ρ
  have h2 : (#(C.filter fun p => dist p z = ρ) : ℝ) ≤ #(A.filter fun p => dist p z = ρ) := by
    exact_mod_cast card_le_card (filter_subset_filter _ hCA)
  rw [hCcard] at hcirc
  have h3 : c₃ * c * #A ≤ c₃ * m := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hm hc₃.le
  linarith

open scoped Classical in
/-- **Lemma 3.2.** Fix `K`, `c > 0` and `B`. If `A` is large and has at most `K` rare
distances, there do not exist `s > 0` and a chain `x 0, …, x (m - 1)` of `m ≥ c · #A`
points of `A` such that each `x i` is at distance `s` from some point of `A`, and each
sub-chain of length at most `s` has at most `B` points. -/
theorem sparse_anchors (K : ℕ) {c : ℝ} (hc : 0 < c) (B : ℕ) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      ∀ (m : ℕ) (x : ℕ → ℂ) (s : ℝ), 0 < s → IsChain m x → (∀ i < m, x i ∈ A) →
        c * #A ≤ m → (∀ i < m, ∃ y ∈ A, dist (x i) y = s) →
        (∀ i j, i ≤ j → j < m → chainLength x i j ≤ s → j - i + 1 ≤ B) → False :=
  sparse_anchors_of_no_heavy_circle K (fun _ hc' => no_heavy_circle K hc') hc B

end RareDistances.AnchorsAux
