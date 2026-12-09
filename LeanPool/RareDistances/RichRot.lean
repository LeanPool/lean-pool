/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.RichRotGeom

/-!
Proof of `rich_rotations_circle` (statement in `RichRotations.lean`): a point set in which no
non-zero vector is the difference of three pairs of points, and which many direct isometries
map largely into itself, has a circle carrying a positive proportion of its points.

The counting lemmas are in `RichRotCount.lean`, the geometric ones in `RichRotGeom.lean`;
this file assembles them and fixes the constants.
-/

@[expose] public section

open Finset

namespace RareDistances.RichRot

open scoped Classical in
/-- The theorem for large `#P`, with all "large" requirements as explicit hypotheses. -/
lemma large_case {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (P : Finset ℂ)
    (S : Finset (ℂ × ℂ))
    (hT : ∀ v : ℂ, v ≠ 0 → #((P ×ˢ P).filter fun q => q.2 - q.1 = v) ≤ 2)
    (hnorm : ∀ g ∈ S, ‖g.1‖ = 1) (hS : c₁ * #P ≤ #S)
    (hrich : ∀ g ∈ S, c₂ * #P ≤ #(Dom P g)) (hP : P.Nonempty)
    (h1 : 2 ≤ c₂ ^ 4 * #S) (h2 : 12 ≤ c₂ ^ 4 * #P) (h3 : 64 ≤ c₂ ^ 8 * #P)
    (h4 : 2 ≤ c₂ * #P) :
    ∃ (z : ℂ) (ρ : ℝ), c₁ * c₂ ^ 13 / 256 * #P ≤ #(P.filter fun p => dist p z = ρ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = #P := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = #S := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hP.card_pos
  have hc4 : 0 < c₂ ^ 4 := by positivity
  have hc8 : 0 < c₂ ^ 8 := by positivity
  have hS0 : ∀ g ∈ S, g.1 ≠ 0 := by
    intro g hg h0
    have h := hnorm g hg
    rw [h0, norm_zero] at h
    exact zero_ne_one h
  have hn0 : 0 < n := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hc4.le h
    rw [hn] at this
    linarith
  -- Step 1
  have hA : c₂ * m * n ≤ ∑ g ∈ S, (#(Dom P g) : ℝ) := by
    calc c₂ * m * n = ∑ _g ∈ S, c₂ * m := by rw [sum_const, nsmul_eq_mul, hn]; ring
      _ ≤ ∑ g ∈ S, (#(Dom P g) : ℝ) := sum_le_sum fun g hg => by rw [hm]; exact hrich g hg
  have h14 := step1 P S hS0
  have hWlow : c₂ ^ 4 * m * (#S : ℝ) ^ 3 ≤
      ∑ g ∈ S, ∑ g' ∈ S, ∑ h ∈ S, (#(Eh P g h ∩ Eh P g' h) : ℝ) := by
    rw [← hm, ← hn] at h14
    rw [← hn]
    have h5 : (c₂ * m * n) ^ 4 ≤ (∑ g ∈ S, (#(Dom P g) : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hA 4
    have h6 : m ^ 3 * n * (c₂ ^ 4 * m * n ^ 3) ≤ m ^ 3 * n *
        ∑ g ∈ S, ∑ g' ∈ S, ∑ h ∈ S, (#(Eh P g h ∩ Eh P g' h) : ℝ) := by
      calc m ^ 3 * n * (c₂ ^ 4 * m * n ^ 3) = (c₂ * m * n) ^ 4 := by ring
        _ ≤ _ := h5.trans h14
    exact le_of_mul_le_mul_left h6 (by positivity)
  -- Step 2
  have hνm : ∀ g g' h : ℂ × ℂ, (#(Eh P g h ∩ Eh P g' h) : ℝ) ≤ m := by
    intro g g' h
    rw [hm]
    exact_mod_cast Finset.card_le_card (inter_subset_left.trans (Eh_subset P g h))
  obtain ⟨g, hg, g', hg', hgg', hH⟩ := step2 S
    (fun g g' h => (#(Eh P g h ∩ Eh P g' h) : ℝ)) (m := m) (δ := c₂ ^ 4) hνm hm0 hc4 hWlow h1
  obtain ⟨H, hHdef⟩ : ∃ H : Finset (ℂ × ℂ),
    H = S.filter fun h => c₂ ^ 4 * m / 4 ≤ (#(Eh P g h ∩ Eh P g' h) : ℝ) := ⟨_, rfl⟩
  rw [← hHdef, ← hn] at hH
  have hHS : H ⊆ S := by rw [hHdef]; exact Finset.filter_subset _ _
  have hHne : H.Nonempty := by
    rw [← Finset.card_pos]
    have h5 : (0 : ℝ) < #H := lt_of_lt_of_le (by positivity) hH
    exact_mod_cast h5
  -- Step 3
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α = g.1 / g'.1 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = (g.2 - g'.2) / g'.1 := ⟨_, rfl⟩
  have hFbig : ∀ h ∈ H, c₂ ^ 4 * m / 4 ≤ (#(F P α β h) : ℝ) := by
    intro h hh
    rw [hHdef] at hh
    have h5 := (Finset.mem_filter.1 hh).2
    have h6 := card_Eh_inter_le P g g' h (hS0 g' hg')
    rw [← hα, ← hβ] at h6
    have h7 : (#(Eh P g h ∩ Eh P g' h) : ℝ) ≤ #(F P α β h) := by exact_mod_cast h6
    linarith
  have hα1 : α ≠ 1 := by
    intro hone
    have hβ0 : β ≠ 0 := by
      intro hzero
      apply hgg'
      have e1 : g.1 = g'.1 := by
        have h5 := hone
        rw [hα, div_eq_one_iff_eq (hS0 g' hg')] at h5
        exact h5
      have e2 : g.2 = g'.2 := by
        have h5 := hzero
        rw [hβ, div_eq_zero_iff] at h5
        rcases h5 with h5 | h5
        · exact sub_eq_zero.1 h5
        · exact absurd h5 (hS0 g' hg')
      exact Prod.ext e1 e2
    obtain ⟨h, hh⟩ := hHne
    have h5 := hFbig h hh
    rw [hone] at h5
    have h6 : (#(F P 1 β h) : ℝ) ≤ 2 := by exact_mod_cast card_F_one_le P hT hβ0 h
    rw [← hm] at h2
    linarith
  have hα0 : α ≠ 0 := by
    rw [hα]
    exact div_ne_zero (hS0 g hg) (hS0 g' hg')
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = β / (1 - α) := ⟨_, rfl⟩
  have hwfix : α * w + β = w := by
    have hd : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα1)
    have h5 : w * (1 - α) = β := by rw [hw]; exact div_mul_cancel₀ β hd
    linear_combination (-1 : ℂ) * h5
  -- Step 4
  obtain ⟨h₀, hh₀, hH'⟩ := step4 H P (fun h => (F P α β h).image (act h))
    (fun h => act h w) (c₂ ^ 4 * m / 4)
    (fun h _ u hu => (mem_image_F P hwfix h u hu).1)
    (fun h hh => by
      rw [Finset.card_image_of_injective _ (act_injective (hS0 h (hHS hh)))]
      exact hFbig h hh)
    (fun h _ h' _ hne => card_inter_le_two P hT hα0 hα1 _ _ _ _
      (fun u hu => (mem_image_F P hwfix h u hu).2)
      (fun u hu => (mem_image_F P hwfix h' u hu).2) hne)
    hHne (by positivity)
  obtain ⟨H', hH'def⟩ : ∃ H' : Finset (ℂ × ℂ),
    H' = H.filter fun h => act h w = act h₀ w := ⟨_, rfl⟩
  rw [← hH'def, ← hm] at hH'
  have hH'S : H' ⊆ S := by rw [hH'def]; exact (Finset.filter_subset _ _).trans hHS
  have hH'low : c₂ ^ 8 / 32 * #H ≤ #H' := by
    have hx : c₂ ^ 8 * m ^ 2 / 32 ≤ (c₂ ^ 4 * m / 4) ^ 2 - 2 * m := by
      rw [← hm] at h3
      have h5 : 0 ≤ m * (c₂ ^ 8 * m - 64) := mul_nonneg hm0.le (by linarith)
      linarith [show (c₂ ^ 4 * m / 4) ^ 2 - 2 * m - c₂ ^ 8 * m ^ 2 / 32
        = m * (c₂ ^ 8 * m - 64) / 32 by ring]
    have h5 := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) #H)
    have h6 : m ^ 2 * (c₂ ^ 8 / 32 * #H) ≤ m ^ 2 * #H' := by
      calc m ^ 2 * (c₂ ^ 8 / 32 * #H) = #H * (c₂ ^ 8 * m ^ 2 / 32) := by ring
        _ ≤ _ := h5.trans hH'
    exact le_of_mul_le_mul_left h6 (by positivity)
  -- Step 5
  obtain ⟨y₀, hy₀, h5⟩ := step5 P H' w (act h₀ w) (fun h hh => hnorm h (hH'S hh))
    (fun h hh => by rw [hH'def] at hh; exact (Finset.mem_filter.1 hh).2) hP
  refine ⟨act h₀ w, dist y₀ w, ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = #(P.filter fun p => dist p (act h₀ w) = dist y₀ w) :=
    ⟨_, rfl⟩
  rw [← hK, ← hm] at h5 ⊢
  have h6 : #H' * (c₂ * m / 2) ≤ m * K := by
    calc #H' * (c₂ * m / 2) = ∑ _h ∈ H', (c₂ * m / 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ H', ((#(Dom P h) : ℝ) - 1) := sum_le_sum fun h hh => by
          have h7 := hrich h (hH'S hh)
          rw [← hm] at h7 h4
          linarith
      _ ≤ m * K := h5
  have h7 : c₂ / 2 * #H' ≤ K := by
    have h8 : m * (c₂ / 2 * #H') ≤ m * K := by linarith
    exact le_of_mul_le_mul_left h8 hm0
  rw [← hm, ← hn] at hS
  calc c₁ * c₂ ^ 13 / 256 * m = c₂ / 2 * (c₂ ^ 8 / 32 * (c₂ ^ 4 / 4 * (c₁ * m))) := by ring
    _ ≤ c₂ / 2 * (c₂ ^ 8 / 32 * (c₂ ^ 4 / 4 * n)) := by gcongr
    _ ≤ c₂ / 2 * (c₂ ^ 8 / 32 * #H) := by gcongr
    _ ≤ c₂ / 2 * #H' := by gcongr
    _ ≤ K := h7

open scoped Classical in
/-- **Rich rotations give a heavy circle.** Let `P` be a finite set of points such that
every vector `v ≠ 0` equals `q - p` for at most two pairs `(p, q)` of points of `P`. If at
least `c₁ #P` direct isometries `z ↦ a * z + b` each map at least `c₂ #P` points of `P`
into `P`, then some circle contains at least `c₃ #P` points of `P`. -/
theorem rich_rotations_circle {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ (P : Finset ℂ) (S : Finset (ℂ × ℂ)),
      (∀ v : ℂ, v ≠ 0 → #((P ×ˢ P).filter fun q => q.2 - q.1 = v) ≤ 2) →
      (∀ g ∈ S, ‖g.1‖ = 1) → c₁ * #P ≤ #S →
      (∀ g ∈ S, c₂ * #P ≤ #(P.filter fun z => ∃ w ∈ P, g.1 * w + g.2 = z)) →
      ∃ (z : ℂ) (ρ : ℝ), c₃ * #P ≤ #(P.filter fun p => dist p z = ρ) := by
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ,
    m₀ = 2 / (c₁ * c₂ ^ 4) + 12 / c₂ ^ 4 + 64 / c₂ ^ 8 + 2 / c₂ := ⟨_, rfl⟩
  have ht1 : 0 < 2 / (c₁ * c₂ ^ 4) := by positivity
  have ht2 : 0 < 12 / c₂ ^ 4 := by positivity
  have ht3 : 0 < 64 / c₂ ^ 8 := by positivity
  have ht4 : 0 < 2 / c₂ := by positivity
  have hm₀pos : 0 < m₀ := by rw [hm₀]; positivity
  have hc₃ : 0 < c₁ * c₂ ^ 13 / 256 := by positivity
  refine ⟨min (c₁ * c₂ ^ 13 / 256) (1 / m₀), lt_min hc₃ (by positivity), ?_⟩
  intro P S hT hnorm hS hrich
  rcases P.eq_empty_or_nonempty with rfl | hP
  · exact ⟨0, 0, by simp⟩
  by_cases hsmall : (#P : ℝ) < m₀
  · obtain ⟨p, hp⟩ := hP
    refine ⟨p, 0, ?_⟩
    have h1 : (1 : ℝ) ≤ #(P.filter fun q => dist q p = 0) := by
      have h : 0 < #(P.filter fun q => dist q p = 0) :=
        Finset.card_pos.2 ⟨p, mem_filter.2 ⟨hp, dist_self p⟩⟩
      exact_mod_cast h
    have h2 : min (c₁ * c₂ ^ 13 / 256) (1 / m₀) * #P ≤ 1 := by
      calc min (c₁ * c₂ ^ 13 / 256) (1 / m₀) * #P ≤ 1 / m₀ * #P :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
        _ ≤ 1 / m₀ * m₀ := mul_le_mul_of_nonneg_left hsmall.le (by positivity)
        _ = 1 := one_div_mul_cancel hm₀pos.ne'
    linarith
  · push Not at hsmall
    have hrich' : ∀ g ∈ S, c₂ * #P ≤ #(Dom P g) := by
      intro g hg
      have h := card_filter_le_card_Dom P g
      have h' : (#(P.filter fun z => ∃ w ∈ P, g.1 * w + g.2 = z) : ℝ) ≤ #(Dom P g) := by
        exact_mod_cast h
      exact (hrich g hg).trans h'
    have hc4 : 0 < c₂ ^ 4 := by positivity
    have hc8 : 0 < c₂ ^ 8 := by positivity
    have e1 : 2 / (c₁ * c₂ ^ 4) ≤ #P := by rw [hm₀] at hsmall; linarith
    have e2 : 12 / c₂ ^ 4 ≤ #P := by rw [hm₀] at hsmall; linarith
    have e3 : 64 / c₂ ^ 8 ≤ #P := by rw [hm₀] at hsmall; linarith
    have e4 : 2 / c₂ ≤ #P := by rw [hm₀] at hsmall; linarith
    have f1 : 2 ≤ c₂ ^ 4 * #S := by
      have h := (div_le_iff₀ (by positivity)).1 e1
      have h' := mul_le_mul_of_nonneg_left hS hc4.le
      linarith
    have f2 : 12 ≤ c₂ ^ 4 * #P := by
      have h := (div_le_iff₀ hc4).1 e2
      linarith
    have f3 : 64 ≤ c₂ ^ 8 * #P := by
      have h := (div_le_iff₀ hc8).1 e3
      linarith
    have f4 : 2 ≤ c₂ * #P := by
      have h := (div_le_iff₀ hc₂).1 e4
      linarith
    obtain ⟨z, ρ, h⟩ := large_case hc₂ P S hT hnorm hS hrich' hP f1 f2 f3 f4
    refine ⟨z, ρ, le_trans ?_ h⟩
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)

end RareDistances.RichRot
