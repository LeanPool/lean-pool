/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerEndpointCodes

/-!
# Cantor reflections are exactly the endpoint identifications

Changing the first binary branch bit reflects the horizontal Cantor coordinate.
At each lower-arch level, the affine rescaling converts that reflection to
reflection about the level's actual center. These identities match the plane
apices with the precise equivalence relation of the tent inverse limit.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.MillerCantor

/-- A sequence is its first bit followed by its tail. -/
theorem prepend_head_tail (s : ℕ → Bool) : prepend (s 0) (fun n ↦ s (n + 1)) = s := by
  funext n
  cases n <;> rfl

/-- Flip only the first branch bit. -/
def flipFirst (s : ℕ → Bool) : ℕ → Bool := prepend (!(s 0)) (fun n ↦ s (n + 1))

/-- Flipping the first branch bit reflects the Cantor coordinate. -/
theorem coordinate_flipFirst (s : ℕ → Bool) : coordinate (flipFirst s) = 1 - coordinate s := by
  have hc := congrArg coordinate (prepend_head_tail s)
  cases hb : s 0
  · rw [hb, coordinate_prepend_false] at hc
    change coordinate (prepend (!(s 0)) (fun n ↦ s (n + 1))) = _
    rw [hb, Bool.not_false, coordinate_prepend_true]
    linarith
  · rw [hb, coordinate_prepend_true] at hc
    change coordinate (prepend (!(s 0)) (fun n ↦ s (n + 1))) = _
    rw [hb, Bool.not_true, coordinate_prepend_false]
    linarith

/-- Equal tails give equal or reflected Cantor coordinates. -/
theorem coordinate_eq_or_reflected_of_tail_eq {s r : ℕ → Bool}
    (h : ∀ n, s (n + 1) = r (n + 1)) :
    coordinate s = coordinate r ∨ coordinate s + coordinate r = 1 := by
  have ht : (fun n ↦ s (n + 1)) = (fun n ↦ r (n + 1)) := funext h
  have hs := congrArg coordinate (prepend_head_tail s)
  have hr := congrArg coordinate (prepend_head_tail r)
  cases hb : s 0 <;> cases hc : r 0
  · rw [hb, coordinate_prepend_false, ht] at hs
    rw [hc, coordinate_prepend_false] at hr
    exact Or.inl (hs.symm.trans hr)
  · rw [hb, coordinate_prepend_false, ht] at hs
    rw [hc, coordinate_prepend_true] at hr
    exact Or.inr (by linarith)
  · rw [hb, coordinate_prepend_true, ht] at hs
    rw [hc, coordinate_prepend_false] at hr
    exact Or.inr (by linarith)
  · rw [hb, coordinate_prepend_true, ht] at hs
    rw [hc, coordinate_prepend_true] at hr
    exact Or.inl (hs.symm.trans hr)

/-- Equal or reflected Cantor coordinates have identical binary tails. -/
theorem tail_eq_of_coordinate_eq_or_reflected {s r : ℕ → Bool}
    (h : coordinate s = coordinate r ∨ coordinate s + coordinate r = 1) :
    ∀ n, s (n + 1) = r (n + 1) := by
  rcases h with he | he
  · exact fun n ↦ congrFun (injective_coordinate he) (n + 1)
  · have hc : coordinate r = coordinate (flipFirst s) := by
      rw [coordinate_flipFirst]
      linarith
    have hr := injective_coordinate hc
    intro n
    rw [hr]
    rfl

/-- At the upper endpoint, coding identifies precisely the equal or reflected coordinates. -/
theorem binaryCoding_one_eq_iff_reflected (s r : ℕ → Bool) :
    BucketHandle.binaryCoding (s, 1) = BucketHandle.binaryCoding (r, 1) ↔
      coordinate s = coordinate r ∨ coordinate s + coordinate r = 1 := by
  rw [BucketHandle.binaryCoding_one_eq_iff]
  exact ⟨coordinate_eq_or_reflected_of_tail_eq, tail_eq_of_coordinate_eq_or_reflected⟩

/-- The coordinate at a first-true level is an affine reflection of the remaining tail. -/
theorem coordinate_firstTrue {s : ℕ → Bool} {n : ℕ} (hn : FirstTrue s n) :
    coordinate s = (1 / 3 : ℝ) ^ n * (1 - coordinate (fun k ↦ s (n + 1 + k)) / 3) := by
  have he := congrArg coordinate hn.decomposition
  rwa [coordinate_zeroPrefix, coordinate_prepend_true] at he

/-- At a lower-arch level the endpoint identification is reflection about its center. -/
theorem binaryCoding_zero_eq_iff_reflected {s r : ℕ → Bool} {n : ℕ}
    (hs : FirstTrue s n) (hr : FirstTrue r n) :
    BucketHandle.binaryCoding (s, 0) = BucketHandle.binaryCoding (r, 0) ↔
      coordinate s = coordinate r ∨ coordinate s + coordinate r = 2 * center s := by
  rw [BucketHandle.binaryCoding_zero_eq_iff_tail hs hr, binaryCoding_one_eq_iff_reflected]
  have hsc := coordinate_firstTrue hs
  have hrc := coordinate_firstTrue hr
  have hcenter := center_of_firstTrue hs
  change center s = (5 / 6) * (1 / 3 : ℝ) ^ n at hcenter
  have hp : (1 / 3 : ℝ) ^ n ≠ 0 := by positivity
  constructor
  · rintro (he | he)
    · left
      rw [hsc, hrc, he]
    · right
      rw [hsc, hrc, hcenter]
      nlinarith [congrArg (fun z : ℝ ↦ (1 / 3 : ℝ) ^ n * z) he]
  · rintro (he | he)
    · left
      rw [hsc, hrc] at he
      have h := mul_left_cancel₀ hp he
      linarith
    · right
      have hmul : (1 / 3 : ℝ) ^ n *
          (coordinate (fun k ↦ s (n + 1 + k)) + coordinate (fun k ↦ r (n + 1 + k))) =
          (1 / 3 : ℝ) ^ n * 1 := by
        rw [hsc, hrc, hcenter] at he
        nlinarith
      exact mul_left_cancel₀ hp hmul

end TopologyByExample.MillerCantor
