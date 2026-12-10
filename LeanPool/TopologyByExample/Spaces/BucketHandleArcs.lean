/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.BucketHandle
public import LeanPool.TopologyByExample.Theorems.ContinuumArcs

/-!
# Proper subcontinua of the bucket-handle

In the bucket-handle every proper subcontinuum has an injective coordinate
projection: otherwise the tent's turning point occurs
cofinally, forcing every coordinate image to be the full interval.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set

namespace TopologyByExample

namespace BucketHandle

/-- The turning point maps to the top endpoint. -/
@[simp] theorem tent_midpoint : tent midpoint = 1 := by
  apply Subtype.ext
  norm_num [tent, midpoint]

/-- The top endpoint maps to the bottom endpoint. -/
@[simp] theorem tent_one : tent 1 = 0 := by
  apply Subtype.ext
  norm_num [tent]

/-- The bottom endpoint is fixed. -/
@[simp] theorem tent_zero : tent 0 = 0 := by
  apply Subtype.ext
  norm_num [tent]

/-- A zero coordinate forces all earlier coordinates to be zero. -/
theorem coordinate_zero_of_le {x : Space} {n m : ℕ} (hnm : n ≤ m)
    (hm : x.val m = 0) : x.val n = 0 := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst n
    exact hm
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with h | h
    · subst n
      exact hm
    · apply ih (by omega)
      have hc := x.property m
      change tent (x.val (m + 1)) = x.val m at hc
      simpa [hm] using hc.symm

/-- Cofinal appearances of the turning point force every coordinate image to be full. -/
theorem eq_univ_of_cofinally_midpoint {K : Set Space} (hK : IsCompact K)
    (hconn : IsPreconnected K)
    (hm : ∀ n, ∃ m, n ≤ m ∧ midpoint ∈
      SequentialInverseLimit.projection
        (X := fun _ ↦ unitInterval) (fun _ ↦ tent) m '' K) : K = univ := by
  apply SequentialInverseLimit.eq_univ_of_cofinally_full_projections
    (X := fun _ ↦ unitInterval) (fun _ ↦ tent) hK
  intro n
  obtain ⟨m, hnm, x, hx, hxm⟩ := hm (n + 1)
  obtain ⟨k, hmk, y, hy, hyk⟩ := hm (m + 1)
  change x.val m = midpoint at hxm
  change y.val k = midpoint at hyk
  have hmpos : 0 < m := by omega
  have hkpos : 1 < k := by omega
  have hxone : x.val (m - 1) = 1 := by
    have hc := x.property (m - 1)
    change tent (x.val (m - 1 + 1)) = x.val (m - 1) at hc
    rw [Nat.sub_add_cancel (by omega), hxm, tent_midpoint] at hc
    exact hc.symm
  have hyzero : y.val (k - 2) = 0 := by
    have hc₁ := y.property (k - 1)
    have hc₂ := y.property (k - 2)
    change tent (y.val (k - 1 + 1)) = y.val (k - 1) at hc₁
    change tent (y.val (k - 2 + 1)) = y.val (k - 2) at hc₂
    rw [Nat.sub_add_cancel (by omega), hyk, tent_midpoint] at hc₁
    rw [show k - 2 + 1 = k - 1 by omega, ← hc₁, tent_one] at hc₂
    exact hc₂.symm
  refine ⟨m - 1, by omega, ?_⟩
  have hc := hconn.image
    (SequentialInverseLimit.projection (X := fun _ ↦ unitInterval) (fun _ ↦ tent) (m - 1))
    (SequentialInverseLimit.projection
      (X := fun _ ↦ unitInterval) (fun _ ↦ tent) (m - 1)).continuous.continuousOn
  apply eq_univ_of_forall
  intro t
  exact hc.Icc_subset ⟨y, hy, coordinate_zero_of_le (by omega) hyzero⟩
    ⟨x, hx, hxone⟩ ⟨bot_le, le_top⟩

/-- A connected subset avoiding the turning point lies on one linear branch. -/
theorem injOn_tent_of_midpoint_not_mem {A : Set unitInterval}
    (hA : IsPreconnected A) (hm : midpoint ∉ A) : InjOn tent A := by
  have hside : A ⊆ Iio midpoint ∨ A ⊆ Ioi midpoint := by
    by_cases h : ∃ x ∈ A, x < midpoint
    · obtain ⟨x, hx, hxm⟩ := h
      left
      intro y hy
      by_contra hmy
      exact hm (hA.Icc_subset hx hy ⟨hxm.le, not_lt.mp hmy⟩)
    · right
      intro y hy
      change midpoint < y
      exact lt_of_le_of_ne (le_of_not_gt fun hlt ↦ h ⟨y, hy, hlt⟩)
        (fun he ↦ hm (he ▸ hy))
  intro x hx y hy he
  apply Subtype.ext
  have he' := congrArg (fun t : unitInterval ↦ (t : ℝ)) he
  rcases hside with hleft | hright
  · rw [tent_of_le_half x (hleft hx).le, tent_of_le_half y (hleft hy).le] at he'
    linarith
  · rw [tent_of_half_le x (hright hx).le, tent_of_half_le y (hright hy).le] at he'
    linarith

/-- Every proper subcontinuum has an injective finite coordinate projection. -/
theorem exists_injOn_projection {K : Set Space} (hK : IsCompact K)
    (hconn : IsPreconnected K) (hne : K ≠ univ) :
    ∃ n, InjOn
      (SequentialInverseLimit.projection (X := fun _ ↦ unitInterval) (fun _ ↦ tent) n) K := by
  have hnot : ¬∀ n, ∃ m, n ≤ m ∧ midpoint ∈
      SequentialInverseLimit.projection (X := fun _ ↦ unitInterval) (fun _ ↦ tent) m '' K :=
    fun h ↦ hne (eq_univ_of_cofinally_midpoint hK hconn h)
  push Not at hnot
  obtain ⟨n, hn⟩ := hnot
  refine ⟨n, SequentialInverseLimit.injOn_projection_of_injOn_bonding
    (X := fun _ ↦ unitInterval) (fun _ ↦ tent) n ?_⟩
  intro m hnm
  exact injOn_tent_of_midpoint_not_mem
    (hconn.image _ (SequentialInverseLimit.projection
      (X := fun _ ↦ unitInterval) (fun _ ↦ tent) (m + 1)).continuous.continuousOn)
    (hn (m + 1) (by omega))

/-- Every proper nondegenerate subcontinuum of the bucket-handle is an arc. -/
theorem proper_subcontinuum_is_arc {K : Set Space} (hK : IsCompact K)
    (hconn : IsConnected K) (hne : K ≠ univ) (hnt : K.Nontrivial) :
    Nonempty (K ≃ₜ unitInterval) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hconn
  let : Nontrivial K := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩⟩
  obtain ⟨n, hn⟩ := exists_injOn_projection hK hconn.2 hne
  apply exists_homeomorph_unitInterval_of_injective_real
    (f := fun x : K ↦ (x.val.val n : ℝ))
  · exact continuous_subtype_val.comp
      ((SequentialInverseLimit.projection
        (X := fun _ ↦ unitInterval) (fun _ ↦ tent) n).continuous.comp
        continuous_subtype_val)
  · intro x y he
    apply Subtype.ext
    apply hn x.property y.property
    exact Subtype.ext he

end BucketHandle
end TopologyByExample
