/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
/-!
# Disjoint polygonal arches with a retained vertical limit

A pair of straight segments joins symmetric points to an apex above their
center. The apex height is one plus the horizontal radius, so arches of
vanishing width retain a nondegenerate vertical limit. At a fixed center,
two arms meet only at a common starting point or the shared apex of a
reflected pair. All coordinate statements are quantitative identities.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.MillerPlane

/-- A straight half-arch, with nonvanishing vertical size as its width tends to zero. -/
def arch (a x u : ℝ) : ℝ × ℝ :=
  (a + (x - a) * (1 - u), (1 + |x - a|) * u)

/-- The arch varies continuously with its center, endpoint and time. -/
theorem continuous_arch : Continuous (fun p : ℝ × ℝ × ℝ ↦ arch p.1 p.2.1 p.2.2) := by
  unfold arch
  fun_prop

/-- The arch starts at its specified horizontal endpoint. -/
theorem arch_zero (a x : ℝ) : arch a x 0 = (x, 0) := by
  ext <;> simp [arch]

/-- The two arms of a reflected pair have the same apex. -/
theorem arch_one (a x : ℝ) : arch a x 1 = (a, 1 + |x - a|) := by
  simp [arch]

/-- The horizontal displacement never exceeds its initial radius. -/
theorem arch_horizontal (a x : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |(arch a x u).1 - a| = |x - a| * (1 - u) := by
  rw [show (arch a x u).1 - a = (x - a) * (1 - u) by simp [arch]]
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - u from sub_nonneg.mpr hu.2)]

/-- The point lies on the horizontal segment between its endpoint and center. -/
theorem arch_fst_mem_interval {a x u l r : ℝ} (ha : a ∈ Icc l r) (hx : x ∈ Icc l r)
    (hu : u ∈ Icc (0 : ℝ) 1) : (arch a x u).1 ∈ Icc l r := by
  change l ≤ a + (x - a) * (1 - u) ∧ a + (x - a) * (1 - u) ≤ r
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hu.2),
      mul_nonneg (sub_nonneg.mpr ha.1) hu.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hu.2),
      mul_nonneg (sub_nonneg.mpr ha.2) hu.1]

/-- Horizontal distance and vertical height determine the radius and time. -/
theorem radius_time_unique {r s u v : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hd : r * (1 - u) = s * (1 - v)) (hh : (1 + r) * u = (1 + s) * v) :
    r = s ∧ u = v := by
  have hsum : r + u = s + v := by nlinarith
  have hprod : (r - s) * (1 + s - u) = 0 := by
    have hm := congrArg (fun z : ℝ ↦ z * (1 + s)) hsum
    nlinarith
  have hrs : r = s := by
    rcases mul_eq_zero.mp hprod with he | he
    · exact sub_eq_zero.mp he
    · have hs0 : s = 0 := by linarith [hu.2]
      have hu1 : u = 1 := by linarith
      have hr0 : r = 0 := by linarith [hv.2]
      exact hr0.trans hs0.symm
  exact ⟨hrs, by linarith⟩

/-- At a fixed center, equality determines time and radius exactly. -/
theorem arch_eq_radius_time {a x y u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (he : arch a x u = arch a y v) :
    |x - a| = |y - a| ∧ u = v := by
  apply radius_time_unique (abs_nonneg _) (abs_nonneg _) hu hv
  · have hh := congrArg (fun p : ℝ × ℝ ↦ |p.1 - a|) he
    rwa [arch_horizontal a x hu, arch_horizontal a y hv] at hh
  · exact congrArg Prod.snd he

/-- Arms with the same center meet only by exact agreement or at a reflected common apex. -/
theorem arch_eq_iff {a x y u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : arch a x u = arch a y v ↔
    u = v ∧ (x = y ∨ (u = 1 ∧ x + y = 2 * a)) := by
  constructor
  · intro he
    obtain ⟨hr, huv⟩ := arch_eq_radius_time hu hv he
    refine ⟨huv, ?_⟩
    by_cases hxy : x = y
    · exact Or.inl hxy
    right
    have hf := congrArg Prod.fst he
    change a + (x - a) * (1 - u) = a + (y - a) * (1 - v) at hf
    have hp : (x - y) * (1 - u) = 0 := by rw [← huv] at hf; nlinarith
    have hu1 : u = 1 := by
      have := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hxy)
      linarith
    refine ⟨hu1, ?_⟩
    rcases abs_eq_abs.mp hr with he | he
    · exact False.elim (hxy (by linarith))
    · linarith
  · rintro ⟨rfl, hxy | ⟨rfl, hxy⟩⟩
    · rw [hxy]
    · rw [arch_one, arch_one]
      have he : x - a = -(y - a) := by linarith
      rw [he, abs_neg]

/-- Zero radius retains a full vertical segment. -/
theorem arch_center (a u : ℝ) : arch a a u = (a, u) := by
  simp [arch]

end TopologyByExample.MillerPlane
