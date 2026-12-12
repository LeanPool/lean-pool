/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.DyadicSolenoid
public import LeanPool.TopologyByExample.Theorems.ContinuumArcs

/-!
# Proper subcontinua of the dyadic solenoid

A connected subset of the circle whose square image is proper lies in one
open semicircle, where squaring is injective. Every proper subcontinuum of
the solenoid therefore has an injective projection onto a proper circle
subset. A rotated argument coordinate makes every nondegenerate such
subcontinuum an arc.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set
open TopologyByExample.SequentialInverseLimit

namespace TopologyByExample.DyadicSolenoid

/-- Equal squares on the circle differ by at most a sign. -/
theorem eq_or_eq_neg_of_square_eq {z w : Circle} (h : square z = square w) :
    z = w ∨ z = -w := by
  have he : (z : ℂ) ^ 2 = (w : ℂ) ^ 2 := congrArg (fun a : Circle ↦ (a : ℂ)) h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact Or.inl (Subtype.ext he)
  · exact Or.inr (Subtype.ext he)

/-- A connected circle subset with proper square image lies on one injective branch. -/
theorem injOn_square_of_image_ne_univ {A : Set Circle} (hA : IsPreconnected A)
    (hne : square '' A ≠ univ) : InjOn square A := by
  obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem _).mp hne
  obtain ⟨u, hu⟩ := surjective_square a
  have hn (z : Circle) (hz : z ∈ A) : sideCoordinate u z ≠ 0 := by
    apply sideCoordinate_ne_zero
    intro he
    exact ha ⟨z, hz, he.trans hu⟩
  have hs : A ⊆ {z | 0 < sideCoordinate u z} ∨ A ⊆ {z | sideCoordinate u z < 0} :=
    hA.mapsTo_Ioi_or_Iio (continuous_sideCoordinate u).continuousOn hn
  intro z hz w hw he
  rcases eq_or_eq_neg_of_square_eq he with he | he
  · exact he
  · exfalso
    rcases hs with hs | hs
    · have hz' := hs hz
      have hw' := hs hw
      change 0 < sideCoordinate u z at hz'
      change 0 < sideCoordinate u w at hw'
      rw [he, sideCoordinate_neg] at hz'
      linarith
    · have hz' := hs hz
      have hw' := hs hw
      change sideCoordinate u z < 0 at hz'
      change sideCoordinate u w < 0 at hw'
      rw [he, sideCoordinate_neg] at hz'
      linarith

/-- A proper compact subset has a proper coordinate image. -/
theorem exists_projection_ne_univ {K : Set Space} (hK : IsCompact K) (hne : K ≠ univ) :
    ∃ n, projection (X := fun _ ↦ Circle) (fun _ ↦ square) n '' K ≠ univ := by
  by_contra h
  push Not at h
  exact hne (eq_univ_of_cofinally_full_projections (X := fun _ ↦ Circle)
    (fun _ ↦ square) hK (fun n ↦ ⟨n, le_rfl, h n⟩))

/-- Once a coordinate image is proper, all later coordinate images are proper. -/
theorem projection_ne_univ_of_le {K : Set Space} {n m : ℕ} (hnm : n ≤ m)
    (hn : projection (X := fun _ ↦ Circle) (fun _ ↦ square) n '' K ≠ univ) :
    projection (X := fun _ ↦ Circle) (fun _ ↦ square) m '' K ≠ univ := by
  intro hm
  apply hn
  apply eq_univ_of_forall
  intro z
  obtain ⟨x, hx⟩ := surjective_projection n z
  obtain ⟨y, hy, he⟩ := (show projection (X := fun _ ↦ Circle) (fun _ ↦ square) m x ∈
      projection (X := fun _ ↦ Circle) (fun _ ↦ square) m '' K by rw [hm]; trivial)
  exact ⟨y, hy, (projection_eq_of_le (X := fun _ ↦ Circle) (fun _ ↦ square) hnm he).trans hx⟩

/-- Every proper subcontinuum has a proper, injective coordinate projection. -/
theorem exists_injOn_projection {K : Set Space} (hK : IsCompact K)
    (hconn : IsPreconnected K) (hne : K ≠ univ) :
    ∃ n, InjOn (projection (X := fun _ ↦ Circle) (fun _ ↦ square) n) K ∧
      projection (X := fun _ ↦ Circle) (fun _ ↦ square) n '' K ≠ univ := by
  obtain ⟨n, hn⟩ := exists_projection_ne_univ hK hne
  refine ⟨n, injOn_projection_of_injOn_bonding (X := fun _ ↦ Circle)
    (fun _ ↦ square) n ?_, hn⟩
  intro m hnm
  apply injOn_square_of_image_ne_univ
    (hconn.image _ (projection
      (X := fun _ ↦ Circle) (fun _ ↦ square) (m + 1)).continuous.continuousOn)
  intro hfull
  exact projection_ne_univ_of_le hnm hn
    ((bonding_image_projection (X := fun _ ↦ Circle) (fun _ ↦ square) K m).symm.trans hfull)

/-- On the circle the principal argument is continuous away from minus one. -/
theorem mem_slitPlane_of_ne_neg_one {z : Circle} (hz : z ≠ -1) :
    (z : ℂ) ∈ Complex.slitPlane := by
  by_cases hi : (z : ℂ).im = 0
  · rcases eq_one_or_neg_one_of_im_zero hi with h | h
    · rw [h]
      exact Complex.one_mem_slitPlane
    · exact (hz h).elim
  · exact Complex.mem_slitPlane_iff.mpr (Or.inr hi)

/-- Every proper nondegenerate subcontinuum of the dyadic solenoid is an arc. -/
theorem proper_subcontinuum_is_arc {K : Set Space} (hK : IsCompact K)
    (hconn : IsConnected K) (hne : K ≠ univ) (hnt : K.Nontrivial) :
    Nonempty (K ≃ₜ unitInterval) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hconn
  let : Nontrivial K := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩⟩
  obtain ⟨n, hinj, hproper⟩ := exists_injOn_projection hK hconn.2 hne
  obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem _).mp hproper
  let q : K → Circle := fun x ↦ x.val.val n / (-a)
  have hq : Continuous q :=
    ((projection (X := fun _ ↦ Circle) (fun _ ↦ square) n).continuous.comp
      continuous_subtype_val).div_const (-a)
  have hqne (x : K) : q x ≠ -1 := by
    intro he
    have hx : x.val.val n = a := by
      have he' := (div_eq_iff_eq_mul).mp he
      simpa using he'
    exact ha ⟨x.val, x.property, hx⟩
  apply exists_homeomorph_unitInterval_of_injective_real
    (f := fun x : K ↦ Complex.arg (q x))
  · rw [continuous_iff_continuousAt]
    intro x
    exact ((Complex.continuousAt_arg (mem_slitPlane_of_ne_neg_one (hqne x))).comp
      continuous_subtype_val.continuousAt).comp hq.continuousAt
  · intro x y he
    apply Subtype.ext
    apply hinj x.property y.property
    exact div_left_injective (Circle.injective_arg he)

end TopologyByExample.DyadicSolenoid
