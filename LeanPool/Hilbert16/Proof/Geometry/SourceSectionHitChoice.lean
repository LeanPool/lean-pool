/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.CrossRouteHitUniqueness
public import LeanPool.Hilbert16.Proof.Geometry.SignedSectionRestriction
public import Mathlib.Analysis.Normed.Module.Normalize

/-! Independence of the source section hits from local auxiliary choices.
Source: §2.3, lines 239–250; PROOF_ROUTE Section 2, items 3–4. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostSectionGaps
open HostSourceFamily SeparatrixGap

/-- Source-compatible hits with continuous coordinates have the same local germ.
Source: §2.3. Shorten to the minimum of the two radii and use continuity at zero to
put all four hits in this patch. Positive tangent multiples and unit norms identify
the rays. Cross-route half-orbit comparison and first-hit avoidance identify the
coordinates, hence the physical hits and gaps. No route or time-window equality is used. -/
theorem sourceSectionHitChoice {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D D' : Data d T) (hglobal : ∀ e, (D.localData e).domain = univ)
    (hparam : ∀ e, (D.localData e).crossSection.parametrization =
      (D'.localData e).crossSection.parametrization)
    (hcont : ∀ e, ContinuousOn (D.localData e).unstableCoordinate D.parameters ∧
      ContinuousOn (D.localData e).stableCoordinate D.parameters)
    (hcont' : ∀ e, ContinuousOn (D'.localData e).unstableCoordinate D'.parameters ∧
      ContinuousOn (D'.localData e).stableCoordinate D'.parameters) :
    ∃ W : Set (Parameters s),
      IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ D.parameters ∩ D'.parameters ∧
      (∀ e,
        EqOn (D.localData e).unstableCoordinate (D'.localData e).unstableCoordinate W ∧
        EqOn (D.localData e).stableCoordinate (D'.localData e).stableCoordinate W ∧
        EqOn (D.localData e).unstableIntersection (D'.localData e).unstableIntersection W ∧
        EqOn (D.localData e).stableIntersection (D'.localData e).stableIntersection W) ∧
      EqOn (gap D) (gap D') W := by
  let e₀ : Edge s := ⟨0, by unfold ChebyshevGeometry.size; omega⟩
  have hopen := (D.localData e₀).parameters_open
  have hopen' := (D'.localData e₀).parameters_open
  have hzero := (D.localData e₀).zero_mem
  have hzero' := (D'.localData e₀).zero_mem
  let radius (e : Edge s) :=
    min (D.localData e).crossSection.radius (D'.localData e).crossSection.radius
  have hpos e : 0 < radius e :=
    lt_min (D.localData e).crossSection.radius_pos (D'.localData e).crossSection.radius_pos
  let K e := (D.localData e).crossSection.shorten (radius e) (hpos e) (min_le_left _ _)
  have hK e : (K e).image ⊆ (D.localData e).crossSection.image := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hx, rfl⟩
  have hK' e : (K e).image ⊆ (D'.localData e).crossSection.image := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hx,
      congrFun (hparam e).symm x⟩
  have hsmall e : ∀ᶠ p in 𝓝 (0 : Parameters s),
      (D.localData e).unstableCoordinate p ∈ Ioo (-(radius e)) (radius e) ∧
      (D.localData e).stableCoordinate p ∈ Ioo (-(radius e)) (radius e) ∧
      (D'.localData e).unstableCoordinate p ∈ Ioo (-(radius e)) (radius e) ∧
      (D'.localData e).stableCoordinate p ∈ Ioo (-(radius e)) (radius e) := by
    have hi : Ioo (-(radius e)) (radius e) ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos (hpos e), hpos e⟩
    have hu := ((hcont e).1.continuousAt (hopen.mem_nhds hzero))
    have hs := ((hcont e).2.continuousAt (hopen.mem_nhds hzero))
    have hu' := ((hcont' e).1.continuousAt (hopen'.mem_nhds hzero'))
    have hs' := ((hcont' e).2.continuousAt (hopen'.mem_nhds hzero'))
    simp only [ContinuousAt, (D.localData e).unstable_zero] at hu
    simp only [ContinuousAt, (D.localData e).stable_zero] at hs
    simp only [ContinuousAt, (D'.localData e).unstable_zero] at hu'
    simp only [ContinuousAt, (D'.localData e).stable_zero] at hs'
    exact Filter.Eventually.and (hu hi)
      (Filter.Eventually.and (hs hi) (Filter.Eventually.and (hu' hi) (hs' hi)))
  have hgood : ∀ᶠ p in 𝓝 (0 : Parameters s),
      p ∈ D.parameters ∩ D'.parameters ∧ ∀ e,
      (D.localData e).unstableCoordinate p ∈ Ioo (-(radius e)) (radius e) ∧
      (D.localData e).stableCoordinate p ∈ Ioo (-(radius e)) (radius e) ∧
      (D'.localData e).unstableCoordinate p ∈ Ioo (-(radius e)) (radius e) ∧
      (D'.localData e).stableCoordinate p ∈ Ioo (-(radius e)) (radius e) :=
    Filter.Eventually.and (Filter.inter_mem (hopen.mem_nhds hzero) (hopen'.mem_nhds hzero'))
      (Filter.eventually_all.mpr hsmall)
  obtain ⟨W, hWgood, hWopen, hWzero⟩ := mem_nhds_iff.mp hgood
  have ray_eq (a b v : Hilbert16Target.Plane) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
      (hav : ∃ c : ℝ, 0 < c ∧ a = c • v) (hbv : ∃ c : ℝ, 0 < c ∧ b = c • v) :
      a = b := by
    obtain ⟨c, hc, rfl⟩ := hav
    obtain ⟨k, hk, rfl⟩ := hbv
    calc
      c • v = NormedSpace.normalize (c • v) :=
        (NormedSpace.normalize_eq_self_of_norm_eq_one ha).symm
      _ = NormedSpace.normalize v := NormedSpace.normalize_smul_of_pos hc v
      _ = NormedSpace.normalize (k • v) := (NormedSpace.normalize_smul_of_pos hk v).symm
      _ = k • v := NormedSpace.normalize_eq_self_of_norm_eq_one hb
  have heq e p (hp : p ∈ W) :
      (D.localData e).unstableCoordinate p = (D'.localData e).unstableCoordinate p ∧
      (D.localData e).stableCoordinate p = (D'.localData e).stableCoordinate p := by
    obtain ⟨⟨hpD, hpD'⟩, hsmall⟩ := hWgood hp
    obtain ⟨hu, hs, hu', hs'⟩ := hsmall e
    constructor
    · apply isUnstableHit_eq_of_commonSection (D.localData e).domain_open (hglobal e)
        (D.localData e).field_smooth (D.localData e).outgoing (D'.localData e).outgoing
        p hpD ((D.localData e).outgoing_rate_pos p hpD)
        ((D'.outgoing_endpoint e p hpD').trans (D.outgoing_endpoint e p hpD).symm)
        (ray_eq _ _ _ ((D'.localData e).outgoing.ray_unit p hpD')
          ((D.localData e).outgoing.ray_unit p hpD)
          (D'.outgoing_direction e p hpD') (D.outgoing_direction e p hpD))
        (K e) (hK e) (hK' e) rfl (hparam e) hu hu'
      · exact (D.localData e).unstable_hit p hpD
      · exact (D'.localData e).unstable_hit p hpD'
    · apply isStableHit_eq_of_commonSection (D.localData e).domain_open (hglobal e)
        (D.localData e).field_smooth (D.localData e).incoming (D'.localData e).incoming
        p hpD ((D.localData e).incoming_rate_neg p hpD)
        ((D'.incoming_endpoint e p hpD').trans (D.incoming_endpoint e p hpD).symm)
        (ray_eq _ _ _ ((D'.localData e).incoming.ray_unit p hpD')
          ((D.localData e).incoming.ray_unit p hpD)
          (D'.incoming_direction e p hpD') (D.incoming_direction e p hpD))
        (K e) (hK e) (hK' e) rfl (hparam e) hs hs'
      · exact (D.localData e).stable_hit p hpD
      · exact (D'.localData e).stable_hit p hpD'
  refine ⟨W, hWopen, hWzero, fun p hp ↦ (hWgood hp).1, ?_, ?_⟩
  · intro e
    refine ⟨fun p hp ↦ (heq e p hp).1, fun p hp ↦ (heq e p hp).2, ?_, ?_⟩
    · intro p hp
      simp only [LocalData.unstableIntersection, hparam e, (heq e p hp).1]
    · intro p hp
      simp only [LocalData.stableIntersection, hparam e, (heq e p hp).2]
  · intro p hp
    funext e
    exact congrArg₂ (fun a b : ℝ ↦ a - b) (heq e p hp).1 (heq e p hp).2

end Hilbert16.HostSectionGaps
