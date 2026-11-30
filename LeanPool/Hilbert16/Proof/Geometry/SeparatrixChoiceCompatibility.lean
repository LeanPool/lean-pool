/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.MelnikovSeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionFieldSmooth
public import LeanPool.Hilbert16.Proof.Geometry.UniqueHitCoordinate
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixHitUniqueness

/-!
# Independence of the local choices for actual separatrix hits

Source: §2.3, lines 232–249, and PROOF_ROUTE Section 2 items 3–4.
Only actual hits are compared. The neighborhoods, corridors and travel windows may
differ; both endpoints must lie in both shortened sections. Continuity supplies this
condition near the reference parameter. No existence of perturbed hits is assumed
except in the explicitly conditional germ theorem.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.Melnikov.ConnectionData
open Hilbert16Target (Plane)
variable {I : Type*} [Fintype I]

namespace GapChoices
variable {D : ConnectionData I} {T : ℝ}

/-- The reference certificates fix both total selectors at zero.
Source: §2.3 and the explicit fallback convention. -/
theorem coordinates_zero (C : GapChoices D T) :
    C.unstableCoordinate 0 = 0 ∧ C.stableCoordinate 0 = 0 :=
  ⟨uniqueHitCoordinate_zero C.reference_unstable_hit,
    uniqueHitCoordinate_zero C.reference_stable_hit⟩

/-- An actual outgoing hit agrees with the total selector.
Source: §2.3; uniqueness follows from the labeled saddle half-orbit comparison. -/
theorem unstableCoordinate_eq_of_hit (C : GapChoices D T) {q : I → ℝ}
    (hq : q ∈ C.parameters) {s : ℝ} (hs : SeparatrixGap.IsUnstableHit C.outgoing q s) :
    C.unstableCoordinate q = s := by
  apply uniqueHitCoordinate_eq hs
  intro r hr
  exact SeparatrixGap.isUnstableHit_unique (C.parameters_open.prod D.domain_open)
    (D.field_joint_smooth T C.parameters) C.outgoing q hq
    (C.outgoing_rate_pos q hq) hr hs

/-- An actual incoming hit agrees with the total selector.
Source: §2.3; use the forward stable half-orbit comparison. -/
theorem stableCoordinate_eq_of_hit (C : GapChoices D T) {q : I → ℝ}
    (hq : q ∈ C.parameters) {s : ℝ} (hs : SeparatrixGap.IsStableHit C.incoming q s) :
    C.stableCoordinate q = s := by
  apply uniqueHitCoordinate_eq hs
  intro r hr
  exact SeparatrixGap.isStableHit_unique (C.parameters_open.prod D.domain_open)
    (D.field_joint_smooth T C.parameters) C.incoming q hq
    (C.incoming_rate_neg q hq) hr hs

/-- Outgoing hits for different choices agree when both endpoints lie in both sections.
Source: §2.3, expanding the independence of local choices. Compare tails with the
same equilibrium and normalized ray. One endpoint lies on the other backward orbit;
the no-earlier-hit clause forces its time to be zero. The original section's left
inverse gives equality of coordinates. Corridors and time windows need not agree. -/
theorem unstable_hit_eq (C C' : GapChoices D T) {q : I → ℝ}
    (hq : q ∈ C.parameters) (hq' : q ∈ C'.parameters) {s r : ℝ}
    (hs : SeparatrixGap.IsUnstableHit C.outgoing q s)
    (hr : SeparatrixGap.IsUnstableHit C'.outgoing q r)
    (hs' : s ∈ Ioo (-C'.crossSection.radius) C'.crossSection.radius)
    (hr' : r ∈ Ioo (-C.crossSection.radius) C.crossSection.radius) : s = r := by
  rcases hs with ⟨hs, a, γ, ha, hγ, hγzero, hγlimit, hγray, hγball, hγcorr, hγavoid⟩
  rcases hr with ⟨hr, b, η, hb, hη, hηzero, hηlimit, hηray, hηball, hηcorr, hηavoid⟩
  have hγdomain : ∀ t, t ≤ 0 → (q, γ t) ∈ C.parameters ×ˢ D.domain := by
    intro t ht
    by_cases h : t ≤ -a
    · exact C.outgoing.ball_in_domain q hq _ (hγball t h).1
    · exact C.outgoing.corridor_in_domain q hq _ (hγcorr t ⟨le_of_not_ge h, ht⟩)
  have hηdomain : ∀ t, t ≤ 0 → (q, η t) ∈ C.parameters ×ˢ D.domain := by
    intro t ht
    refine ⟨hq, ?_⟩
    by_cases h : t ≤ -b
    · exact (C'.outgoing.ball_in_domain q hq' _ (hηball t h).1).2
    · exact (C'.outgoing.corridor_in_domain q hq' _ (hηcorr t ⟨le_of_not_ge h, ht⟩)).2
  have heq : C'.outgoing.equilibrium q = C.outgoing.equilibrium q :=
    (C'.outgoing_equilibrium q hq').trans (C.outgoing_equilibrium q hq).symm
  have hray : C'.outgoing.ray q = C.outgoing.ray q :=
    (C'.outgoing_ray q hq').trans (C.outgoing_ray q hq).symm
  have hc := SeparatrixGap.saddleHalfOrbitComparison
    (C.parameters_open.prod D.domain_open) (D.field_joint_smooth T C.parameters)
    C.outgoing q hq 1 (Or.inl rfl) (by simpa using C.outgoing_rate_pos q hq) γ η
    (by simpa only [one_mul, Set.Iic] using hγ)
    (by simpa only [one_mul, Set.Iic] using hη)
    (by simpa only [one_mul] using hγdomain)
    (by simpa only [one_mul] using hηdomain)
    (by simpa only [one_mul] using hγlimit)
    (by simpa only [one_mul, heq] using hηlimit)
    (by simpa only [one_mul] using hγray)
    (by simpa only [one_mul, heq, hray] using hηray)
  have hηmem : η 0 ∈ C.crossSection.image := by
    refine ⟨r, hr', ?_⟩
    rw [C.section_parametrization, ← C'.section_parametrization]
    exact hηzero.symm
  have hγmem : γ 0 ∈ C'.crossSection.image := by
    refine ⟨s, hs', ?_⟩
    rw [C'.section_parametrization, ← C.section_parametrization]
    exact hγzero.symm
  have hend : γ 0 = η 0 := by
    rcases hc with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · have ht0 : t = 0 := (by simpa only [one_mul] using ht : t ≤ 0).eq_or_lt.resolve_right
        (fun hlt ↦ hγavoid t hlt (he ▸ hηmem))
      simpa only [ht0] using he
    · have ht0 : t = 0 := (by simpa only [one_mul] using ht : t ≤ 0).eq_or_lt.resolve_right
        (fun hlt ↦ hηavoid t hlt (he ▸ hγmem))
      simpa only [ht0] using he.symm
  have hp : D.crossSection.parametrization s = D.crossSection.parametrization r := by
    rw [← C.section_parametrization, ← hγzero, hend, hηzero, C'.section_parametrization,
      C.section_parametrization]
  have hsD : s ∈ Ioo (-D.crossSection.radius) D.crossSection.radius :=
    ⟨lt_of_le_of_lt (neg_le_neg C.section_radius_le) hs.1, hs.2.trans_le C.section_radius_le⟩
  have hrD : r ∈ Ioo (-D.crossSection.radius) D.crossSection.radius :=
    ⟨lt_of_le_of_lt (neg_le_neg C'.section_radius_le) hr.1, hr.2.trans_le C'.section_radius_le⟩
  simpa only [D.crossSection.left_inverse s hsD, D.crossSection.left_inverse r hrD]
    using congrArg D.crossSection.coordinate hp

/-- Incoming hits for different choices agree when both endpoints lie in both sections.
Source: §2.3, expanding the independence of local choices. Compare tails with the
same equilibrium and normalized ray. One endpoint lies on the other forward orbit;
the no-later-hit clause forces its time to be zero. The original section's left
inverse gives equality of coordinates. Corridors and time windows need not agree. -/
theorem stable_hit_eq (C C' : GapChoices D T) {q : I → ℝ}
    (hq : q ∈ C.parameters) (hq' : q ∈ C'.parameters) {s r : ℝ}
    (hs : SeparatrixGap.IsStableHit C.incoming q s)
    (hr : SeparatrixGap.IsStableHit C'.incoming q r)
    (hs' : s ∈ Ioo (-C'.crossSection.radius) C'.crossSection.radius)
    (hr' : r ∈ Ioo (-C.crossSection.radius) C.crossSection.radius) : s = r := by
  rcases hs with ⟨hs, a, γ, ha, hγ, hγzero, hγlimit, hγray, hγball, hγcorr, hγavoid⟩
  rcases hr with ⟨hr, b, η, hb, hη, hηzero, hηlimit, hηray, hηball, hηcorr, hηavoid⟩
  have hγdomain : ∀ t, 0 ≤ t → (q, γ t) ∈ C.parameters ×ˢ D.domain := by
    intro t ht
    by_cases h : a ≤ t
    · exact C.incoming.ball_in_domain q hq _ (hγball t h).1
    · exact C.incoming.corridor_in_domain q hq _ (hγcorr t ⟨ht, le_of_not_ge h⟩)
  have hηdomain : ∀ t, 0 ≤ t → (q, η t) ∈ C.parameters ×ˢ D.domain := by
    intro t ht
    refine ⟨hq, ?_⟩
    by_cases h : b ≤ t
    · exact (C'.incoming.ball_in_domain q hq' _ (hηball t h).1).2
    · exact (C'.incoming.corridor_in_domain q hq' _ (hηcorr t ⟨ht, le_of_not_ge h⟩)).2
  have heq : C'.incoming.equilibrium q = C.incoming.equilibrium q :=
    (C'.incoming_equilibrium q hq').trans (C.incoming_equilibrium q hq).symm
  have hray : C'.incoming.ray q = C.incoming.ray q :=
    (C'.incoming_ray q hq').trans (C.incoming_ray q hq).symm
  have hηray' := hηray.comp tendsto_neg_atBot_atTop
  have hc := SeparatrixGap.saddleHalfOrbitComparison
    (C.parameters_open.prod D.domain_open) (D.field_joint_smooth T C.parameters)
    C.incoming q hq (-1) (Or.inr rfl) (by simpa using C.incoming_rate_neg q hq) γ η
    (by simpa only [neg_one_mul, neg_nonpos, Set.Ici] using hγ)
    (by simpa only [neg_one_mul, neg_nonpos, Set.Ici] using hη)
    (by simpa only [neg_one_mul, neg_nonpos] using hγdomain)
    (by simpa only [neg_one_mul, neg_nonpos] using hηdomain)
    (by simpa only [neg_one_mul, Function.comp_def] using hγlimit.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def, heq] using hηlimit.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def] using hγray.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def, heq, hray] using hηray')
  have hηmem : η 0 ∈ C.crossSection.image := by
    refine ⟨r, hr', ?_⟩
    rw [C.section_parametrization, ← C'.section_parametrization]
    exact hηzero.symm
  have hγmem : γ 0 ∈ C'.crossSection.image := by
    refine ⟨s, hs', ?_⟩
    rw [C'.section_parametrization, ← C.section_parametrization]
    exact hγzero.symm
  have hend : γ 0 = η 0 := by
    rcases hc with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · have ht' : 0 ≤ t := by simpa only [neg_one_mul, neg_nonpos] using ht
      have ht0 : t = 0 :=
        (ht'.eq_or_lt.resolve_right (fun hlt ↦ hγavoid t hlt (he ▸ hηmem))).symm
      simpa only [ht0] using he
    · have ht' : 0 ≤ t := by simpa only [neg_one_mul, neg_nonpos] using ht
      have ht0 : t = 0 :=
        (ht'.eq_or_lt.resolve_right (fun hlt ↦ hηavoid t hlt (he ▸ hγmem))).symm
      simpa only [ht0] using he.symm
  have hp : D.crossSection.parametrization s = D.crossSection.parametrization r := by
    rw [← C.section_parametrization, ← hγzero, hend, hηzero, C'.section_parametrization,
      C.section_parametrization]
  have hsD : s ∈ Ioo (-D.crossSection.radius) D.crossSection.radius :=
    ⟨lt_of_le_of_lt (neg_le_neg C.section_radius_le) hs.1, hs.2.trans_le C.section_radius_le⟩
  have hrD : r ∈ Ioo (-D.crossSection.radius) D.crossSection.radius :=
    ⟨lt_of_le_of_lt (neg_le_neg C'.section_radius_le) hr.1, hr.2.trans_le C'.section_radius_le⟩
  simpa only [D.crossSection.left_inverse s hsD, D.crossSection.left_inverse r hrD]
    using congrArg D.crossSection.coordinate hp

/-- Continuous selectors of actual hits give the same coordinate and gap germs,
independently of corridors and travel windows.

Source: §2.3 lines 239–249, the choice-independence part of G06A. The reference
certificates and the zero fallback make all four selectors zero at the base.
Continuity puts the two selected endpoints in both section intervals near zero.
Intersect these neighborhoods with the two open parameter neighborhoods and the
assumed actual-hit neighborhoods. Apply `unstable_hit_eq` and `stable_hit_eq`
pointwise. Subtraction gives the signed-gap equality. This also covers an empty
parameter index type and arbitrarily different positive section radii. -/
theorem coordinate_germs_eq (C C' : GapChoices D T)
    (hu : ContinuousAt C.unstableCoordinate 0)
    (hs : ContinuousAt C.stableCoordinate 0)
    (hu' : ContinuousAt C'.unstableCoordinate 0)
    (hs' : ContinuousAt C'.stableCoordinate 0)
    (hhit : ∀ᶠ q in 𝓝 (0 : I → ℝ),
      SeparatrixGap.IsUnstableHit C.outgoing q (C.unstableCoordinate q) ∧
      SeparatrixGap.IsStableHit C.incoming q (C.stableCoordinate q))
    (hhit' : ∀ᶠ q in 𝓝 (0 : I → ℝ),
      SeparatrixGap.IsUnstableHit C'.outgoing q (C'.unstableCoordinate q) ∧
      SeparatrixGap.IsStableHit C'.incoming q (C'.stableCoordinate q)) :
    C'.unstableCoordinate =ᶠ[𝓝 0] C.unstableCoordinate ∧
    C'.stableCoordinate =ᶠ[𝓝 0] C.stableCoordinate ∧ C'.gap =ᶠ[𝓝 0] C.gap := by
  have into (f : (I → ℝ) → ℝ) (hf : ContinuousAt f 0) (hf0 : f 0 = 0)
      (r : ℝ) (hr : 0 < r) : ∀ᶠ q in 𝓝 (0 : I → ℝ), f q ∈ Ioo (-r) r := by
    apply hf.eventually
    apply isOpen_Ioo.mem_nhds
    rw [hf0]
    exact ⟨neg_neg_of_pos hr, hr⟩
  have heq : ∀ᶠ q in 𝓝 (0 : I → ℝ),
      C'.unstableCoordinate q = C.unstableCoordinate q ∧
      C'.stableCoordinate q = C.stableCoordinate q := by
    filter_upwards [C.parameters_open.mem_nhds C.zero_mem,
      C'.parameters_open.mem_nhds C'.zero_mem, hhit, hhit',
      into _ hu C.coordinates_zero.1 _ C'.crossSection.radius_pos,
      into _ hs C.coordinates_zero.2 _ C'.crossSection.radius_pos,
      into _ hu' C'.coordinates_zero.1 _ C.crossSection.radius_pos,
      into _ hs' C'.coordinates_zero.2 _ C.crossSection.radius_pos]
      with q hq hq' hh hh' hum hsm hum' hsm'
    exact ⟨C'.unstable_hit_eq C hq' hq hh'.1 hh.1 hum' hum,
      C'.stable_hit_eq C hq' hq hh'.2 hh.2 hsm' hsm⟩
  exact ⟨heq.mono (fun _ h ↦ h.1), heq.mono (fun _ h ↦ h.2),
    heq.mono (fun _ h ↦ by simp only [gap, h.1, h.2])⟩

end GapChoices
end Hilbert16.Melnikov.ConnectionData
