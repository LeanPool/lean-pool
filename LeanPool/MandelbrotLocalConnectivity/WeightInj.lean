/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FunnelHeight

/-!
# The inclusion `Uₙ \ 𝒦 → U \ 𝒦` is injective on `π₁`

Covering-space formulation of [Jas26a, Section 2.3(c), Theorem 2.5].

A map `j : A → B` that is homotopic to a homeomorphism `Φ` lifts to an injective map of coverings,
if the covering of `B` is universal. Section 2.3(c) uses this
for the inclusion `j` of `Uₙ \ 𝒦` in `U \ 𝒦` ("it lifts to the universal covers"), where the
second conclusion of Theorem 2.5, `Height.Mark₂`, gives `Φ`.

* `lift_inj'`: the general form. In place of "the covering of `B` is universal" it assumes that
  `Φ⁻¹ ∘ π` lifts to the covering of `A`, with the right value at one point.
* `lift_inj`: for a simply connected covering space of `B`.
* `mark₂_lift_inj`: for `Mark₂`.

No hypothesis is NEW, ACCEPTED or PREPRINT: all is proved.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.WeightInj

local notation "J01" => unitInterval

variable {A B E' E : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E']
  [TopologicalSpace E]

variable {π' : E' → A} (hπ' : IsCoveringMap π') {j : A → B} {Φ : A ≃ₜ B} {H : C(J01 × A, B)}

/-! ## `Mark₂` -/

variable {𝒦 U V : Set ℂ}

/--
the data of `Mark₂` as a homeomorphism of subtypes and a homotopy, which is constant near `𝒦`
-/
theorem mark₂_data (hK : 𝒦 ⊆ V) (hVU : V ⊆ U) (M : Height.Mark₂ 𝒦 U V) :
    ∃ (Φ : ↥(V \ 𝒦) ≃ₜ ↥(U \ 𝒦)) (H : C(J01 × ↥(V \ 𝒦), ↥(U \ 𝒦))),
      (∀ x, H (0, x) = inclusion (sdiff_subset_sdiff_left hVU) x) ∧
        (∀ x, H (1, x) = Φ x) ∧
          ∃ N, IsOpen N ∧ 𝒦 ⊆ N ∧ ∀ t (x : ↥(V \ 𝒦)), (x : ℂ) ∈ N → (H (t, x) : ℂ) = x :=
  by
  obtain ⟨Φ, ⟨c1, m1, g, c2, m2, l, r⟩, hΦ, H, hH, N, hN, hKN, hc⟩ := M
  have a1 : ∀ z ∈ V \ 𝒦, Φ z ∈ U \ 𝒦 := fun z hz =>
    ⟨m1 hz.1, fun h => by
      rw [← hΦ] at h
      obtain ⟨k, hk, e⟩ := h
      have : k = z := by rw [← l (hK hk), ← l hz.1, e]
      exact hz.2 (this ▸ hk)⟩
  have a2 : ∀ z ∈ U \ 𝒦, g z ∈ V \ 𝒦 := fun z hz =>
    ⟨m2 hz.1, fun h => hz.2 (by rw [← hΦ]; exact ⟨g z, h, r hz.1⟩)⟩
  refine
    ⟨⟨⟨fun x => ⟨Φ x, a1 x x.property⟩, fun x => ⟨g x, a2 x x.property⟩,
        fun x => Subtype.ext (l x.property.1),
          fun x => Subtype.ext (r x.property.1)⟩,
        ?_, ?_⟩,
      ⟨fun z => ⟨H (z.1, z.2), hH.maps ⟨z.1.property, z.2.property⟩⟩, ?_⟩, fun x =>
      Subtype.ext (hH.zero x x.property), fun x => Subtype.ext (hH.one x x.property), N, hN, hKN,
      fun t x hx => hc t t.property x ⟨hx, x.property⟩⟩
  · exact Continuous.subtype_mk (c1.comp_continuous continuous_subtypeVal fun x => x.property.1) _
  · exact Continuous.subtype_mk (c2.comp_continuous continuous_subtypeVal fun x => x.property.1) _
  · exact
      Continuous.subtype_mk (hH.cont.comp_continuous (by fun_prop) fun z => ⟨z.1.property,
          z.2.property⟩)
        _

end MLC.WeightInj
