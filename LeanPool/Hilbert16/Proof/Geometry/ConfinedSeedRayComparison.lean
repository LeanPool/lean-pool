/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ConfinedSeedPhysicalTimeComparison
public import LeanPool.Hilbert16.Proof.Geometry.SaddleHalfOrbitComparison

/-!
# Comparing continued divided tails with selected physical hits

Source: §2.3, lines 232–249, of `Hilbert16_PowerLowerBound_Proof.tex`.
This supplies the same-ray step without an assumed intersection of the tails.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- Physical half-orbits on the prescribed endpoint ray have ordered endpoints,
using saddleward time for either choice of saddle. Source: §2.3, lines 232–249.
Reverse outgoing time to invoke the existing backward unstable comparison; keep
incoming time and invoke forward stable comparison. Both domain and ray labels
are those of the actual chosen route. -/
theorem confinedSeed_physicalRayOrder {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (stable : Bool) (q : I → ℝ) (hq : q ∈ C.parameters) (γ η : ℝ → Plane)
    (hγ : IsIntegralCurveOn γ
      (fun _ z ↦ (if stable then (1 : ℝ) else -1) • D.field T q z) (Ici 0))
    (hη : IsIntegralCurveOn η
      (fun _ z ↦ (if stable then (1 : ℝ) else -1) • D.field T q z) (Ici 0))
    (hγD : MapsTo γ (Ici 0) D.domain) (hηD : MapsTo η (Ici 0) D.domain)
    (hγlim : Tendsto γ atTop (𝓝 (if stable then D.pointPlus else D.pointMinus)))
    (hηlim : Tendsto η atTop (𝓝 (if stable then D.pointPlus else D.pointMinus)))
    (hγray : Tendsto (fun t ↦
      ‖γ t - (if stable then D.pointPlus else D.pointMinus)‖⁻¹ •
        (γ t - (if stable then D.pointPlus else D.pointMinus))) atTop
      (𝓝 (if stable then C.incoming.ray q else C.outgoing.ray q)))
    (hηray : Tendsto (fun t ↦
      ‖η t - (if stable then D.pointPlus else D.pointMinus)‖⁻¹ •
        (η t - (if stable then D.pointPlus else D.pointMinus))) atTop
      (𝓝 (if stable then C.incoming.ray q else C.outgoing.ray q))) :
    (∃ t ≥ 0, γ t = η 0) ∨ (∃ t ≥ 0, η t = γ 0) := by
  cases stable
  · have reverse (ξ : ℝ → Plane)
        (hξ : IsIntegralCurveOn ξ (fun _ z ↦ (-1 : ℝ) • D.field T q z) (Ici 0)) :
        IsIntegralCurveOn (fun t ↦ ξ (-t)) (fun _ ↦ D.field T q) (Iic 0) := by
      simpa [IsIntegralCurveOn, Function.comp_def, Set.Iic, Set.Ici, Pi.neg_apply]
        using hξ.comp_mul (-1)
    have hc := SeparatrixGap.saddleHalfOrbitComparison
      (C.parameters_open.prod D.domain_open) (D.field_joint_smooth T C.parameters)
      C.outgoing q hq 1 (Or.inl rfl) (by simpa using C.outgoing_rate_pos q hq)
      (fun t ↦ γ (-t)) (fun t ↦ η (-t))
      (by simpa only [one_mul, Set.Iic] using reverse γ hγ)
      (by simpa only [one_mul, Set.Iic] using reverse η hη)
      (fun t ht ↦ ⟨hq, hγD (by simpa using ht)⟩)
      (fun t ht ↦ ⟨hq, hηD (by simpa using ht)⟩)
      (by simpa [C.outgoing_equilibrium q hq, Function.comp_def] using
        hγlim.comp tendsto_neg_atBot_atTop)
      (by simpa [C.outgoing_equilibrium q hq, Function.comp_def] using
        hηlim.comp tendsto_neg_atBot_atTop)
      (by simpa [C.outgoing_equilibrium q hq, Function.comp_def] using
        hγray.comp tendsto_neg_atBot_atTop)
      (by simpa [C.outgoing_equilibrium q hq, Function.comp_def] using
        hηray.comp tendsto_neg_atBot_atTop)
    rcases hc with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · exact Or.inl ⟨-t, by linarith, by simpa using he⟩
    · exact Or.inr ⟨-t, by linarith, by simpa using he⟩
  · have hc := SeparatrixGap.saddleHalfOrbitComparison
      (C.parameters_open.prod D.domain_open) (D.field_joint_smooth T C.parameters)
      C.incoming q hq (-1) (Or.inr rfl) (by simpa using C.incoming_rate_neg q hq)
      γ η
      (by simpa [Set.Ici] using hγ)
      (by simpa [Set.Ici] using hη)
      (fun t ht ↦ ⟨hq, hγD (by simpa using ht)⟩)
      (fun t ht ↦ ⟨hq, hηD (by simpa using ht)⟩)
      (by simpa [C.incoming_equilibrium q hq, Function.comp_def] using
        hγlim.comp tendsto_neg_atBot_atTop)
      (by simpa [C.incoming_equilibrium q hq, Function.comp_def] using
        hηlim.comp tendsto_neg_atBot_atTop)
      (by simpa [C.incoming_equilibrium q hq, Function.comp_def] using
        hγray.comp tendsto_neg_atBot_atTop)
      (by simpa [C.incoming_equilibrium q hq, Function.comp_def] using
        hηray.comp tendsto_neg_atBot_atTop)
    simpa using hc

/-- The selected section point occurs on every complete divided half-orbit that
starts on the section and tends to the prescribed endpoint on the prescribed ray.
Source: §2.3, lines 232–249. DAG: G06A_ConfinedSeedRayComparison.

Construct the physical clock separately on this convergent half-orbit; compactness
of its image with the limiting endpoint supplies the speed bound. The clock
preserves the endpoint and normalized ray. Compare with the actual selected physical
hit using `confinedSeed_physicalRayOrder`. If the constructed section endpoint occurs
on the selected witness, its no-later-hit property forces that time to zero. The
remaining order is transported back by the inverse clock. No uniform tail bounds,
finite crossing construction, or first-hit property of the constructed curve is
assumed. -/
theorem confinedSeed_selectedHit_on_halfOrbit {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (stable : Bool) (q : I → ℝ) (hq : q ∈ C.parameters) (s : ℝ)
    (hhit : if stable then SeparatrixGap.IsStableHit C.incoming q s
      else SeparatrixGap.IsUnstableHit C.outgoing q s)
    (γ : ℝ → Plane)
    (hγ : IsIntegralCurveOn γ
      (fun _ z ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q z) (Ici 0))
    (hγD : MapsTo γ (Ici 0) D.domain)
    (hγlim : Tendsto γ atTop (𝓝 (if stable then D.pointPlus else D.pointMinus)))
    (hγray : Tendsto (fun t ↦
      ‖γ t - (if stable then D.pointPlus else D.pointMinus)‖⁻¹ •
        (γ t - (if stable then D.pointPlus else D.pointMinus))) atTop
      (𝓝 (if stable then -(‖deriv D.curve 1‖⁻¹ • deriv D.curve 1)
        else ‖deriv D.curve 0‖⁻¹ • deriv D.curve 0)))
    (hsection : γ 0 ∈ C.crossSection.image) :
    ∃ t ≥ 0, γ t = C.crossSection.parametrization s := by
  have he : (if stable then D.pointPlus else D.pointMinus) ∈ D.domain := by
    cases stable
    · exact D.curve_mem_domain 0 (D.interval_subset_arcDomain (by norm_num))
    · exact D.curve_mem_domain 1 (D.interval_subset_arcDomain (by norm_num))
  obtain ⟨M, ψ, H, hphysical⟩ := confinedSeed_physicalClock D T C.time_nonneg q
    (if stable then 1 else -1) γ _ he hγ hγD hγlim
  obtain ⟨η, hη, hηzero, hηD, hηlim, hηray, hηno⟩ :=
    confinedSeed_selectedPhysicalHalfOrbit D T C stable q hq s hhit
  have hψ := (H.ends atTop (Or.inl ⟨rfl, Subset.rfl⟩)).2.1
  have hray : (if stable then C.incoming.ray q else C.outgoing.ray q) =
      (if stable then -(‖deriv D.curve 1‖⁻¹ • deriv D.curve 1)
        else ‖deriv D.curve 0‖⁻¹ • deriv D.curve 0) := by
    cases stable
    · exact C.outgoing_ray q hq
    · exact C.incoming_ray q hq
  have hc := confinedSeed_physicalRayOrder D T C stable q hq (γ ∘ ψ) η
    hphysical hη (hγD.comp H.inverse_bij.mapsTo) hηD
    (hγlim.comp hψ) hηlim (by simpa only [hray, Function.comp_def] using hγray.comp hψ) hηray
  rcases hc with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
  · exact ⟨ψ t, H.inverse_bij.mapsTo ht, heq.trans hηzero⟩
  · have ht0 : t = 0 := by
      by_contra hn
      exact hηno t (lt_of_le_of_ne ht (Ne.symm hn)) (by
        rw [heq, H.initial]
        exact hsection)
    subst t
    exact ⟨0, le_rfl, by simpa only [H.initial] using heq.symm.trans hηzero⟩

end Hilbert16.Melnikov
