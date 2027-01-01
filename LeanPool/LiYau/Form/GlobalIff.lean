/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GlobalTrace
public import LeanPool.LiYau.Form.PotentialWeak

/-! # Characterization of positive finite-energy solutions by their initial measures -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

namespace Kernel

variable [Nonempty X] {I : Set ℝ} {u : ℝ → X → ℝ} {A Λ δ T : ℝ}

/-- The measure can have infinite total mass. Only its positive-time
potentials on the given strip are required to be in L². -/
def MeasureData (μ : Measure X) (p : ℝ → X → X → ℝ) (I : Set ℝ)
    (u : ℝ → X → ℝ) : Prop :=
  Measurable ((I ×ˢ univ).indicator (fun q : ℝ × X => u q.1 q.2)) ∧
  ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧
    (∀ t ∈ I, ∀ x, Integrable (p t x) ν) ∧
    (∀ t ∈ I, MemLp (fun x => ∫ y, p t x y ∂ν) 2 μ) ∧
    ∀ᵐ t ∂volume, t ∈ I → u t =ᵐ[μ] fun x => ∫ y, p t x y ∂ν

include K m

theorem global_iff (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hi : IsOpen I) (hc : OrdConnected I)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) (hp : ∀ t ∈ I, 0 < t ∧ t / 2 ∈ I) :
    D.Weak I univ u ∧ Positive μ (I ×ˢ univ) u ∧ D.GlobalEnergy I u ↔ MeasureData μ p I u := by
  constructor
  · rintro ⟨hw,hu,z⟩
    obtain ⟨ν,r,n,e,i,l,_⟩ := K.global_representation h d m hA hΛ hδ L hi hc h0 hp hw hu z
    exact ⟨hw.1,ν,r,n,fun t ht x => (i t ht x).1,l,e⟩
  rintro ⟨hm,ν,r,n,i,l,e⟩
  exact K.potential_weak hi h0.exists (fun t ht => (hp t ht).1) n i l hm e

theorem global_strip_iff (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hT : 0 < T) :
    D.PositiveWeak T u ∧ D.GlobalEnergy (Ioo 0 T) u ↔ MeasureData μ p (Ioo 0 T) u := by
  rw [PositiveWeak,and_assoc]
  refine K.global_iff h d m hA hΛ hδ L isOpen_Ioo ordConnected_Ioo ?_
    (fun t ht => ⟨ht.1,half_pos ht.1,(half_lt_self ht.1).trans ht.2⟩)
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hT).filter_mono nhdsWithin_le_nhds]
    with s hs hst using ⟨hs,hst⟩

theorem global_forever_iff (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) :
    D.Weak (Ioi 0) univ u ∧ Positive μ (Ioi 0 ×ˢ univ) u ∧ D.GlobalEnergy (Ioi 0) u ↔
      MeasureData μ p (Ioi 0) u :=
  K.global_iff h d m hA hΛ hδ L isOpen_Ioi ordConnected_Ioi
    self_mem_nhdsWithin (fun t ht => ⟨ht,half_pos (show 0 < t from ht)⟩)

end Kernel
end
end LiYau.FormData.IsDirichlet
