/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.VagueTrace
public import LeanPool.LiYau.Form.GlobalIff

/-! # The initial measure is determined by the almost-everywhere weak solution -/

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

include K m

omit [Nonempty X] in
theorem measure_unique (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I)
    {ν ρ : Measure X} [ν.Regular] [ρ.Regular] {c : ℝ} (hc : 0 < c) (o : X)
    (i : Integrable (p c o) ν) (j : Integrable (p c o) ρ)
    (e : ∀ᵐ t ∂volume, t ∈ I → u t =ᵐ[μ] fun x => ∫ y, p t x y ∂ν)
    (r : ∀ᵐ t ∂volume, t ∈ I → u t =ᵐ[μ] fun x => ∫ y, p t x y ∂ρ) : ν = ρ := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicGradient h d m
  have : SFinite G.μ := (inferInstance : SFinite μ)
  have a : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  have g (t : ℝ) (ht : 0 < t) : G.p t = p t := K.intrinsicHeat_pos_eq h d m ht
  rw [← g c hc] at i j
  apply G.initial_unique hA hΛ hδ a hc o i j
  rw [frequently_iff]
  intro U hU
  obtain ⟨b,hb,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (inter_mem hU h0)
  obtain ⟨t,ht,he,hr⟩ := (Measure.dense_of_ae (e.and r)).inter_open_nonempty
    (Ioo 0 b) isOpen_Ioo (nonempty_Ioo.mpr hb)
  refine ⟨t,(k ht).1,?_⟩
  rw [g t ht.1]
  exact (he (k ht).2).symm.trans (hr (k ht).2)

theorem unique_representation (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hi : IsOpen I) (hc : OrdConnected I)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) (hp : ∀ t ∈ I, 0 < t ∧ t / 2 ∈ I)
    (hw : D.Weak I univ u) (hu : Positive μ (I ×ˢ univ) u) (z : D.GlobalEnergy I u) :
    ∃! ν : Measure X, Represents μ p I u ν := by
  obtain ⟨ν,b⟩ := K.global_representation h d m hA hΛ hδ L hi hc h0 hp hw hu z
  refine ⟨ν,b,?_⟩
  rintro ρ ⟨r,_,e,i,_⟩
  obtain ⟨q,_,f,j,_⟩ := b
  obtain ⟨c,k⟩ := h0.exists
  let o := Classical.arbitrary X
  exact K.measure_unique h d m hA hΛ hδ L h0 (hp c k).1 o (i c k o).1 (j c k o).1 e f

end Kernel
end
end LiYau.FormData.IsDirichlet
