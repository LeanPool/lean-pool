/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StrB
public import LeanPool.MandelbrotLocalConnectivity.Fibers
public import LeanPool.MandelbrotLocalConnectivity.LoopNil

/-! # Two hybrid conjugacies give a hybrid conjugacy of the quadratic polynomials

`transit`: if `h₁`, `h₂` are hybrid conjugacies of `g`, near a compact set `K` with `g(K) ⊆ K`, to
`f_y` and `f_y'`, then `T = h₂ ∘ h₁⁻¹` is one of `f_y` to `f_y'`.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal ComplexConjugate

namespace MLC.Str
open MLC.Gehr MLC.BersR MLC.Mr MLC.Fib
open NoWanderingDomains

/-- `T` is a hybrid conjugacy of `f_y` to `f_y'` near the filled Julia set -/
structure Trans (y y' : ℂ) (Ω : Set ℂ) (T : ℂ → ℂ) (H : ℝ) : Prop where
  mqc : MQc Ω T H
  sub : FJ y ⊆ Ω
  det : ∀ᵐ z, z ∈ Ω → DifferentiableAt ℝ T z ∧ 0 < (fderiv ℝ T z).det
  dyn : ∀ z ∈ Ω, T (f y z) = f y' (T z)
  image : T '' FJ y = FJ y'
  hol : ∀ᵐ z, z ∈ FJ y → DifferentiableAt ℂ T z

theorem transit {g ψ₁ ψ₂ : ℂ → ℂ} {K : Set ℂ} {y y' : ℂ} (hK : IsCompact K) (hg : ∀ z ∈ K,
    ContinuousAt g z) (hgK : MapsTo g K K) (h₁ : HybVia ψ₁ g K y) (h₂ : HybVia ψ₂ g K y') :
    ∃ Ω T H, Trans y y' Ω T H := by
  obtain ⟨N₁, H₁, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h₁
  obtain ⟨N₂, H₂, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h₂
  -- a common open set on which both conjugate
  obtain ⟨N, hNo, hKN, hN⟩ : ∃ N, IsOpen N ∧ K ⊆ N ∧ N ⊆ N₁ ∩ N₂ ∩ g ⁻¹' (N₁ ∩ N₂) := by
    refine ⟨interior (N₁ ∩ N₂ ∩ g ⁻¹' (N₁ ∩ N₂)), isOpen_interior, fun z hz =>
        mem_interior_iff_mem_nhds.2 ?_, interior_subset⟩
    exact inter_mem ((a1.inter b1).mem_nhds ⟨a2 hz, b2 hz⟩) (hg z hz ((a1.inter b1).mem_nhds ⟨a2
        (hgK hz), b2 (hgK hz)⟩))
  have m₁' : MQc N₁ ψ₁ H₁ := ⟨a1, a3, a4, a5⟩
  have m₂' : MQc N₂ ψ₂ H₂ := ⟨b1, b3, b4, b5⟩
  have d₁' : ∀ᵐ z, z ∈ N₁ → 0 < (fderiv ℝ ψ₁ z).det := (ae_restrict_iff' a1.measurableSet).1 a6
  have d₂' : ∀ᵐ z, z ∈ N₂ → 0 < (fderiv ℝ ψ₂ z).det := (ae_restrict_iff' b1.measurableSet).1 b6
  have hNN : N ⊆ N₁ ∩ N₂ := fun z hz => (hN hz).1
  set W := N₁ ∩ N₂ with hW
  have hWo : IsOpen W := a1.inter b1
  have m₁ : MQc W ψ₁ H₁ := mono m₁' hWo inter_subset_left
  have m₂ : MQc W ψ₂ H₂ := mono m₂' hWo inter_subset_right
  have d₁ : ∀ᵐ z, z ∈ W → 0 < (fderiv ℝ ψ₁ z).det := d₁'.mono fun z h hz => h hz.1
  obtain ⟨s, L, hs, hsi⟩ := exists_inv m₁ d₁
  have hsm : MapsTo s (ψ₁ '' W) W := by rintro _ ⟨z, hz, rfl⟩; rwa [hsi z hz]
  obtain ⟨H, hH⟩ := comp m₂ hs hsm
  have hΩo : IsOpen (ψ₁ '' N) := image_open m₁ hNo hNN
  have hΩs : ψ₁ '' N ⊆ ψ₁ '' W := image_mono hNN
  have hT : ∀ z ∈ W, ψ₂ (s (ψ₁ z)) = ψ₂ z := fun z hz => by rw [hsi z hz]
  -- points of `Ω`
  have hright : ∀ z ∈ W, ∀ᶠ u in 𝓝 (ψ₁ z), ψ₁ (s u) = u := fun z hz => by
    filter_upwards [hs.isOpen.mem_nhds (mem_image_of_mem ψ₁ hz)] with u hu
    obtain ⟨x, hx, rfl⟩ := hu
    rw [hsi x hx]
  have hsc : ∀ z ∈ W, ContinuousAt s (ψ₁ z) := fun z hz => hs.cont.continuousAt
      (hs.isOpen.mem_nhds (mem_image_of_mem ψ₁ hz))
  -- the exceptional set has a null image
  have key : ∀ P : ℂ → Prop, (∀ᵐ z, z ∈ W → P z) → ∀ᵐ w, w ∈ ψ₁ '' W → ∃ z ∈ W, ψ₁ z = w ∧ P z :=
      fun P hP => by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (null_image m₁ d₁ (ae_iff.1 hP))] with w hw hwΩ
    obtain ⟨z, hz, rfl⟩ := hwΩ
    refine ⟨z, hz, rfl, ?_⟩
    by_contra hcon
    exact hw ⟨z, ⟨fun h => hcon (h hz), hz⟩, rfl⟩
  have hKe : ψ₁ '' K = FJ y := a8
  have hKe' : ψ₂ '' K = FJ y' := b8
  refine ⟨ψ₁ '' N, fun w => ψ₂ (s w), H, mono hH hΩo hΩs, by rw [← hKe]; exact image_mono hKN, ?_,
      ?_, ?_, ?_⟩
  · have h1 : ∀ᵐ z, z ∈ W → DifferentiableAt ℝ ψ₁ z ∧ 0 < (fderiv ℝ ψ₁ z).det ∧ DifferentiableAt ℝ
      ψ₂ z ∧ 0 < (fderiv ℝ ψ₂ z).det := by
      filter_upwards [m₁.ae_diff, d₁, m₂.ae_diff, d₂'] with z c1 c2 c3 c4 hz
      exact ⟨c1 hz, c2 hz, c3 hz, c4 hz.2⟩
    filter_upwards [key _ h1] with w hw hwΩ
    obtain ⟨z, hz, rfl, c1, c2, c3, c4⟩ := hw (hΩs hwΩ)
    have e := hsi z hz
    exact quot_det (f := ψ₁) (by rw [e]; exact c1) (by rw [e]; exact c2) (by rw [e]; exact c3)
        (by rw [e]; exact c4) (hsc z hz) (hright z hz)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z1, z2⟩ := hN hz
    rw [← a7 z z1.1 z2.1, hT _ z2, hT _ z1, b7 z z1.2 z2.2]
  · rw [← hKe, ← hKe', image_image]
    exact image_congr fun z hz => hT z (hNN (hKN hz))
  · have h1 : ∀ᵐ z, z ∈ W → z ∈ K → DifferentiableAt ℂ ψ₁ z ∧ 0 < (fderiv ℝ ψ₁ z).det ∧
      DifferentiableAt ℂ ψ₂ z := by
      filter_upwards [(ae_restrict_iff' hK.measurableSet).1 a9, d₁, (ae_restrict_iff'
          hK.measurableSet).1 b9] with z c1 c2 c3 hz hzK
      exact ⟨c1 hzK, c2 hz, c3 hzK⟩
    filter_upwards [key _ h1] with w hw hwK
    rw [← hKe] at hwK
    obtain ⟨x, hx, rfl⟩ := hwK
    have hxW := hNN (hKN hx)
    obtain ⟨z, hz, hzx, hP⟩ := hw (mem_image_of_mem ψ₁ hxW)
    obtain rfl : z = x := m₁.inj hz hxW hzx
    obtain ⟨c1, c2, c3⟩ := hP hx
    have e := hsi z hz
    refine (quot_hol (f := ψ₁) (c := dz ψ₂ z / dz ψ₁ z) (by rw [e]; exact c1.restrictScalars ℝ)
        (by rw [e]; exact c2) (by rw [e]; exact c3.restrictScalars ℝ) ?_ (hsc z hz)
        (hright z hz)).differentiableAt
    rw [e]
    exact prop_of_coeff (m := 0) c2 (by rw [dz_hol c1, zero_mul]) (by rw [dz_hol c3, zero_mul])

end MLC.Str
