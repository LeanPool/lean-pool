/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GoodContinuous
public import LeanPool.LiYau.Form.UniqueTrace

/-! # Unique initial measure of a positive weak solution, without global energy -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
variable [Nonempty X] {I : Set ℝ} {T : ℝ}

/-- No global integrability of the solution or finiteness of the measure is required. -/
def PositiveTrace (μ : Measure X) (p : ℝ → X → X → ℝ) (I : Set ℝ)
    (v : ℝ → X → ℝ) (ν : Measure X) : Prop :=
  ν.Regular ∧ ν ≠ 0 ∧
  (∀ᵐ t ∂volume, t ∈ I → v t =ᵐ[μ] fun x => ∫ y, p t x y ∂ν) ∧
  (∀ t ∈ I, ∀ x, Integrable (p t x) ν ∧ 0 < ∫ y, p t x y ∂ν) ∧
  ContinuousOn (fun q : ℝ × X => ∫ y, p q.1 q.2 y ∂ν) (I ×ˢ univ)

include K m

theorem positive_trace (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hi : IsOpen I) (hc : OrdConnected I)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) (hp : ∀ t ∈ I, 0 < t)
    (hw : D.Weak I univ v) (hu : Positive μ (I ×ˢ univ) v) :
    ∃! ν : Measure X, PositiveTrace μ p I v ν := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let H := K.entropyOfLY h d m hδ L
  let o := Classical.arbitrary X
  have l : H.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  have e (t : ℝ) (ht : t ∈ I) : H.p t = p t := K.intrinsicHeat_pos_eq h d m (hp _ ht)
  obtain ⟨S,G⟩ := K.good_times h d m hA hΛ hδ L o hi hc hw hu
  have C := G.continuous h d m K hA hΛ hδ L hi hc
  have P (t : ℝ) (ht : t ∈ I) := G.version_pos h K hi ht
  have j (t : ℝ) (ht : t ∈ I) : 0 < t ∧ ∃ c ∈ I, t < c := by
    have ev : ∀ᶠ c in 𝓝[>] t, c ∈ I := mem_nhdsWithin_of_mem_nhds (hi.mem_nhds ht)
    obtain ⟨c,i,k⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨hp _ ht,c,i,k⟩
  obtain ⟨ν,r,n,q⟩ := H.representation_of_moments (u := G.version hi) hA hΛ hδ l h0 j P
    (fun _ ht => G.version_measurable h K hi ht) (by
      intro t ht x
      rw [e t ht]
      have h₁ : Tendsto (fun s : ℝ => s+t) (𝓝[>] 0) (𝓝 t) := by
        simpa using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
          nhdsWithin_le_nhds).add_const t
      have E : ∀ᶠ s in 𝓝[>] (0:ℝ), Integrable (fun y => p t x y * G.version hi s y) μ ∧
          G.version hi (s+t) x = ∫ y, p t x y * G.version hi s y ∂μ := by
        filter_upwards [h0,h₁.eventually (hi.mem_nhds ht)] with s hs hst
        simpa using G.version_evolves h K hi hs hst (lt_add_of_pos_right s (hp t ht)) x
      have w := C.continuousAt ((hi.prod isOpen_univ).mem_nhds
        (show (t,x) ∈ I ×ˢ univ from ⟨ht,mem_univ _⟩))
      exact ⟨E.mono fun _ i => i.1,(w.tendsto.comp
        (h₁.prodMk_nhds (tendsto_const_nhds (x := x)))).congr' (E.mono fun _ i => i.2)⟩)
  have f (t : ℝ) (ht : t ∈ I) (x : X) :
      Integrable (p t x) ν ∧ G.version hi t x = ∫ y, p t x y ∂ν := by
    rw [← e t ht]
    exact q t ht x
  have E : ∀ᵐ t ∂volume, t ∈ I → v t =ᵐ[μ] fun x => ∫ y, p t x y ∂ν := by
    filter_upwards [G.version_agrees h K hi] with t he ht
    exact (he ht).trans (Eventually.of_forall fun x => (f t ht x).2)
  refine ⟨ν,⟨r,n,E,fun t ht x => ⟨(f t ht x).1,(P t ht x).trans_eq (f t ht x).2⟩,
    C.congr fun q hq => (f q.1 hq.1 q.2).2.symm⟩,?_⟩
  rintro ρ ⟨r',_,e',i,_⟩
  obtain ⟨t,ht⟩ := h0.exists
  exact K.measure_unique h d m hA hΛ hδ L h0 (hp t ht) o (i t ht o).1 (f t ht o).1 e' E
end Kernel
end
end LiYau.FormData.IsDirichlet
